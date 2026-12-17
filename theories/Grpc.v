(** * gRPC over HTTP/2: the message layer.

    gRPC (the "gRPC over HTTP2" protocol document, PROTOCOL-HTTP2.md in
    grpc/grpc) runs on an HTTP/2 stream and adds one layer of framing on
    top of it.  This file is that layer, built on the HTTP/2 model of
    [H2Wire], [H2Msg], [Hpack] and [Locality]:

    - the request body (the concatenated DATA payloads, [H2Msg.q_body])
      is a sequence of Length-Prefixed-Messages: one Compressed-Flag byte
      (0 or 1), a 4-byte big-endian Message-Length, then that many
      bytes ([drain], [gdecode]);
    - the request header section must say [:method POST], carry
      [te: trailers] and a [content-type] of [application/grpc],
      optionally followed by "+" or ";" and more, and the [:path] is
      "/" Service-Name "/" Method-Name ([grpc_read_req]);
    - the response is Response-Headers, messages and Trailers carrying
      [grpc-status] and [grpc-message], or a single Trailers-Only header
      section that ends the stream ([grpc_read_resp]).

    What is proved:

    - [drain_app], [feed_concat]: a streaming reader that decodes each
      DATA payload as it arrives, keeping the unfinished prefix, reads
      exactly the messages of the concatenated body.  So the HTTP/2
      frame boundaries carry no meaning at this layer, whichever way an
      intermediary re-splits the body.
    - [drain_limit_irrelevant], [gdecode_limit_irrelevant]: the one
      decision point of this layer, the receiver's maximum message size,
      can only reject; it never moves a message boundary.
    - [grpc_server_profile_free]: the whole stack, from bytes on the
      connection to the gRPC call (wire, HPACK, message layer, gRPC
      layer), has no freedom about what it read: two receivers that both
      accept the same bytes read the same call.

    Approximations, in the style of [docs/traceability.md]: message
    payloads stay bytes (no Protocol Buffers); [grpc-message] is kept
    percent-encoded; [grpc-timeout], [grpc-accept-encoding] and other
    optional request headers are metadata like any other; the HTTP
    status mapping is the table of doc/http-grpc-status-mapping.md and
    is used only when [grpc-status] is absent ([grpc_read_resp]); the
    client reading, the protocol grammar ([grpc_resp_conforms]) and the
    status a client synthesizes for a non-gRPC response are kept apart.  gRPC-Web and JSON transcoding are
    out of scope here ([docs/grpc.md]). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec H2Wire H2Msg.
From FvHttp Require Locality Hpack H2Frame H2Resp Downgrade.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition gs (s : String.string) : bytes := String.list_byte_of_string s.

(** ** Length-Prefixed-Message *)

Record gmsg := mkGMsg {
  gm_compressed : bool;
  gm_payload : bytes;
}.

(** Written in Horner form, so that computing it on small lengths stays
    small. *)
Definition be32 (a b c d : byte) : nat :=
  ((bnat a * 256 + bnat b) * 256 + bnat c) * 256 + bnat d.

Inductive gerr :=
| GeBadFlag          (** a Compressed-Flag other than 0 or 1 *)
| GeTooBig.          (** above the receiver's maximum message size *)

(** The messages complete in [x], and the unfinished rest. *)
Inductive drain_result :=
| DOk (ms : list gmsg) (tail : bytes)
| DErr (e : gerr).

(** [lim n = true] iff a message of [n] bytes is accepted. *)
Fixpoint drain_fuel (lim : nat -> bool) (fuel : nat) (x : bytes) : drain_result :=
  match fuel with
  | 0 => DOk [] x
  | S f =>
      match x with
      | fl :: a :: b :: c :: d :: rest =>
          if 1 <? bnat fl then DErr GeBadFlag
          else if negb (lim (be32 a b c d)) then DErr GeTooBig
          else
            match take (be32 a b c d) rest with
            | None => DOk [] x
            | Some (pl, rest') =>
                match drain_fuel lim f rest' with
                | DOk ms t => DOk (mkGMsg (Nat.eqb (bnat fl) 1) pl :: ms) t
                | e => e
                end
            end
      | _ => DOk [] x
      end
  end.

Definition drain (lim : nat -> bool) (x : bytes) : drain_result :=
  drain_fuel lim (S (length x)) x.

Lemma drain_fuel_enough lim f1 :
  forall f2 x, length x < f1 -> length x < f2 ->
  drain_fuel lim f1 x = drain_fuel lim f2 x.
Proof.
  induction f1 as [|f1 IH]; intros f2 x H1 H2; [lia|].
  destruct f2 as [|f2]; [lia|].
  cbn [drain_fuel].
  destruct x as [|fl [|a [|b [|c [|d rest]]]]]; try reflexivity.
  destruct (1 <? bnat fl); [reflexivity|].
  destruct (negb (lim (be32 a b c d))); [reflexivity|].
  destruct (take (be32 a b c d) rest) as [[pl rest']|] eqn:T; [|reflexivity].
  destruct (take_length _ _ _ _ T) as [_ Hx]. subst rest.
  cbn [length] in H1, H2. rewrite length_app in H1, H2.
  rewrite (IH f2 rest') by lia. reflexivity.
Qed.

Lemma drain_fuel_suffix lim f :
  forall x ms t, drain_fuel lim f x = DOk ms t -> exists p, x = p ++ t.
Proof.
  induction f as [|f IH]; intros x ms t H.
  - cbn in H. injection H as _ <-. exists []. reflexivity.
  - cbn [drain_fuel] in H.
    destruct x as [|fl [|a [|b [|c [|d rest]]]]];
      try (injection H as _ <-; exists []; reflexivity).
    destruct (1 <? bnat fl); [discriminate|].
    destruct (negb (lim (be32 a b c d))); [discriminate|].
    destruct (take (be32 a b c d) rest) as [[pl rest']|] eqn:T;
      [|injection H as _ <-; exists []; reflexivity].
    destruct (drain_fuel lim f rest') as [ms' t'|e] eqn:E; [|discriminate].
    injection H as _ <-.
    destruct (IH rest' ms' t' E) as [p Hp].
    destruct (take_length _ _ _ _ T) as [_ Hx].
    exists (fl :: a :: b :: c :: d :: pl ++ p).
    rewrite Hx, Hp. cbn. rewrite app_assoc. reflexivity.
Qed.

Lemma take_app n u v pl r :
  take n u = Some (pl, r) -> take n (u ++ v) = Some (pl, r ++ v).
Proof.
  revert u pl r. induction n as [|n IH]; intros u pl r H.
  - cbn in H. injection H as <- <-. reflexivity.
  - destruct u as [|b u]; [discriminate|]. cbn in H |- *.
    destruct (take n u) as [[pl' r']|] eqn:E; [|discriminate].
    injection H as <- <-. rewrite (IH u pl' r' E). reflexivity.
Qed.

(** Sequencing two drains. *)
Definition dthen (r : drain_result) (k : bytes -> drain_result) : drain_result :=
  match r with
  | DErr e => DErr e
  | DOk ms t =>
      match k t with
      | DOk ms' t' => DOk (ms ++ ms') t'
      | DErr e => DErr e
      end
  end.

Lemma dthen_incomplete lim f x y :
  drain_fuel lim (S f) x = DOk [] x ->
  dthen (drain_fuel lim (S f) x) (fun t => drain_fuel lim (S f) (t ++ y))
  = drain_fuel lim (S f) (x ++ y).
Proof.
  intros E. rewrite E. cbn [dthen app].
  destruct (drain_fuel lim (S f) (x ++ y)); reflexivity.
Qed.

Lemma drain_fuel_cons lim f fl a b c d rest :
  drain_fuel lim (S f) (fl :: a :: b :: c :: d :: rest) =
  if 1 <? bnat fl then DErr GeBadFlag
  else if negb (lim (be32 a b c d)) then DErr GeTooBig
  else
    match take (be32 a b c d) rest with
    | None => DOk [] (fl :: a :: b :: c :: d :: rest)
    | Some (pl, rest') =>
        match drain_fuel lim f rest' with
        | DOk ms t => DOk (mkGMsg (Nat.eqb (bnat fl) 1) pl :: ms) t
        | e => e
        end
    end.
Proof. reflexivity. Qed.

Lemma drain_fuel_app lim f :
  forall x y, length (x ++ y) < f ->
  drain_fuel lim f (x ++ y) = dthen (drain_fuel lim f x) (fun t => drain_fuel lim f (t ++ y)).
Proof.
  induction f as [|f IH]; intros x y Hf; [lia|].
  destruct x as [|fl [|a [|b [|c [|d rest]]]]];
    try (symmetry; apply dthen_incomplete; reflexivity).
  destruct (1 <? bnat fl) eqn:F; [cbn [app]; rewrite !drain_fuel_cons, F; reflexivity|].
  destruct (negb (lim (be32 a b c d))) eqn:L;
    [cbn [app]; rewrite !drain_fuel_cons, F, L; reflexivity|].
  destruct (take (be32 a b c d) rest) as [[pl rest']|] eqn:T.
  - cbn [app]. rewrite !drain_fuel_cons, F, L, T.

    rewrite (take_app _ _ y _ _ T).
    destruct (take_length _ _ _ _ T) as [_ Hx].
    assert (Hl : length (rest' ++ y) < f).
    { rewrite Hx in Hf. cbn [length app] in Hf. rewrite !length_app in *. lia. }
    rewrite (IH rest' y Hl).
    destruct (drain_fuel lim f rest') as [ms t|e] eqn:E; [|reflexivity].
    cbn [dthen].
    destruct (drain_fuel_suffix _ _ _ _ _ E) as [p Hp].
    assert (Ht : length (t ++ y) < f)
      by (rewrite Hp in Hl; rewrite !length_app in *; lia).
    rewrite (drain_fuel_enough lim f (S f) (t ++ y) Ht) by lia.
    destruct (drain_fuel lim (S f) (t ++ y)); reflexivity.
  - symmetry. apply dthen_incomplete. rewrite drain_fuel_cons, F, L, T. reflexivity.
Qed.

(** Reading [x ++ y] is reading [x], then reading what [x] left over
    followed by [y]. *)
Theorem drain_app lim x y :
  drain lim (x ++ y) = dthen (drain lim x) (fun t => drain lim (t ++ y)).
Proof.
  unfold drain.
  rewrite (drain_fuel_app lim (S (length (x ++ y))) x y) by lia.
  rewrite (drain_fuel_enough lim (S (length (x ++ y))) (S (length x)) x)
    by (rewrite ?length_app; lia).
  destruct (drain_fuel lim (S (length x)) x) as [ms t|e] eqn:E; [|reflexivity].
  cbn [dthen].
  destruct (drain_fuel_suffix _ _ _ _ _ E) as [p Hp].
  rewrite (drain_fuel_enough lim (S (length (x ++ y))) (S (length (t ++ y))) (t ++ y))
    by (subst x; rewrite !length_app; lia).
  reflexivity.
Qed.

(** ** A streaming reader
    A receiver that does not wait for END_STREAM: on each DATA payload
    it appends the payload to what it kept, hands over every message
    now complete, and keeps the rest. *)
Fixpoint feed (lim : nat -> bool) (ms : list gmsg) (buf : bytes) (chunks : list bytes)
  : drain_result :=
  match chunks with
  | [] => DOk ms buf
  | c :: cs =>
      match drain lim (buf ++ c) with
      | DErr e => DErr e
      | DOk ms' t => feed lim (ms ++ ms') t cs
      end
  end.

Definition prepend (ms : list gmsg) (r : drain_result) : drain_result :=
  match r with
  | DOk ms' t => DOk (ms ++ ms') t
  | DErr e => DErr e
  end.

(** What a reader keeps is an unfinished message: reading it again
    yields nothing and keeps all of it. *)
Lemma drain_fuel_tail lim f :
  forall x ms t, length x < f -> drain_fuel lim f x = DOk ms t ->
  drain lim t = DOk [] t.
Proof.
  induction f as [|f IH]; intros x ms t Hf H; [lia|].
  destruct x as [|fl [|a [|b [|c [|d rest]]]]];
    try (cbn in H; injection H as _ <-; reflexivity).
  rewrite drain_fuel_cons in H.
  destruct (1 <? bnat fl) eqn:F; [discriminate|].
  destruct (negb (lim (be32 a b c d))) eqn:L; [discriminate|].
  destruct (take (be32 a b c d) rest) as [[pl rest']|] eqn:T.
  - destruct (drain_fuel lim f rest') as [ms' t'|e] eqn:E; [|discriminate].
    injection H as _ <-.
    destruct (take_length _ _ _ _ T) as [_ Hx]. subst rest.
    cbn [length] in Hf. rewrite length_app in Hf.
    exact (IH rest' ms' t' ltac:(lia) E).
  - injection H as _ <-. unfold drain. rewrite drain_fuel_cons, F, L, T. reflexivity.
Qed.

Lemma drain_tail lim x ms t : drain lim x = DOk ms t -> drain lim t = DOk [] t.
Proof. intros H. exact (drain_fuel_tail lim (S (length x)) x ms t ltac:(lia) H). Qed.

Lemma feed_drain lim chunks :
  forall ms buf, drain lim buf = DOk [] buf ->
  feed lim ms buf chunks = prepend ms (drain lim (buf ++ concat chunks)).
Proof.
  induction chunks as [|c cs IH]; intros ms buf Hb.
  - cbn [feed concat]. rewrite app_nil_r, Hb. cbn. rewrite app_nil_r. reflexivity.
  - cbn [feed concat]. rewrite app_assoc, (drain_app lim (buf ++ c) (concat cs)).
    destruct (drain lim (buf ++ c)) as [ms' t|e] eqn:E; [|reflexivity].
    rewrite (IH (ms ++ ms') t (drain_tail _ _ _ _ E)).
    cbn [dthen]. destruct (drain lim (t ++ concat cs)); cbn; [|reflexivity].
    rewrite app_assoc. reflexivity.
Qed.

(** The streaming reader reads the concatenated body, message for
    message and error for error, however the body was cut into DATA
    payloads. *)
Theorem feed_concat lim chunks : feed lim [] [] chunks = drain lim (concat chunks).
Proof.
  rewrite feed_drain by reflexivity. cbn [app prepend].
  destruct (drain lim (concat chunks)); reflexivity.
Qed.

Corollary feed_split_free lim ch1 ch2 :
  concat ch1 = concat ch2 -> feed lim [] [] ch1 = feed lim [] [] ch2.
Proof. intros E. rewrite !feed_concat, E. reflexivity. Qed.

(** ** The whole body
    At END_STREAM the body must end on a message boundary; an
    unfinished message is a protocol error (status INTERNAL). *)
Inductive gdec :=
| MsgsOk (ms : list gmsg)
| MsgsErr (e : gerr)
| MsgsTrunc.

Definition gdecode (lim : nat -> bool) (x : bytes) : gdec :=
  match drain lim x with
  | DOk ms [] => MsgsOk ms
  | DOk _ _ => MsgsTrunc
  | DErr e => MsgsErr e
  end.

(** ** The size limit only rejects *)
Lemma drain_fuel_limit_irrelevant l1 l2 f :
  forall x ms1 t1 ms2 t2,
  drain_fuel l1 f x = DOk ms1 t1 -> drain_fuel l2 f x = DOk ms2 t2 ->
  ms1 = ms2 /\ t1 = t2.
Proof.
  induction f as [|f IH]; intros x ms1 t1 ms2 t2 H1 H2.
  - cbn in H1, H2. injection H1 as <- <-. injection H2 as <- <-. split; reflexivity.
  - destruct x as [|fl [|a [|b [|c [|d rest]]]]];
      try (cbn in H1, H2; injection H1 as <- <-; injection H2 as <- <-; split; reflexivity).
    rewrite drain_fuel_cons in H1, H2.
    destruct (1 <? bnat fl); [discriminate|].
    destruct (negb (l1 (be32 a b c d))); [discriminate|].
    destruct (negb (l2 (be32 a b c d))); [discriminate|].
    destruct (take (be32 a b c d) rest) as [[pl rest']|].
    + destruct (drain_fuel l1 f rest') as [m1 u1|] eqn:E1; [|discriminate].
      destruct (drain_fuel l2 f rest') as [m2 u2|] eqn:E2; [|discriminate].
      injection H1 as <- <-. injection H2 as <- <-.
      destruct (IH _ _ _ _ _ E1 E2) as [-> ->]. split; reflexivity.
    + injection H1 as <- <-. injection H2 as <- <-. split; reflexivity.
Qed.

Theorem drain_limit_irrelevant l1 l2 x ms1 t1 ms2 t2 :
  drain l1 x = DOk ms1 t1 -> drain l2 x = DOk ms2 t2 -> ms1 = ms2 /\ t1 = t2.
Proof. apply drain_fuel_limit_irrelevant. Qed.

Theorem gdecode_limit_irrelevant l1 l2 x ms1 ms2 :
  gdecode l1 x = MsgsOk ms1 -> gdecode l2 x = MsgsOk ms2 -> ms1 = ms2.
Proof.
  unfold gdecode.
  destruct (drain l1 x) as [m1 [|b1 u1]|] eqn:E1; try discriminate.
  destruct (drain l2 x) as [m2 [|b2 u2]|] eqn:E2; try discriminate.
  intros H1 H2. injection H1 as <-. injection H2 as <-.
  exact (proj1 (drain_limit_irrelevant _ _ _ _ _ _ _ E1 E2)).
Qed.

(** ** Examples
    Two messages, "hi" uncompressed and an empty compressed one, cut
    across three DATA payloads at the worst places: inside the first
    prefix, and between the second prefix and nothing. *)
Definition no_lim : nat -> bool := fun _ => true.

Definition ex_body : bytes :=
  [x00; x00; x00; x00; x02; x68; x69; x01; x00; x00; x00; x00].

Example ex_body_whole :
  gdecode no_lim ex_body = MsgsOk [mkGMsg false [x68; x69]; mkGMsg true []].
Proof. vm_compute. reflexivity. Qed.

Example ex_body_split :
  feed no_lim [] [] [[x00; x00]; [x00; x00; x02; x68; x69; x01]; [x00; x00; x00; x00]]
  = DOk [mkGMsg false [x68; x69]; mkGMsg true []] [].
Proof. vm_compute. reflexivity. Qed.

Example ex_trunc : gdecode no_lim [x00; x00; x00; x00; x03; x68] = MsgsTrunc.
Proof. vm_compute. reflexivity. Qed.

Example ex_bad_flag : gdecode no_lim [x02; x00; x00; x00; x00] = MsgsErr GeBadFlag.
Proof. vm_compute. reflexivity. Qed.

(** A receiver whose limit is 3 bytes (implementations default to
    4 MiB): a 4-byte message is refused at its prefix. *)
Example ex_too_big :
  gdecode (fun n => n <=? 3) [x00; x00; x00; x00; x04] = MsgsErr GeTooBig.
Proof. vm_compute. reflexivity. Qed.

(** ** The request *)

Definition values (n : bytes) (fs : list field) : list bytes :=
  map snd (filter (fun f => bytes_eqb (fst f) n) fs).

Definition s_post : bytes := gs "POST".
Definition s_content_type : bytes := gs "content-type".
Definition s_app_grpc : bytes := gs "application/grpc".
Definition s_grpc_encoding : bytes := gs "grpc-encoding".
Definition s_identity : bytes := gs "identity".

Fixpoint strip_prefix (p x : bytes) : option bytes :=
  match p, x with
  | [], _ => Some x
  | b :: p', c :: x' => if byte_eqb b c then strip_prefix p' x' else None
  | _ :: _, [] => None
  end.

(** Content-Type: "application/grpc" [("+proto" / "+json" / {custom})];
    implementations also accept parameters after ";". *)
Definition ctype_ok (v : bytes) : bool :=
  match strip_prefix s_app_grpc v with
  | Some [] => true
  | Some (b :: _) => byte_eqb b x2b || byte_eqb b x3b
  | None => false
  end.

Fixpoint break_slash (l : bytes) : bytes * bytes :=
  match l with
  | [] => ([], [])
  | b :: r =>
      if byte_eqb b x2f then ([], l)
      else let (u, w) := break_slash r in (b :: u, w)
  end.

(** Path: "/" Service-Name "/" {method name}, both non-empty; the
    method name is what follows the last "/". *)
Definition path_ok (v : bytes) : bool :=
  match v with
  | b :: r =>
      byte_eqb b x2f
      && match break_slash (rev r) with
         | (mrev, _ :: srev) => negb (Nat.eqb (length mrev) 0) && negb (Nat.eqb (length srev) 0)
         | _ => false
         end
  | [] => false
  end.

(** Fields that are part of the protocol rather than metadata the
    application sees. *)
Definition reserved (n : bytes) : bool :=
  bytes_eqb n te_name || bytes_eqb n s_content_type
  || bytes_eqb n cl_name || bytes_eqb n host_name.

Record gcall := mkGCall {
  g_path : bytes;
  g_ctype : bytes;
  g_meta : list field;           (** custom metadata, in order *)
  g_msgs : list gmsg;
}.

(** Compressed-Flag 1 needs a [grpc-encoding] other than identity. *)
Definition compression_ok (fs : list field) (ms : list gmsg) : bool :=
  negb (existsb gm_compressed ms)
  || match values s_grpc_encoding fs with
     | e :: _ => negb (bytes_eqb e s_identity)
     | [] => false
     end.

(** The gRPC reading of an HTTP/2 request that the message layer
    ([H2Msg.accept]) accepted. *)
Definition grpc_read_req (lim : nat -> bool) (q : h2req) : option gcall :=
  if bytes_eqb (q_method q) s_post
     && existsb (bytes_eqb trailers_value) (values te_name (q_fields q))
     && path_ok (q_path q)
  then
    match values s_content_type (q_fields q) with
    | [ct] =>
        if ctype_ok ct then
          match gdecode lim (q_body q) with
          | MsgsOk ms =>
              if compression_ok (q_fields q) ms
              then Some (mkGCall (q_path q) ct
                           (filter (fun f => negb (reserved (fst f))) (q_fields q)) ms)
              else None
          | _ => None
          end
        else None
    | _ => None
    end
  else None.

Lemma grpc_read_req_limit_free l1 l2 q c1 c2 :
  grpc_read_req l1 q = Some c1 -> grpc_read_req l2 q = Some c2 -> c1 = c2.
Proof.
  unfold grpc_read_req.
  destruct (_ && _ && _); [|discriminate].
  destruct (values s_content_type (q_fields q)) as [|ct [|]]; try discriminate.
  destruct (ctype_ok ct); [|discriminate].
  destruct (gdecode l1 (q_body q)) as [m1| |] eqn:E1; try discriminate.
  destruct (gdecode l2 (q_body q)) as [m2| |] eqn:E2; try discriminate.
  rewrite (gdecode_limit_irrelevant _ _ _ _ _ E1 E2).
  destruct (compression_ok _ m2); [|discriminate].
  intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

(** ** The whole server side
    Bytes on the connection, through the HTTP/2 front end of [Locality]
    (wire, HPACK, message layer), to the gRPC call. *)
Definition grpc_server (h : Hpack.hprofile) (ok : nat -> bool) (verify : bool)
  (p : mprofile) (lim : nat -> bool) (sid : nat) (x : bytes) : option gcall :=
  match Locality.pipeline (Hpack.hdecode h) ok verify p sid x with
  | Some q => grpc_read_req lim q
  | None => None
  end.

(** Every decision point of the stack, from the frame size and padding
    check to the HPACK table size, the field validation levels and the
    message size limit, only decides whether: two gRPC servers that both
    accept the same bytes read the same call. *)
Theorem grpc_server_profile_free h1 h2 ok1 ok2 v1 v2 p1 p2 l1 l2 sid x c1 c2 :
  grpc_server h1 ok1 v1 p1 l1 sid x = Some c1 ->
  grpc_server h2 ok2 v2 p2 l2 sid x = Some c2 ->
  c1 = c2.
Proof.
  unfold grpc_server.
  destruct (Locality.pipeline (Hpack.hdecode h1) ok1 v1 p1 sid x) as [q1|] eqn:P1;
    [|discriminate].
  destruct (Locality.pipeline (Hpack.hdecode h2) ok2 v2 p2 sid x) as [q2|] eqn:P2;
    [|discriminate].
  assert (q1 = q2) as <- by exact (Hpack.f_layer_adds_no_point _ _ _ _ _ _ _ _ _ _ _ _ P1 P2).
  apply grpc_read_req_limit_free.
Qed.

(** The same with the connection's HPACK state ([Hpack.pipeline_st]):
    from any compression state, not only a fresh connection, two gRPC
    servers that both accept the same stream read the same call and
    leave the same decoder state. *)
Definition grpc_server_st (h : Hpack.hprofile) (ok : nat -> bool) (verify : bool)
  (p : mprofile) (lim : nat -> bool) (st : Hpack.hstate) (sid : nat) (x : bytes)
  : option Hpack.hstate * option gcall :=
  match Hpack.pipeline_st h ok verify p st sid x with
  | (s, Some q) => (s, grpc_read_req lim q)
  | (s, None) => (s, None)
  end.

Theorem grpc_server_st_profile_free h1 h2 ok1 ok2 v1 v2 p1 p2 l1 l2 st sid x s1 s2 c1 c2 :
  grpc_server_st h1 ok1 v1 p1 l1 st sid x = (Some s1, Some c1) ->
  grpc_server_st h2 ok2 v2 p2 l2 st sid x = (Some s2, Some c2) ->
  s1 = s2 /\ c1 = c2.
Proof.
  unfold grpc_server_st.
  destruct (Hpack.pipeline_st h1 ok1 v1 p1 st sid x) as [u1 [q1|]] eqn:P1; [|discriminate].
  destruct (Hpack.pipeline_st h2 ok2 v2 p2 st sid x) as [u2 [q2|]] eqn:P2; [|discriminate].
  destruct u1 as [w1|], u2 as [w2|];
    try (intros H; injection H as H; discriminate).
  destruct (Hpack.pipeline_st_profile_free h1 h2 ok1 ok2 v1 v2 p1 p2 st sid x w1 q1 w2 q2 P1 P2)
    as [<- <-].
  intros H1 H2. injection H1 as <- G1. injection H2 as <- G2. split; [reflexivity|].
  exact (grpc_read_req_limit_free l1 l2 q1 c1 c2 G1 G2).
Qed.

(** ** The response *)

Definition s_status : bytes := gs ":status".
Definition s_200 : bytes := gs "200".
Definition s_grpc_status : bytes := gs "grpc-status".
Definition s_grpc_message : bytes := gs "grpc-message".

Record gresp := mkGResp {
  r_code : nat;                  (** the gRPC status code *)
  r_message : bytes;             (** grpc-message, still percent-encoded *)
  r_msgs : list gmsg;
}.

(** doc/http-grpc-status-mapping.md: what a client reports when the
    HTTP status is not 200. *)
Definition http_to_grpc (st : bytes) : nat :=
  if bytes_eqb st (gs "400") then 13                       (** INTERNAL *)
  else if bytes_eqb st (gs "401") then 16                  (** UNAUTHENTICATED *)
  else if bytes_eqb st (gs "403") then 7                   (** PERMISSION_DENIED *)
  else if bytes_eqb st (gs "404") then 12                  (** UNIMPLEMENTED *)
  else if bytes_eqb st (gs "429") || bytes_eqb st (gs "502")
          || bytes_eqb st (gs "503") || bytes_eqb st (gs "504") then 14   (** UNAVAILABLE *)
  else 2.                                                  (** UNKNOWN *)

(** What a section says about [grpc-status]: a single decimal value
    (with [grpc-message], if any), nothing at all, or something that
    cannot be a status (repeated, or not a number). *)
Inductive gstat := GsGiven (n : nat) (m : bytes) | GsAbsent | GsBad.

Definition grpc_status_in (fs : list field) : gstat :=
  match values s_grpc_status fs with
  | [] => GsAbsent
  | [v] =>
      match decimal v with
      | Some n => GsGiven n (match values s_grpc_message fs with m :: _ => m | [] => [] end)
      | None => GsBad
      end
  | _ => GsBad
  end.

(** The response's Content-Type, if it is a gRPC one. *)
Definition grpc_ctype (hs : list field) : bool :=
  match values s_content_type hs with
  | [ct] => ctype_ok ct
  | _ => false
  end.

(** The status a client synthesizes when the response carries none:
    the table, for every HTTP status including 200 (UNKNOWN: "200 is
    UNKNOWN because there should be a grpc-status in case of truly OK
    response"). *)
Definition synth (st : bytes) : gresp := mkGResp (http_to_grpc st) [] [].

(** The client's reading of one response stream: the header fields
    (with [:status]), the DATA payloads, and the trailer fields if a
    trailer section ended the stream.  A header section that ends the
    stream by itself ([data = []], no trailers, [H2Wire.assemble]'s
    first case) is Trailers-Only.

    The order of the checks is the protocol document's:

    - doc/http-grpc-status-mapping.md: "If grpc-status was provided, it
      _must_ be used"; the HTTP-to-gRPC table is "to be used _only_ for
      clients that received a response that did not include
      grpc-status".  So the HTTP status is consulted only when
      [grpc-status] is absent, and then for 200 as for any other code.
    - PROTOCOL-HTTP2.md: "Trailers-Only -> HTTP-Status Content-Type
      Trailers", the same Content-Type as Response-Headers.  A response
      whose Content-Type is not gRPC's is not a gRPC response; the
      document expects "broken deployments" to send "a variety of
      non-GRPC content-types" and says implementations "must synthesize
      a Status", so the status is the table's, on both paths alike.
    - "If the Message-Encoding header is omitted then the
      Compressed-Flag must be 0": the response's [grpc-encoding] is in
      its header section, so [compression_ok] is checked against it as
      it is for requests.

    [None] is a protocol violation the client reports as INTERNAL: no
    single [:status], an unreadable [grpc-status], or a message layer
    that does not decode (bad length prefix, flag out of range, a
    compressed message with no encoding). *)
Definition grpc_read_resp (lim : nat -> bool) (hs : list field) (data : list bytes)
  (tr : option (list field)) : option gresp :=
  match values s_status hs with
  | [st] =>
      if negb (grpc_ctype hs) then Some (synth st)
      else
        match data, tr with
        | [], None =>                                   (** Trailers-Only *)
            match grpc_status_in hs with
            | GsGiven n m => Some (mkGResp n m [])
            | GsAbsent => Some (synth st)
            | GsBad => None
            end
        | _, Some t =>
            match grpc_status_in t with
            | GsGiven n m =>
                match gdecode lim (concat data) with
                | MsgsOk ms => if compression_ok hs ms then Some (mkGResp n m ms) else None
                | _ => None
                end
            | GsAbsent => Some (synth st)
            | GsBad => None
            end
        | _ :: _, None => Some (synth st)   (** ended without trailers *)
        end
  | _ => None
  end.

(** The F03 rule: a valid [grpc-status] is what the client reports,
    whatever the HTTP status -- a 503 carrying [grpc-status: 5] is
    NOT_FOUND, not UNAVAILABLE. *)
Theorem grpc_status_wins_trailers_only lim st hs n m :
  values s_status hs = [st] -> grpc_ctype hs = true ->
  grpc_status_in hs = GsGiven n m ->
  grpc_read_resp lim hs [] None = Some (mkGResp n m []).
Proof.
  intros S C G. unfold grpc_read_resp. rewrite S, C, G. reflexivity.
Qed.

Theorem grpc_status_wins_trailers lim st hs data t n m ms :
  values s_status hs = [st] -> grpc_ctype hs = true ->
  grpc_status_in t = GsGiven n m ->
  gdecode lim (concat data) = MsgsOk ms -> compression_ok hs ms = true ->
  grpc_read_resp lim hs data (Some t) = Some (mkGResp n m ms).
Proof.
  intros S C G D K. unfold grpc_read_resp. rewrite S, C.
  destruct data as [|d data]; rewrite G, D, K; reflexivity.
Qed.

(** Without [grpc-status], the table: 200 reads as UNKNOWN (2). *)
Theorem missing_status_uses_table lim st hs :
  values s_status hs = [st] -> grpc_status_in hs = GsAbsent ->
  grpc_read_resp lim hs [] None = Some (synth st).
Proof.
  intros S G. unfold grpc_read_resp. rewrite S.
  destruct (grpc_ctype hs); cbn [negb]; [rewrite G|]; reflexivity.
Qed.

Theorem ok_without_status_is_unknown : http_to_grpc s_200 = 2.
Proof. vm_compute. reflexivity. Qed.

(** F06: Trailers-Only is held to the same Content-Type as a response
    with headers: without a gRPC Content-Type, the status is synthesized
    from the HTTP status, on both paths. *)
Theorem non_grpc_ctype_synthesized lim st hs data tr :
  values s_status hs = [st] -> grpc_ctype hs = false ->
  grpc_read_resp lim hs data tr = Some (synth st).
Proof. intros S C. unfold grpc_read_resp. rewrite S, C. reflexivity. Qed.

(** A compressed message in a response whose header section declares no
    [grpc-encoding] (or identity) is a protocol error. *)
Theorem compressed_response_needs_encoding lim st hs data t n m ms :
  values s_status hs = [st] -> grpc_ctype hs = true ->
  grpc_status_in t = GsGiven n m ->
  gdecode lim (concat data) = MsgsOk ms -> existsb gm_compressed ms = true ->
  values s_grpc_encoding hs = [] ->
  grpc_read_resp lim hs data (Some t) = None.
Proof.
  intros S C G D K E. unfold grpc_read_resp. rewrite S, C.
  assert (compression_ok hs ms = false) as Hk
    by (unfold compression_ok; rewrite K, E; reflexivity).
  destruct data as [|d data]; rewrite G, D, Hk; reflexivity.
Qed.

(** ** [grpc-message] percent-decoding

    PROTOCOL-HTTP2.md: "Status-Message -> 'grpc-message' Percent-Encoded"
    and "When decoding invalid values, implementations MUST NOT error or
    throw away the message.  At worst, the implementation can abort
    decoding the status message altogether such that the user would
    received the raw percent-encoded form."  [r_message] stays the
    field's bytes as sent; [grpc_message_text] is what a client shows.
    A [%] not followed by two hex digits is kept as it is, which is the
    "do not error" rule.  (An earlier version left the message encoded
    and listed that as an approximation -- G6 of the independent-case
    check.) *)
Definition hexval (b : byte) : option nat :=
  let n := Byte.to_nat b in
  if Nat.leb 48 n && Nat.leb n 57 then Some (n - 48)
  else if Nat.leb 65 n && Nat.leb n 70 then Some (n - 55)
  else if Nat.leb 97 n && Nat.leb n 102 then Some (n - 87)
  else None.

Fixpoint pct_decode (x : bytes) : bytes :=
  match x with
  | b :: tl =>
      match tl with
      | h :: l :: rest =>
          if byte_eqb b x25 then
            match hexval h, hexval l with
            | Some a, Some c =>
                match Byte.of_nat (a * 16 + c) with
                | Some d => d :: pct_decode rest
                | None => b :: pct_decode tl
                end
            | _, _ => b :: pct_decode tl
            end
          else b :: pct_decode tl
      | _ => x
      end
  | [] => []
  end.

Definition grpc_message_text (r : gresp) : bytes := pct_decode (r_message r).

(** Decoding never fails, and a message with no [%] is read as sent. *)
Theorem pct_decode_plain x : forallb (fun b => negb (byte_eqb b x25)) x = true -> pct_decode x = x.
Proof.
  induction x as [|b tl IH]; [reflexivity|].
  cbn [forallb]. intros H. apply andb_prop in H as [Hb Ht].
  apply negb_true_iff in Hb. specialize (IH Ht).
  destruct tl as [|h [|l rest]]; [reflexivity|reflexivity|].
  cbn [pct_decode]. rewrite Hb. f_equal. exact IH.
Qed.

Example ex_pct_decode : pct_decode (gs "a%20b%zz%4") = gs "a b%zz%4".
Proof. vm_compute. reflexivity. Qed.

(** ** The client's whole response stream

    [grpc_read_resp] takes a response already cut into its header
    section, DATA and trailers.  Two things a gRPC client sees on the
    stream come before that cut:

    - http-grpc-status-mapping.md: "1xx should have the entire header
      skipped and a subsequent header be read" -- RFC 9113 §8.1's
      interim responses;
    - PROTOCOL-HTTP2.md, "Errors": a RST_STREAM before the stream ends
      is reported with the status its error code maps to -- except
      STREAM_CLOSED, for which the table says "No mapping as there is no
      open stream to propagate to.  Implementations should log."

    [grpc_client] reads a stream's events in order: header sections
    (with END_STREAM), DATA (with END_STREAM) and RST_STREAM.  Every
    header section goes through [H2Resp.resp_headers], the HTTP/2
    response state machine, so the gRPC reading inherits its rules
    rather than restating them: a 101 is rejected (RFC 9113 §8.6), an
    interim response that ends the stream is malformed, a header section
    after the final one must end the stream (the trailers).  The outcome
    distinguishes four things a client can end with: a status
    ([GStatus]), a protocol violation ([GMalformed], reported as
    INTERNAL), no status at all from a stream that has ended
    ([GNoStatus]: it was reset with STREAM_CLOSED), and a stream that has
    not ended yet ([GPending]).  A
    RST_STREAM after the end of the stream does not reach the client's
    reading, as in [H2Resp.rst_keeps_complete].

    An earlier version classified 1xx by itself (so 101 fell through to
    the ordinary path) and mapped STREAM_CLOSED to INTERNAL; R02 and R01
    of the second external review. *)
Inductive gevent :=
| GHeaders (fs : list field) (es : bool)
| GData (b : bytes) (es : bool)
| GRst (e : H2Frame.errcode).

(** [GPending] and [GNoStatus] were one outcome before T04 of the third
    external review: a stream that has not ended yet and a stream reset
    with STREAM_CLOSED both had no status.  They differ in what comes
    next -- the first may still end with a status, the second never will
    ([grpc_final_is_final], [grpc_pending_iff], [grpc_no_status_iff]). *)
Inductive gout := GStatus (r : gresp) | GMalformed | GNoStatus | GPending.

(** PROTOCOL-HTTP2.md's table: REFUSED_STREAM -> UNAVAILABLE, CANCEL ->
    CANCELLED, ENHANCE_YOUR_CALM -> RESOURCE_EXHAUSTED,
    INADEQUATE_SECURITY -> PERMISSION_DENIED, STREAM_CLOSED -> no
    mapping, every other code (NO_ERROR, PROTOCOL_ERROR, INTERNAL_ERROR,
    ...) -> INTERNAL. *)
Definition rst_to_grpc (e : H2Frame.errcode) : option nat :=
  match e with
  | H2Frame.REFUSED_STREAM => Some 14
  | H2Frame.CANCEL => Some 1
  | H2Frame.ENHANCE_YOUR_CALM => Some 8
  | H2Frame.INADEQUATE_SECURITY => Some 7
  | H2Frame.STREAM_CLOSED => None
  | _ => Some 13
  end.

Definition rst_out (e : H2Frame.errcode) : gout :=
  match rst_to_grpc e with
  | Some n => GStatus (mkGResp n [] [])
  | None => GNoStatus
  end.

Definition of_read (o : option gresp) : gout :=
  match o with Some r => GStatus r | None => GMalformed end.

(** The HTTP/2 response state machine's verdict on a header section. *)
Definition hstage (st : H2Resp.rstage) (hs : list field) (es : bool)
  : option H2Resp.rstage :=
  match values s_status hs with
  | [v] =>
      match H2Resp.status_code v with
      | Some c => H2Resp.resp_headers st es c
      | None => None
      end
  | _ => None
  end.

(** ** The HTTP/2 reading of the response stream (T03)

    The third external review (T03) found that [grpc_client] took only
    the stage decision of [H2Resp.resp_headers] from the HTTP/2 layer:
    a trailer section with a pseudo-header field (RFC 9113 §8.3), a
    request pseudo-header in a response, a field that fails the §8.2
    checks or a Content-Length that disagrees with the DATA (§8.1.1)
    reached the gRPC reading unchecked.  So [grpc_client] is now the
    composition of two readers:

    - [h2_resp_stream]: the HTTP/2 client's reading of one response
      stream -- the header-section stages of [H2Resp.resp_headers], each
      header section checked as it arrives ([h2_section_ok]: the
      [:status] projection and the §8.2 field checks), and the complete
      response checked whole by [H2Resp.accept_resp], with the method
      of the request it answers, POST (PROTOCOL-HTTP2.md: ":method
      POST").  Its outcome is a complete, valid response ([HrOk]), a
      reset ([HrReset]), malformed ([HrMalformed]) or not yet ended
      ([HrOpen]);
    - [grpc_of_h2]: gRPC's reading of that outcome.

    [grpc_client_factors] says this holds by construction;
    [grpc_status_is_h2_valid] is the statement the review asked for:
    a status read off a response means that response is one an HTTP/2
    client accepts under [H2Resp.accept_resp], or a reset with a mapped
    code.  The HTTP/2 rules are inherited, not restated: there is no
    gRPC-specific copy of any of them. *)
Definition post_m : bytes := gs "POST".

(** The HTTP/2 message profile the cross-check driver reads responses
    with: the strictest reading of RFC 9113 §8.2-§8.3. *)
Definition grpc_h2_profile : mprofile :=
  mkMProfile Downgrade.VFull Downgrade.VFull Downgrade.PlSyntax true.

Lemma grpc_h2_profile_strict : grpc_h2_profile = p_strict.
Proof. reflexivity. Qed.

Inductive h2rs :=
| HrOk (hs : list field) (data : list bytes) (tr : option (list field))
| HrReset (e : H2Frame.errcode)
| HrMalformed
| HrOpen.

Definition trl (tr : option (list field)) : list field :=
  match tr with Some t => t | None => [] end.

(** A complete response, judged whole by the HTTP/2 message layer. *)
Definition h2_complete (p : mprofile) (hs : list field) (data : list bytes)
  (tr : option (list field)) : h2rs :=
  match H2Resp.accept_resp p post_m hs data (trl tr) with
  | Some _ => HrOk hs data tr
  | None => HrMalformed
  end.

(** A header section that does not end the stream, judged as it
    arrives: what [H2Resp.accept_resp] checks of the section alone. *)
Definition h2_section_ok (p : mprofile) (hs : list field) : bool :=
  match H2Resp.project_resp hs [] [] with
  | Some (_, r) => field_checks p (H2Resp.p_fields r)
  | None => false
  end.

(** After the final response's header section: DATA, then trailers or a
    DATA frame that ends the stream.  A header section here is the
    trailer section, so it must end the stream -- exactly
    [H2Resp.resp_headers RFinal] ([trailers_follow_h2resp]). *)
Fixpoint h2_resp_body (p : mprofile) (hs : list field) (acc : list bytes)
  (evs : list gevent) : h2rs :=
  match evs with
  | [] => HrOpen
  | GData b true :: _ => h2_complete p hs (acc ++ [b]) None
  | GData b false :: evs' => h2_resp_body p hs (acc ++ [b]) evs'
  | GHeaders t es :: _ => if es then h2_complete p hs acc (Some t) else HrMalformed
  | GRst e :: _ => HrReset e
  end.

Fixpoint h2_resp_from (p : mprofile) (st : H2Resp.rstage) (evs : list gevent) : h2rs :=
  match evs with
  | [] => HrOpen
  | GHeaders hs es :: evs' =>
      match hstage st hs es with
      | None => HrMalformed
      | Some H2Resp.RInterim =>
          if h2_section_ok p hs then h2_resp_from p H2Resp.RInterim evs' else HrMalformed
      | Some H2Resp.RDone => h2_complete p hs [] None
      | Some _ => if h2_section_ok p hs then h2_resp_body p hs [] evs' else HrMalformed
      end
  | GData _ _ :: _ => HrMalformed
  | GRst e :: _ => HrReset e
  end.

Definition h2_resp_stream (p : mprofile) (evs : list gevent) : h2rs :=
  h2_resp_from p H2Resp.RStart evs.

(** gRPC's reading of the HTTP/2 outcome. *)
Definition grpc_of_h2 (lim : nat -> bool) (r : h2rs) : gout :=
  match r with
  | HrOk hs data tr => of_read (grpc_read_resp lim hs data tr)
  | HrReset e => rst_out e
  | HrMalformed => GMalformed
  | HrOpen => GPending
  end.

Definition grpc_client_from (p : mprofile) (lim : nat -> bool) (st : H2Resp.rstage)
  (evs : list gevent) : gout :=
  grpc_of_h2 lim (h2_resp_from p st evs).

Definition grpc_client (p : mprofile) (lim : nat -> bool) (evs : list gevent) : gout :=
  grpc_client_from p lim H2Resp.RStart evs.

Theorem grpc_client_factors p lim evs :
  grpc_client p lim evs = grpc_of_h2 lim (h2_resp_stream p evs).
Proof. reflexivity. Qed.

(** Every [HrOk] is a response [H2Resp.accept_resp] accepts. *)
Lemma h2_complete_ok p hs data tr hs' data' tr' :
  h2_complete p hs data tr = HrOk hs' data' tr' ->
  hs' = hs /\ data' = data /\ tr' = tr
  /\ exists r, H2Resp.accept_resp p post_m hs data (trl tr) = Some r.
Proof.
  unfold h2_complete. destruct (H2Resp.accept_resp p post_m hs data (trl tr)) as [r|] eqn:A;
    [|discriminate].
  intros E. injection E as <- <- <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists r. reflexivity.
Qed.

Lemma h2_resp_body_ok p hs acc evs hs' data tr :
  h2_resp_body p hs acc evs = HrOk hs' data tr ->
  exists r, H2Resp.accept_resp p post_m hs' data (trl tr) = Some r.
Proof.
  revert acc. induction evs as [|ev evs IH]; intros acc; cbn [h2_resp_body]; [discriminate|].
  destruct ev as [t es|b es|e].
  - destruct es; [|discriminate].
    intros H. destruct (h2_complete_ok _ _ _ _ _ _ _ H) as (-> & -> & -> & K). exact K.
  - destruct es; [|apply IH].
    intros H. destruct (h2_complete_ok _ _ _ _ _ _ _ H) as (-> & -> & -> & K). exact K.
  - discriminate.
Qed.

Theorem h2_resp_ok_valid p st evs hs data tr :
  h2_resp_from p st evs = HrOk hs data tr ->
  exists r, H2Resp.accept_resp p post_m hs data (trl tr) = Some r.
Proof.
  revert st. induction evs as [|ev evs IH]; intros st; cbn [h2_resp_from]; [discriminate|].
  destruct ev as [hs0 es|b es|e]; [|discriminate|discriminate].
  destruct (hstage st hs0 es) as [[| | |]|]; try discriminate.
  - destruct (h2_section_ok p hs0); [apply h2_resp_body_ok|discriminate].
  - destruct (h2_section_ok p hs0); [apply IH|discriminate].
  - destruct (h2_section_ok p hs0); [apply h2_resp_body_ok|discriminate].
  - intros H. destruct (h2_complete_ok _ _ _ _ _ _ _ H) as (-> & -> & -> & K). exact K.
Qed.

(** T03: a status read off a response stream means either that the
    stream carried a complete response the HTTP/2 client accepts, or
    that it was reset with a code PROTOCOL-HTTP2.md maps. *)
Theorem grpc_status_is_h2_valid p lim evs g :
  grpc_client p lim evs = GStatus g ->
  (exists hs data tr r, h2_resp_stream p evs = HrOk hs data tr
     /\ H2Resp.accept_resp p post_m hs data (trl tr) = Some r
     /\ grpc_read_resp lim hs data tr = Some g)
  \/ (exists e n, h2_resp_stream p evs = HrReset e /\ rst_to_grpc e = Some n
      /\ g = mkGResp n [] []).
Proof.
  rewrite grpc_client_factors.
  destruct (h2_resp_stream p evs) as [hs data tr|e| |] eqn:S; cbn [grpc_of_h2].
  - unfold of_read. destruct (grpc_read_resp lim hs data tr) as [g'|] eqn:R; [|discriminate].
    intros E. injection E as <-. left.
    destruct (h2_resp_ok_valid _ _ _ _ _ _ S) as [r A].
    exists hs, data, tr, r. split; [reflexivity|]. split; [exact A|exact R].
  - unfold rst_out. destruct (rst_to_grpc e) as [n|] eqn:R; [|discriminate].
    intros E. injection E as <-. right. exists e, n.
    split; [reflexivity|]. split; [exact R|reflexivity].
  - discriminate.
  - discriminate.
Qed.

(** Whatever the HTTP/2 layer finds malformed, the gRPC client does too. *)
Theorem h2_malformed_is_grpc_malformed p lim evs :
  h2_resp_stream p evs = HrMalformed -> grpc_client p lim evs = GMalformed.
Proof. intros H. rewrite grpc_client_factors, H. reflexivity. Qed.

(** ** Waiting and terminated without a status (T04)

    An event ends the stream if it carries END_STREAM or is a reset.
    [GPending] is exactly "the HTTP/2 stream has not ended" and says
    that no event so far ended it; [GNoStatus] is exactly a reset with
    STREAM_CLOSED; and every outcome other than [GPending] is final: no
    later event changes it. *)
Definition ev_ends (ev : gevent) : bool :=
  match ev with GHeaders _ es | GData _ es => es | GRst _ => true end.

Theorem grpc_pending_iff p lim evs :
  grpc_client p lim evs = GPending <-> h2_resp_stream p evs = HrOpen.
Proof.
  rewrite grpc_client_factors. split; [|intros ->; reflexivity].
  destruct (h2_resp_stream p evs) as [hs data tr|e| |]; cbn [grpc_of_h2]; try reflexivity.
  - unfold of_read. destruct (grpc_read_resp lim hs data tr); discriminate.
  - unfold rst_out. destruct (rst_to_grpc e); discriminate.
  - discriminate.
Qed.

Theorem grpc_no_status_iff p lim evs :
  grpc_client p lim evs = GNoStatus <-> h2_resp_stream p evs = HrReset H2Frame.STREAM_CLOSED.
Proof.
  rewrite grpc_client_factors. split; [|intros ->; reflexivity].
  destruct (h2_resp_stream p evs) as [hs data tr|e| |]; cbn [grpc_of_h2].
  - unfold of_read. destruct (grpc_read_resp lim hs data tr); discriminate.
  - unfold rst_out. destruct (rst_to_grpc e) eqn:R; [discriminate|].
    intros _. destruct e; cbn in R; try discriminate R; reflexivity.
  - discriminate.
  - discriminate.
Qed.

Lemma h2_resp_body_open p hs acc evs :
  h2_resp_body p hs acc evs = HrOpen -> forall ev, In ev evs -> ev_ends ev = false.
Proof.
  revert acc. induction evs as [|ev evs IH]; intros acc; cbn [h2_resp_body]; [intros _ ev []|].
  destruct ev as [t es|b es|e].
  - destruct es; [unfold h2_complete; destruct (H2Resp.accept_resp _ _ _ _ _); discriminate|discriminate].
  - destruct es; [unfold h2_complete; destruct (H2Resp.accept_resp _ _ _ _ _); discriminate|].
    intros H ev' [<-|I]; [reflexivity|exact (IH _ H ev' I)].
  - discriminate.
Qed.

Lemma h2_resp_from_open p st evs :
  h2_resp_from p st evs = HrOpen -> forall ev, In ev evs -> ev_ends ev = false.
Proof.
  revert st. induction evs as [|ev evs IH]; intros st; cbn [h2_resp_from]; [intros _ ev []|].
  destruct ev as [hs es|b es|e]; [|discriminate|discriminate].
  destruct (hstage st hs es) as [s|] eqn:S; [|discriminate].
  assert (Es : s <> H2Resp.RDone -> es = false).
  { intros N. unfold hstage in S. destruct (values s_status hs) as [|v [|]]; try discriminate.
    destruct (H2Resp.status_code v) as [c|]; [|discriminate].
    destruct st; cbn [H2Resp.resp_headers] in S;
      repeat match type of S with context [if ?b then _ else _] => destruct b end;
      try discriminate; injection S as <-; try reflexivity; congruence. }
  destruct s.
  - destruct (h2_section_ok p hs); [|discriminate].
    intros H ev' [<-|I]; [apply Es; discriminate|exact (h2_resp_body_open _ _ _ _ H ev' I)].
  - destruct (h2_section_ok p hs); [|discriminate].
    intros H ev' [<-|I]; [apply Es; discriminate|exact (IH _ H ev' I)].
  - destruct (h2_section_ok p hs); [|discriminate].
    intros H ev' [<-|I]; [apply Es; discriminate|exact (h2_resp_body_open _ _ _ _ H ev' I)].
  - unfold h2_complete. destruct (H2Resp.accept_resp _ _ _ _ _); discriminate.
Qed.

(** A client still waiting has seen no event that ends the stream. *)
Theorem grpc_pending_no_end p lim evs :
  grpc_client p lim evs = GPending -> forall ev, In ev evs -> ev_ends ev = false.
Proof. intros H. apply grpc_pending_iff in H. exact (h2_resp_from_open _ _ _ H). Qed.

Lemma h2_resp_body_final p hs acc evs more :
  h2_resp_body p hs acc evs <> HrOpen ->
  h2_resp_body p hs acc (evs ++ more) = h2_resp_body p hs acc evs.
Proof.
  revert acc. induction evs as [|ev evs IH]; intros acc; cbn [h2_resp_body app];
    [intros H; exfalso; apply H; reflexivity|].
  destruct ev as [t es|b es|e]; [reflexivity| |reflexivity].
  destruct es; [reflexivity|apply IH].
Qed.

Lemma h2_resp_from_final p st evs more :
  h2_resp_from p st evs <> HrOpen ->
  h2_resp_from p st (evs ++ more) = h2_resp_from p st evs.
Proof.
  revert st. induction evs as [|ev evs IH]; intros st; cbn [h2_resp_from app];
    [intros H; exfalso; apply H; reflexivity|].
  destruct ev as [hs es|b es|e]; [|reflexivity|reflexivity].
  destruct (hstage st hs es) as [[| | |]|]; try reflexivity;
    destruct (h2_section_ok p hs); try reflexivity;
    first [apply IH | apply h2_resp_body_final].
Qed.

(** Every outcome other than [GPending] is final. *)
Theorem grpc_final_is_final p lim evs more :
  grpc_client p lim evs <> GPending ->
  grpc_client p lim (evs ++ more) = grpc_client p lim evs.
Proof.
  intros H. rewrite !grpc_client_factors. unfold h2_resp_stream.
  rewrite h2_resp_from_final; [reflexivity|].
  intros E. apply H. apply grpc_pending_iff. exact E.
Qed.

Example ex_pending_then_status :
  grpc_client p_strict (fun _ => true)
    [GHeaders [(gs ":status", gs "200"); (gs "content-type", gs "application/grpc")] false]
  = GPending.
Proof. vm_compute. reflexivity. Qed.

(** R02: every header section the client goes on from is one the HTTP/2
    response state machine accepts, at the stage it is in. *)
Theorem client_follows_h2resp p lim st hs es evs :
  hstage st hs es = None -> grpc_client_from p lim st (GHeaders hs es :: evs) = GMalformed.
Proof. intros H. unfold grpc_client_from. cbn [h2_resp_from]. rewrite H. reflexivity. Qed.

Theorem trailers_follow_h2resp es :
  H2Resp.resp_headers H2Resp.RFinal es 0 = (if es then Some H2Resp.RDone else None).
Proof. destruct es; reflexivity. Qed.

(** In particular §8.6: a 101 is never a gRPC response, interim or
    final. *)
Theorem client_rejects_101 p lim hs es evs :
  values s_status hs = [gs "101"] ->
  grpc_client p lim (GHeaders hs es :: evs) = GMalformed.
Proof.
  intros H. apply client_follows_h2resp. unfold hstage. rewrite H.
  destruct es; reflexivity.
Qed.

(** An interim response (a 1xx other than 101, without END_STREAM) that
    is itself well formed is skipped whole. *)
Theorem interim_skipped p lim st hs evs :
  hstage st hs false = Some H2Resp.RInterim -> h2_section_ok p hs = true ->
  grpc_client_from p lim st (GHeaders hs false :: evs) = grpc_client_from p lim H2Resp.RInterim evs.
Proof.
  intros H K. unfold grpc_client_from. cbn [h2_resp_from]. rewrite H, K. reflexivity.
Qed.

Lemma h2_resp_body_data p hs acc data rest :
  h2_resp_body p hs acc (map (fun b => GData b false) data ++ rest)
  = h2_resp_body p hs (acc ++ data) rest.
Proof.
  revert acc. induction data as [|d data IH]; intros acc.
  - rewrite app_nil_r. reflexivity.
  - cbn [map app h2_resp_body]. rewrite IH, <- app_assoc. reflexivity.
Qed.

(** Without interim responses or resets, [grpc_client] is
    [grpc_read_resp] on a response the HTTP/2 layer accepts: a
    Trailers-Only section, or headers, DATA and trailers. *)
Theorem client_trailers_only p lim hs r :
  hstage H2Resp.RStart hs true = Some H2Resp.RDone ->
  H2Resp.accept_resp p post_m hs [] [] = Some r ->
  grpc_client p lim [GHeaders hs true] = of_read (grpc_read_resp lim hs [] None).
Proof.
  intros H A. unfold grpc_client, grpc_client_from. cbn [h2_resp_from]. rewrite H.
  unfold h2_complete. cbn [trl]. rewrite A. reflexivity.
Qed.

Theorem client_is_read_resp p lim hs data t r :
  hstage H2Resp.RStart hs false = Some H2Resp.RFinal ->
  h2_section_ok p hs = true ->
  H2Resp.accept_resp p post_m hs data t = Some r ->
  grpc_client p lim (GHeaders hs false :: map (fun b => GData b false) data ++ [GHeaders t true])
  = of_read (grpc_read_resp lim hs data (Some t)).
Proof.
  intros H K A. unfold grpc_client, grpc_client_from. cbn [h2_resp_from]. rewrite H, K.
  rewrite h2_resp_body_data. cbn [h2_resp_body app]. unfold h2_complete. cbn [trl].
  rewrite A. reflexivity.
Qed.

(** §8.3, inherited: a trailer section with a pseudo-header field makes
    the response malformed, whatever gRPC would have read in it. *)
Theorem client_rejects_pseudo_in_trailers p lim hs data t :
  hstage H2Resp.RStart hs false = Some H2Resp.RFinal ->
  existsb (fun f => is_pseudo (fst f)) t = true ->
  grpc_client p lim (GHeaders hs false :: map (fun b => GData b false) data ++ [GHeaders t true])
  = GMalformed.
Proof.
  intros H P. unfold grpc_client, grpc_client_from. cbn [h2_resp_from]. rewrite H.
  destruct (h2_section_ok p hs); [|reflexivity].
  rewrite h2_resp_body_data. cbn [h2_resp_body app]. unfold h2_complete. cbn [trl].
  unfold H2Resp.accept_resp, H2Resp.project_resp. rewrite P. reflexivity.
Qed.

(** §8.3, inherited: a request pseudo-header field in a response header
    section makes it malformed, at any stage. *)
Theorem client_rejects_request_pseudo p lim st v hs es evs :
  grpc_client_from p lim st (GHeaders ((pname PkMethod, v) :: hs) es :: evs) = GMalformed.
Proof.
  unfold grpc_client_from. cbn [h2_resp_from].
  assert (K : h2_section_ok p ((pname PkMethod, v) :: hs) = false) by reflexivity.
  destruct (hstage st ((pname PkMethod, v) :: hs) es) as [[| | |]|]; rewrite ?K; try reflexivity.
Qed.

(** G3: a reset before the stream ends is the reset's status, whatever
    came before it -- for every code the table maps. *)
Theorem rst_before_end_is_its_status p lim hs data e n :
  hstage H2Resp.RStart hs false = Some H2Resp.RFinal ->
  h2_section_ok p hs = true ->
  rst_to_grpc e = Some n ->
  grpc_client p lim (GHeaders hs false :: map (fun b => GData b false) data ++ [GRst e])
  = GStatus (mkGResp n [] []).
Proof.
  intros H K R. unfold grpc_client, grpc_client_from. cbn [h2_resp_from]. rewrite H, K.
  rewrite h2_resp_body_data. cbn [h2_resp_body grpc_of_h2]. unfold rst_out. rewrite R.
  reflexivity.
Qed.

(** R01: STREAM_CLOSED is the one code with no mapping, so a stream
    reset with it ends with no status, never with INTERNAL. *)
Theorem stream_closed_has_no_status p lim hs data :
  hstage H2Resp.RStart hs false = Some H2Resp.RFinal ->
  h2_section_ok p hs = true ->
  grpc_client p lim (GHeaders hs false :: map (fun b => GData b false) data
                       ++ [GRst H2Frame.STREAM_CLOSED])
  = GNoStatus.
Proof.
  intros H K. unfold grpc_client, grpc_client_from. cbn [h2_resp_from]. rewrite H, K.
  rewrite h2_resp_body_data. reflexivity.
Qed.

Theorem rst_to_grpc_none_iff e : rst_to_grpc e = None <-> e = H2Frame.STREAM_CLOSED.
Proof. destruct e; cbn; split; congruence. Qed.

Example ex_rst_refused :
  grpc_client p_strict (fun _ => true)
    [GHeaders [(gs ":status", gs "200"); (gs "content-type", gs "application/grpc")] false;
     GRst H2Frame.REFUSED_STREAM]
  = GStatus (mkGResp 14 [] []).
Proof. vm_compute. reflexivity. Qed.

Example ex_interim_then_trailers_only :
  grpc_client p_strict (fun _ => true)
    [GHeaders [(gs ":status", gs "100")] false;
     GHeaders [(gs ":status", gs "200"); (gs "content-type", gs "application/grpc");
               (gs "grpc-status", gs "5")] true]
  = GStatus (mkGResp 5 [] []).
Proof. vm_compute. reflexivity. Qed.

Example ex_101_rejected :
  grpc_client p_strict (fun _ => true)
    [GHeaders [(gs ":status", gs "101")] false;
     GHeaders [(gs ":status", gs "200"); (gs "content-type", gs "application/grpc");
               (gs "grpc-status", gs "0")] true]
  = GMalformed.
Proof. vm_compute. reflexivity. Qed.

(** §8.1.1, inherited: a Content-Length that disagrees with the DATA. *)
Example ex_cl_mismatch_rejected :
  grpc_client p_strict (fun _ => true)
    [GHeaders [(gs ":status", gs "200"); (gs "content-type", gs "application/grpc");
               (gs "content-length", gs "9")] false;
     GData [x00; x00; x00; x00; x00] false;
     GHeaders [(gs "grpc-status", gs "0")] true]
  = GMalformed.
Proof. vm_compute. reflexivity. Qed.

(** §8.2, inherited: a connection-specific field in the trailers. *)
Example ex_connection_in_trailers_rejected :
  grpc_client p_strict (fun _ => true)
    [GHeaders [(gs ":status", gs "200"); (gs "content-type", gs "application/grpc")] false;
     GData [x00; x00; x00; x00; x00] false;
     GHeaders [(gs "grpc-status", gs "0"); (gs "connection", gs "close")] true]
  = GMalformed.
Proof. vm_compute. reflexivity. Qed.

(** The protocol grammar, as a predicate apart from the client's reading:
    a conforming response has [:status 200], a gRPC Content-Type, a
    [grpc-status] in its trailers (or in its only section), messages
    that decode and a Compressed-Flag consistent with [grpc-encoding].
    The client reading of a conforming response is the status the server
    sent, never a synthesized one. *)
Definition grpc_resp_conforms (lim : nat -> bool) (hs : list field)
  (data : list bytes) (tr : option (list field)) : bool :=
  match values s_status hs with
  | [st] =>
      bytes_eqb st s_200 && grpc_ctype hs
      && match data, tr with
         | [], None => match grpc_status_in hs with GsGiven _ _ => true | _ => false end
         | _, Some t =>
             match grpc_status_in t, gdecode lim (concat data) with
             | GsGiven _ _, MsgsOk ms => compression_ok hs ms
             | _, _ => false
             end
         | _ :: _, None => false
         end
  | _ => false
  end.

Theorem conforming_response_reports_sent_status lim hs data tr :
  grpc_resp_conforms lim hs data tr = true ->
  exists n m ms, grpc_read_resp lim hs data tr = Some (mkGResp n m ms)
    /\ grpc_status_in (match tr with Some t => t | None => hs end) = GsGiven n m.
Proof.
  unfold grpc_resp_conforms, grpc_read_resp.
  destruct (values s_status hs) as [|st [|]]; try discriminate.
  destruct (bytes_eqb st s_200); [|discriminate].
  destruct (grpc_ctype hs); [|discriminate]. cbn [andb negb].
  destruct data as [|d data], tr as [t|]; cbn beta iota.
  all: try discriminate.
  all: first [ destruct (grpc_status_in t) as [n m| |]; try discriminate;
               destruct (gdecode lim (concat _)) as [ms| |]; try discriminate;
               intros K; rewrite K; exists n, m, ms; split; reflexivity
             | destruct (grpc_status_in hs) as [n m| |]; try discriminate;
               intros _; exists n, m, []; split; reflexivity ].
Qed.

(** The reading sees only five names. *)
Definition resp_name (n : bytes) : bool :=
  bytes_eqb n s_status || bytes_eqb n s_content_type
  || bytes_eqb n s_grpc_status || bytes_eqb n s_grpc_message
  || bytes_eqb n s_grpc_encoding.

Lemma named_filter n g fs :
  g n = true ->
  filter (fun f : field => bytes_eqb (fst f) n) (filter (fun f : field => g (fst f)) fs)
  = filter (fun f : field => bytes_eqb (fst f) n) fs.
Proof.
  intros Hg. induction fs as [|f fs IH]; [reflexivity|].
  cbn [filter]. destruct (g (fst f)) eqn:G.
  - cbn [filter]. destruct (bytes_eqb (fst f) n); rewrite IH; reflexivity.
  - destruct (bytes_eqb (fst f) n) eqn:E; [|exact IH].
    apply bytes_eqb_eq in E. rewrite E, Hg in G. discriminate.
Qed.

Lemma values_filter n g fs :
  g n = true -> values n (filter (fun f : field => g (fst f)) fs) = values n fs.
Proof. intros Hg. unfold values. f_equal. exact (named_filter n g fs Hg). Qed.

(** A header filter that keeps those five names changes nothing in the
    reading. *)
Theorem grpc_read_resp_filter lim g hs data tr :
  (forall n, resp_name n = true -> g n = true) ->
  grpc_read_resp lim (filter (fun f : field => g (fst f)) hs) data
    (option_map (filter (fun f : field => g (fst f))) tr)
  = grpc_read_resp lim hs data tr.
Proof.
  intros Hg.
  assert (V : forall n, resp_name n = true ->
                forall l, values n (filter (fun f : field => g (fst f)) l) = values n l)
    by (intros n Hn l; apply values_filter; apply Hg; exact Hn).
  assert (S : forall l, grpc_status_in (filter (fun f : field => g (fst f)) l) = grpc_status_in l).
  { intros l. unfold grpc_status_in.
    rewrite (V s_grpc_status eq_refl), (V s_grpc_message eq_refl). reflexivity. }
  assert (K : forall ms, compression_ok (filter (fun f : field => g (fst f)) hs) ms
                         = compression_ok hs ms).
  { intros ms. unfold compression_ok. rewrite (V s_grpc_encoding eq_refl). reflexivity. }
  assert (C : grpc_ctype (filter (fun f : field => g (fst f)) hs) = grpc_ctype hs).
  { unfold grpc_ctype. rewrite (V s_content_type eq_refl). reflexivity. }
  unfold grpc_read_resp.
  rewrite (V s_status eq_refl), C, S.
  destruct tr as [t|]; cbn [option_map]; [rewrite S|];
    destruct (gdecode lim (concat data)); try reflexivity;
    rewrite ?K; reflexivity.
Qed.

(** The reading of the body depends on the DATA payloads only through
    their concatenation, and on whether there was any DATA frame. *)
Theorem grpc_read_resp_rechunk lim hs d1 d2 tr :
  concat d1 = concat d2 -> (d1 = [] <-> d2 = []) ->
  grpc_read_resp lim hs d1 tr = grpc_read_resp lim hs d2 tr.
Proof.
  intros C E. unfold grpc_read_resp. rewrite C.
  destruct d1 as [|a1 d1], d2 as [|a2 d2]; try reflexivity.
  - destruct E as [E _]. discriminate (E eq_refl).
  - destruct E as [_ E]. discriminate (E eq_refl).
Qed.

(** Examples: a unary response, and the same status as Trailers-Only. *)
Definition ex_hs : list field := [(s_status, s_200); (s_content_type, s_app_grpc)].
Definition ex_ok : list field := [(s_grpc_status, gs "0")].

Example ex_resp_unary :
  grpc_read_resp no_lim ex_hs [[x00; x00; x00; x00; x02; x68; x69]] (Some ex_ok)
  = Some (mkGResp 0 [] [mkGMsg false [x68; x69]]).
Proof. vm_compute. reflexivity. Qed.

Example ex_resp_trailers_only :
  grpc_read_resp no_lim (ex_hs ++ [(s_grpc_status, gs "5")]) [] None
  = Some (mkGResp 5 [] []).
Proof. vm_compute. reflexivity. Qed.

(** A header section without END_STREAM and no trailers: the status is
    missing, so the table gives UNKNOWN for the 200. *)
Example ex_resp_no_trailers :
  grpc_read_resp no_lim ex_hs [[]] None = Some (mkGResp 2 [] []).
Proof. vm_compute. reflexivity. Qed.

(** F03: a 503 that carries grpc-status 5 is NOT_FOUND; the same 503
    without it is UNAVAILABLE. *)
Example ex_resp_503_with_status :
  grpc_read_resp no_lim [(s_status, gs "503"); (s_content_type, s_app_grpc);
                         (s_grpc_status, gs "5")] [] None = Some (mkGResp 5 [] [])
  /\ grpc_read_resp no_lim [(s_status, gs "503"); (s_content_type, s_app_grpc)] [] None
     = Some (mkGResp 14 [] []).
Proof. split; vm_compute; reflexivity. Qed.

(** F06: Trailers-Only without a gRPC Content-Type: the grpc-status in
    it is not read, the 200 is UNKNOWN. *)
Example ex_trailers_only_needs_ctype :
  grpc_read_resp no_lim [(s_status, s_200); (s_grpc_status, gs "0")] [] None
  = Some (mkGResp 2 [] []).
Proof. vm_compute. reflexivity. Qed.

(** A compressed message (flag 1) with no grpc-encoding in the response
    headers, and the same with gzip declared. *)
Example ex_resp_compression :
  grpc_read_resp no_lim ex_hs [[x01; x00; x00; x00; x01; x68]] (Some ex_ok) = None
  /\ grpc_read_resp no_lim (ex_hs ++ [(s_grpc_encoding, gs "gzip")])
       [[x01; x00; x00; x00; x01; x68]] (Some ex_ok)
     = Some (mkGResp 0 [] [mkGMsg true [x68]]).
Proof. split; vm_compute; reflexivity. Qed.

Example ex_resp_503 :
  grpc_read_resp no_lim [(s_status, gs "503")] [] None = Some (mkGResp 14 [] []).
Proof. vm_compute. reflexivity. Qed.

Example ex_req_checks :
  path_ok (gs "/pkg.Svc/Method") = true /\ path_ok (gs "/Method") = false
  /\ path_ok (gs "/pkg.Svc/") = false
  /\ ctype_ok (gs "application/grpc+proto") = true
  /\ ctype_ok (gs "application/grpc;charset=utf-8") = true
  /\ ctype_ok (gs "application/grpcx") = false
  /\ ctype_ok (gs "application/json") = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
