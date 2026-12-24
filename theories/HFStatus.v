(** * HF-I-B, status codes (HF16-HF19, RFC 9110 §15)

    What a status code says, and what a server owes when it sends it:

    - HF16: the five classes, and how a recipient reads a code it does
      not know ([interpret]);
    - HF17: framing by status and method ([Framed]), interim responses
      ([InterimOk]);
    - HF18: redirection, both sides ([RedirectOk], [Follows]);
    - HF19: the situation each standard error code names ([situation]),
      when it holds ([Holds]) and what the response owes ([ErrorOk]).

    [response] and the rules of [Server.server_ok] are the HTTP/1.1
    writer's; [one_ok_framed] and [one_ok_interim] place them here. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Cache CacheMore Origin Server HFContext.
Import ListNotations.

(** ** Classes and unknown codes (HF16) *)

Inductive sclass := Informational | Successful | Redirection | ClientError | ServerError.

Definition sclass_of (st : nat) : option sclass :=
  if st <? 100 then None else if st <? 200 then Some Informational else if st <? 300 then Some Successful
  else if st <? 400 then Some Redirection else if st <? 500 then Some ClientError
  else if st <? 600 then Some ServerError else None.

(** §15: a client reads a code outside 100-599 as a 5xx (SHOULD). *)
Definition recv_class (st : nat) : sclass := match sclass_of st with Some c => c | None => ServerError end.

Definition x00 (c : sclass) : nat :=
  match c with Informational => 100 | Successful => 200 | Redirection => 300 | ClientError => 400 | ServerError => 500 end.

(** §15: "treat an unrecognized status code as being equivalent to the
    x00 status code of that class"; [u] is what the recipient knows. *)
Definition interpret (u : nat -> bool) (st : nat) : nat := if u st then st else x00 (recv_class st).

(** The codes RFC 9110 defines. *)
Definition standard_status : list nat :=
  [100; 101; 200; 201; 202; 203; 204; 205; 206; 300; 301; 302; 303; 304; 305; 306; 307; 308;
   400; 401; 402; 403; 404; 405; 406; 407; 408; 409; 410; 411; 412; 413; 414; 415; 416; 417; 418; 421; 422; 426;
   500; 501; 502; 503; 504; 505].
Definition is_standard (st : nat) : bool := existsb (Nat.eqb st) standard_status.

Theorem standard_valid st : is_standard st = true -> exists c, sclass_of st = Some c.
Proof.
  unfold is_standard. rewrite existsb_exists. intros (y & I & E). apply Nat.eqb_eq in E. subst y.
  cbn in I. repeat (destruct I as [<-|I]; [eexists; reflexivity|]). destruct I.
Qed.

Lemma sclass_x00 c : sclass_of (x00 c) = Some c.
Proof. destruct c; reflexivity. Qed.

(** Whatever the recipient knows, it gets the class right. *)
Theorem interpret_class u st : recv_class (interpret u st) = recv_class st.
Proof.
  unfold interpret. destruct (u st); [reflexivity|]. unfold recv_class at 1. rewrite sclass_x00. reflexivity.
Qed.

Theorem interpret_idem u st : interpret u (interpret u st) = interpret u st.
Proof. unfold interpret at 1. rewrite interpret_class. unfold interpret. 
  destruct (u st) eqn:E; [rewrite E; reflexivity|destruct (u (x00 (recv_class st))); reflexivity].
Qed.

Lemma sclass_info st : sclass_of st = Some Informational <-> 100 <= st < 200.
Proof.
  unfold sclass_of. destruct (st <? 100) eqn:A; [apply Nat.ltb_lt in A; split; [discriminate|lia]|].
  apply Nat.ltb_ge in A. destruct (st <? 200) eqn:B; [apply Nat.ltb_lt in B; split; [lia|reflexivity]|].
  apply Nat.ltb_ge in B. split; [|lia].
  destruct (st <? 300), (st <? 400), (st <? 500), (st <? 600); discriminate.
Qed.

(** A recipient that knows 101 takes the same responses for interim ones
    as the exchange reader of [Response] does: an unknown 1xx never ends
    the exchange, nothing else is skipped. *)
Theorem interpret_interim u st : u 101 = true -> interim (interpret u st) = interim st.
Proof.
  intros U. unfold interpret. destruct (u st) eqn:E; [reflexivity|].
  assert (N : st <> 101) by congruence. unfold recv_class.
  assert (O : ~ 100 <= st < 200 -> interim st = false).
  { intros X. unfold interim. destruct (Nat.leb_spec 100 st); [|reflexivity].
    destruct (Nat.ltb_spec st 200); [lia|reflexivity]. }
  destruct (sclass_of st) as [c|] eqn:C; [destruct (sclass_info st) as [I _]; destruct c|];
    try (rewrite O; [reflexivity|intros X; apply sclass_info in X; congruence]).
  specialize (I C). unfold interim at 2. destruct (Nat.leb_spec 100 st); [|lia]. destruct (Nat.ltb_spec st 200); [|lia].
  destruct (Nat.eqb_spec st 101); [congruence|reflexivity].
Qed.

(** §15.1: the heuristically cacheable codes are all final and standard;
    [Cache.heur_status] is that list. *)
Theorem heur_standard st : In st heur_status -> is_standard st = true /\ interim st = false.
Proof. cbn. intros I. repeat (destruct I as [<-|I]; [split; reflexivity|]). destruct I. Qed.

(** ** Framing by status and method (HF17, §8.6, §9.3.2, §9.3.6, §15.2-15.4) *)

Definition values (n : bytes) (r : resp) : list bytes := field_values n (rfields r).

(** No content after HEAD, 1xx, 204, 304 and a tunnel ([RSer.bodiless])
    and with 205; no Content-Length in 1xx, 204 and a 2xx to CONNECT;
    no Transfer-Encoding in a 2xx to CONNECT, 1xx and 204 (RFC 9112 §6.1);
    a Content-Length on content is its length.  For HEAD and 304 the
    value is a matter of the GET response: [HFMethod.HeadOf],
    [HFProcessing.Length304]. *)
Record Framed (m : bytes) (r : resp) : Prop := mkFramed {
  fr_empty : bodiless m (status r) = true \/ status r = 205 -> rbody r = [];
  fr_no_length : no_cl m (status r) = true -> values s_content_length r = [] /\ values s_transfer_encoding r = [];
  fr_length : bodiless m (status r) = false -> values s_content_length r = [] \/ cl_ok (rfields r) (rbody r) = true
}.

Definition to_resp (r : response) : resp := mkResp (rsp_status r) (rsp_fields r) (rsp_body r).

(** An error comes with an explanation, except to HEAD (§15.5, §15.6;
    SHOULD).  What it says is for its reader; [note] stands for any. *)
Definition note : bytes := [x21].
Definition Explained (lv : level) (q : request) (r : resp) : Prop :=
  lv = Should -> req_method q <> s_HEAD_c -> rbody r <> [].

Lemma framed_bare m r : values s_content_length r = [] -> values s_transfer_encoding r = [] ->
  (bodiless m (status r) = true \/ status r = 205 -> rbody r = []) -> Framed m r.
Proof. intros H1 H2 H3. constructor; auto. Qed.

Lemma bodiless_error m st : m <> s_HEAD_c -> 400 <= st -> bodiless m st = false.
Proof.
  intros M L. unfold bodiless, tunnel, no_body.
  replace (bytes_eqb m s_HEAD) with false by (symmetry; apply not_true_iff_false; intros X; apply bytes_eqb_eq in X; exact (M X)).
  destruct (Nat.ltb_spec st 300); [lia|]. destruct (Nat.ltb_spec st 200); [lia|].
  destruct (Nat.eqb_spec st 101); [lia|]. destruct (Nat.eqb_spec st 204); [lia|]. destruct (Nat.eqb_spec st 304); [lia|].
  rewrite !andb_false_r. reflexivity.
Qed.

(** An error response a server can always write: [note] unless HEAD. *)
Definition err_body (q : request) : bytes := if bytes_eqb (req_method q) s_HEAD_c then [] else note.
Lemma err_framed q st fs : 400 <= st -> field_values s_content_length fs = [] -> field_values s_transfer_encoding fs = [] ->
  Framed (req_method q) (mkResp st fs (err_body q)).
Proof.
  intros L H1 H2. apply framed_bare; [exact H1|exact H2|]. cbn [status rbody]. unfold err_body.
  destruct (bytes_eqb (req_method q) s_HEAD_c) eqn:M; [reflexivity|]. intros [B|B]; [|lia].
  rewrite bodiless_error in B; [discriminate| |exact L]. intros X. apply bytes_eqb_eq in X. congruence.
Qed.
Lemma err_explained lv q st fs : Explained lv q (mkResp st fs (err_body q)).
Proof.
  intros _ N. cbn. unfold err_body. destruct (bytes_eqb (req_method q) s_HEAD_c) eqn:M; [|discriminate].
  apply bytes_eqb_eq in M. congruence.
Qed.

(** ** Interim responses (HF17, §15.2, §7.8) *)

Definition InterimOk (q : request) (r : resp) : Prop :=
  100 <= status r < 200 /\ 1 <= snd (req_version q) /\ Framed (req_method q) r /\
  (status r = 101 ->
     elems_lower s_upgrade (rfields r) <> [] /\
     forall u, In u (elems_lower s_upgrade (rfields r)) -> In u (elems_lower s_upgrade (req_fields q))).

Lemma mem_In u l : mem u l = true <-> In u l.
Proof.
  unfold mem. rewrite existsb_exists. split.
  - intros (y & I & E). apply bytes_eqb_eq in E. subst. exact I.
  - intros I. exists u. split; [exact I|apply bytes_eqb_eq; reflexivity].
Qed.

Theorem one_ok_framed q r : one_ok q r = true -> Framed (req_method q) (to_resp r).
Proof.
  intros H. pose proof (one_ok_rser _ _ H) as R. unfold one_ok in H. unfold rser_ok in R. rewrite !andb_true_iff in H, R.
  destruct H as [_ [[H205 _] _]]. destruct R as [[[_ TE] _] F]. unfold rframe_ok in F.
  assert (T : field_values s_transfer_encoding (rsp_fields r) = []) by (destruct (field_values _ _); [reflexivity|discriminate]).
  constructor; unfold values; cbn [to_resp status rfields rbody].
  - intros [B|E].
    + rewrite B in F. apply andb_true_iff in F as [F _]. destruct (rsp_body r); [reflexivity|discriminate].
    + rewrite E in H205. cbn in H205. destruct (rsp_body r); [reflexivity|discriminate].
  - intros N. assert (B : bodiless (req_method q) (rsp_status r) = true).
    { unfold no_cl in N. unfold bodiless, no_body. destruct (tunnel _ _); [reflexivity|]. cbn in *.
      apply orb_true_iff in N as [N|N]; rewrite N; rewrite ?orb_true_r; reflexivity. }
    rewrite B, N in F. rewrite !andb_true_iff in F. destruct F as [_ [F _]]. cbn in F. split; [|exact T].
    destruct (field_values s_content_length (rsp_fields r)); [reflexivity|discriminate].
  - intros B. rewrite B in F. apply andb_true_iff in F as [_ F]. right. exact F.
Qed.

Theorem one_ok_interim q r : one_ok q r = true -> is_1xx (rsp_status r) = true -> InterimOk q (to_resp r).
Proof.
  intros H I. pose proof (one_ok_framed _ _ H) as F. unfold one_ok in H. rewrite !andb_true_iff in H.
  destruct H as [[[[[_ V] S] _] _] _]. rewrite I in V. cbn [negb orb] in V. apply Nat.leb_le in V.
  unfold is_1xx in I. apply andb_true_iff in I as [I1 I2]. apply Nat.leb_le in I1. apply Nat.ltb_lt in I2.
  split; [cbn; lia|]. split; [exact V|]. split; [exact F|]. cbn [to_resp status rfields]. intros E. rewrite E in S. cbn [Nat.eqb negb orb] in S.
  
  rewrite !andb_true_iff in S. destruct S as [[_ S1] S2]. split.
  - intros X. rewrite X in S1. discriminate.
  - intros u Hu. rewrite forallb_forall in S2. apply mem_In. exact (S2 u Hu).
Qed.

(** §15: interim responses, then one final one; a 101 ends the exchange
    too, since HTTP/1.1 ends with it. *)
Inductive Replies (q : request) : list resp -> Prop :=
| R_final r : 200 <= status r < 600 -> Framed (req_method q) r -> Replies q [r]
| R_switch r : status r = 101 -> InterimOk q r -> Replies q [r]
| R_interim r rs : status r <> 101 -> InterimOk q r -> Replies q rs -> Replies q (r :: rs).

(** What [Server.server_ok] lets an HTTP/1.1 server write is such a list. *)
Theorem server_ok_replies q rs : server_ok q rs = true -> Replies q (map to_resp rs).
Proof.
  unfold server_ok. intros H. rewrite !andb_true_iff in H. destruct H as [[S F] _].
  induction rs as [|r rs IH]; [discriminate|]. cbn [forallb] in F. apply andb_true_iff in F as [F1 F2].
  pose proof (one_ok_rser _ _ F1) as R. unfold rser_ok in R. rewrite !andb_true_iff in R.
  destruct R as [[[[[[[[_ R1] R2] _] _] _] _] _] _]. apply Nat.leb_le in R1. apply Nat.ltb_lt in R2.
  assert (D : interim (rsp_status r) = false -> rsp_status r = 101 \/ 200 <= rsp_status r).
  { unfold interim. destruct (Nat.eqb_spec (rsp_status r) 101); [auto|]. destruct (Nat.leb_spec 100 (rsp_status r)); [|lia].
    destruct (Nat.ltb_spec (rsp_status r) 200); [discriminate|auto]. }
  assert (I1 : rsp_status r < 200 -> is_1xx (rsp_status r) = true).
  { intros L. unfold is_1xx. destruct (Nat.leb_spec 100 (rsp_status r)); [|lia].
    destruct (Nat.ltb_spec (rsp_status r) 200); [reflexivity|lia]. }
  destruct rs as [|r2 rs].
  - cbn [shape_ok] in S. apply negb_true_iff in S. destruct (D S) as [E|L].
    + apply R_switch; [exact E|]. apply one_ok_interim; [exact F1|apply I1; lia].
    + apply R_final; [cbn; lia|]. apply one_ok_framed. exact F1.
  - change (interim (rsp_status r) && shape_ok (r2 :: rs) = true) in S. apply andb_true_iff in S as [S1 S2].
    unfold interim in S1. rewrite !andb_true_iff in S1. destruct S1 as [[_ S1] S3]. apply Nat.ltb_lt in S1.
    apply negb_true_iff, Nat.eqb_neq in S3.
    cbn [map]. apply R_interim; [exact S3|apply one_ok_interim; auto|]. exact (IH S2 F2).
Qed.

(** What the connection is after the final response: HTTP goes on, or the
    octets belong to a tunnel (§9.3.6), or to the protocols a 101 names
    (§15.2.2).  HS studies when acting on this is safe; the test is the
    one it uses, [Response.tunnel]. *)
Inductive mode := MHttp | MTunnel | MSwitched (protocols : list bytes).

Definition mode_after (m : bytes) (r : resp) : mode :=
  if status r =? 101 then MSwitched (elems_lower s_upgrade (rfields r))
  else if tunnel m (status r) then MTunnel else MHttp.

Theorem mode_after_http m r : mode_after m r = MHttp <-> tunnel m (status r) = false.
Proof.
  unfold mode_after. destruct (status r =? 101) eqn:E.
  - apply Nat.eqb_eq in E. rewrite E. unfold tunnel. rewrite (Nat.eqb_refl 101), orb_true_r. split; intros X; discriminate X.
  - destruct (tunnel m (status r)); split; congruence.
Qed.

Theorem tunnel_only_connect m r : mode_after m r = MTunnel -> m = s_CONNECT /\ is_2xx (status r) = true.
Proof.
  unfold mode_after, tunnel, is_2xx. destruct (status r =? 101); [discriminate|]. rewrite orb_false_r.
  destruct (bytes_eqb m s_CONNECT) eqn:M; [|discriminate]. apply bytes_eqb_eq in M. cbn [andb].
  destruct ((200 <=? status r) && (status r <? 300)) eqn:C; [auto|discriminate].
Qed.

(** ** Facts about a server and a request that status codes speak of *)

Inductive server_kind := KOrigin | KGateway | KProxy.

(** One situation for each error code of §15.5 and §15.6. *)
Inductive situation :=
| SBadRequest        (* 400: perceived to be a client error *)
| SUnauthenticated   (* 401: no valid credentials for the target *)
| SForbidden         (* 403: understood, refused *)
| SNoRepresentation  (* 404: no current representation, or not willing to disclose one *)
| SMethodNotAllowed  (* 405: known, not supported by the target *)
| SNotAcceptable     (* 406 *)
| SProxyAuth         (* 407: no credentials for the proxy *)
| STimeout           (* 408 *)
| SConflict          (* 409: conflict with the state of the target *)
| SGone              (* 410 *)
| SLengthRequired    (* 411: refused without a Content-Length *)
| SPrecondition      (* 412 *)
| STooLarge          (* 413 *)
| SUriTooLong        (* 414 *)
| SMediaType         (* 415 *)
| SRange             (* 416 *)
| SExpectation       (* 417 *)
| SMisdirected       (* 421 *)
| SUnprocessable     (* 422 *)
| SUpgrade           (* 426 *)
| SUnexpected        (* 500 *)
| SNotImplemented    (* 501 *)
| SBadGateway        (* 502 *)
| SUnavailable       (* 503 *)
| SGatewayTimeout    (* 504 *)
| SVersion.          (* 505 *)

Definition situations : list (nat * situation) :=
  [(400, SBadRequest); (401, SUnauthenticated); (403, SForbidden); (404, SNoRepresentation); (405, SMethodNotAllowed);
   (406, SNotAcceptable); (407, SProxyAuth); (408, STimeout); (409, SConflict); (410, SGone); (411, SLengthRequired);
   (412, SPrecondition); (413, STooLarge); (414, SUriTooLong); (415, SMediaType); (416, SRange); (417, SExpectation);
   (421, SMisdirected); (422, SUnprocessable); (426, SUpgrade);
   (500, SUnexpected); (501, SNotImplemented); (502, SBadGateway); (503, SUnavailable); (504, SGatewayTimeout);
   (505, SVersion)].

(** 402 and 418 are reserved or unused; they, and codes RFC 9110 does not
    define, say no more than their class. *)
Definition situation_of (st : nat) : situation :=
  match find (fun p => fst p =? st) situations with
  | Some p => snd p
  | None => if st <? 500 then SBadRequest else SUnexpected
  end.

Record facts := mkFacts {
  f_kind : server_kind;
  f_implemented : bool;          (* the method is recognized and implemented *)
  f_allow : list bytes;          (* the methods the target supports now *)
  f_sit : situation -> Prop;     (* what the application or the server's limits decide *)
  f_temporary : bool;            (* a 413 whose cause will pass *)
  f_preferred : bool             (* a 300 with a preferred choice *)
}.

Definition Allowed (f : facts) (q : request) : Prop := In (req_method q) (f_allow f).

(** When a situation holds: some follow from the request or the server's
    role; the rest is the application's. *)
Definition Holds (f : facts) (q : request) (c : situation) : Prop :=
  match c with
  | SMethodNotAllowed => f_implemented f = true /\ ~ Allowed f q
  | SNotImplemented => f_implemented f = false \/ f_sit f c
  | SNoRepresentation => f_sit f c \/ f_sit f SForbidden   (* §15.5.4: 404 may hide a 403 *)
  | SLengthRequired => f_sit f c /\ ~ present s_content_length q
  | SExpectation => f_sit f c /\ present s_expect q
  | SRange => f_sit f c /\ present s_range q
  | SProxyAuth => f_sit f c /\ f_kind f = KProxy
  | SMisdirected => f_sit f c /\ f_kind f <> KProxy
  | SBadGateway | SGatewayTimeout => f_sit f c /\ f_kind f <> KOrigin
  | _ => f_sit f c
  end.

(** ** Redirection, server side (HF18, §15.4) *)

Definition s_location : bytes := bytes_of [108;111;99;97;116;105;111;110].
Definition s_retry_after : bytes := bytes_of [114;101;116;114;121;45;97;102;116;101;114].

(** URI-reference = URI / relative-ref (RFC 3986 §4.1, §4.2), from the
    rules of [Grammar]. *)
Definition segment_nz_nc : rule := RPlus (RAlts [unreserved; pct_encoded; sub_delims; RChar x40]).
Definition relative_part : rule :=
  RAlts [RSeq (RStr [x2f; x2f]) (RSeq authority path_abempty); path_absolute; RSeq segment_nz_nc path_abempty; REps].
Definition opt_query : rule := ROpt (RSeq (RChar x3f) query).
Definition opt_fragment : rule := ROpt (RSeq (RChar x23) query).   (* fragment has the characters of query *)
Definition uri_reference : rule :=
  RAlt (RSeq absolute_URI opt_fragment) (RSeq relative_part (RSeq opt_query opt_fragment)).

(** "/a?b", "//h/x", "../b#f", "http://h/a#f" and the empty reference
    are URI-references; "/a b", "1:b", "/%zz" and "/a#b#c" are not. *)
Example uri_reference_examples :
  forallb (matchb uri_reference)
    [[x2f; x61; x3f; x62]; [x2f; x2f; x68; x2f; x78]; [x2e; x2e; x2f; x62; x23; x66];
     [x68; x74; x74; x70; x3a; x2f; x2f; x68; x2f; x61; x23; x66]; []] = true /\
  existsb (matchb uri_reference)
    [[x2f; x61; x20; x62]; [x31; x3a; x62]; [x2f; x25; x7a; x7a]; [x2f; x61; x23; x62; x23; x63]] = false.
Proof. split; vm_compute; reflexivity. Qed.

(** Location is a single URI-reference (§10.2.2). *)
Definition OneLocation (r : resp) : Prop := exists v, values s_location r = [v] /\ matchb uri_reference v = true.
Definition LocationOk (r : resp) : Prop := values s_location r = [] \/ OneLocation r.

(** 304 belongs to [HFProcessing]; 305 is deprecated and 306 unused.  303
    is defined by its Location; for the others Location is a SHOULD. *)
Definition RedirectOk (lv : level) (f : facts) (m : bytes) (r : resp) : Prop :=
  300 <= status r < 400 /\ status r <> 304 /\ status r <> 305 /\ status r <> 306 /\ LocationOk r /\
  (status r = 303 -> OneLocation r) /\
  (lv = Should -> In (status r) [301; 302; 307; 308] \/ (status r = 300 /\ f_preferred f = true) -> OneLocation r) /\
  (lv = Should -> status r = 300 -> m <> s_HEAD_c -> rbody r <> []).

(** ** Redirection, client side (HF18)

    [Follows lv st resolve q v q']: an automatic redirect of [q] on a
    response with status [st] and Location [v].  [resolve] makes the
    target of the reference (§10.2.2), including the inherited fragment. *)

(** §15.4: 303 is followed by a retrieval; 301 and 302 may turn POST into
    GET; otherwise the method is kept. *)
Definition MethodFollows (st : nat) (m m' : bytes) : Prop :=
  if st =? 303 then (m' = s_GET \/ m' = s_HEAD_c) /\ (m = s_HEAD_c -> m' = s_HEAD_c)
  else m' = m \/ ((st = 301 \/ st = 302) /\ m = s_POST_h /\ m' = s_GET).

(** §15.4: dropped when the method becomes GET or HEAD. *)
Definition content_fields : list bytes :=
  [bytes_of [99;111;110;116;101;110;116;45;101;110;99;111;100;105;110;103];
   bytes_of [99;111;110;116;101;110;116;45;108;97;110;103;117;97;103;101];
   bytes_of [99;111;110;116;101;110;116;45;108;111;99;97;116;105;111;110];
   s_content_type; s_content_length; bytes_of [100;105;103;101;115;116]; s_last_modified].

Definition Follows (lv : level) (st : nat) (resolve : bytes -> bytes -> option bytes)
  (q : request) (v : bytes) (q' : request) : Prop :=
  300 <= st < 400 /\ st <> 304 /\
  resolve (req_target q) v = Some (req_target q') /\
  MethodFollows st (req_method q) (req_method q') /\
  (req_method q' = req_method q -> req_body q' = req_body q) /\
  (lv = Should -> req_method q' <> req_method q ->
     req_body q' = [] /\ forall n, In n content_fields -> field_values n (req_fields q') = []).

(** 307 and 308, and a code the client does not know, keep the method. *)
Theorem follow_keeps_method lv st res q v q' :
  Follows lv st res q v q' -> st <> 301 -> st <> 302 -> st <> 303 -> req_method q' = req_method q.
Proof.
  intros (_ & _ & _ & M & _) A B C. unfold MethodFollows in M. destruct (Nat.eqb_spec st 303); [congruence|].
  destruct M as [M|([E|E] & _)]; congruence.
Qed.

(** Only POST is ever turned into a retrieval without a 303. *)
Theorem follow_changes_post lv st res q v q' :
  Follows lv st res q v q' -> st <> 303 -> req_method q' <> req_method q -> req_method q = s_POST_h /\ req_method q' = s_GET.
Proof.
  intros (_ & _ & _ & M & _) C N. unfold MethodFollows in M. destruct (Nat.eqb_spec st 303); [congruence|].
  destruct M as [M|(_ & E1 & E2)]; [congruence|auto].
Qed.

(** A redirect never makes a safe request unsafe. *)
Theorem follow_safe lv st res q v q' :
  Follows lv st res q v q' -> state_changing (req_method q) = false -> state_changing (req_method q') = false.
Proof.
  intros (_ & _ & _ & M & _) S. unfold MethodFollows in M. destruct (st =? 303).
  - destruct M as ([E|E] & _); rewrite E; reflexivity.
  - destruct M as [E|(_ & _ & E)]; rewrite E; [exact S|reflexivity].
Qed.

(** ** Error responses (HF19, §15.5, §15.6) *)

Definition nonempty_list (n : bytes) (r : resp) : Prop := list_elems (values n r) <> [].

(** The fields a status code cannot do without.  A new row is at once
    asked of every error response, and kept in the response to HEAD
    ([HFMethod.HeadOf]). *)
Definition required_table : list (nat * bytes) :=
  [(101, s_upgrade); (303, s_location); (401, s_www_auth); (405, s_allow); (407, s_proxy_auth); (426, s_upgrade)].
Definition Required (r : resp) : Prop := forall n, In (status r, n) required_table -> values n r <> [].

(** The fields a code obliges the server to send, and what is in them. *)
Definition ErrorFields (lv : level) (f : facts) (r : resp) : Prop :=
  Required r /\
  (status r = 401 -> nonempty_list s_www_auth r) /\
  (status r = 405 -> values s_allow r <> [] /\ forall m, In m (list_elems (values s_allow r)) <-> In m (f_allow f)) /\
  (status r = 407 -> nonempty_list s_proxy_auth r) /\
  (status r = 426 -> nonempty_list s_upgrade r) /\
  (lv = Should -> status r = 413 -> f_temporary f = true -> values s_retry_after r <> []).

(** The status fits the situation; the fields are there; and, a SHOULD,
    there is an explanation unless the request was HEAD. *)
Definition ErrorOk (lv : level) (f : facts) (q : request) (r : resp) : Prop :=
  400 <= status r < 600 /\ Holds f q (situation_of (status r)) /\ ErrorFields lv f r /\
  Explained lv q r.

Theorem error_obeys a b f q r : obeys a b -> ErrorOk a f q r -> ErrorOk b f q r.
Proof. intros O. destruct (obeys_facts a b O) as (_ & _ & F). unfold ErrorOk, ErrorFields, Explained. tauto. Qed.
Theorem redirect_obeys a b f m r : obeys a b -> RedirectOk a f m r -> RedirectOk b f m r.
Proof. intros O. destruct (obeys_facts a b O) as (_ & _ & F). unfold RedirectOk. tauto. Qed.

(** [Server.required_fields] asks for less: the field, not a challenge
    or the right methods in it. *)
Theorem error_required lv f q r : ErrorOk lv f q r -> required_fields (status r) (rfields r) = true.
Proof.
  intros (_ & _ & (_ & A & B & C & _) & _). unfold required_fields, nonempty_list, values in *.
  assert (P : forall n, list_elems (field_values n (rfields r)) <> [] -> negb (is_nil_list (field_values n (rfields r))) = true).
  { intros n H. destruct (field_values n (rfields r)); [exfalso; apply H; reflexivity|reflexivity]. }
  destruct (Nat.eqb_spec (status r) 405) as [E|_].
  - rewrite E. cbn. destruct (B E) as [X _]. destruct (field_values s_allow (rfields r)); [congruence|reflexivity].
  - destruct (Nat.eqb_spec (status r) 401) as [E|_].
    + rewrite E. cbn. rewrite (P _ (A E)). reflexivity.
    + destruct (Nat.eqb_spec (status r) 407) as [E|_]; [cbn; exact (P _ (C E))|reflexivity].
Qed.

Lemma redirect_required lv f m r : RedirectOk lv f m r -> Required r.
Proof.
  intros ((L1 & L2) & _ & _ & _ & _ & L & _) n H. unfold required_table in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [pose proof (f_equal fst H) as E1; pose proof (f_equal snd H) as E2;
    cbn [fst snd] in E1, E2; try lia; clear H; subst n|]); [|destruct H].
  destruct (L (eq_sym E1)) as (v & V & _). rewrite V. discriminate.
Qed.

Lemma plain_fields lv f r : existsb (fun p => fst p =? status r) required_table = false -> status r <> 413 ->
  ErrorFields lv f r.
Proof.
  intros E N.
  assert (Q : forall k n, In (k, n) required_table -> status r <> k).
  { intros k n I X. rewrite <- not_true_iff_false in E. apply E. apply existsb_exists. exists (k, n).
    split; [exact I|]. apply Nat.eqb_eq. symmetry. exact X. }
  split; [intros n I; destruct (Q _ _ I eq_refl)|].
  split; [intros X; destruct (Q 401 s_www_auth ltac:(cbn; auto 8) X)|].
  split; [intros X; destruct (Q 405 s_allow ltac:(cbn; auto 8) X)|].
  split; [intros X; destruct (Q 407 s_proxy_auth ltac:(cbn; auto 8) X)|].
  split; [intros X; destruct (Q 426 s_upgrade ltac:(cbn; auto 8) X)|]. intros _ X. contradiction.
Qed.

(** An unknown error code is judged as its x00. *)
Theorem unknown_error_situation st : is_standard st = false -> 400 <= st < 600 ->
  situation_of st = situation_of (interpret is_standard st).
Proof.
  intros U R. unfold interpret. rewrite U. unfold recv_class, sclass_of.
  destruct (Nat.ltb_spec st 100); [lia|]. destruct (Nat.ltb_spec st 200); [lia|].
  destruct (Nat.ltb_spec st 300); [lia|]. destruct (Nat.ltb_spec st 400); [lia|].
  assert (D : situation_of st = if st <? 500 then SBadRequest else SUnexpected).
  { unfold situation_of. destruct (find _ situations) as [p|] eqn:F; [|reflexivity]. apply find_some in F as [I E].
    apply Nat.eqb_eq in E. subst st. exfalso. cbn [In situations] in I.
    repeat (destruct I as [<-|I]; [discriminate U|]). destruct I. }
  rewrite D. destruct (st <? 500); [reflexivity|]. destruct (Nat.ltb_spec st 600); [reflexivity|lia].
Qed.
