(** * Responses (RFC 9112 §4, §6.3; RFC 9110 §15)

    The response direction, as seen by a client reading one response to a
    request with a known method.  Two things differ from requests:

    - the message body length depends on the request method and on the
      status code (RFC 9112 §6.3 items 1 and 2), and
    - a response may be delimited by the server closing the connection
      (items 3 and 7), so the relation takes [eof]: whether the input is
      everything the connection will ever carry.

    The field section and the chunked coding are the request ones
    ([Spec.Fields], [Spec.Chunked]), at the same profile positions; the
    decision points that only responses have come in S2b.

    Results, mirroring the request side:
    - [spec_resp_sound]: the executable [spec_resp p] stays inside the
      RFC-level relation [RAllowed];
    - [spec_resp_complete]: every [Resp p] parse is found by [spec_resp p]
      with the same boundary and connection state, up to SP runs;
    - [Resp_mono]: a larger profile accepts more, with the same parse;
    - [resp_unique]: on one input, no two profiles split a response
      differently. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Sound Complete Mono Prefix.
Import ListNotations.

(** ** Fixed-length rules *)

Fixpoint fixed_len (r : rule) : option nat :=
  match r with
  | REps => Some 0
  | RRange _ _ => Some 1
  | RSeq a b =>
      match fixed_len a, fixed_len b with Some m, Some n => Some (m + n) | _, _ => None end
  | RAlt a b =>
      match fixed_len a, fixed_len b with
      | Some m, Some n => if m =? n then Some m else None
      | _, _ => None
      end
  | RStar _ => None
  end.

Lemma fixed_len_sound r w : matches r w -> forall n, fixed_len r = Some n -> length w = n.
Proof.
  induction 1 as [|lo hi c _|a b u v Ha IHa Hb IHb|a b u Ha IHa|a b u Hb IHb|a|a u v _ _ _ _];
    simpl; intros n E; try discriminate.
  - injection E as <-. reflexivity.
  - injection E as <-. reflexivity.
  - destruct (fixed_len a) as [m|], (fixed_len b) as [k|]; try discriminate.
    injection E as <-. rewrite length_app, (IHa m), (IHb k); reflexivity.
  - destruct (fixed_len a) as [m|], (fixed_len b) as [k|]; try discriminate.
    destruct (m =? k); [|discriminate]. injection E as <-. apply IHa. reflexivity.
  - destruct (fixed_len a) as [m|], (fixed_len b) as [k|]; try discriminate.
    destruct (m =? k) eqn:Q; [|discriminate]. apply Nat.eqb_eq in Q. subst k.
    injection E as <-. apply IHb. reflexivity.
Qed.

(** ** Status line (RFC 9112 §4) *)

(** status-code = 3DIGIT *)
Definition status_code : rule := RSeq DIGIT (RSeq DIGIT DIGIT).
(** reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ), optional in
    status-line, so its star here. *)
Definition reason_phrase : rule := RStar (RAlts [HTAB_r; SP_r; VCHAR; obs_text]).

Lemma version_len v : matches HTTP_version v -> length v = 8.
Proof. intros H. exact (fixed_len_sound _ _ H 8 eq_refl). Qed.

Lemma status_len s : matches status_code s -> length s = 3.
Proof. intros H. exact (fixed_len_sound _ _ H 3 eq_refl). Qed.

(** status-line = HTTP-version SP status-code SP [ reason-phrase ].  The
    second SP is required even when the reason phrase is empty. *)
Inductive StatusLine : bytes -> nat * nat -> nat -> bytes -> Prop :=
| SL_intro v s r :
    matches HTTP_version v -> matches status_code s -> matches reason_phrase r ->
    StatusLine (v ++ SP :: s ++ SP :: r) (version_of v) (decimal_value s) r.

(** ** Messages *)

Record response := mkResponse {
  rsp_version : nat * nat;
  rsp_status : nat;
  rsp_reason : bytes;
  rsp_fields : list field;
  rsp_body : bytes;
  rsp_trailers : list field;
}.

(** What the connection carries after the response: more responses
    ([CKeep]), nothing ([CClose]), or bytes of another protocol
    ([CTunnel]: a 2xx answer to CONNECT, or 101 Switching Protocols). *)
Inductive conn := CKeep | CClose | CTunnel.

Definition s_HEAD : bytes := [x48; x45; x41; x44].

(** RFC 9112 §6.3 item 2 and RFC 9110 §15.2.2: after these the connection
    is no longer HTTP/1.1. *)
Definition tunnel (m : bytes) (st : nat) : bool :=
  (bytes_eqb m s_CONNECT && (200 <=? st) && (st <? 300)) || (st =? 101).

(** RFC 9112 §6.3 item 1: no content, whatever the header fields say
    (and §6.3: "A client MUST ignore any Content-Length or
    Transfer-Encoding header fields received in such a message"). *)
Definition no_body (m : bytes) (st : nat) : bool :=
  bytes_eqb m s_HEAD || ((100 <=? st) && (st <? 200)) || (st =? 204) || (st =? 304).

(** RFC 9112 §6.3 item 3, second half: Transfer-Encoding is present and
    chunked is not the final coding, so the response is delimited by the
    server closing the connection.  The other checks on Transfer-Encoding
    are the ones of the request side. *)
Definition TeClose (p : Profile) (minor : nat) (fs : list field) : Prop :=
  let te := field_values s_transfer_encoding fs in
  let els := list_elems te in
  te <> [] /\ els <> [] /\ Forall (matches transfer_coding) els /\
  last (map coding_name els) [] <> s_chunked /\
  (field_values s_content_length fs <> [] -> te_with_cl p = true) /\
  (minor = 0 -> te_in_http10 p = true).

(** ** Message body (RFC 9112 §6.3, response cases) *)
Inductive RBody (p : Profile) (eof : bool) (m : bytes) (st minor : nat) (fs : list field) :
  bytes -> bytes -> list field -> bytes -> conn -> Prop :=
| RB_tunnel x :
    tunnel m st = true ->
    RBody p eof m st minor fs x [] [] x CTunnel
| RB_nobody x :
    tunnel m st = false -> no_body m st = true ->
    RBody p eof m st minor fs x [] [] x CKeep
| RB_te_close x :
    tunnel m st = false -> no_body m st = false ->
    TeClose p minor fs -> eof = true ->
    RBody p eof m st minor fs x x [] [] CClose
| RB_eof x :
    (* item 7: neither field, so read until the connection closes *)
    tunnel m st = false -> no_body m st = false ->
    field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] ->
    eof = true ->
    RBody p eof m st minor fs x x [] [] CClose
| RB_framed x body tr x' forced :
    (* items 3 (chunked), 4 and 5: framed as for a request *)
    tunnel m st = false -> no_body m st = false ->
    (field_values s_transfer_encoding fs <> [] \/ field_values s_content_length fs <> []) ->
    Body p minor fs x body tr x' forced ->
    RBody p eof m st minor fs x body tr x' (if forced then CClose else CKeep).

(** RFC 9112 §9.3: a connection may always be closed after a response; it
    stays open only if persistence applies; a tunnel is a tunnel. *)
Definition conn_ok (c0 : conn) (minor : nat) (fs : list field) (c : conn) : Prop :=
  match c0 with
  | CTunnel => c = CTunnel
  | CClose => c = CClose
  | CKeep => c = CClose \/ (c = CKeep /\ persistent minor fs = true)
  end.

(** ** One response *)
Inductive RHead (p : Profile) : bytes -> nat * nat -> nat -> bytes -> list field -> bytes -> Prop :=
| RH_intro x c x1 ver st rs fs x' :
    pline p PStart x = LOk c x1 ->
    StatusLine c ver st rs ->
    Fields p PFields None true x1 fs x' ->
    RHead p x ver st rs fs x'.

Inductive Resp (p : Profile) (eof : bool) (m : bytes) :
  bytes -> response -> bytes -> conn -> Prop :=
| Rs_intro x maj minor st rs fs x1 body tr x' c0 c :
    RHead p x (maj, minor) st rs fs x1 ->
    maj = 1 ->
    RBody p eof m st minor fs x1 body tr x' c0 ->
    conn_ok c0 minor fs c ->
    Resp p eof m x (mkResponse (maj, minor) st rs fs body tr) x' c.

(** ** The RFC-level relation *)
Inductive routcome :=
| RAccept (r : response) (rest : bytes) (c : conn)
| RReject
| RNeedMore.

(** A client may reject when no extension of the input (no extension at
    all once the connection has closed) is a strictly well-formed
    response; it may wait only while the connection is open and nothing
    strictly well-formed is complete. *)
Definition RAllowed (eof : bool) (m x : bytes) (o : routcome) : Prop :=
  match o with
  | RAccept r rest c => Resp lenient eof m x r rest c
  | RReject =>
      ~ exists y e r rest c, Resp strict e m (x ++ y) r rest c /\ (eof = true -> y = [] /\ e = true)
  | RNeedMore => eof = false /\ ~ exists r rest c, Resp strict false m x r rest c
  end.

(** ** The executable layer *)

Definition te_close_b (p : Profile) (minor : nat) (fs : list field) : bool :=
  let te := field_values s_transfer_encoding fs in
  let els := list_elems te in
  negb (is_nil_list te) && negb (is_nil_list els) && forallb (matchb transfer_coding) els &&
  negb (bytes_eqb (last (map coding_name els) []) s_chunked) &&
  (is_nil_list (field_values s_content_length fs) || te_with_cl p) &&
  (negb (minor =? 0) || te_in_http10 p).

Definition statusline_exec (c : bytes) : option (nat * nat * nat * bytes) :=
  match c with
  | v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: b1 :: s1 :: s2 :: s3 :: b2 :: r =>
      if byte_eqb b1 SP && byte_eqb b2 SP &&
         matchb HTTP_version [v1; v2; v3; v4; v5; v6; v7; v8] &&
         matchb status_code [s1; s2; s3] && matchb reason_phrase r
      then Some (version_of [v1; v2; v3; v4; v5; v6; v7; v8], decimal_value [s1; s2; s3], r)
      else None
  | _ => None
  end.

Definition rhead_exec (p : Profile) (fuel : nat) (x : bytes)
  : res (nat * nat * nat * bytes * list field) :=
  match pline p PStart x with
  | LMore => More
  | LBad => Err 0
  | LOk c x1 =>
      match statusline_exec c with
      | Some (ver, st, rs) => res_map (fun fs => (ver, st, rs, fs)) (fields_loop p PFields fuel None true x1)
      | None => Err 0
      end
  end.

Definition rbody_exec (p : Profile) (eof : bool) (fuel : nat) (m : bytes) (st minor : nat)
           (fs : list field) (x : bytes) : res (bytes * list field * conn) :=
  if tunnel m st then Ok ([], [], CTunnel) x
  else if no_body m st then Ok ([], [], CKeep) x
  else if te_close_b p minor fs
          || (is_nil_list (field_values s_transfer_encoding fs)
              && is_nil_list (field_values s_content_length fs))
  then (if eof then Ok (x, [], CClose) [] else @More (bytes * list field * conn))
  else res_map (fun bt : bytes * list field * bool => let '(b, tr, f) := bt in (b, tr, if f then CClose else CKeep)) (body_exec p fuel minor fs x).

Definition conn_exec (c0 : conn) (minor : nat) (fs : list field) : conn :=
  match c0 with CKeep => if persistent minor fs then CKeep else CClose | c => c end.

Definition resp_exec (p : Profile) (eof : bool) (fuel : nat) (m x : bytes) : res (response * conn) :=
  match rhead_exec p fuel x with
  | Ok (maj, minor, st, rs, fs) x1 =>
      if negb (maj =? 1) then Err 0
      else res_map (fun '(b, tr, c0) => (mkResponse (maj, minor) st rs fs b tr, conn_exec c0 minor fs))
                   (rbody_exec p eof fuel m st minor fs x1)
  | Err s => Err s
  | More => More
  | OutOfFuel => OutOfFuel
  end.

Definition spec_resp (p : Profile) (eof : bool) (m x : bytes) : routcome :=
  match resp_exec p eof (S (length x)) m x with
  | Ok (r, c) rest => RAccept r rest c
  | Err _ => RReject
  | More | OutOfFuel => if eof then RReject else RNeedMore
  end.

Definition rsp_sim (r r' : response) : Prop :=
  rsp_version r = rsp_version r' /\ rsp_status r = rsp_status r' /\ rsp_reason r = rsp_reason r' /\
  fs_sim (rsp_fields r) (rsp_fields r') /\ rsp_body r = rsp_body r' /\
  fs_sim (rsp_trailers r) (rsp_trailers r').

Lemma rsp_sim_sym r r' : rsp_sim r r' -> rsp_sim r' r.
Proof. intros (A & B & C & D & E & F). repeat split; auto using fs_sim_sym. Qed.

Lemma rsp_sim_trans r1 r2 r3 : rsp_sim r1 r2 -> rsp_sim r2 r3 -> rsp_sim r1 r3.
Proof.
  intros (A & B & C & D & E & F) (A' & B' & C' & D' & E' & F').
  repeat split; try congruence; eauto using fs_sim_trans.
Qed.

(** ** Facts about the framing decision *)

Lemma forallb_matchb r l : forallb (matchb r) l = true <-> Forall (matches r) l.
Proof.
  rewrite forallb_forall, Forall_forall.
  split; intros H u Hu; apply matchb_spec; auto; apply H; auto.
Qed.

Lemma is_nil_list_iff {A} (l : list A) : is_nil_list l = true <-> l = [].
Proof. destruct l; simpl; split; congruence. Qed.

Lemma is_nil_list_len {A B} (l : list A) (l' : list B) :
  length l = length l' -> is_nil_list l = is_nil_list l'.
Proof. destruct l, l'; simpl; congruence. Qed.

Lemma te_close_b_iff p minor fs : te_close_b p minor fs = true <-> TeClose p minor fs.
Proof.
  unfold te_close_b, TeClose.
  rewrite !andb_true_iff, !negb_true_iff, !orb_true_iff, forallb_matchb.
  split.
  - intros [[[[[N1 N2] F] L] C] V]. repeat split; auto.
    + intros E. rewrite E in N1. discriminate.
    + intros E. rewrite E in N2. discriminate.
    + intros E. rewrite E in L. rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl) in L.
      discriminate.
    + intros Hc. destruct C as [C|C]; auto. apply is_nil_list_iff in C. contradiction.
    + intros M. subst minor. destruct V as [V|V]; [discriminate|auto].
  - intros (N1 & N2 & F & L & C & V). repeat split; auto.
    + destruct (field_values s_transfer_encoding fs); [contradiction|reflexivity].
    + destruct (list_elems _); [contradiction|reflexivity].
    + destruct (bytes_eqb _ _) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity].
    + destruct (field_values s_content_length fs) eqn:E; [left; reflexivity|right; apply C; discriminate].
    + destruct minor; [right; auto|left; reflexivity].
Qed.

Lemma te_close_b_sim p minor fs fs' : fs_sim fs fs' -> te_close_b p minor fs = te_close_b p minor fs'.
Proof.
  intros Hs. unfold te_close_b.
  pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
  pose proof (field_values_sim s_content_length _ _ Hs) as Vcl.
  assert (Els : map sq (list_elems (field_values s_transfer_encoding fs)) =
                map sq (list_elems (field_values s_transfer_encoding fs'))).
  { rewrite <- (list_elems_sq (field_values s_transfer_encoding fs)),
            <- (list_elems_sq (field_values s_transfer_encoding fs')), Vte. reflexivity. }
  rewrite (is_nil_list_len _ _ (map_sq_length _ _ Vte)),
          (is_nil_list_len _ _ (map_sq_length _ _ Els)),
          (map_sq_forallb _ _ _ Cl_transfer_coding Els),
          (map_sq_coding _ _ Els),
          (is_nil_list_len _ _ (map_sq_length _ _ Vcl)).
  reflexivity.
Qed.

Lemma Body_not_te_close p minor fs x b tr x' f :
  Body p minor fs x b tr x' f -> te_close_b p minor fs = false.
Proof.
  intros H. destruct (te_close_b p minor fs) eqn:E; [|reflexivity].
  apply te_close_b_iff in E as (N1 & _ & _ & L & _).
  destruct H as [? ? ? ? _ _ _ Hl|? ? ? ? Hte|? Hte]; try contradiction.
Qed.

(** ** Soundness of the executable layer *)
Section RSound.
  Variable p : Profile.

  Lemma statusline_exec_sound c ver st rs : statusline_exec c = Some (ver, st, rs) -> StatusLine c ver st rs.
  Proof.
    unfold statusline_exec.
    destruct c as [|v1 [|v2 [|v3 [|v4 [|v5 [|v6 [|v7 [|v8 [|b1 [|s1 [|s2 [|s3 [|b2 r]]]]]]]]]]]]];
      try discriminate.
    destruct (byte_eqb b1 SP && byte_eqb b2 SP && _ && _ && _) eqn:G; [|discriminate].
    rewrite !andb_true_iff in G. destruct G as [[[[G1 G2] G3] G4] G5].
    apply byte_eqb_eq in G1, G2. apply matchb_spec in G3, G4, G5. subst.
    intros H. injection H as <- <- <-.
    exact (SL_intro [v1; v2; v3; v4; v5; v6; v7; v8] [s1; s2; s3] r G3 G4 G5).
  Qed.

  Lemma rhead_exec_sound n x ver st rs fs x' :
    rhead_exec p n x = Ok (ver, st, rs, fs) x' -> RHead p x ver st rs fs x'.
  Proof.
    unfold rhead_exec. destruct (pline p PStart x) as [c x1| |] eqn:E; try discriminate.
    destruct (statusline_exec c) as [[[ver0 st0] rs0]|] eqn:S; [|discriminate].
    intros H. apply res_map_ok in H as [fs0 [Hf Heq]]. injection Heq as <- <- <- <-.
    eapply RH_intro; eauto using statusline_exec_sound, fields_loop_sound.
  Qed.

  Lemma rbody_exec_sound eof n m st minor fs x b tr x' c :
    rbody_exec p eof n m st minor fs x = Ok (b, tr, c) x' -> RBody p eof m st minor fs x b tr x' c.
  Proof.
    unfold rbody_exec.
    destruct (tunnel m st) eqn:Tu; [intros H; injection H as <- <- <- <-; apply RB_tunnel; auto|].
    destruct (no_body m st) eqn:Nb; [intros H; injection H as <- <- <- <-; apply RB_nobody; auto|].
    destruct (te_close_b p minor fs) eqn:Tc; simpl.
    - destruct eof; [|discriminate]. intros H; injection H as <- <- <- <-.
      apply RB_te_close; auto. apply te_close_b_iff; auto.
    - destruct (is_nil_list (field_values s_transfer_encoding fs)
                && is_nil_list (field_values s_content_length fs)) eqn:Nn.
      + destruct eof; [|discriminate]. intros H; injection H as <- <- <- <-.
        apply andb_true_iff in Nn as [N1 N2]. apply is_nil_list_iff in N1, N2.
        apply RB_eof; auto.
      + intros H. apply res_map_ok in H as [[[b0 tr0] f] [Hb Heq]]. injection Heq as <- <- Ec. subst c.
        apply RB_framed; auto; [|eapply body_exec_sound; eauto].
        destruct (field_values s_transfer_encoding fs); [|left; discriminate].
        destruct (field_values s_content_length fs); [discriminate|right; discriminate].
  Qed.

  Lemma conn_exec_ok c0 minor fs : conn_ok c0 minor fs (conn_exec c0 minor fs).
  Proof.
    destruct c0; simpl; auto. destruct (persistent minor fs) eqn:E; [right; auto|left; auto].
  Qed.

  Lemma resp_exec_sound eof n m x r x' c :
    resp_exec p eof n m x = Ok (r, c) x' -> Resp p eof m x r x' c.
  Proof.
    unfold resp_exec.
    destruct (rhead_exec p n x) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:H; try discriminate.
    destruct (negb (maj =? 1)) eqn:V; [discriminate|]. apply negb_false_iff, Nat.eqb_eq in V.
    intros E. apply res_map_ok in E as [[[b tr] c0] [Hb Heq]]. injection Heq as Er Ec. subst r c.
    econstructor; eauto using rhead_exec_sound, rbody_exec_sound, conn_exec_ok.
  Qed.
End RSound.

(** ** Completeness of the executable layer *)
Section RComplete.
  Variable p : Profile.

  Lemma statusline_exec_complete c ver st rs : StatusLine c ver st rs -> statusline_exec c = Some (ver, st, rs).
  Proof.
    intros [v s r Hv Hs Hr].
    pose proof (version_len _ Hv) as Lv. pose proof (status_len _ Hs) as Ls.
    destruct v as [|v1 [|v2 [|v3 [|v4 [|v5 [|v6 [|v7 [|v8 [|]]]]]]]]]; simpl in Lv; try discriminate.
    destruct s as [|s1 [|s2 [|s3 [|]]]]; simpl in Ls; try discriminate.
    apply matchb_spec in Hv, Hs, Hr. simpl. rewrite Hv, Hs, Hr. reflexivity.
  Qed.

  Lemma RHead_length x ver st rs fs x' : RHead p x ver st rs fs x' -> length x' < length x.
  Proof.
    intros [x0 c x1 ver0 st0 rs0 fs0 x0' E _ HF].
    unfold pline in E. llen E. pose proof (Fields_length _ _ _ _ _ _ _ HF). lia.
  Qed.

  Lemma rhead_exec_complete x ver st rs fs x' :
    RHead p x ver st rs fs x' -> forall n, length x < n ->
    exists fs', rhead_exec p n x = Ok (ver, st, rs, fs') x' /\ fs_sim fs fs'.
  Proof.
    intros [x0 c x1 ver0 st0 rs0 fs0 x0' E Hs HF] n Hlt.
    unfold rhead_exec. rewrite E, (statusline_exec_complete _ _ _ _ Hs).
    unfold pline in E. llen E.
    destruct (fields_loop_complete p _ _ _ _ _ _ HF None n I) as (fs' & E' & Hf); [lia|].
    rewrite E'. exists fs'. split; [reflexivity|exact Hf].
  Qed.

  Lemma rbody_exec_complete eof m st minor fs fs' x b tr x' c :
    RBody p eof m st minor fs x b tr x' c -> fs_sim fs fs' -> forall n, length x < n ->
    exists tr', rbody_exec p eof n m st minor fs' x = Ok (b, tr', c) x' /\ fs_sim tr tr'.
  Proof.
    intros H Hs n Hlt. unfold rbody_exec.
    pose proof (map_sq_nil _ _ (field_values_sim s_transfer_encoding _ _ Hs)) as Nte.
    pose proof (map_sq_nil _ _ (field_values_sim s_content_length _ _ Hs)) as Ncl.
    destruct H as [x Tu|x Tu Nb|x Tu Nb Tc E|x Tu Nb Hte Hcl E|x body tr x' f Tu Nb Hne Hb].
    - rewrite Tu. exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb. exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb. apply te_close_b_iff in Tc. rewrite <- (te_close_b_sim _ _ _ _ Hs), Tc. subst eof.
      exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb, (proj1 Nte Hte), (proj1 Ncl Hcl), orb_true_r. subst eof.
      exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb, <- (te_close_b_sim _ _ _ _ Hs), (Body_not_te_close _ _ _ _ _ _ _ _ Hb). simpl.
      assert (Nn : is_nil_list (field_values s_transfer_encoding fs')
                   && is_nil_list (field_values s_content_length fs') = false).
      { destruct Hne as [Ne|Ne].
        - destruct (field_values s_transfer_encoding fs') eqn:E; [|reflexivity].
          exfalso. apply Ne, Nte. reflexivity.
        - destruct (field_values s_content_length fs') eqn:E; [|apply andb_false_r].
          exfalso. apply Ne, Ncl. reflexivity. }
      rewrite Nn.
      destruct (body_exec_complete p _ _ _ _ _ _ _ _ Hb Hs n Hlt) as (tr' & Eb & Ht).
      rewrite Eb. exists tr'. split; [reflexivity|exact Ht].
  Qed.

  Theorem resp_exec_complete eof m x r x' c :
    Resp p eof m x r x' c -> forall n, length x < n ->
    exists r' c', resp_exec p eof n m x = Ok (r', c') x' /\ rsp_sim r r'.
  Proof.
    intros H n Hlt. inversion H as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh Hmaj Hb Hc]; subst.
    unfold resp_exec. destruct (rhead_exec_complete _ _ _ _ _ _ Hh n Hlt) as (fs' & Eh & Hs). rewrite Eh.
    simpl. pose proof (RHead_length _ _ _ _ _ _ Hh).
    destruct (rbody_exec_complete _ _ _ _ _ _ _ _ _ _ _ Hb Hs n) as (tr' & Eb & Ht); [lia|].
    rewrite Eb. simpl. eexists. eexists. split; [reflexivity|]. repeat split; auto.
  Qed.
End RComplete.

(** ** Prefix stability of rejection *)
Section RPrefix.
  Variable p : Profile.

  Lemma rhead_exec_prefix n n' x y : n <= n' -> settled (rhead_exec p n x) ->
    rhead_exec p n' (x ++ y) = extend y (rhead_exec p n x).
  Proof.
    intros Hle Hs. unfold rhead_exec in *.
    destruct (pline p PStart x) as [c x1| |] eqn:E; [|prefix_step E|destruct Hs].
    prefix_step E. destruct (statusline_exec c) as [[[ver st] rs]|]; [|reflexivity].
    rewrite extend_map. f_equal. apply fields_loop_prefix; [exact Hle|]. eapply settled_map; eauto.
  Qed.

  Lemma rbody_exec_err e e' n n' m st minor fs x y s : n <= n' ->
    rbody_exec p e n m st minor fs x = Err s -> rbody_exec p e' n' m st minor fs (x ++ y) = Err s.
  Proof.
    intros Hle. unfold rbody_exec.
    destruct (tunnel m st); [discriminate|]. destruct (no_body m st); [discriminate|].
    destruct (_ || _); [destruct e; discriminate|].
    intros E. rewrite (body_exec_prefix p n n' minor fs x y Hle).
    - destruct (body_exec p n minor fs x) as [a z| | |]; try discriminate. simpl in *. exact E.
    - destruct (body_exec p n minor fs x); try discriminate; exact I.
  Qed.

  Lemma resp_exec_err e e' n n' m x y s : n <= n' ->
    resp_exec p e n m x = Err s -> resp_exec p e' n' m (x ++ y) = Err s.
  Proof.
    intros Hle. unfold resp_exec.
    destruct (rhead_exec p n x) as [[[[[maj minor] st] rs] fs] x1| s0| |] eqn:H; try discriminate.
    - rewrite (rhead_exec_prefix _ _ _ y Hle) by (rewrite H; exact I). rewrite H. simpl.
      destruct (negb (maj =? 1)); [auto|].
      intros E. destruct (rbody_exec p e n m st minor fs x1) as [a z|s1| |] eqn:Eb; try discriminate.
      simpl in E. injection E as ->.
      rewrite (rbody_exec_err e e' n n' m st minor fs x1 y s Hle Eb). reflexivity.
    - rewrite (rhead_exec_prefix _ _ _ y Hle) by (rewrite H; exact I). rewrite H. auto.
  Qed.
End RPrefix.

(** ** Monotonicity in the profile *)
Section RMono.
  Variables p q : Profile.
  Hypothesis Hle : profile_le p q.

  Lemma crf_status : alpha_ok crf status_code = true. Proof. vm_compute. reflexivity. Qed.
  Lemma crf_reason : alpha_ok crf reason_phrase = true. Proof. vm_compute. reflexivity. Qed.

  Lemma StatusLine_crfree c ver st rs : StatusLine c ver st rs -> crfree c.
  Proof.
    intros [v s0 r Hv Hs Hr]. apply crfree_app. split; [exact (crfree_of _ _ crf_version Hv)|].
    constructor; [reflexivity|]. apply crfree_app. split; [exact (crfree_of _ _ crf_status Hs)|].
    constructor; [reflexivity|exact (crfree_of _ _ crf_reason Hr)].
  Qed.

  Lemma RHead_mono x ver st rs fs x' : RHead p x ver st rs fs x' -> RHead q x ver st rs fs x'.
  Proof.
    intros [x0 c x1 ver0 st0 rs0 fs0 x0' E Hs HF].
    eapply RH_intro; [|exact Hs|exact (Fields_mono p q Hle _ _ _ _ _ _ HF)].
    rewrite <- (qview_crfree p q PStart c (StatusLine_crfree _ _ _ _ Hs)).
    exact (pline_mono p q Hle _ _ _ _ E).
  Qed.

  Lemma Body_mono' minor fs x b tr x' f : Body p minor fs x b tr x' f -> Body q minor fs x b tr x' f.
  Proof. apply Body_mono. exact Hle. Qed.

  Lemma TeClose_mono minor fs : TeClose p minor fs -> TeClose q minor fs.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & Htc & _ & H10 & _).
    intros (N1 & N2 & F & L & C & V). repeat split; auto.
  Qed.

  Lemma RBody_mono eof m st minor fs x b tr x' c :
    RBody p eof m st minor fs x b tr x' c -> RBody q eof m st minor fs x b tr x' c.
  Proof.
    destruct 1; [eapply RB_tunnel|eapply RB_nobody|eapply RB_te_close|eapply RB_eof|eapply RB_framed]; eauto using TeClose_mono, Body_mono'.
  Qed.

  Theorem Resp_mono eof m x r x' c : Resp p eof m x r x' c -> Resp q eof m x r x' c.
  Proof.
    intros [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh Hmaj Hb Hc].
    econstructor; eauto using RHead_mono, RBody_mono.
  Qed.
End RMono.

(** ** Main results *)

Theorem spec_resp_sound (p : Profile) eof m x : RAllowed eof m x (spec_resp p eof m x).
Proof.
  unfold spec_resp.
  destruct (resp_exec p eof (S (length x)) m x) as [[r c] rest|s| |] eqn:E; simpl.
  - eapply Resp_mono; [apply profile_le_lenient|]. eapply resp_exec_sound; eauto.
  - intros (y & e & r & rest & c & HR & He).
    apply (Resp_mono strict p (profile_le_strict p)) in HR.
    destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length (x ++ y)))) as (r' & c' & Hc & _); [lia|].
    rewrite (resp_exec_err p eof e (S (length x)) (S (length (x ++ y))) m x y s) in Hc;
      [discriminate|rewrite length_app; lia|exact E].
  - destruct eof; simpl.
    + intros (y & e & r & rest & c & HR & He). destruct (He eq_refl) as [-> ->].
      rewrite app_nil_r in HR. apply (Resp_mono strict p (profile_le_strict p)) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
    + split; [reflexivity|]. intros (r & rest & c & HR).
      apply (Resp_mono strict p (profile_le_strict p)) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
  - destruct eof; simpl.
    + intros (y & e & r & rest & c & HR & He). destruct (He eq_refl) as [-> ->].
      rewrite app_nil_r in HR. apply (Resp_mono strict p (profile_le_strict p)) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
    + split; [reflexivity|]. intros (r & rest & c & HR).
      apply (Resp_mono strict p (profile_le_strict p)) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
Qed.

Theorem spec_resp_complete (p : Profile) eof m x r rest c :
  Resp p eof m x r rest c ->
  exists r' c', spec_resp p eof m x = RAccept r' rest c' /\ rsp_sim r r'.
Proof.
  intros H. destruct (resp_exec_complete p _ _ _ _ _ _ H (S (length x))) as (r' & c' & Hc & Hs); [lia|].
  exists r', c'. unfold spec_resp. rewrite Hc. auto.
Qed.

(** No framing ambiguity in responses: for one request method and one
    connection state, two profiles never split a response differently. *)
Theorem resp_unique p q eof m x r1 rest1 c1 r2 rest2 c2 :
  Resp p eof m x r1 rest1 c1 -> Resp q eof m x r2 rest2 c2 -> rsp_sim r1 r2 /\ rest1 = rest2.
Proof.
  intros H1 H2.
  apply (Resp_mono p lenient (profile_le_lenient p)) in H1.
  apply (Resp_mono q lenient (profile_le_lenient q)) in H2.
  destruct (spec_resp_complete lenient _ _ _ _ _ _ H1) as (r1' & c1' & E1 & S1).
  destruct (spec_resp_complete lenient _ _ _ _ _ _ H2) as (r2' & c2' & E2 & S2).
  rewrite E1 in E2. inversion E2; subst. split; [|reflexivity].
  exact (rsp_sim_trans _ _ _ S1 (rsp_sim_sym _ _ S2)).
Qed.
