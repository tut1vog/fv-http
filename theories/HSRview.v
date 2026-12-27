(** * HS475: the response view of the frozen candidate (HCC v1)

    HCC v1 sees a response as [RResp5.rview]: the status, the method of
    the request the component took it for, interim or final, the content
    boundary as that component took it, and whether it took the
    connection to end after it.  This file builds that view from what HF
    itself holds about a response ([rv_of]), and settles two things about
    it.

    The boundary comes from HF's own framing judgment [HFOctets.rsp_kind]
    (RFC 9112 §6.3 in its order), so an interim response is always
    [NoBody] ([rv_interim_nobody]) and a response with neither
    Transfer-Encoding nor Content-Length is [ToClose]
    ([rv_bnd_close]); where HF cannot tell ([KFault]) or the connection
    leaves HTTP/1.1 ([KSwitch]) there is no boundary to record, and the
    view is then not [RResp5.rfullc] ([rv_full]).

    The second thing is a limit, and it is the response-side counterpart
    of HS474's: HF's [HFDuplex.SentAs] -- the response as decided against
    the response as written so far -- gives the status, the method and the
    role, i.e. [RResp5.rfwdc] ([sent_rfwdc]), but **not** [RResp5.rokc]:
    the boundary a counted response carries is the length of the octets
    actually there, so a decided response and its own prefix are two
    views ([sent_not_rokc]).  That is the formal content of the rule that
    [s_said] may not be read as bytes already written. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun HFUri Response HFOctets HFDuplex RCore5 RField5 RResp5 HSQview.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Definition bnd_of (m : bytes) (r : response) : option bnd :=
  match rsp_kind m (rsp_status r) (rsp_fields r) with
  | KEmpty => Some NoBody
  | KChunks => Some Chunked
  | KCount => Some (Len (length (rsp_body r)))
  | KClosing => Some ToClose
  | KSwitch => None
  | KFault => None
  end.

(** [rend] is the writer's end decision for this group, [last] says this
    is the response the decision falls on. *)
Definition rv_of (m : bytes) (rend last : bool) (r : response) : rview :=
  RV (Some (rsp_status r)) (Some m)
     (Some (if interim (rsp_status r) then Interim else Final))
     (bnd_of m r) (Some (rend && last)).

Theorem rv_faithful m rend l r :
  rs (rv_of m rend l r) = Some (rsp_status r) /\ rmeth (rv_of m rend l r) = Some m /\
  rrole (rv_of m rend l r) = Some (if interim (rsp_status r) then Interim else Final) /\
  rbnd (rv_of m rend l r) = bnd_of m r /\ rclose (rv_of m rend l r) = Some (rend && l).
Proof. repeat split. Qed.

(** The end decision falls on the last response and on no other. *)
Theorem rv_close_last m rend r :
  rclose (rv_of m rend true r) = Some rend /\ rclose (rv_of m rend false r) = Some false.
Proof. cbn. rewrite Bool.andb_true_r, Bool.andb_false_r. split; reflexivity. Qed.

Theorem rv_role m rend l r :
  (interim (rsp_status r) = true -> rrole (rv_of m rend l r) = Some Interim) /\
  (interim (rsp_status r) = false -> rrole (rv_of m rend l r) = Some Final).
Proof. split; intros E; cbn; rewrite E; reflexivity. Qed.

(** ** The boundary is HF's own framing judgment *)

Lemma interim_not_tunnel m st : interim st = true -> tunnel m st = false.
Proof.
  unfold interim, tunnel. intros E. apply andb_true_iff in E as (E & N).
  apply andb_true_iff in E as (L & U). apply Nat.leb_le in L. apply Nat.ltb_lt in U.
  apply negb_true_iff in N. apply Nat.eqb_neq in N.
  apply orb_false_iff. split; [|apply Nat.eqb_neq; exact N].
  apply andb_false_iff. left. apply andb_false_iff. right. apply Nat.leb_nle. lia.
Qed.

Lemma interim_no_body m st : interim st = true -> no_body m st = true.
Proof.
  unfold interim, no_body. intros E. apply andb_true_iff in E as (E & _).
  rewrite E. rewrite orb_true_r, orb_true_l. reflexivity.
Qed.

Theorem rv_interim_nobody m rend l r : interim (rsp_status r) = true -> rbnd (rv_of m rend l r) = Some NoBody.
Proof.
  intros E. cbn. unfold bnd_of, rsp_kind.
  rewrite (interim_not_tunnel m _ E), (interim_no_body m _ E). reflexivity.
Qed.

Theorem rv_bnd_nobody m rend l r : tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = true ->
  rbnd (rv_of m rend l r) = Some NoBody.
Proof. intros T N. cbn. unfold bnd_of, rsp_kind. rewrite T, N. reflexivity. Qed.

Theorem rv_bnd_close m rend l r : tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = false ->
  field_values s_transfer_encoding (rsp_fields r) = [] -> field_values s_content_length (rsp_fields r) = [] ->
  rbnd (rv_of m rend l r) = Some ToClose.
Proof.
  intros T N Et Ec. cbn. unfold bnd_of, rsp_kind, coded_kind. rewrite T, N, Et, Ec. reflexivity.
Qed.

Theorem rv_bnd_len m rend l r : tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = false ->
  field_values s_transfer_encoding (rsp_fields r) = [] -> field_values s_content_length (rsp_fields r) <> [] ->
  rbnd (rv_of m rend l r) = Some (Len (length (rsp_body r))).
Proof.
  intros T N Et Ec. cbn. unfold bnd_of, rsp_kind, coded_kind. rewrite T, N, Et.
  destruct (field_values s_content_length (rsp_fields r)) as [|x xs]; [destruct (Ec eq_refl)|reflexivity].
Qed.

Theorem rv_full m rend l r : bnd_of m r <> None -> rfullc (rv_of m rend l r).
Proof.
  intros B. unfold rfullc. cbn.
  split; [discriminate|split; [discriminate|split; [discriminate|split; [exact B|discriminate]]]].
Qed.

(** ** The method tie of [RResp5.ConnWF] *)

Theorem rv_meth_qv cx n q rend l r : magree (rmeth (rv_of (req_method q) rend l r)) (qm (qv_of cx n q)).
Proof. intros a b E1 E2. cbn in E1, E2. injection E1 as <-. injection E2 as <-. reflexivity. Qed.

(** ** HS475's limit: the decided response and the written one

    [HFDuplex.SentAs] relates the response a server decided on to the
    response its octets so far spell out.  It gives the status, the
    method and the role, which is exactly the relay part of the
    candidate ([RResp5.rfwdc]). *)

Theorem sent_rfwdc m rend l r r' : SentAs r r' -> rfwdc (rv_of m rend l r) (rv_of m rend l r').
Proof.
  intros (_ & E & _). unfold rfwdc. cbn. rewrite E.
  split; [intros a b A B; rewrite A in B; injection B as <-; reflexivity|].
  split; intros a b A B; rewrite A in B; injection B as <-; reflexivity.
Qed.

(** It does not give [RResp5.rokc]: a counted response carries the length
    of the octets that are there, so the response as decided and the
    response as written so far are two views of one span.  This is the
    formal content of the rule that [s_said] may not be read as bytes
    already written. *)
Definition rsp_said : response := mkResponse (1, 1) 200 [] [(B "Content-Length", B "1")] [x41] [].
Definition rsp_out : response := mkResponse (1, 1) 200 [] [(B "Content-Length", B "1")] [] [].

Theorem sent_not_rokc :
  SentAs rsp_said rsp_out /\ ~ rokc (rv_of (B "GET") false false rsp_said) (rv_of (B "GET") false false rsp_out).
Proof.
  split.
  - split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [apply fs_sim_refl|exists [x41]; reflexivity]]]].
  - intros (_ & _ & _ & B & _). specialize (B (Len 1) (Len 0) eq_refl eq_refl). discriminate B.
Qed.
