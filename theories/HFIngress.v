(** RFC 9112 §§6, 9.2–9.3. Version-specific framing precedes
    interpretation of a request method. This is the entry point for
    sequences with a framed CONNECT request, including after refusal.
    It does not authorize treating tunnel octets as a subsequent request. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Mono HFOctets HFContext
  HFServerRead HFPersist HFSeq HFH1Detail.
Import ListNotations.

Definition compatible q :=
  req_method q = s_CONNECT ->
  field_values s_transfer_encoding (req_fields q) = [] /\
  Forall (fun d => decimal_value d = 0)
    (cl_elems (field_values s_content_length (req_fields q))).

Lemma empty_framing p minor fs f x :
  field_values s_transfer_encoding fs = [] ->
  Forall (fun d => decimal_value d = 0) (cl_elems (field_values s_content_length fs)) ->
  Framing p minor fs f -> Body p minor fs x [] [] x f.
Proof.
  intros T Z F. destruct F; [contradiction| |now constructor].
  eapply B_length with (n:=0); eauto.
Qed.
Lemma empty_body p minor fs x b tr r f :
  field_values s_transfer_encoding fs = [] ->
  Forall (fun d => decimal_value d = 0) (cl_elems (field_values s_content_length fs)) ->
  Body p minor fs x b tr r f -> b = [] /\ tr = [] /\ r = x.
Proof.
  intros T Z B. destruct B; [contradiction| |auto].
  match goal with N : cl_elems _ <> [] |- _ =>
    destruct (cl_elems (field_values s_content_length fs)) as [|d ds] eqn:E; [contradiction|]
  end.
  inversion Z; subst. match goal with D : Forall (fun e => decimal_value e = _) (_ :: _) |- _ =>
    inversion D; subst end.
  destruct body; cbn in *; intuition congruence.
Qed.

Theorem common p x q r c : compatible q ->
  (FramedRequest p x q r c <-> Req p x q r c).
Proof.
  intros A. destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M.
  2: { apply other_method. intros E. apply bytes_eqb_eq in E. congruence. }
  specialize (A (proj1 (bytes_eqb_eq _ _) M)).
  split.
  - intros R. destruct R as [x m t a n fs u b tr r f c H V K O C B P].
    destruct A as [T Z]. cbn in T,Z,M.
    eapply R_intro with (x1:=u) (forced:=f); try eassumption.
    unfold ReqBody. rewrite M. destruct (empty_body _ _ _ _ _ _ _ _ T Z B) as [I [J L]].
    repeat split; auto. eapply Body_framing; eauto.
  - intros R. destruct R as [x m t a n fs u b tr r f c H V K O C B P].
    destruct A as [T Z]. cbn in T,Z,M. unfold ReqBody in B. rewrite M in B.
    destruct B as [-> [-> [-> F]]]. econstructor; eauto using empty_framing.
Qed.

(** [Finished] means no decision on the unread suffix, not TCP EOF.
    A refused request can be drained using its frame even if its
    semantics were not accepted. Continuation also needs the specific
    refusal to permit reuse. *)
Inductive handling := Accepted (data : bytes) | Declined.
Section Decoder.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable stays_http : request -> handling -> Prop.
Definition record := (request * handling)%type.
Definition eligible (permits : request -> Prop) q how :=
  match how with Accepted data => decoded_method decode q data | Declined => permits q end.
Inductive prefix (px : bool) (permits : request -> Prop) :
    bytes -> list record -> bytes -> Prop :=
| Finished x : prefix px permits x [] x
| Consume p x q r c how rest z :
    ws_colon p = false -> FramedRequest p x q r c -> eligible permits q how ->
    (rest <> [] -> MayGoOn px q c /\ stays_http q how) ->
    prefix px permits r rest z ->
    prefix px permits x ((q,how)::rest) z.

Theorem append_input px permits x rs z y :
  prefix px permits x rs z -> prefix px permits (x ++ y) rs (z ++ y).
Proof.
  induction 1; [constructor|]. econstructor; eauto using request_more.
Qed.
Theorem boundaries px py permits permits' x a b z w :
  prefix px permits x a z -> prefix py permits' x b w ->
  length a = length b -> z = w /\ Forall2 req_sim (map fst a) (map fst b).
Proof.
  intros A. revert b w. induction A; intros b w B L; inversion B; subst;
    cbn in L; try discriminate; [split; constructor|].
  match goal with
  | F : FramedRequest _ x _ _ _ |- _ =>
    destruct (request_one_cut _ _ _ _ _ _ _ _ _ H0 F) as [S R]; subst
  end.
  edestruct IHA as [E Q]; [eassumption|lia|]. split; [assumption|constructor; assumption].
Qed.

Theorem completed_connect px permits x q data rest z :
  prefix px permits x ((q,Accepted data)::rest) z ->
  req_method q = s_CONNECT -> data = [].
Proof.
  intros H M. inversion H; subst.
  match goal with E : eligible _ _ _ |- _ => exact (proj2 E M) end.
Qed.
Theorem switched_last px permits x q how rest z :
  prefix px permits x ((q,how)::rest) z ->
  ~ stays_http q how -> rest = [].
Proof.
  intros H X. inversion H; subst. destruct rest; [reflexivity|].
  exfalso. apply X. match goal with
  | R : _ <> [] -> _ /\ _ |- _ => exact (proj2 (R ltac:(discriminate))) end.
Qed.

(** For interoperating with the earlier connection semantics we only
    translate fully accepted prefixes in the proven common domain. *)
Theorem accepted_sequence px permits x rs z lim lv :
  prefix px permits x rs z ->
  Forall (fun r => compatible (fst r) /\ snd r <> Declined) rs ->
  Sequence px lim lv x (map (fun r => Took (fst r)) rs) Halted z.
Proof.
  induction 1 as [z|p x q r c how rest z W F E M R IH]; intros A; [constructor|].
  inversion A as [|? ? [K _] B]; subst. cbn [fst] in K. cbn [map fst].
  apply (common _ _ _ _ _ K) in F.
  pose proof (Req_mono _ _ (profile_le_lenient_req p W) _ _ _ _ F) as L.
  destruct rest as [|y ys].
  - inversion R; subst. exact (Q_last _ _ _ _ _ _ _ L).
  - eapply Q_take; [exact L|exact (proj1 (M ltac:(discriminate)))|auto].
Qed.
End Decoder.
