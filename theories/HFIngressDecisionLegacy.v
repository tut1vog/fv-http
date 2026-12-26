(** Sufficient agreement conditions with the method-dependent reader.
    Rejection uses arbitrary extensions, so a claim just about the
    method of a single successful parse would not suffice. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response SpRun Mono
  HFContext HFOctets HFWaits HFServerRead HFSeq HFPersist HFH1Detail
  HFIngress HFIngressDecision.
Import ListNotations.

Definition ordinary x :=
  forall y m t v fs data, Head lenient_req (x ++ y) (m,t,v) fs data ->
    m <> s_CONNECT.
Definition after_blank x :=
  forall rest, x = CR :: LF :: rest -> ordinary rest.

Lemma known_method x m t v fs data :
  Head lenient_req x (m,t,v) fs data -> m <> s_CONNECT -> ordinary x.
Proof.
  intros H N y m' t' v' fs' data' G.
  destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & F).
  rewrite <- app_assoc in G.
  destruct (head_one _ _ _ _ _ _ _ _ (F _) G) as [E _]. congruence.
Qed.
Lemma ordinary_now x m t v fs data :
  ordinary x -> Head lenient_req x (m,t,v) fs data -> m <> s_CONNECT.
Proof. intros O H. eapply (O []); now rewrite app_nil_r; eauto. Qed.

Lemma same_more x p y q r c : ordinary x -> ws_colon p = false ->
  (FramedRequest p (x ++ y) q r c <-> Req p (x ++ y) q r c).
Proof.
  intros O W. split; intro R.
  - apply other_method; [|exact R]. inversion R; subst. cbn [req_method].
    eapply O. eapply (Head_mono p lenient_req (profile_le_lenient_req p W)); eauto.
  - apply other_method; [|exact R]. inversion R; subst. cbn [req_method].
    eapply O. eapply (Head_mono p lenient_req (profile_le_lenient_req p W)); eauto.
Qed.
Lemma same_now x p q r c : ordinary x -> ws_colon p = false ->
  (FramedRequest p x q r c <-> Req p x q r c).
Proof.
  intros O W. pose proof (same_more x p [] q r c O W) as T. now rewrite app_nil_r in T.
Qed.
Lemma same_incomplete x : ordinary x -> (incomplete x <-> NoRequest x).
Proof.
  intros O. split; intros H (q&r&c&F); apply H; exists q,r,c;
    apply (same_now _ strict _ _ _ O eq_refl); exact F.
Qed.
Lemma same_impossible x : ordinary x -> (impossible x <-> Hopeless x).
Proof.
  intros O. split; intros H (y&q&r&c&F); apply H; exists y,q,r,c;
    apply (same_more _ strict _ _ _ _ O eq_refl); exact F.
Qed.
Lemma same_host x : ordinary x -> (missing_host x <-> EmptyHost x).
Proof.
  intros O. split; intros (q&r&c&F&E); exists q,r,c; split; try exact E;
    apply (same_now _ lenient_req _ _ _ O eq_refl); exact F.
Qed.
Lemma same_chunk x state : ordinary x ->
  (chunk_status state x <-> exists m t n fs data,
    Head lenient_req x (m,t,(1,n)) fs data /\ bytes_eqb m s_CONNECT = false /\
    field_values s_transfer_encoding fs <> [] /\ state data).
Proof.
  intros O. split.
  - intros (m&t&n&fs&data&H&E). exists m,t,n,fs,data. split; auto. split; auto.
    destruct (bytes_eqb _ _) eqn:B; auto. apply bytes_eqb_eq in B.
    contradict B. eapply ordinary_now; eauto.
  - intros (m&t&n&fs&data&H&_&E). exists m,t,n,fs,data. auto.
Qed.
Lemma same_wait x : ordinary x -> (may_wait x <-> MayWait x).
Proof.
  intros O. unfold may_wait, MayWait. rewrite (same_incomplete x O),
    (same_chunk x ChunksDead O), (same_chunk x ChunksOver O).
  unfold NoRequest, ReqOver. cbn [Allowed]. unfold BodyDead. tauto.
Qed.
Lemma same_grounds x st : ordinary x -> (grounds x st <-> Allowed x (OReject st)).
Proof.
  intros O. unfold grounds. rewrite (same_impossible x O), (same_host x O),
    (same_incomplete x O). reflexivity.
Qed.
Lemma same_refusal lim lv x st : ordinary x -> after_blank x ->
  (refusal lim lv x st <-> Refusal lim lv x st).
Proof.
  intros O B. unfold refusal, Refusal. rewrite (same_grounds x st O), (same_wait x O).
  split; intros [G [L [C [T F]]]]; split; auto; split; auto; split; auto; split; auto;
    intros S rest E; specialize (B rest E).
  - rewrite <- (same_impossible rest B), <- (same_grounds rest st B). auto.
  - rewrite (same_impossible rest B), (same_grounds rest st B). auto.
Qed.
Theorem says_iff lim lv e x v : ordinary x -> after_blank x ->
  (decision lim lv e x v <-> ServerSays lim lv e x v).
Proof.
  intros O B. split; intros D; destruct D.
  - apply SS_read. now apply (same_now _ lenient_req _ _ _ O eq_refl).
  - apply SS_refuse. now apply (same_refusal _ _ _ _ O B).
  - apply SS_wait; auto. now apply (same_wait _ O).
  - apply SS_incomplete; auto. now apply (same_incomplete _ O).
  - now apply SS_end.
  - apply Read. now apply (same_now _ lenient_req _ _ _ O eq_refl).
  - apply Reject. now apply (same_refusal _ _ _ _ O B).
  - apply Wait; auto. now apply (same_wait _ O).
  - apply Incomplete; auto. now apply (same_incomplete _ O).
  - now apply Idle.
Qed.
Theorem read_iff lim lv e x q r c : compatible q ->
  (decision lim lv e x (SRead q r c) <-> ServerSays lim lv e x (SRead q r c)).
Proof.
  intros C. split; intros D; inversion D; subst;
    [apply SS_read|apply Read]; apply (common _ _ _ _ _ C); assumption.
Qed.

Definition refused_at lim lv x st :=
  exists u y e, x = u ++ y /\ ReqBegun lv u /\ decision lim lv e u (SRefuse (Some st)).
Lemma refused_more lim lv x st y :
  refused_at lim lv x st -> refused_at lim lv (x ++ y) st.
Proof.
  intros (u&w&e&->&B&D). exists u,(w++y),e. rewrite app_assoc. auto.
Qed.

(** Even a refusal at a short prefix can be transported to the old
    model when its eventual non-CONNECT head has already been seen
    at the time of refusal. *)
Lemma legacy_refused lim lv x st u y e :
  x = u ++ y -> ReqBegun lv u -> ordinary u -> after_blank u ->
  decision lim lv e u (SRefuse (Some st)) -> RefusedAt lim lv x st.
Proof.
  intros E B O A D. exists u,y,e. split; auto. split; auto.
  now apply (says_iff _ _ _ _ _ O A).
Qed.

(** A syntactic discard can also occur on a refusal that has no
    semantically acceptable request record (e.g. a missing Host). *)
Definition discarded px x r :=
  exists m t minor fs data b tr, Head lenient_req x (m,t,(1,minor)) fs data /\
    Body lenient_req minor fs data b tr r false /\ Persists px false minor fs true.
Lemma discard_read px x q r c :
  FramedRequest lenient_req x q r c -> MayGoOn px q c -> discarded px x r.
Proof.
  intros D [E P]. destruct D as [x m t a n fs data b tr r f c H V T O C B F].
  destruct (F E) as [Z _]. subst. exists m,t,n,fs,data,b,tr. auto.
Qed.
Lemma discard_iff px x r : ordinary x -> (discarded px x r <-> PassedBy px x r).
Proof.
  intros O. split; intros (m&t&n&fs&data&b&tr&H&B&P);
    exists m,t,n,fs,data,b,tr; split; [exact H| |exact H|]; split; try exact P;
    unfold ReqBody in *; destruct (bytes_eqb m s_CONNECT) eqn:M; try assumption;
    apply bytes_eqb_eq in M; contradict M; eapply ordinary_now; eauto.
Qed.
Theorem legacy_pass px lim lv x st a r l m z u y e :
  x = u ++ y -> ReqBegun lv u -> ordinary u -> after_blank u ->
  decision lim lv e u (SRefuse (Some st)) -> discarded px x r ->
  Sequence px lim lv r l m z -> Sequence px lim lv x (Refused st a :: l) m z.
Proof.
  intros E B O A D G S. eapply Q_pass; [eapply legacy_refused; eauto| |exact S].
  apply discard_iff; [|exact G]. subst x. intros w. rewrite <-app_assoc. apply O.
Qed.

Theorem ordinary_exists lim lv e x : ordinary x -> after_blank x ->
  exists v, decision lim lv e x v.
Proof.
  intros O B. destruct (server_exists lim lv e x) as (v&n&D&_).
  exists v. now apply (says_iff _ _ _ _ _ O B).
Qed.
Theorem mandatory_impossible x : Only400 x -> impossible x.
Proof.
  intros O (y&q&r&c&R).
  apply (read_safe no_limits Should EOpen (x++y) q r c).
  - apply Read. exact (request_mono _ _ _ _ _ _ (profile_le_strict _) R).
  - now apply only_400_more.
Qed.
Theorem mandatory_refusal lim lv e x :
  Only400 x -> (forall rest, x <> CR::LF::rest) ->
  decision lim lv e x (SRefuse (Some 400)).
Proof.
  intros O B. apply Reject. unfold refusal.
  split.
  - left. split; [auto|]. split; [now apply mandatory_impossible|auto].
  - split; [unfold limit; intros [E|[E|E]]; discriminate|].
    split; [auto|]. split; [discriminate|]. intros _ rest E. contradiction (B rest).
Qed.
