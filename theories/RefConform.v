(** One statement for a run of the HTTP/1.1 server: the entries of the
    final role list that apply to it hold of the same execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response SpRun Mono HFOctets HFServerRead HFServerConn HFSeq HFLimits HFDuplex
  HFIngressTransaction RefServer RefRender RefLife RefIngress RefTrace.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.

(** ** The two logs *)
Lemma head_open px lim lv x l q z : Sequence px lim lv x l (Bodying q) z -> Sequence px lim lv x l Reading z.
Proof.
  intros H. remember (Bodying q) as m eqn:M. induction H; try discriminate; try constructor.
  - eapply Q_take; [eassumption|eassumption|auto].
  - eapply Q_pass; [eassumption|eassumption|auto].
Qed.

Lemma req_shorter x q r c : Req lenient_req x q r c -> length r < length x.
Proof.
  intros H. destruct (proj1 (req_octets _ _ _ _ _) H) as (u & -> & N & _).
  rewrite length_app. destruct u; [contradiction|cbn; lia].
Qed.
Lemma shorter px lim lv y : forall l x, Sequence px lim lv x l Reading y -> only_taken l ->
  length y + length l <= length x.
Proof.
  induction l as [|a l IH]; intros x H T.
  - inversion H; subst. cbn. lia.
  - inversion T as [|? ? (q & ->) T']; subst.
    apply reading_uncons in H as (r & (c & Q) & K). apply req_shorter in Q.
    specialize (IH _ K T'). cbn [length]. lia.
Qed.

(** Two readings of the same octets that stop at the same place took the
    same requests, up to the unfolding of obsolete line folding. *)
Theorem same_requests lim1 lim2 lv1 lv2 y : forall qs x l,
  Sequence false lim1 lv1 x (map Took qs) Reading y -> Sequence false lim2 lv2 x l Reading y ->
  only_taken l -> exists ps, l = map Took ps /\ Forall2 req_sim qs ps.
Proof.
  assert (TT : forall qs, only_taken (map Took qs)).
  { induction qs; constructor; eauto. }
  induction qs as [|q qs IH]; intros x [|a l] A B T.
  - exists []. split; [reflexivity|constructor].
  - inversion A; subst. apply (shorter _ _ _ _ _ _ B) in T. cbn in T. lia.
  - inversion B; subst. apply shorter in A; [cbn in A; lia|exact (TT (q :: qs))].
  - inversion T as [|? ? (q' & ->) T']; subst.
    apply reading_uncons in A as (r & (c & Q) & K). apply reading_uncons in B as (r' & (c' & Q') & K').
    destruct (req_one_cut _ _ _ _ _ _ _ _ _ Q Q') as [<- S].
    destruct (IH _ _ K K' T') as (ps & -> & F). exists (q' :: ps). split; [reflexivity|now constructor].
Qed.

(** ** Refusals *)
Lemma taken_before l a : only_taken (l ++ a) -> only_taken l.
Proof. apply Forall_app. Qed.
Lemma taken_path s : SRun origin sfresh s -> only_taken (s_log s) -> exists ss, RfcRefusalPath origin (s :: ss).
Proof.
  intros R. induction R as [|s1 s2 R IH H]; intros T.
  - exists []. split; [exact no_limits_ok|constructor].
  - destruct (sstep_log _ _ _ H) as [E|(a & E)]; rewrite E in T.
    + destruct (IH T) as (ss & L & K). exists (s1 :: ss). split; [exact L|].
      apply KP_step; [exact K|exact H|exact (proj1 (refusal_quiet origin _ _ E))].
    + destruct (IH (taken_before _ _ T)) as (ss & L & K). exists (s1 :: ss). split; [exact L|].
      apply KP_step; [exact K|exact H|]. intros b B. rewrite E in B. apply app_inv_head in B. injection B as <-.
      apply Forall_app in T as [_ T]. inversion T as [|? ? (q & ->) _]; subst. exact I.
Qed.
Lemma quiet_step c s ss t : RfcRefusalPath c (s :: ss) -> SStep c s t -> s_log t = s_log s ->
  RfcRefusalPath c (t :: s :: ss).
Proof. intros [L K] H E. split; [exact L|]. apply KP_step; [exact K|exact H|exact (proj1 (refusal_quiet c _ _ E))]. Qed.

(** A message refused for its form. The log names a method for the
    refusal; whichever one the octets allow, and it has to be the one they
    already fix, what the server wrote is a response framed for it. *)
Theorem refused_path f a e x o st m : Running a e x o None ->
  server_says reader e x = SRefuse (Some st) -> AnswersFor x m -> RefusalEntry x (Refused st m) ->
  exists s ss l, RfcRefusalPath origin (s :: ss) /\ s_all s = a /\ s_log s = l ++ [Refused st m] /\ only_taken l /\
    s_out s = o ++ wire f (bare_answer st) (rser (bare_answer st)) /\ s_write s = WLast.
Proof.
  intros R E M F. destruct (live_now _ _ _ _ _ (running_sound _ _ _ _ _ R)) as (l & g & S & T).
  destruct (taken_path _ S T) as (ss & P).
  destruct (refused_steps f a x e l g o st m E M) as (t & u & H & L & U & V & W & _ & A & O & Z).
  pose proof (W_write origin u (s_left u) [] (eq_sym (app_nil_r _)) (or_intror (or_introl Z))) as Y.
  assert (P1 : RfcRefusalPath origin (t :: cursor a x e l g o None :: ss)).
  { destruct P as [Lo K]. split; [exact Lo|]. apply KP_step; [exact K|exact H|].
    intros b B. cbn [cursor s_log s_in] in B |- *. rewrite L in B. apply app_inv_head in B. injection B as <-. exact F. }
  pose proof (quiet_step _ _ _ _ (quiet_step _ _ _ _ P1 U V) Y eq_refl) as P2.
  do 2 eexists. exists l. split; [exact P2|]. cbn [s_all s_log s_out s_write].
  split; [exact A|]. split; [now rewrite V,L|]. split; [exact T|]. split; [now rewrite O,W|exact Z].
Qed.
(** There is such a method. *)
Lemma some_method x st : blank x = false -> ~ ~ exists m, AnswersFor x m /\ RefusalEntry x (Refused st m).
Proof.
  intros B N. destruct (answers_for x) as (m & M). apply N. exists m. split; [exact M|].
  intros _ f F. exfalso. apply N. exists f. split; [now apply rfc_answers|].
  intros _ g G. destruct F as [(y & t & v & z & F1) _], G as [_ G2]. exact (G2 _ _ _ _ _ F1).
Qed.
