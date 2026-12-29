(** * SD-2.0-V: given up after all was written (SD2-41, SD2-42)

    The ruling SD2-R07: a gateway that wrote a whole response and then
    gives the exchange up has not made the two ends disagree.  Whether
    what it wrote was whole is not taken from the client: [ref] says how a
    response is read, and [complete], by it, that the message now open is
    all there.

    - [mend]: a story in which such a giving up is read as the end of the
      message.  Nothing else is changed ([mend_same]).  [Consistent]:
      [TRStory.DownConsistent] of it.
    - [drop_or_close]: after a complete message it makes no difference, now
      or later, which of the two was recorded; [drop_core]: nor to the
      core, for a final message.
    - [filed_complete]: what the client has filed rightly was complete.
    - [mend_stays], [mend_can], [mend_settled]: what was proved of
      [DownConsistent] is so of [Consistent].
    - [strict_in]: what was consistent is so; [mend_none]: without a giving
      up the two are one.
    - [CoreN]: the core with it.  [new_right]: the client has no octet of
      another request. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRStory.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Mend.
Context {B : Type}.
Variable ref : nat -> list B -> option (bool * nat).
Local Abbreviation story := (story B).
Local Abbreviation ev := (@ev B).

(** ** The message that is open is all there *)
Definition complete (d : story) (i : nat) : bool := match w_cur (writer_of d) with
  | Some (j, l, a) => (j =? i) && match ref j (skipn a (octets d)) with Some (f, n) => Bool.eqb f l && (a + n =? w_pos (writer_of d)) | None => false end
  | None => false end.
Definition mend1 (d : story) (x : fact2 B) : fact2 B := match x with Was (Sub (Abort i)) => if complete d i then Was (Sub (Close i)) else x | _ => x end.
Definition mend (d : story) : story := fold_left (fun a x => a ++ [mend1 a x]) d [].
Definition Consistent (d : story) : Prop := DownConsistent (mend d).
Definition CoreN (d : story) : Prop := Core2F (thin d) /\ Consistent d.
Lemma mend_snoc d x : mend (d ++ [x]) = mend d ++ [mend1 (mend d) x].
Proof. unfold mend. now rewrite fold_left_app. Qed.
Lemma mend_app d d' : exists z, mend (d ++ d') = mend d ++ z.
Proof. induction d' as [|x d' (z & IH)] using rev_ind; [exists []; now rewrite !app_nil_r|]. rewrite app_assoc, mend_snoc, IH, <- app_assoc. eauto. Qed.

(** The writer is where it was, and has done with the same messages. *)
Definition less (m m' : msgd) : Prop := m_to m = m_to m' /\ m_last m = m_last m' /\ m_from m = m_from m' /\ m_end m = m_end m' /\ (m_whole m = true -> m_whole m' = true).
Lemma less_self m : less m m.
Proof. unfold less. auto. Qed.
Record Near (w w' : writer) : Prop := { nr_cur : w_cur w = w_cur w'; nr_pos : w_pos w = w_pos w'; nr_ok : w_ok w = w_ok w'; nr_done : Forall2 less (w_done w) (w_done w') }.
Lemma near_self w : Near w w.
Proof. constructor; try reflexivity. induction (w_done w); constructor; [apply less_self|assumption]. Qed.
Lemma near_step w w' (e : ev) : Near w w' -> Near (writes_on w e) (writes_on w' e).
Proof.
  destruct w as [d c p k], w' as [d' c' p' k']. intros [E1 E2 E3 E4]. cbn [w_cur w_pos w_ok w_done] in *. subst c' p' k'.
  destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; cbn [writes_on]; destruct c as [[[j0 l0] a]|]; try destruct (j0 =? i); constructor; cbn [w_cur w_pos w_ok w_done]; try reflexivity; try exact E4; (apply Forall2_app; [exact E4|constructor; [apply less_self|constructor]]).
Qed.
Lemma near_drop w w' i l a : Near w w' -> w_cur w' = Some (i, l, a) -> Near (writes_on w (ECommit (Abort i) : ev)) (writes_on w' (ECommit (Close i) : ev)).
Proof.
  destruct w as [d c p k], w' as [d' c' p' k']. intros [E1 E2 E3 E4] C. cbn [w_cur w_pos w_ok w_done] in *. subst c' p' k' c. cbn [writes_on]. rewrite Nat.eqb_refl.
  constructor; cbn [w_cur w_pos w_ok w_done]; try reflexivity. apply Forall2_app; [exact E4|]. constructor; [|constructor]. unfold less. auto.
Qed.
Lemma complete_cur d i : complete d i = true -> exists l a, w_cur (writer_of d) = Some (i, l, a).
Proof. unfold complete. destruct (w_cur _) as [[[j l] a]|]; [|discriminate]. intros E. apply andb_true_iff in E as [E _]. apply Nat.eqb_eq in E as ->. eauto. Qed.
Lemma mend1_near d d' x : Near (writer_of d) (writer_of d') -> Near (writer_of (d ++ [x])) (writer_of (d' ++ [mend1 d' x])).
Proof.
  intros N. rewrite !writer_app. unfold down_part. cbn [map fold_left].
  assert (G : Near (writes_on (writer_of d) (ev_back x)) (writes_on (writer_of d') (ev_back x))) by now apply near_step.
  destruct x as [[y|[i l s|i|i|i]]|i bs y|j f n]; cbn [mend1]; try exact G. destruct (complete d' i) eqn:C; [|exact G]. apply complete_cur in C as (l & a & C). exact (near_drop _ _ _ _ _ N C).
Qed.
Theorem mend_same d : filed (mend d) = filed d /\ octets (mend d) = octets d /\ owners (mend d) = owners d /\ Near (writer_of d) (writer_of (mend d)).
Proof.
  induction d as [|x d (I1 & I2 & I3 & I4)] using rev_ind; [repeat split; constructor|]. pose proof (mend1_near _ _ x I4) as G. rewrite mend_snoc, !filed_app, !octets_app, !owners_app, I1, I2, I3.
  split; [|split; [|split; [|exact G]]]; f_equal; destruct x as [[y|[i l s|i|i|i]]|i bs y|j f n]; cbn [mend1]; try reflexivity; now destruct (complete _ i).
Qed.
Lemma mend_ok d : Serial2 (mend d) <-> Serial2 d.
Proof. destruct (mend_same d) as (_ & _ & _ & [_ _ E _]). unfold Serial2. now rewrite E. Qed.
Lemma mend_owned d : Owned (mend d) <-> Owned d.
Proof. destruct (mend_same d) as (E1 & _ & E2 & _). unfold Owned, from_. now rewrite E1, E2. Qed.
Lemma mend_front d e0 e1 : mend d = e0 ++ e1 -> exists d0 d1, d = d0 ++ d1 /\ mend d0 = e0.
Proof.
  revert e0 e1. induction d as [|x d IH] using rev_ind; intros e0 e1 E; [cbn in E; symmetry in E; apply app_eq_nil in E as [-> _]; exists [], []; auto|]. rewrite mend_snoc in E.
  destruct e1 as [|y e1 _] using rev_ind; [rewrite app_nil_r in E; subst e0; exists (d ++ [x]), []; split; [now rewrite app_nil_r|apply mend_snoc]|]. rewrite app_assoc in E. apply app_inj_tail in E as [E _]. destruct (IH _ _ E) as (d0 & d1 & -> & <-). exists d0, (d1 ++ [x]). split; [now rewrite app_assoc|reflexivity].
Qed.
(** The definition again, without [mend] in the way. *)
Theorem consistent_iff d : Consistent d <-> Owned d /\ forall d0 d1, d = d0 ++ d1 -> Serial2 d0 -> Down (mend d0).
Proof.
  unfold Consistent, DownConsistent. rewrite mend_owned. split; intros [O H]; (split; [exact O|]).
  - intros d0 d1 -> S. destruct (mend_app d0 d1) as (z & E). apply (H _ z E). now apply mend_ok.
  - intros e0 e1 E S. apply mend_front in E as (d0 & d1 & -> & <-). apply (H d0 d1 eq_refl). now apply mend_ok.
Qed.

(** ** Which of the two was recorded *)
Theorem drop_or_close d i b : complete (mend d) i = true -> mend (d ++ Was (Sub (Abort i)) :: b) = mend (d ++ Was (Sub (Close i)) :: b).
Proof.
  intros C. induction b as [|x b IH] using rev_ind; [rewrite !mend_snoc; cbn [mend1]; now rewrite C|]. rewrite !app_comm_cons, !app_assoc, !mend_snoc. now rewrite IH.
Qed.
Corollary drop_verdict d i b : complete (mend d) i = true -> (Consistent (d ++ Was (Sub (Abort i)) :: b) <-> Consistent (d ++ Was (Sub (Close i)) :: b)).
Proof. intros C. unfold Consistent. now rewrite (drop_or_close _ _ _ C). Qed.

(** ** What was proved before *)
Theorem mend_stays d d' : ~ Consistent d -> ~ Consistent (d ++ d').
Proof. unfold Consistent. destruct (mend_app d d') as (z & ->). apply down_stays. Qed.
Lemma down_near (d d' : story) : filed d = filed d' -> Near (writer_of d) (writer_of d') -> Down d -> Down d'.
Proof.
  intros F [E1 E2 _ E4] H k j f n E. rewrite <- F in E. destruct (H _ _ _ _ E) as [(m & N & W & T & K & Fr & En)|(K & C & P)].
  - left. assert (G : exists m', nth_error (w_done (writer_of d')) k = Some m' /\ less m m').
    { clear -E4 N. revert k N. induction E4 as [|x y l l' L _ IH]; intros [|k] N; try discriminate N; [injection N as <-; exists y; split; [reflexivity|exact L]|exact (IH _ N)]. }
    destruct G as (m' & N' & (L1 & L2 & L3 & L4 & L5)). exists m'. unfold from_ in *. rewrite <- F, <- L1, <- L2, <- L3, <- L4. auto 7.
  - right. unfold Pending, from_ in *. rewrite <- F, <- E1, <- E2, <- (Forall2_length E4). auto.
Qed.
Theorem strict_in d : DownConsistent d -> Consistent d.
Proof. intros [O H]. apply consistent_iff. split; [exact O|]. intros d0 d1 E S. destruct (mend_same d0) as (F & _ & _ & N). exact (down_near _ _ (eq_sym F) N (H _ _ E S)). Qed.
Theorem mend_none d : (forall i, ~ In (Was (Sub (Abort i))) d) -> mend d = d.
Proof.
  induction d as [|x d IH] using rev_ind; intros H; [reflexivity|]. rewrite mend_snoc, IH by (intros i I; apply (H i), in_or_app; now left). f_equal. f_equal. destruct x as [[y|[i l s|i|i|i]]|i bs y|j f n]; try reflexivity. destruct (H i). apply in_or_app. right. now left.
Qed.

(** ** On the core *)
Lemma late_same i b : (fold_left (next i) b (Some Finished) = None <-> fold_left (next i) b (Some Stopped) = None).
Proof. induction b as [|x b IH]; [cbn; split; discriminate|]. cbn [fold_left next]. destruct x as [t|s]; [destruct (puts i t)|destruct (sub_to s =? i); [destruct s|]]; cbn [moves]; rewrite ?none_on; tauto. Qed.
Theorem drop_core d i b : phase_of i d = Some (Sending true) -> (Core2F (d ++ Sub (Abort i) :: b) <-> Core2F (d ++ Sub (Close i) :: b)).
Proof.
  intros P. assert (Eb : base (d ++ Sub (Abort i) :: b) = base (d ++ Sub (Close i) :: b)) by now rewrite !base_app.
  assert (Lv : Living (d ++ Sub (Abort i) :: b) <-> Living (d ++ Sub (Close i) :: b)).
  { assert (G : forall j, phase_of j (d ++ Sub (Abort i) :: b) = None <-> phase_of j (d ++ Sub (Close i) :: b) = None).
    { intros j. rewrite !phase_app. cbn [fold_left]. unfold next at 2 4. cbn [sub_to]. destruct (Nat.eqb_spec i j) as [<-|N]; [rewrite P; cbn [moves]; symmetry; apply late_same|]. destruct (phase_of j d); tauto. }
    unfold Living. split; intros H j E; apply (H j); now apply G. }
  assert (Op : forall i0 l s, In (Sub (Open i0 l s)) (d ++ Sub (Abort i) :: b) <-> In (Sub (Open i0 l s)) (d ++ Sub (Close i) :: b)) by (intros i0 l s; rewrite !in_app_iff; cbn; intuition discriminate).
  unfold Core2F. rewrite Eb. split; intros (s & L & [H1 H2 H3 H4 H5 H6 H7 H8]); exists s; (split; [exact L|]); constructor; rewrite ?Eb in *; try assumption; try (now apply Lv); intros i0 l c k I; apply (H5 i0 l c k); now apply Op.
Qed.
End Mend.

(** ** On executions *)
Section Runs.
Context {B U : Type}.
Variables (parse ref : nat -> list B -> option (bool * nat)) (u0 : U) (ustep : U -> turn -> U -> Prop).
Hypothesis Ulaid : forall u h, URun u0 ustep u h -> Happened h.
Hypothesis Uquiet : forall u h, URun u0 ustep u h -> Forall quiet (deeds h) /\ convs h = [].
Hypothesis P_in : forall j l f n, parse j l = Some (f, n) -> 0 < n <= len l.
Hypothesis P_more : forall j l f n l', parse j l = Some (f, n) -> parse j (l ++ l') = Some (f, n).
Local Abbreviation Exec := (Exec parse u0 ustep).
Local Abbreviation ev := (@ev B).
Definition mend_e (t : list ev) (e : ev) : ev := match e with ECommit (Abort i) => if complete ref (story_of t) i then ECommit (Close i) else e | _ => e end.
Definition mendt (t : list ev) : list ev := fold_left (fun a e => a ++ [mend_e a e]) t [].
Lemma mendt_snoc t e : mendt (t ++ [e]) = mendt t ++ [mend_e (mendt t) e].
Proof. unfold mendt. now rewrite fold_left_app. Qed.
Lemma mendt_app t t' : exists z, mendt (t ++ t') = mendt t ++ z.
Proof. induction t' as [|x t' (z & IH)] using rev_ind; [exists []; now rewrite !app_nil_r|]. rewrite app_assoc, mendt_snoc, IH, <- app_assoc. eauto. Qed.
Theorem mendt_story t : story_of (mendt t) = mend ref (story_of t).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite mendt_snoc, !story_app, IH. cbn [story_of map]. rewrite mend_snoc. f_equal. f_equal. unfold mend_e. rewrite IH.
  destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; try reflexivity. cbn [fact_of mend1]. now destruct (complete _ _ i).
Qed.
Lemma mendt_ups t : ups (mendt t) = ups t.
Proof. induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite mendt_snoc, !ups_app, IH. f_equal. unfold mend_e. destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; try reflexivity. now destruct (complete _ _ i). Qed.
Lemma mendt_reads t : bytes_of (mendt t) = bytes_of t /\ files (mendt t) = files t /\ (Serial (mendt t) <-> Serial t).
Proof.
  destruct (story_reads t) as (E1 & E2 & _), (story_reads (mendt t)) as (F1 & F2 & _). destruct (mend_same ref (story_of t)) as (G1 & G2 & _). rewrite mendt_story in F1, F2. split; [congruence|]. split; [congruence|].
  rewrite <- (proj2 (agree_story t)), <- (proj2 (agree_story (mendt t))), mendt_story. apply mend_ok.
Qed.
Lemma exec_swap t t' z u : bytes_of t = bytes_of t' -> files t = files t' -> ups t = ups t' -> (forall v, Exec t v -> Exec t' v) -> Exec (t ++ z) u -> Exec (t' ++ z) u.
Proof.
  intros E1 E2 E3 H. revert u. induction z as [|e z IH] using rev_ind; intros u X; [rewrite app_nil_r in *; auto|]. rewrite app_assoc in *.
  assert (F1 : bytes_of (t ++ z) = bytes_of (t' ++ z)) by (unfold bytes_of in *; rewrite !flat_map_app; congruence). assert (F2 : files (t ++ z) = files (t' ++ z)) by (unfold files in *; rewrite !flat_map_app; congruence). assert (F3 : ups (t ++ z) = ups (t' ++ z)) by (rewrite !ups_app; congruence).
  remember ((t ++ z) ++ [e]) as w eqn:W. destruct X; [now destruct (t ++ z)|..]; apply app_inj_tail in W as [-> <-].
  - econstructor; eauto.
  - constructor; auto.
  - constructor; rewrite <- ?F3; auto.
  - rewrite F2. constructor; [auto|]. rewrite <- F2, <- F1. assumption.
Qed.
Theorem exec_mend t u : Exec t u <-> Exec (mendt t) u.
Proof.
  revert u. induction t as [|e t IH] using rev_ind; intros u; [reflexivity|]. rewrite mendt_snoc. destruct (mendt_reads t) as (E1 & E2 & _). pose proof (mendt_ups t) as E3.
  assert (G : Exec (t ++ [e]) u <-> Exec (mendt t ++ [e]) u) by (split; apply exec_swap; auto; intros v; apply IH). rewrite G. unfold mend_e. destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; try reflexivity. destruct (complete _ _ i); [|reflexivity].
  assert (C : forall s s', Exec (mendt t ++ [ECommit s]) u -> Exec (mendt t ++ [ECommit s']) u) by (intros s s' X; constructor; remember (mendt t ++ [ECommit s]) as w eqn:W; destruct X; [now destruct (mendt t)|..]; apply app_inj_tail in W as [-> W]; try discriminate W; assumption). split; apply C.
Qed.
Lemma agree_near (t t' : list ev) : files t = files t' -> Near (written t) (written t') -> Agree t -> Agree t'.
Proof.
  intros F [_ _ _ E4] A k j f n E. rewrite <- F in E. destruct (A _ _ _ _ E) as (m & N & W & T & K & Fr & En). assert (G : exists m', nth_error (w_done (written t')) k = Some m' /\ less m m').
  { clear -E4 N. revert k N. induction E4 as [|x y l l' L _ IH]; intros [|k] N; try discriminate N; [injection N as <-; exists y; split; [reflexivity|exact L]|exact (IH _ N)]. }
  destruct G as (m' & N' & (L1 & L2 & L3 & L4 & L5)). exists m'. rewrite <- F, <- L1, <- L2, <- L3, <- L4. auto 7.
Qed.
Lemma near_later t z : Near (written (mendt t ++ z)) (written (mendt (t ++ z))).
Proof.
  induction z as [|e z IH] using rev_ind; [rewrite !app_nil_r; apply near_self|]. rewrite !app_assoc, mendt_snoc. destruct (story_reads (mendt t ++ z)) as (_ & _ & E1), (story_reads (mendt (t ++ z))) as (_ & _ & E2). rewrite <- E1, <- E2 in IH.
  apply (mend1_near ref _ _ (fact_of e)) in IH. destruct (story_reads ((mendt t ++ z) ++ [e])) as (_ & _ & E3), (story_reads (mendt (t ++ z) ++ [mend_e (mendt (t ++ z)) e])) as (_ & _ & E4). rewrite <- E3, <- E4, (story_app (mendt t ++ z)), (story_app (mendt (t ++ z))). cbn [story_of map].
  replace (fact_of (mend_e (mendt (t ++ z)) e)) with (mend1 ref (story_of (mendt (t ++ z))) (fact_of e)); [exact IH|]. unfold mend_e. destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; try reflexivity. cbn [fact_of mend1]. now destruct (complete _ _ i).
Qed.
(** It fails exactly if nothing that may still happen makes the two ends
    agree; and once nothing is open, exactly if they do not. *)
Theorem mend_can t u : Exec t u -> Serial t -> (Down (mend ref (story_of t)) <-> exists t' u', Exec (t ++ t') u' /\ Serial (t ++ t') /\ Agree (mendt (t ++ t'))).
Proof.
  intros X S. destruct (mendt_reads t) as (E1 & E2 & E3). pose proof (proj1 (exec_mend _ _) X) as X'. pose proof (proj2 E3 S) as S'. rewrite <- mendt_story. rewrite (down_can parse u0 ustep P_in _ _ X' S'). split.
  - intros (t' & u' & X1 & S1 & A). exists t', u'. pose proof (near_later t t') as N. split; [|split].
    + revert X1. apply exec_swap; auto; [apply mendt_ups|]. intros v. apply exec_mend.
    + apply (mendt_reads (t ++ t')). unfold Serial in *. now rewrite <- (nr_ok _ _ N).
    + refine (agree_near _ _ _ N A). rewrite (proj1 (proj2 (mendt_reads (t ++ t')))). unfold files in *. rewrite !flat_map_app. congruence.
  - intros (t' & u' & X1 & S1 & A). destruct (mendt_app t t') as (z & Z). exists z, u'. rewrite <- Z. split; [exact (proj1 (exec_mend _ _) ltac:(eassumption))|]. split; [exact (proj2 (proj2 (proj2 (mendt_reads _))) ltac:(eassumption))|exact A].
Qed.
Theorem mend_serial t u : Exec t u -> Serial t -> (Consistent ref (story_of t) <-> Down (mend ref (story_of t))).
Proof. intros X S. unfold Consistent. rewrite <- mendt_story. apply (down_serial parse u0 ustep Ulaid Uquiet P_in _ u); [exact (proj1 (exec_mend _ _) ltac:(eassumption))|exact (proj2 (proj2 (proj2 (mendt_reads _))) ltac:(eassumption))]. Qed.
Theorem mend_settled t u : Exec t u -> Serial t -> w_cur (written t) = None -> (Consistent ref (story_of t) <-> Agree (mendt t)).
Proof.
  intros X S C. unfold Consistent. rewrite <- mendt_story. apply (down_settled parse u0 ustep Ulaid Uquiet P_in _ u); [exact (proj1 (exec_mend _ _) ltac:(eassumption))|exact (proj2 (proj2 (proj2 (mendt_reads _))) ltac:(eassumption))|]. pose proof (near_later [] t) as [N _ _ _]. exact (eq_trans (eq_sym N) C).
Qed.
(** What the client filed in its place was complete, if it reads as [ref]
    does. *)
Theorem filed_complete t u i l a : (forall j x, parse j x = ref j x) -> Exec t u -> Down (story_of t) -> w_cur (written t) = Some (i, l, a) -> len (w_done (written t)) < len (files t) -> complete ref (story_of t) i = true.
Proof.
  intros Same_ X H C L. destruct (story_reads t) as (E1 & E2 & E3). destruct (nth_error (files t) (len (w_done (written t)))) as [[[j f] n]|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (H (len (w_done (written t))) j f n ltac:(now rewrite E2)) as [(m & M & _)|(_ & Cu & Po)]; [rewrite E3 in M; assert (len (w_done (written t)) < len (w_done (written t))) by (apply nth_error_Some; congruence); lia|]. rewrite E3 in Cu, Po. rewrite C in Cu. injection Cu as -> -> ->.
  pose proof (exec_sane parse u0 ustep P_in _ _ X) as [Sa _]. rewrite E2, E3 in Sa. pose proof (gone_upto _ _ _ _ _ N) as G. destruct (file_says parse u0 ustep P_in P_more _ _ X _ _ _ _ N) as [_ P]. unfold complete. rewrite E1, E3, C, Nat.eqb_refl. unfold from_ in *. rewrite E2 in *.
  rewrite <- Same_, P, eqb_reflx. cbn. apply Nat.eqb_eq. lia.
Qed.
Theorem new_right t u : Exec t u -> CoreN ref (story_of t) -> forall s, Laid (base (tale_of t)) s -> ~ Foreign s t.
Proof.
  intros X [C H] s L Fo. rewrite thin_story in C. apply consistent_iff in H as [O _]. apply (foreign_exact _ _ _ _ _ _ X C L) in Fo as (k & j & f & n & p & i & a & E & Lp & Eo & N). apply N. destruct (story_reads t) as (_ & Fi & _). apply (O k j f n p i).
  - now rewrite Fi.
  - unfold from_. now rewrite Fi.
  - rewrite <- (owners_out _ _ _ Uquiet _ _ _ X L), nth_error_map, Eo. reflexivity.
Qed.
End Runs.
