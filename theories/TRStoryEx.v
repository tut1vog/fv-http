(** * SD-2.0-IV: the way down: witnesses (SD2-35, SD2-36, SD2-39)

    [dcb]: [DownConsistent], computed.
    - [controls]: two answers; an interim and a final one; one long
      answer: consistent.  [caught]: a second final response, surplus
      octets, one given up without a word, two in the wrong order: not.
      The last three are those that [Core2] accepts.
    - [read_first]: the client has a whole response before the gateway
      says that it is done: [Agree] fails and then holds; [Down] holds
      throughout.
    - [overlap_fine], [mixed_caught]: without [Serial] things may be right
      and may be wrong; if an octet is misfiled, [Owned] sees it.
    - [kind_owned]: [Owned] alone does not see the wrong kind.
    - [dropped_whole]: a response written whole, read, and then given up:
      by [Down] a disagreement, though no octet is misfiled.
    - [core_apart]: neither of the core and [DownConsistent] gives the
      other.  [two_wrongs]: both fail, and the client still has the right
      octets. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst HFXPairEx XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRSync TRSyncEx TRApart TRWhen TRWhenEx TRCore TRSeven TRDown TRDownEx TRFree TRServe TRServeStay TRReader TRServeEx TRStory.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation n5 := (len ta).
Local Abbreviation nh := (len th).

Section Dec.
Context {B : Type}.
Local Abbreviation story := (story B).
Definition eachb {A} (l : list A) (g : nat -> A -> bool) : bool := forallb (fun k => match nth_error l k with Some x => g k x | None => true end) (seq 0 (len l)).
Lemma eachb_iff {A} (l : list A) g : eachb l g = true <-> forall k x, nth_error l k = Some x -> g k x = true.
Proof.
  unfold eachb. rewrite forallb_forall. split.
  - intros H k x E. assert (L : k < len l) by (apply nth_error_Some; congruence). specialize (H k ltac:(apply in_seq; lia)). now rewrite E in H.
  - intros H k _. destruct (nth_error l k) eqn:E; auto.
Qed.
Definition ownedb (d : story) : bool := eachb (filed d) (fun k y => let '(j, _, n) := y in forallb (Nat.eqb j) (slice (from_ d k) n (owners d))).
Lemma ownedb_iff d : ownedb d = true <-> Owned d.
Proof.
  unfold ownedb. rewrite eachb_iff. split.
  - intros H k j f n p i E L O. specialize (H _ _ E). cbn in H. rewrite forallb_forall in H. symmetry. apply Nat.eqb_eq, H, in_slice. eauto.
  - intros H k [[j f] n] E. apply forallb_forall. intros i I. apply in_slice in I as (p & L & O). apply Nat.eqb_eq. symmetry. eauto.
Qed.
Definition downb (d : story) : bool := let w := writer_of d in eachb (filed d) (fun k y => let '(j, f, n) := y in match nth_error (w_done w) k with
  | Some m => m_whole m && (m_to m =? j) && Bool.eqb (m_last m) f && (m_from m =? from_ d k) && (m_end m =? m_from m + n)
  | None => (k =? len (w_done w)) && match w_cur w with Some (i, l, a) => (i =? j) && Bool.eqb l f && (a =? from_ d k) && (w_pos w <=? from_ d k + n) | None => false end end).
Lemma downb_iff d : downb d = true <-> Down d.
Proof.
  unfold downb. cbv zeta. rewrite eachb_iff. split.
  - intros H k j f n E. specialize (H _ _ E). cbn in H. unfold Same, Pending. destruct (nth_error _ k) as [m|] eqn:N.
    + rewrite !andb_true_iff, !Nat.eqb_eq, eqb_true_iff in H. left. exists m. tauto.
    + destruct (w_cur _) as [[[i l] a]|]; [|rewrite andb_false_r in H; discriminate H]. rewrite !andb_true_iff, !Nat.eqb_eq, eqb_true_iff, Nat.leb_le in H. right. destruct H as (-> & ((-> & ->) & ->) & L). auto.
  - intros H k [[j f] n] E. destruct (H _ _ _ _ E) as [(m & N & W & T & K & F & En)|(Ek & Cu & P)].
    + rewrite N, W, T, K, F, En, !Nat.eqb_refl, eqb_reflx, F, Nat.eqb_refl. reflexivity.
    + rewrite (proj2 (nth_error_None _ _)) by lia. rewrite Cu, Ek, !Nat.eqb_refl, eqb_reflx, <- Ek, (proj2 (Nat.leb_le _ _) P). reflexivity.
Qed.
Definition dcb (d : story) : bool := ownedb d && forallb (fun n => negb (w_ok (writer_of (firstn n d))) || downb (firstn n d)) (seq 0 (S (len d))).
Theorem dcb_iff d : dcb d = true <-> DownConsistent d.
Proof.
  unfold dcb, DownConsistent, Serial2. rewrite andb_true_iff, ownedb_iff, forallb_forall. split; intros [H1 H2]; (split; [exact H1|]).
  - intros d0 d1 -> S. specialize (H2 (len d0) ltac:(apply in_seq; rewrite length_app; lia)). rewrite firstn_app, firstn_all, Nat.sub_diag in H2. cbn [firstn] in H2. rewrite app_nil_r, S in H2. now apply downb_iff.
  - intros n _. destruct (w_ok _) eqn:S; [|reflexivity]. apply downb_iff. exact (H2 _ (skipn n d) (eq_sym (firstn_skipn n d)) S).
Qed.
End Dec.

Local Abbreviation ev := (@ev oct).
Definition told_ (H : hist) (d : list ev) : story oct := story_of (up_all H ++ d).
Ltac dc := apply dcb_iff; vm_compute; reflexivity.
Ltac ndc := let H := fresh in intros H; apply dcb_iff in H; vm_compute in H; discriminate H.
Ltac runs2 := match goal with |- Runs2 ?d => refine (proj1 (goes_exec up2 (proj1 up2_right) d (up_all up2) (up_done up2) (ups_all up2) _)); vm_compute; reflexivity end.
Ltac core2_ := match goal with |- CoreOf up2 ?d => apply (core_by up2 (proj1 up2_right) up2_quiet state2 d laid2 right2) end; [vm_compute; reflexivity|vm_compute; reflexivity|apply (living_by 2); vm_compute; reflexivity].

(** ** What was seen before (SD2-36) *)
Theorem controls : DownConsistent (told_ up2 d_both) /\ DownConsistent (told_ up1 d_each) /\ DownConsistent (told_ up2 d_within).
Proof. repeat split; dc. Qed.
Theorem caught : ~ DownConsistent (told_ up2 d_twice) /\ ~ DownConsistent (told_ up2 d_surplus) /\ ~ DownConsistent (told_ up2 d_gave_up) /\ ~ DownConsistent (told_ up2 d_order).
Proof. repeat split; ndc. Qed.
(** The two that had one history have two stories. *)
Theorem told_apart : tale_of (up_all up2 ++ d_within) = tale_of (up_all up2 ++ d_surplus) /\ DownConsistent (told_ up2 d_within) /\ ~ DownConsistent (told_ up2 d_surplus).
Proof. split; [exact (proj1 tale_blind)|]. split; [dc|ndc]. Qed.

(** ** The client is first (SD2-33) *)
Definition d_first : list ev := [ECommit (Open 0 true (Some (0, 0))); EPut 0 (From 0 0) (reply true n5) []; EFile 0 true n5].
Theorem read_first : Runs2 d_first /\ CoreOf up2 d_first /\ ~ Agree (up_all up2 ++ d_first) /\ DownConsistent (told_ up2 d_first) /\
  Agree (up_all up2 ++ d_first ++ [ECommit (Close 0)]) /\ DownConsistent (told_ up2 (d_first ++ [ECommit (Close 0)])).
Proof.
  split; [runs2|]. split; [core2_|]. split; [intros A; destruct (A 0 _ _ _ ltac:(vm_compute; reflexivity)) as (m & N & _); vm_compute in N; discriminate N|]. split; [dc|]. split; [|dc].
  intros k j f n E. destruct k as [|k]; [|destruct k; vm_compute in E; discriminate E]. vm_compute in E. injection E as <- <- <-. eexists. split; [vm_compute; reflexivity|]. repeat split; vm_compute; reflexivity.
Qed.
(** The gateway writes on in the message that the client took for whole:
    from then on they can not agree. *)
Theorem written_on : Runs2 (d_first ++ [EPut 0 (From 0 0) [None] []]) /\ ~ DownConsistent (told_ up2 (d_first ++ [EPut 0 (From 0 0) [None] []])).
Proof. split; [runs2|ndc]. Qed.

(** ** Without [Serial] (SD2-35) *)
(** The second message is begun before the first is written. *)
Definition d_overlap : list ev := [ECommit (Open 0 true (Some (0, 0))); ECommit (Open 1 true (Some (0, 1))); EPut 0 (From 0 0) (reply true n5) []; ECommit (Close 0); EPut 1 (From 0 n5) (reply true n5) []; ECommit (Close 1); EFile 0 true n5; EFile 1 true n5].
Theorem overlap_fine : Runs2 d_overlap /\ CoreOf up2 d_overlap /\ ~ Serial (up_all up2 ++ d_overlap) /\ DownConsistent (told_ up2 d_overlap).
Proof. split; [runs2|]. split; [core2_|]. split; [vm_compute; discriminate|dc]. Qed.
(** The octets of the second within the first. *)
Definition d_mixed : list ev := [ECommit (Open 0 true (Some (0, 0))); ECommit (Open 1 true (Some (0, 1))); EPut 1 (From 0 n5) (reply true n5) []; EPut 0 (From 0 0) (reply true n5) []; ECommit (Close 0); ECommit (Close 1); EFile 0 true n5].
Theorem mixed_caught : Runs2 d_mixed /\ CoreOf up2 d_mixed /\ ~ Serial (up_all up2 ++ d_mixed) /\ Taken up2 d_mixed 0 1 /\ ~ Owned (told_ up2 d_mixed).
Proof.
  split; [runs2|]. split; [core2_|]. split; [vm_compute; discriminate|]. split; [|intros O; apply ownedb_iff in O; vm_compute in O; discriminate O]. exists 0, true, n5, 0, 1, (repeat 1 (len gb)). vm_compute. repeat split; lia.
Qed.

(** ** The parts of the condition *)
Theorem kind_owned : CoreOf up1 (d_kind None) /\ Owned (told_ up1 (d_kind None)) /\ ~ DownConsistent (told_ up1 (d_kind None)).
Proof. split; [exact (proj1 (proj2 kind_unseen))|]. split; [apply ownedb_iff; vm_compute; reflexivity|ndc]. Qed.
Theorem dropped_whole : Runs2 (d_first ++ [ECommit (Abort 0)]) /\ CoreOf up2 (d_first ++ [ECommit (Abort 0)]) /\ Owned (told_ up2 (d_first ++ [ECommit (Abort 0)])) /\ ~ DownConsistent (told_ up2 (d_first ++ [ECommit (Abort 0)])).
Proof. split; [runs2|]. split; [core2_|]. split; [apply ownedb_iff; vm_compute; reflexivity|ndc]. Qed.

(** ** Against the core (SD2-39) *)
(** The octets of the other's response, in good order. *)
Definition d_swapped : list ev := send 0 true None n5 (reply true n5) ++ [EFile 0 true n5].
(** Each in the place of the other, and both read. *)
Definition d_crossed : list ev := send 1 true None 0 (reply true n5) ++ send 0 true None n5 (reply true n5) ++ [EFile 0 true n5; EFile 1 true n5].
Lemma not_put d i x bs A : In (EPut i (From 0 x) bs []) d -> Runs2 d -> forall p, x <= p < x + len bs -> nth_error (p_back (st_pipe state2 0)) p = Some A -> ~ Own_ A i -> ~ CoreOf up2 d.
Proof.
  intros I X p Lp E N C. pose proof (replay_laid up2 (proj1 up2_right)) as Hl. pose proof (replay_quiet up2 (up2_quiet)) as Hq. pose proof (exec_up _ _ _ _ _ X) as R. pose proof (replay_run _ _ _ R) as Eu. rewrite firstn_all in Eu.
  destruct (exec_laid _ _ _ Hl Hq _ _ X) as (s0 & s & L0 & _). assert (s0 = state2) as -> by (pose proof (laid_state _ _ L0) as Q; rewrite Eu, laid2 in Q; congruence).
  apply (serve_core _ _ _ Hl Hq _ _ _ X L0) in C as (_ & P & _). apply N. apply (P i 0 x bs [] ltac:(apply in_or_app; now right) p A Lp E).
Qed.
Theorem core_apart : (CoreOf up2 d_surplus /\ ~ DownConsistent (told_ up2 d_surplus)) /\ (Runs2 d_swapped /\ ~ CoreOf up2 d_swapped /\ DownConsistent (told_ up2 d_swapped)).
Proof.
  split; [split; [exact (proj1 (proj2 surplus_unseen))|ndc]|]. assert (X : Runs2 d_swapped) by runs2. split; [exact X|]. split; [|dc].
  apply (not_put d_swapped 0 n5 (reply true n5) (repeat 1 (len gb)) ltac:(right; left; reflexivity) X n5); [vm_compute; lia|vm_compute; reflexivity|]. intros [_ H]. specialize (H 1 ltac:(vm_compute; now left)). discriminate H.
Qed.
(** An error on each side of the gateway, one undoing the other: what the
    client files is of its own requests.  Both conditions fail all the
    same: they judge what was done, not what came of it. *)
Theorem two_wrongs : Runs2 d_crossed /\ ~ CoreOf up2 d_crossed /\ ~ DownConsistent (told_ up2 d_crossed) /\ forall s, Laid (base (tale_of (up_all up2 ++ d_crossed))) s -> ~ Foreign s (up_all up2 ++ d_crossed).
Proof.
  assert (X : Runs2 d_crossed) by runs2. split; [exact X|]. split; [|split; [ndc|]].
  - apply (not_put d_crossed 1 0 (reply true n5) (repeat 0 (len ga)) ltac:(right; left; reflexivity) X 0); [vm_compute; lia|vm_compute; reflexivity|]. intros [_ H]. specialize (H 0 ltac:(vm_compute; now left)). discriminate H.
  - intros s L (k & j & f & n & p & i & A & E & Lp & Eo & N). apply laid_state in L. apply N, ownb_own.
    assert (C : match laid (base (tale_of (up_all up2 ++ d_crossed))) with Some s0 => eachb (files (up_all up2 ++ d_crossed)) (fun k y => let '(j, _, n) := y in forallb (fun q => match snd q with Some A => ownb A j | None => true end) (slice (gone (firstn k (files (up_all up2 ++ d_crossed)))) n (st_out s0))) | None => false end = true) by (vm_compute; reflexivity).
    rewrite L in C. pose proof (proj1 (eachb_iff _ _) C _ _ E) as D. cbn beta iota in D. rewrite forallb_forall in D. apply (D (i, Some A)), in_slice. eauto.
Qed.
