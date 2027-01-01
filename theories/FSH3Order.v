(** * FS-III-A, FS-F12: an end's own SETTINGS before its messages

    [FSH3Local.say_ok] asks that an end has WRITTEN its own SETTINGS
    before it writes a frame of a message.  RFC 9114 §6.2.1 has SETTINGS
    first on the control stream, and §7.2.4.2 has settings sent "as soon as
    the transport is ready to send data".  No text orders the writing on
    two streams.  So this is a way to read the second, and here is what
    hangs on it.  [Conf_ false] is the conformance without it.

    - [sets_exact]: [Conf] is [Conf_ false] and [Sets_first] of both ends,
      and nothing else;
    - [crossed_conf]: nothing is asked of the peer's SETTINGS, and nothing
      of what comes first: whole requests are read and answered before
      either end has any octet of the other's control stream;
    - [late_conf]: what is left out: a request written before the client's
      SETTINGS, in a connection that is complete otherwise;
    - [late_same]: on that one, agreement, the verdict of SD 2.1, and all
      that [FSH3Conf], [FSH3Src] and [FSH3Use] say of every connection that
      conforms hold as well, for these theorems are of both;
    - [order_exact]: the readings and levels contain each other alike in
      both domains;
    - [never_]: without it an end that never sends SETTINGS conforms, which
      §3.2 does not allow.  This is why it is kept. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRUnits3 TRVia3Ex TRMade3 FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src FSH3Use.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Sets_first (w : side) (c : list cev) : Prop := forall c1 i txt u fs c2, c = c1 ++ CX (XSay w i txt u fs) :: c2 -> message_frame u = true -> set_said w (xs c1) = true.
Lemma set_own w c : set_said w (xs (own w c)) = set_said w (xs c).
Proof.
  rewrite xs_own. unfold set_said, ownx. induction (xs c) as [|x l IH]; [reflexivity|]. cbn [filter existsb]. destruct (by_x w x) eqn:B; cbn [existsb]; rewrite IH; [reflexivity|].
  destruct x; try reflexivity. cbn in B. now rewrite B.
Qed.
Lemma step_loose ord v r c b d e w p x : step_ok v r c b d e w p x = true -> step_ok_ ord v r c b d e w p x = true.
Proof.
  destruct x as [[]|? ?|? ?]; auto. cbn [step_ok_]. unfold say_ok. cbv zeta. destruct (message_frame u), ord; auto. cbn [negb orb]. rewrite !andb_true_iff. tauto.
Qed.
Theorem conf_any ord v r cfg c : Conf v r cfg c -> Conf_ ord v r cfg c.
Proof.
  intros (R & C). split; [exact R|]. intros w. specialize (C w). unfold EndConf_ in *. destruct (cfg w) as [d e]. destruct C as (m & b & O & I & F & E & S). exists m, b. do 4 (split; [assumption|]). refine (each_wider _ _ _ _ _ S). intros p x. apply step_loose.
Qed.
Theorem sets_exact v r cfg c : Conf v r cfg c <-> Conf_ false v r cfg c /\ forall w, Sets_first w c.
Proof.
  split.
  - intros C. split; [exact (conf_any false _ _ _ _ C)|]. intros w c1 i txt u fs c2 E M. destruct C as (_ & C). destruct (end_parts _ _ _ _ _ (C w)) as (m & b & _ & _ & _ & _ & S).
    rewrite E, own_app in S. cbn [own filter by_c by_x] in S. rewrite same_side_refl in S. apply each_at in S. cbn [step_ok_] in S. unfold say_ok in S. cbv zeta in S. rewrite M in S. cbn [negb orb] in S. rewrite !andb_true_iff in S. change (filter (by_c w) c1) with (own w c1) in S. rewrite <- set_own. tauto.
  - intros ((R & C) & F). split; [exact R|]. intros w. specialize (C w). specialize (F w). unfold EndConf_ in *. destruct (cfg w) as [d e]. destruct C as (m & b & O & I & Fi & E & S). exists m, b. do 4 (split; [assumption|]).
    apply each_all. intros a x z Ex. pose proof S as K. rewrite Ex in K. apply each_at in K. destruct x as [[w' i txt u fs| | | | | | | |]|? ?|? ?]; try exact K.
    destruct (own_split _ _ _ _ _ Ex) as (c1 & c2 & Ec & E1 & Q). cbn in Q. apply same_side_iff in Q as ->. cbn [step_ok_] in *. unfold say_ok in *. cbv zeta in *. destruct (message_frame u) eqn:M; [|exact K]. cbn [negb orb] in *. rewrite <- E1, set_own, (F _ _ _ _ _ _ Ec M), E1. exact K.
Qed.

(** ** Connections *)
Definition fits_ (v : side -> level) (r : timing) (c : list cev) : bool := each (step_ok_ false (v AtClient) r 0 0 0 0 AtClient) [] (own AtClient c) && each (step_ok_ false (v AtServer) r 0 0 0 0 AtServer) [] (own AtServer c).
Theorem plain_loose v r c : goes_c c = true -> plays c -> fits_ v r c = true -> Conf_ false v r plain c.
Proof.
  intros G P F. split; [exists (state_ c); exact (goes_ _ G)|]. apply andb_true_iff in F as [Fc Fs]. intros w. destruct (P w) as ((o & O) & (i & I) & N). refine (end_static _ _ _ _ _ _ _ _ _ _ _ eq_refl O I N _). destruct w; assumption.
Qed.
Local Ltac all_fit f v r := unfold f; generalize (v AtClient); generalize (v AtServer); intros a b; destruct a, b, r; vm_compute; reflexivity.
Definition crossed_ : list cev := ctl AtClient 2 ++ ctl AtServer 3 ++ asks3 ++ replies3 ++ ctl_got AtServer 2 ++ ctl_got AtClient 3 ++ farewell.
Lemma crossed_plays : plays crossed_. Proof. ends_play. Qed.
Theorem crossed_conf v r : Conf v r plain crossed_ /\ Prompted crossed_ /\ exists a b, crossed_ = a ++ b /\ (forall w i, i = 0 \/ i = 4 -> In (CDone w i) a) /\ forall w i n, In (CX (XArrive w i n)) a -> on_request i = true.
Proof.
  split; [apply plain_conf; [vm_compute; reflexivity|exact crossed_plays|all_fit fits v r]|]. split; [apply promptb_right; vm_compute; reflexivity|].
  exists (ctl AtClient 2 ++ ctl AtServer 3 ++ asks3 ++ replies3), (ctl_got AtServer 2 ++ ctl_got AtClient 3 ++ farewell). split; [unfold crossed_; now rewrite <- !app_assoc|]. split; [intros [] i [-> | ->]; vm_compute; tauto|].
  assert (A : forallb (fun e => match e with CX (XArrive _ i _) => on_request i | _ => true end) (ctl AtClient 2 ++ ctl AtServer 3 ++ asks3 ++ replies3) = true) by (vm_compute; reflexivity).
  intros w i n I. exact (proj1 (forallb_forall _ _) A _ I).
Qed.
Definition late_ : list cev := say_q 0 x61 qa ++ greet ++ say_q 4 x62 qb ++ get_q 4 x62 qb ++ get_q 0 x61 qa ++ replies3 ++ farewell.
Lemma late_plays : plays late_. Proof. ends_play. Qed.
Theorem late_conf v r : Conf_ false v r plain late_ /\ ~ Sets_first AtClient late_ /\ forall v' r' cfg, ~ Conf v' r' cfg late_.
Proof.
  assert (N : ~ Sets_first AtClient late_) by (intros F; specialize (F [] _ _ _ _ _ eq_refl eq_refl); discriminate F).
  split; [apply plain_loose; [vm_compute; reflexivity|exact late_plays|all_fit fits_ v r]|]. split; [exact N|]. intros v' r' cfg C. apply N. exact (proj2 (proj1 (sets_exact _ _ _ _) C) AtClient).
Qed.
Theorem late_same v r : Conf_ false v r plain late_ /\ Prompted late_ /\ (forall w, Sound3 w (xs late_)) /\ forall t, (exists s, WRun t s) -> conn t = late_ -> (Desync_plus t <-> Astray t).
Proof.
  pose proof (proj1 (late_conf v r)) as C. assert (P : Prompted late_) by (apply promptb_right; vm_compute; reflexivity). split; [exact C|]. split; [exact P|]. split; [exact (conf_sound _ _ _ _ C)|]. intros t W E. apply (conf21_verdict (ord := false) v r plain); [split; [exact W|now rewrite E]|now rewrite E].
Qed.
(** Two requests and two responses, and no SETTINGS from either end. *)
Definition never_ : list cev := asks3 ++ replies3.
Lemma never_plays : plays never_. Proof. ends_play. Qed.
Theorem never_conf v r : Conf_ false v r plain never_ /\ forall w, set_said w (xs never_) = false.
Proof. split; [apply plain_loose; [vm_compute; reflexivity|exact never_plays|all_fit fits_ v r]|]. intros []; vm_compute; reflexivity. Qed.

(** ** The readings and the levels *)
Theorem order_exact ord v r v' r' : conf_le v r v' r' <-> forall cfg c, Conf_ ord v r cfg c -> Conf_ ord v' r' cfg c.
Proof.
  split; [intros L cfg c; now apply conf_mono|]. intros H. destruct (conf_le_dec v r v' r') as [L|N]; [exact L|]. exfalso. destruct (rle r r') eqn:R.
  - assert (D : exists w, v w = LMust /\ v' w = LShould).
    { assert (X : forall w, lle (v w) (v' w) = true \/ v w = LMust /\ v' w = LShould) by (intros w; destruct (v w), (v' w); auto). destruct (X AtClient) as [A|A]; [|eauto]. destruct (X AtServer) as [B|B]; [|eauto]. destruct N. split; [|exact R]. intros []; assumption. }
    destruct D as (w & A & B). exact (leave_apart w _ _ _ B (H _ _ (conf_any ord _ _ _ _ (leave_conf w _ _ A)))).
  - exact (timing_apart _ _ R _ _ (H _ _ (conf_any ord _ _ _ _ (mark_conf v r)))).
Qed.
