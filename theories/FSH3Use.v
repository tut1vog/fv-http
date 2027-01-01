(** * FS-III-A, FS52: the conformance of HTTP/3 under SD 2.1, and how to
      use it

    [Conf21]: an execution [TRMade3.WRun], as SD 2.1 takes it, whose
    connection conforms.  It says nothing of what a response was made for
    or used for.

    - [conf21_onto]: every connection that conforms carries any sources;
    - [conf21_open]: at every level and under every reading there is one
      connection with three executions: one with no SD 2.1 desync, one
      where the source alone is wrong, one where the use alone is.  So no
      conformance here has [~ Astray], [Own_stream] or [By_stream] in it;
    - [conf21_verdict]: with both ends conforming, SD 2.1's desync is
      [Astray], if besides nobody declares a message complete before it
      was told of the end ([HFXH3End.Prompted]).  That is a condition, and
      not in [Conf21]: [hasty_conf].  Whether the protocol asks it is
      HSD-H3-G5, which is open.

    What SD 2.1 counts as a source is a request of which the client had
    WRITTEN a frame of a message when the response was made ([TRMade3.
    Begun]).  Against the readings:

    - [timely_fine]: each response of the request on its stream, used for
      that, and made after that request was so begun: no desync, under any
      reading;
    - [read_fine]: under [ReadG], and so under [DecodeG], every connection
      that conforms has such sources, and none of their uses by the
      stream is a desync;
    - [ahead_astray]: under [ByteG], and so under [StreamG], that is not
      so.  A client may send a frame of an unknown type first (RFC 9114
      §4.1, §9).  A response written when only that has come is [Astray]
      for every source it can be given, the one on its own stream too.
      SD 2.1 and the two wider readings part here.  Neither is changed.

    For SK: [Within], [Within21], [Given21] and their monotony;
    [Formal]: the readings that
    were ruled to be ones, by [FSInterp.ruled]; here [ByteG] alone.
    [Settled] has the two policies besides, and [all_settled21]: what
    holds under [ByteG] holds under each of the three.  For DELTA: [FSH3Conf.ends_conf]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src.
From FvHttp Require FSInterp.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Conf21_ (o : bool) (v : side -> level) (r : timing) (cfg : config) (t : list wev) : Prop := (exists s, WRun t s) /\ Conf_ o v r cfg (conn t).
Abbreviation Conf21 := (Conf21_ true).
Theorem conf21_onto {ord : bool} v r cfg c N g h : Conf_ ord v r cfg c -> (forall i a, g i a < N) -> (forall n, Named (h n)) ->
  exists t, Conf21_ ord v r cfg t /\ conn t = c /\ makes (inner t) = map h (seq 0 N) /\ forall i a n, Frame_of (inner t) i a n -> n = g i a.
Proof.
  intros C G H. pose proof C as ((s & R) & _). destruct (up_ _ _ _ _ _ R G H) as (m & M & U & K & F). destruct (mrun_w _ _ M) as [W E]. exists (map WOf m). unfold Conf21_, conn. rewrite E, U. split; [split; [now exists s|exact C]|]. auto.
Qed.
Theorem conf21_sound {ord : bool} v r cfg t : Conf21_ ord v r cfg t -> forall w, Sound3 w (xs (conn t)).
Proof. intros (_ & C). exact (conf_sound _ _ _ _ C). Qed.
Theorem conf21_verdict {ord : bool} v r cfg t : Conf21_ ord v r cfg t -> Prompted (conn t) -> (Desync_plus t <-> Astray t).
Proof. intros C P. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (sound_desync _ _ W Sd P). Qed.
(** A server declares a request complete of which it has heard nothing. *)
Definition hasty_ : list cev := greet ++ [CDone AtServer 0].
Lemma hasty_plays : plays hasty_. Proof. ends_play. Qed.
Theorem hasty_conf v r : Conf v r plain hasty_ /\ ~ Prompted hasty_.
Proof.
  split.
  - apply plain_conf; [vm_compute; reflexivity|exact hasty_plays|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b, r; vm_compute; reflexivity.
  - intros P. specialize (P AtServer 0 greet [] eq_refl). vm_compute in P. repeat (destruct P as [P|P]; [discriminate P|]). destruct P.
Qed.

(** ** One connection, three executions *)
Definition by_streamb (t : list wev) : bool := forallb (fun e => match e with WTake i _ n => n =? i | _ => true end) t.
Lemma by_streamb_ok t : by_streamb t = true -> By_stream t.
Proof. intros F i p n T. exact (proj1 (Nat.eqb_eq _ _) (proj1 (forallb_forall _ _) F _ T)). Qed.
Definition own_streamb (m : list mev) : bool := forallb (fun e => match e with MPut k (CX (XSay AtServer i _ _ _)) => match nth_error (makes m) k with Some (Some j) => j =? i | _ => false end | _ => true end) m.
Lemma own_streamb_ok m : own_streamb m = true -> Own_stream m.
Proof.
  intros F i a src (n & (m1 & txt & u & fs & m2 & E & _) & N). assert (I : In (MPut n (CX (XSay AtServer i txt u fs))) m) by (rewrite E; apply in_or_app; right; now left).
  pose proof (proj1 (forallb_forall _ _) F _ I) as Q. cbn beta iota in Q. rewrite N in Q. destruct src as [j|]; [|discriminate Q]. apply Nat.eqb_eq in Q. now subst.
Qed.
Definition before_bye : list cev := greet ++ asks3 ++ replies3.
Definition pair_ (srcs : list (option nat)) (uses : list wev) : list wev := put_next before_bye (len (greet ++ asks3)) by_lane srcs uses ++ map WOf (map MConn farewell).
Definition used_ : list wev := use 0 10 0 ++ use 4 10 4.
Definition right_ := pair_ [Some 0; Some 4] used_.
Definition wrong_source := pair_ [Some 4; Some 4] used_.
Definition wrong_use := pair_ [Some 0; Some 4] (use 0 10 4 ++ use 4 10 4).
Theorem conf21_open v r : exists c, Conf v r plain c /\ Prompted c /\
  (exists t, conn t = c /\ Conf21 v r plain t /\ Grounded (inner t) /\ By_stream t /\ Own_stream (inner t) /\ (exists i p n, Takes t i p n) /\ ~ Astray t /\ ~ Desync_plus t) /\
  (exists t, conn t = c /\ Conf21 v r plain t /\ Grounded (inner t) /\ By_stream t /\ ~ Own_stream (inner t) /\ Astray t /\ Desync_plus t) /\
  (exists t, conn t = c /\ Conf21 v r plain t /\ Grounded (inner t) /\ ~ By_stream t /\ Own_stream (inner t) /\ Astray t /\ Desync_plus t).
Proof.
  pose proof (proj1 full_whole) as Pr.
  assert (Mk : forall t, goes_w t = true -> conn t = full_ -> Conf21 v r plain t) by (intros t G E; split; [exact (goes_run _ G)|rewrite E; apply there_is]).
  assert (Fine : forall t, Conf21 v r plain t -> Grounded (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Astray t) by (intros t C G O B; pose proof (conf21_sound _ _ _ _ C) as Sd; destruct C as ((s & W) & _); exact (proj1 (own_fine _ _ W Sd G O B))).
  assert (V : forall t, Conf21 v r plain t -> conn t = full_ -> (Desync_plus t <-> Astray t)) by (intros t C E; apply (conf21_verdict _ _ _ _ C); now rewrite E).
  exists full_. split; [apply there_is|]. split; [exact Pr|]. split; [|split].
  - exists right_. assert (E : conn right_ = full_) by (vm_compute; reflexivity). assert (C : Conf21 v r plain right_) by (apply Mk; [vm_compute; reflexivity|exact E]). assert (G : Grounded (inner right_)) by (apply grounded_ok; vm_compute; reflexivity). assert (B : By_stream right_) by (apply by_streamb_ok; vm_compute; reflexivity). assert (O : Own_stream (inner right_)) by (apply own_streamb_ok; vm_compute; reflexivity).
    split; [exact E|]. split; [exact C|]. split; [exact G|]. split; [exact B|]. split; [exact O|]. split; [exists 0, 0, 0; unfold Takes; vm_compute; tauto|]. rewrite (V _ C E). split; exact (Fine _ C G O B).
  - exists wrong_source. assert (E : conn wrong_source = full_) by (vm_compute; reflexivity). assert (C : Conf21 v r plain wrong_source) by (apply Mk; [vm_compute; reflexivity|exact E]). assert (G : Grounded (inner wrong_source)) by (apply grounded_ok; vm_compute; reflexivity). assert (B : By_stream wrong_source) by (apply by_streamb_ok; vm_compute; reflexivity).
    assert (A : Astray wrong_source) by (apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]).
    split; [exact E|]. split; [exact C|]. split; [exact G|]. split; [exact B|]. split; [intros O; exact (Fine _ C G O B A)|]. rewrite (V _ C E). auto.
  - exists wrong_use. assert (E : conn wrong_use = full_) by (vm_compute; reflexivity). assert (C : Conf21 v r plain wrong_use) by (apply Mk; [vm_compute; reflexivity|exact E]). assert (G : Grounded (inner wrong_use)) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_stream (inner wrong_use)) by (apply own_streamb_ok; vm_compute; reflexivity).
    assert (A : Astray wrong_use) by (apply (astray_at _ 0 0 4); [vm_compute; tauto|vm_compute; reflexivity]).
    split; [exact E|]. split; [exact C|]. split; [exact G|]. split; [intros B; exact (Fine _ C G O B A)|]. split; [exact O|]. rewrite (V _ C E). auto.
Qed.

(** ** The readings against what SD 2.1 takes for a source *)
Definition Timely (m : list mev) : Prop := forall m1 j m2, m = m1 ++ MMake (Some j) :: m2 -> Begun j (under m1).
Theorem timely_fine t s : WRun t s -> Timely (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Astray t.
Proof.
  intros W G O B. pose proof (wrun_m _ _ W) as M. intros (i & p & n & k & T & Oc & N). pose proof (B _ _ _ T) as ->. destruct (octet_made _ _ _ _ _ M Oc) as (src & m0 & K). pose proof Oc as (m1 & txt & u & fs & m2 & E & _).
  assert (src = Some i) as ->.
  { apply (O i (at_octet i (under m1))). exists k. split; [exists m1, txt, u, fs, m2; auto|]. destruct K as (m3 & Em & L). rewrite Em, makes_app, <- L, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  apply N. exists m0. split; [exact K|]. destruct K as (m3 & Em & _). exact (G _ _ _ Em).
Qed.
Theorem grounded_timely t s : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> Grounded (inner t) -> Timely (inner t).
Proof. intros W Sd G m1 j m2 E. exact (heard_evident _ _ W Sd _ _ _ _ E (G _ _ _ E)). Qed.
(** [t] extends the sources found by any uses. *)
Theorem read_fine {ord : bool} v cfg c : Conf_ ord v ReadG cfg c -> exists m s, MRun m s /\ under m = c /\ Own_stream m /\ Timely m /\ forall t, Conf21_ ord v ReadG cfg t -> inner t = m -> By_stream t -> ~ Astray t /\ (Prompted c -> ~ Desync_plus t).
Proof.
  intros C. assert (C' : Conf_ ord v ByteG cfg c) by (refine (conf_mono _ _ _ _ _ _ _ C); split; [intros w; apply lle_refl|reflexivity]). destruct (proj1 (read_iff _ _ _ C') C) as (m & s & M & U & G & O). exists m, s. split; [exact M|]. split; [exact U|]. split; [exact O|].
  destruct (mrun_w _ _ M) as [W E]. assert (T : Timely m) by (rewrite <- E; apply (grounded_timely _ _ W); [unfold conn; rewrite E, U; exact (conf_sound _ _ _ _ C)|now rewrite E]). split; [exact T|].
  intros t Ct Et B. pose proof Ct as ((s' & W') & _). assert (A : ~ Astray t) by (apply (timely_fine _ _ W'); [now rewrite Et|now rewrite Et|exact B]). split; [exact A|]. intros P D. apply A. apply (conf21_verdict _ _ _ _ Ct); [unfold conn; now rewrite Et, U|exact D].
Qed.

(** *** A response when only a frame of an unknown type has come *)
Definition strange : cev := CX (XSay AtClient 0 [x21; x00] (UFrame (FUnknown 33 [])) None).
Definition ahead_ : list cev := greet ++ [strange; CX (XArrive AtClient 0 2); say_h 0; say_d 0; fin_ 0] ++ say_q 0 x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0].
Lemma ahead_plays : plays ahead_. Proof. ends_play. Qed.
Theorem ahead_conf v : Conf v ByteG plain ahead_ /\ Prompted ahead_.
Proof.
  split; [|apply promptb_right; vm_compute; reflexivity]. apply plain_conf; [vm_compute; reflexivity|exact ahead_plays|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b; vm_compute; reflexivity.
Qed.
Definition any_begun (c : list cev) : bool := existsb (fun e => match e with CX (XSay AtClient _ _ u _) => of_message u | _ => false end) c.
Lemma begun_any j c : Begun j c -> any_begun c = true.
Proof. intros ([txt u] & I & M). apply said_in in I as (fs & I). apply existsb_exists. exists (CX (XSay AtClient j txt u fs)). split; [now apply cx_in_xs|exact M]. Qed.
Theorem ahead_astray t s : WRun t s -> conn t = ahead_ -> forall p n, Takes t 0 p n -> Astray t.
Proof.
  intros W E p n T. pose proof (wrun_m _ _ W) as M. pose proof (conf_sound _ _ _ _ (proj1 (ahead_conf (fun _ => LMust)))) as Sd. rewrite <- E in Sd. destruct (take_heard _ _ _ _ _ W T) as [Rq I].
  assert (I' : In_message (said AtServer 0 (xs (under (inner t)))) p).
  { destruct (Sd AtServer) as [[H _] _]. specialize (H 0). cbn [opposite] in H. unfold conn in *. rewrite H in I. rewrite <- (firstn_skipn (len (heard AtClient 0 (xs (under (inner t))))) (said AtServer 0 (xs (under (inner t))))). apply in_message_app; [exact (in_message_low _ _ I)|exact I]. }
  destruct (octet_there _ _ _ _ M Rq I') as (k & O). exists 0, p, n, k. split; [exact T|]. split; [exact O|]. intros (m0 & K & B). destruct O as (m1 & txt & u & fs & m2 & Em & _).
  assert (P : exists l, m1 = m0 ++ l).
  { rewrite Em in M. destruct (put_in_run _ _ _ _ _ M) as [_ L]. destruct (nth_error (makes m1) k) as [src|] eqn:N; [|apply nth_error_None in N; lia]. destruct (made_at _ _ _ N) as (a & b & E1 & L1). assert (K' : Made (inner t) k src a) by (exists (b ++ MPut k (CX (XSay AtServer 0 txt u fs)) :: m2); split; [rewrite Em, E1, <- app_assoc; reflexivity|exact L1]). destruct (made_one _ _ _ _ _ _ K K') as [_ <-]. eauto. }
  destruct P as (l & ->). assert (Q : any_begun (under m0 ++ under l) = true) by (unfold any_begun; rewrite existsb_app; fold (any_begun (under m0)); now rewrite (begun_any _ _ B)).
  assert (Chk : each (fun a e => match e with CX (XSay AtServer 0 _ _ _) => negb (any_begun a) | _ => true end) [] ahead_ = true) by (vm_compute; reflexivity).
  rewrite <- E in Chk. unfold conn in Chk. rewrite Em, <- app_assoc, !under_app in Chk. change (under (MPut k (CX (XSay AtServer 0 txt u fs)) :: m2)) with (CX (XSay AtServer 0 txt u fs) :: under m2) in Chk. rewrite app_assoc in Chk. apply each_at in Chk. rewrite Q in Chk. discriminate Chk.
Qed.
(** With the right stream, the right source and the right use. *)
Definition ahead_x : list wev := put_next ahead_ (len greet + 2) (fun _ _ => 0) [Some 0] (use 0 10 0).
Theorem ahead_there v : Conf21 v ByteG plain ahead_x /\ conn ahead_x = ahead_ /\ Own_stream (inner ahead_x) /\ By_stream ahead_x /\ ~ Timely (inner ahead_x) /\ Astray ahead_x /\ Desync_plus ahead_x.
Proof.
  assert (E : conn ahead_x = ahead_) by (vm_compute; reflexivity). destruct (goes_run ahead_x ltac:(vm_compute; reflexivity)) as (s & W). assert (C : Conf21 v ByteG plain ahead_x) by (split; [now exists s|rewrite E; apply ahead_conf]).
  assert (A : Astray ahead_x) by (apply (ahead_astray _ _ W E 0 0); unfold Takes; vm_compute; tauto). assert (O : Own_stream (inner ahead_x)) by (apply own_streamb_ok; vm_compute; reflexivity). assert (B : By_stream ahead_x) by (apply by_streamb_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [exact E|]. split; [exact O|]. split; [exact B|]. split; [intros T; exact (timely_fine _ _ W T O B A)|]. split; [exact A|]. apply (conf21_verdict _ _ _ _ C); [rewrite E; exact (proj2 (ahead_conf v))|exact A].
Qed.

(** ** For SK *)
Definition Within v r (P : list cev -> Prop) : Prop := forall cfg c, Conf v r cfg c -> P c.
Definition Within21 v r (P : list wev -> Prop) : Prop := forall cfg t, Conf21 v r cfg t -> P t.
Definition Given21 v r (C P : list wev -> Prop) : Prop := Within21 v r (fun t => C t -> P t).
Theorem within_mono v r v' r' P : conf_le v r v' r' -> Within v' r' P -> Within v r P.
Proof. intros L W cfg c C. exact (W cfg c (conf_mono _ _ _ _ _ _ L C)). Qed.
Theorem within21_mono v r v' r' P : conf_le v r v' r' -> Within21 v' r' P -> Within21 v r P.
Proof. intros L W cfg t (R & C). exact (W cfg t (conj R (conf_mono _ _ _ _ _ _ L C))). Qed.
(** The user's ruling D8 (docs/fs-i-a.md): [StreamG] is open, [ByteG] may
    be taken, and the other two are policies, which only leave out. *)
Definition timing_standing (r : timing) : FSInterp.standing := match r with StreamG => FSInterp.Unresolved | ByteG => FSInterp.Admissible | ReadG | DecodeG => FSInterp.Policy end.
Definition Formal (r : timing) : Prop := FSInterp.ruled (timing_standing r).
Lemma formal_is r : Formal r <-> r = ByteG.
Proof. unfold Formal, FSInterp.ruled. destruct r; cbn; split; intros H; try discriminate H; try reflexivity; try (destruct H; discriminate); now right. Qed.
Theorem all_formal v P : (forall r, Formal r -> Within v r P) <-> Within v ByteG P.
Proof. split; [intros H; apply H; now apply formal_is|]. intros W r F. apply formal_is in F as ->. exact W. Qed.
Theorem all_formal21 v P : (forall r, Formal r -> Within21 v r P) <-> Within21 v ByteG P.
Proof. split; [intros H; apply H; now apply formal_is|]. intros W r F. apply formal_is in F as ->. exact W. Qed.
(** Apart from that, the formal reading with the two policies, which are
    choices of a server and no readings of the text. *)
Definition Settled (r : timing) : Prop := timing_standing r <> FSInterp.Unresolved.
Lemma settled_is r : Settled r <-> rle r ByteG = true.
Proof. destruct r; cbn; split; intros H; try reflexivity; try discriminate; try (intros X; discriminate X). now destruct H. Qed.
Theorem all_settled v P : (forall r, Settled r -> Within v r P) <-> Within v ByteG P.
Proof. split; [intros H; apply H; now apply settled_is|]. intros W r F. refine (within_mono _ _ _ _ _ _ W). split; [intros w; apply lle_refl|now apply settled_is]. Qed.
Theorem all_settled21 v P : (forall r, Settled r -> Within21 v r P) <-> Within21 v ByteG P.
Proof. split; [intros H; apply H; now apply settled_is|]. intros W r F. refine (within21_mono _ _ _ _ _ _ W). split; [intros w; apply lle_refl|now apply settled_is]. Qed.
(** A theorem of this form for every reading, the open one included. *)
Theorem given21 v r : Given21 v r (fun t => Prompted (conn t) /\ Timely (inner t) /\ Own_stream (inner t) /\ By_stream t) (fun t => ~ Desync_plus t).
Proof. intros cfg t C (P & T & O & B) D. apply (conf21_verdict _ _ _ _ C P) in D. destruct C as ((s & W) & _). exact (timely_fine _ _ W T O B D). Qed.
