(** * FS-V-A, FS82 over HTTP/3: what an interpretation admits, and what it
      does not decide

    [FSThree22.FullMessageConf22] is the formal entry of HTTP/3, with the
    duty to complete (HSD-H3-G5) in it.  When a server may begin a response
    is read in four ways ([FSH3Local.timing]).  For any two of which the
    first is not within the second:
    - [h3_apart]: there is one connection that the first admits, by that
      entry, and the second does not, with any configuration and at any
      level; it has one execution that is safe and one with a desync;
    - [h3_not_judge]: so to be refused by a reading is neither to have a
      desync nor to be free of one. Only one
      of the four is a formal reading ([FSH3Use.formal_is]).
    The verdict is the one of [FSFinalNine] ([side3o]).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HFXPairEx HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRJust TRUnits TRRelay TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src FSH3Use FSJoinGap FSH3Side FSH3Done FSH3Msg FSH3Resp FSH3Entry FSH3Full FSThree22.
From FvHttp Require HFH3Frames HFXH2PairEx FSJoinState TRSides.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** What has come of the request when its response is begun. *)
Definition by_then (r : timing) : list cev := greet ++ say_q 0 x61 qa ++ match r with
  | StreamG => say_q 4 x62 qb ++ [CX (XArrive AtClient 4 13)]
  | ByteG => [CX (XArrive AtClient 0 5)]
  | ReadG => [CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61))))]
  | DecodeG => get_q 0 x61 qa end.
Definition begun_ (r : timing) : list cev := by_then r ++ [say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; done0].
Lemma begun_plays r : plays (begun_ r). Proof. destruct r; ends_play. Qed.
Theorem begun_conf v r : Conf v r plain (begun_ r).
Proof. apply plain_conf; [destruct r; vm_compute; reflexivity|apply begun_plays|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b, r; vm_compute; reflexivity. Qed.
Theorem begun_apart r r' : rle r r' = false -> forall v cfg, ~ Conf v r' cfg (begun_ r).
Proof.
  intros N v cfg C. assert (E : exists a b, own AtServer (begun_ r) = a ++ say_h 0 :: b /\ need r' 0 a = false).
  { exists (own AtServer (by_then r)), [say_d 0; fin_ 0]. destruct r, r'; try discriminate N; vm_compute; auto. }
  destruct E as (a & b & E & Q). pose proof (proj2 (need_at _ _ _ _ _ _ _ _ _ _ C E eq_refl eq_refl)) as Q'. congruence.
Qed.
Lemma begun_messages r : Asks base3 (begun_ r) /\ Shaped base3 (begun_ r) /\ Answers SentR base3 (begun_ r).
Proof.
  assert (Fs : forall i, is_req i -> Fits_ base3 (HFH3Frames.Reply get_) (events AtServer i (begun_ r)) (In (XFin AtServer i) (xs (begun_ r)))).
  { intros i Rq. assert (X : events AtServer i (begun_ r) = [] /\ ~ In (XFin AtServer i) (xs (begun_ r)) \/ i = 0) by (lanes i Rq; [now right|left|left]; (split; [destruct r; quiet_lane|destruct r; absent])). destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|].
    replace (events AtServer 0 (begun_ r)) with [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")] by (destruct r; quiet_lane). split; [intros _; apply accepted_well|intros _]; apply ok_right. }
  split; [|split].
  - apply asks_by; intros i Rq.
    + lanes i Rq.
      * right. replace (events AtClient 0 (begun_ r)) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by (destruct r; quiet_lane). apply ask_right; auto.
      * destruct r; [right; replace (events AtClient 4 (begun_ StreamG)) with [HFH3Frames.Headers (ask_ get_ (B "/b"))] by quiet_lane; apply ask_right; auto|left; quiet_lane..].
      * left. destruct r; quiet_lane.
    + lanes i Rq; [intros E; destruct r; vm_compute in E; discriminate E|destruct r; [intros E; vm_compute in E; discriminate E|intros _; absent..]|intros _; destruct r; absent].
  - intros i Rq. exists get_. split; [discriminate|exact (Fs i Rq)].
  - apply (sent_by _ _ (state_ (begun_ r))); [apply state_run; destruct r; vm_compute; reflexivity|]. intros i m Rq N M. assert (m = get_) as ->; [|exact (Fs i Rq)]. lanes i Rq; destruct r; vm_compute in M; try discriminate M; injection M as <-; reflexivity.
Qed.
Lemma begun_prompted r : Prompted (begun_ r). Proof. apply promptb_right. destruct r; vm_compute; reflexivity. Qed.

(** Two executions of it, by what the response was made for. *)
Definition made_ (src : option nat) (r : timing) : list wev := put_next (begun_ r) (List.length (by_then r)) (fun _ _ => 0) [src] (use 0 10 0).
Lemma made_conn src r : src = Some 0 \/ src = None -> conn (made_ src r) = begun_ r.
Proof. intros [->| ->]; destruct r; vm_compute; reflexivity. Qed.
Lemma made_full src r v : src = Some 0 \/ src = None -> FullMessageConf22 SentR base3 v r plain (made_ src r).
Proof.
  intros H. apply prompted_full; [|rewrite (made_conn _ _ H); apply begun_prompted]. split; [split; [apply goes_run; destruct H as [->| ->], r; vm_compute; reflexivity|rewrite (made_conn _ _ H); apply begun_conf]|]. rewrite (made_conn _ _ H). apply begun_messages.
Qed.
Definition Viol3 (t : list wev) : Prop := Desync_on (side3o t).
Definition Safe3 (t : list wev) : Prop := ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Lemma made_none r : ~ Ahead (made_ None r).
Proof.
  intros (i & p & n & k & m0 & _ & _ & (m3 & E & _) & _). assert (X : In (Some n) (makes (inner (made_ None r)))) by (rewrite E, makes_app; apply in_or_app; right; now left).
  replace (makes (inner (made_ None r))) with [@None nat] in X by (destruct r; vm_compute; reflexivity). destruct X as [X|[]]. discriminate X.
Qed.
Theorem h3_apart v r r' : rle r r' = false ->
  exists c ok bad, conn ok = c /\ conn bad = c /\ FullMessageConf22 SentR base3 v r plain ok /\ FullMessageConf22 SentR base3 v r plain bad /\ Safe3 ok /\ Viol3 bad /\
    forall v' cfg, ~ Conf v' r' cfg c.
Proof.
  intros Le. pose proof (made_full (Some 0) r v (or_introl eq_refl)) as F1. pose proof (made_full None r v (or_intror eq_refl)) as F2.
  exists (begun_ r), (made_ (Some 0) r), (made_ None r). split; [apply made_conn; auto|]. split; [apply made_conn; auto|]. split; [exact F1|]. split; [exact F2|]. split; [split|split].
  - rewrite (full22_verdict _ _ _ _ _ _ F1). destruct F1 as ((((s & W) & _) & _) & _). intros A. apply (fine_ok (made_ (Some 0) r)); [destruct r; vm_compute; reflexivity|]. apply (astray_split _ _ W). now left.
  - destruct F1 as [(C & _) O]. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (out_closed _ _ W Sd O).
  - apply (full22_verdict _ _ _ _ _ _ F2). destruct F2 as ((((s & W) & _) & _) & _). assert (A : Astray (made_ None r)) by (apply (astray_at _ 0 0 0); [destruct r; vm_compute; tauto|destruct r; vm_compute; reflexivity]).
    apply (astray_split _ _ W) in A as [A|A]; [exact A|destruct (made_none r A)].
  - intros v' cfg. exact (begun_apart _ _ Le v' cfg).
Qed.
Corollary h3_not_judge v r r' : rle r r' = false -> let Out t := FullMessageConf22 SentR base3 v r plain t /\ ~ FullMessageConf22 SentR base3 v r' plain t in
  ~ (forall t, Out t -> Viol3 t) /\ ~ (forall t, Out t -> ~ Viol3 t).
Proof.
  intros Le Out. destruct (h3_apart v r r' Le) as (c & ok & bad & E1 & E2 & F1 & F2 & [S _] & V & N).
  assert (X : forall t, conn t = c -> ~ FullMessageConf22 SentR base3 v r' plain t) by (intros t E [[[_ C] _] _]; rewrite E in C; exact (N _ _ C)).
  split; intros H; [exact (S (H _ (conj F1 (X _ E1))))|exact (H _ (conj F2 (X _ E2)) V)].
Qed.
