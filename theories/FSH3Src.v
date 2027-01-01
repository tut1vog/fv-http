(** * FS-III-A, FS44: connections, and executions with sources

    What the connection carries ([HFXH3End.CRun]) and what each response
    was made for are two things.  Between the layers:

    - [down_]: every execution with sources has a connection under it, and
      one with uses, one with sources;
    - [up_]: every connection is that of an execution with sources, with
      any way of parting its response frames among responses, and any
      requests that these were made for;
    - [conf_fibre]: so whether the connection conforms is the same for all
      of the executions over it, and tells nothing of their sources;
    - [read_iff]: of a connection that conforms when a server may begin
      once octets have come: it also does under [ReadG] if and only if it
      has sources where every response is of the request on its own stream
      and was made after that request was read.  So the third reading is
      what the connection shows of [HXMade3.Grounded] and [Own_stream].

    What is lost on the way down: which response a frame is of, what each
    was made for, when it was made, those of which nothing was written,
    and what the client used the octets for.  [FSH3Use.conf21_open] has
    executions that differ in these alone, one a desync and one not. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXH3Plays HFXH3End HFXBackH3 HXMade3 HXMade3Put FSH3Local FSH3Conf FSH3Stage.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Theorem down_ m s : MRun m s -> CRun (under m) s. Proof. exact (under_run m s). Qed.
Theorem up_ c s N g h : CRun c s -> (forall i a, g i a < N) -> (forall n, Named (h n)) -> exists m, MRun m s /\ under m = c /\ makes m = map h (seq 0 N) /\ forall i a n, Frame_of m i a n -> n = g i a.
Proof. apply any_labels. Qed.
Theorem conf_fibre {ord : bool} v r cfg m m' s : MRun m s -> under m = under m' -> (Conf_ ord v r cfg (under m) <-> Conf_ ord v r cfg (under m')). Proof. intros _ ->. reflexivity. Qed.

(** ** The reading that sources show *)
Lemma each_all f l : (forall a e b, l = a ++ e :: b -> f a e = true) -> each f [] l = true.
Proof.
  assert (X : forall l p, (forall a e b, l = a ++ e :: b -> f (p ++ a) e = true) -> each f p l = true).
  { clear. induction l as [|e l IH]; intros p H; [reflexivity|]. cbn [each]. rewrite <- (app_nil_r p) at 1. rewrite (H [] e l eq_refl). cbn [andb]. apply IH. intros a x b E. rewrite <- app_assoc. exact (H (e :: a) x b (f_equal (cons e) E)). }
  exact (X l []).
Qed.
Lemma own_split w c : forall a e b, own w c = a ++ e :: b -> exists c1 c2, c = c1 ++ e :: c2 /\ own w c1 = a /\ by_c w e = true.
Proof.
  unfold own. induction c as [|x c IH]; intros a e b E; [destruct a; discriminate E|]. cbn [filter] in E. destruct (by_c w x) eqn:Q.
  - destruct a as [|y a]; injection E as -> E; [exists [], c; auto|]. destruct (IH _ _ _ E) as (c1 & c2 & -> & E1 & Q1). exists (y :: c1), c2. split; [reflexivity|]. split; [cbn [filter]; rewrite Q; now f_equal|exact Q1].
  - destruct (IH _ _ _ E) as (c1 & c2 & -> & E1 & Q1). exists (x :: c1), c2. split; [reflexivity|]. split; [cbn [filter]; now rewrite Q|exact Q1].
Qed.
Lemma own_taken i c : taken_up i (own AtServer c) = taken_up i c. Proof. unfold taken_up. now rewrite own_heard_. Qed.
Lemma taken_is i c : taken_up i c = true <-> Heard_of i c.
Proof. unfold taken_up, Heard_of. apply existsb_exists. Qed.
Lemma writes_own c c1 i : Writes c c1 i -> exists a txt u fs b, own AtServer c = own AtServer c1 ++ CX (XSay AtServer i txt u fs) :: b /\ on_request i = true /\ message_frame u = true /\ a = own AtServer c1.
Proof. intros (txt & u & fs & c2 & -> & Q & M). eexists _, txt, u, fs, _. rewrite own_app. cbn [own filter by_c by_x same_side]. split; [reflexivity|]. auto. Qed.
Theorem raised {ord : bool} v cfg c : Conf_ ord v ByteG cfg c -> (forall c1 i, Writes c c1 i -> Heard_of i c1) -> Conf_ ord v ReadG cfg c.
Proof.
  intros (R & C) H. split; [exact R|]. intros []; [exact (client_any _ _ _ _ _ (C AtClient))|]. specialize (C AtServer). unfold EndConf_ in *. destruct (cfg AtServer) as [d e]. destruct C as (m & b & O & I & F & E & S). exists m, b. do 4 (split; [assumption|]).
  apply each_all. intros a x z Ex. pose proof S as K. rewrite Ex in K. apply each_at in K. destruct x as [x|w i|w i]; try exact K. destruct x as [w i txt u fs| | | | | | | |]; try exact K.
  destruct (own_split _ _ _ _ _ Ex) as (c1 & c2 & Ec & E1 & Q). cbn in Q. destruct w; [discriminate Q|]. cbn [step_ok_] in *. unfold say_ok in *. cbv zeta in *. destruct (on_request i) eqn:Rq; [|exact K]. destruct (message_frame u) eqn:M; [|exact K].
  rewrite !andb_true_iff in *. cbn [need] in *. destruct K as [[[K1 K2] K3] [K4 K5]]. repeat split; try assumption. apply andb_true_iff. split; [exact K5|]. rewrite <- E1, own_taken. apply taken_is. apply (H c1 i). exists txt, u, fs, c2. auto.
Qed.
Lemma read_writes {ord : bool} v cfg c c1 i : Conf_ ord v ReadG cfg c -> Writes c c1 i -> Heard_of i c1.
Proof.
  intros (_ & C) W. destruct (writes_own _ _ _ W) as (a & txt & u & fs & b & E & Q & M & _). destruct (end_parts _ _ _ _ _ (C AtServer)) as (m & k & _ & _ & _ & _ & S). rewrite E in S. apply each_at in S. cbn [step_ok_] in S. unfold say_ok in S. cbv zeta in S. rewrite Q, M in S. cbn [need] in S. rewrite !andb_true_iff in S. apply taken_is. rewrite <- own_taken. tauto.
Qed.
Definition itself (i : nat) : option nat := if on_request i then Some i else None.
Theorem read_iff {ord : bool} v cfg c : Conf_ ord v ByteG cfg c -> (Conf_ ord v ReadG cfg c <-> exists m s, MRun m s /\ under m = c /\ Grounded m /\ Own_stream m).
Proof.
  intros C. split.
  - intros D. destruct C as ((s & R) & _). destruct (grounded_lanes c s itself R) as (m & M & U & G & S & _).
    + intros i j E. unfold itself in E. destruct (on_request i) eqn:Q; [|discriminate E]. now injection E as <-.
    + intros c1 i j W E. unfold itself in E. destruct (on_request i); [|discriminate E]. injection E as <-. exact (read_writes _ _ _ _ _ D W).
    + exists m, s. split; [exact M|]. split; [exact U|]. split; [exact G|]. intros i a src H. rewrite (S _ _ _ H). destruct H as (n & (m1 & txt & u & fs & m2 & E & _) & _). rewrite E in M. destruct (put_in_run _ _ _ _ _ M) as [K _]. change (on_request i && message_frame u = true) in K. apply andb_true_iff in K as [K _]. unfold itself. now rewrite K.
  - intros (m & s & M & <- & G & O). apply (raised _ _ _ C). intros c1 i W. destruct (writes_put _ _ _ _ M W) as (n & m1 & P & <-). exact (own_heard _ _ _ _ _ _ M G O P).
Qed.
