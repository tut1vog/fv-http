(** * FS-III-A, FS46, FS49 to FS51: connections that conform, and where the
      choices part

    Both ends announce 0 and 0 here ([plain]), so no table is used.

    - [full_]: both SETTINGS, two requests, their two responses in the
      other order, GOAWAY from both ends, and both leave.  It conforms at
      every level and under every reading ([there_is]), so the strongest
      choice has a complete execution, and by [FSH3Conf.conf_front] all
      its beginnings;
    - [open_], [come_], [got_]: a response begun when only a later stream
      has been opened, when octets of the request have come, and when its
      HEADERS frame has been read.  Each conforms under one reading and
      under no narrower one, whatever is announced ([timing_apart]);
    - [leave_ w]: [w] closes with no GOAWAY: apart only for the SHOULD;
      [refuse_]: an end gives the connection up;
    - [conf_exact], [conf_exact_sets]: one choice has all the executions
      of another if and only if it asks no more of either end and has a
      reading at least as wide.  So the four readings are a chain with
      every step strict, and neither level is that of the other. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HSH3Fit HFXPairEx TRConn3 TRVia3Ex FSH3Local FSH3Conf.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Checking a connection *)
Definition plain : config := fun _ => (0, 0).
Definition plays (c : list cev) : Prop := forall w, (exists o, Out unlimited unlimited 0 0 w (xs (own w c)) o) /\ (exists i, In_ unlimited unlimited 0 0 w (xs (own w c)) i) /\ gives_up w (xs (own w c)) = false.
Definition fits (v : side -> level) (r : timing) (c : list cev) : bool := each (step_ok (v AtClient) r 0 0 0 0 AtClient) [] (own AtClient c) && each (step_ok (v AtServer) r 0 0 0 0 AtServer) [] (own AtServer c).
Definition goes_c (c : list cev) : bool := match cgo ist0 c with Some _ => true | None => false end.
Theorem plain_conf v r c : goes_c c = true -> plays c -> fits v r c = true -> Conf v r plain c.
Proof.
  intros G P F. split; [exists (state_ c); exact (goes_ _ G)|]. apply andb_true_iff in F as [Fc Fs]. intros w. destruct (P w) as ((o & O) & (i & I) & N). refine (end_static _ _ _ _ _ _ _ _ _ _ _ eq_refl O I N _). destruct w; assumption.
Qed.
Ltac ends_play := intros []; (split; [|split]); [eexists; match goal with |- Out _ _ _ _ _ ?t _ => let l := eval vm_compute in t in replace t with (snocs [] l) by (vm_compute; reflexivity) end; cbv beta iota fix delta [snocs]; fow
  |eexists; match goal with |- In_ _ _ _ _ _ ?t _ => let l := eval vm_compute in t in replace t with (snocs [] l) by (vm_compute; reflexivity) end; cbv beta iota fix delta [snocs]; fir|vm_compute; reflexivity
  |eexists; match goal with |- Out _ _ _ _ _ ?t _ => let l := eval vm_compute in t in replace t with (snocs [] l) by (vm_compute; reflexivity) end; cbv beta iota fix delta [snocs]; fow
  |eexists; match goal with |- In_ _ _ _ _ _ ?t _ => let l := eval vm_compute in t in replace t with (snocs [] l) by (vm_compute; reflexivity) end; cbv beta iota fix delta [snocs]; fir|vm_compute; reflexivity].

(** ** The connections *)
Definition ctl (w : side) (i : nat) : list cev := [CX (XSay w i [x00] (UType 0) None); CX (XSay w i [x04; x00] (UFrame (FSettings [])) None)].
Definition ctl_got (w : side) (i : nat) : list cev := [CX (XArrive (opposite w) i 3); CX (XRead w i [x00] (UType 0)); CX (XRead w i [x04; x00] (UFrame (FSettings [])))].
Definition greet : list cev := ctl AtClient 2 ++ ctl AtServer 3 ++ ctl_got AtServer 2 ++ ctl_got AtClient 3.
Definition bye (w : side) (i : nat) (x : byte) (id : nat) : list cev := [CX (XSay w i [x07; x01; x] (UFrame (FGoaway id)) None); CX (XArrive w i 3); CX (XRead (opposite w) i [x07; x01; x] (UFrame (FGoaway id)))].
Definition farewell : list cev := bye AtServer 3 x08 8 ++ bye AtClient 2 x00 0 ++ [CX (XLeave AtClient); CX (XLeave AtServer)].
Definition full_ : list cev := greet ++ asks3 ++ replies3 ++ farewell.
Definition open_ : list cev := greet ++ say_q 4 x62 qb ++ [CX (XArrive AtClient 4 13); say_h 0; fin_ 0].
Definition come_ : list cev := greet ++ say_q 0 x61 qa ++ [CX (XArrive AtClient 0 5); say_h 0; fin_ 0].
Definition got_ : list cev := greet ++ say_q 0 x61 qa ++ [CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61)))); say_h 0; fin_ 0].
Definition leave_ (w : side) : list cev := greet ++ [CX (XLeave w)].
Definition refuse_ : list cev := greet ++ [CX (XRefuse AtClient NoStream)].

Lemma full_plays : plays full_. Proof. ends_play. Qed.
Lemma open_plays : plays open_. Proof. ends_play. Qed.
Lemma come_plays : plays come_. Proof. ends_play. Qed.
Lemma got_plays : plays got_. Proof. ends_play. Qed.
Lemma leave_plays w : plays (leave_ w). Proof. destruct w; ends_play. Qed.
Lemma refuse_plays : plays refuse_. Proof. ends_play. Qed.
Local Ltac all_fit := intros; repeat match goal with v : side -> level |- _ => let a := fresh in let b := fresh in unfold fits; generalize (v AtClient); generalize (v AtServer); clear v; intros a b; destruct a, b | r : timing |- _ => destruct r end; vm_compute; reflexivity.

(** ** FS51: one for every choice *)
Theorem there_is v r : Conf v r plain full_.
Proof. apply plain_conf; [vm_compute; reflexivity|exact full_plays|all_fit]. Qed.
Theorem full_whole : Prompted full_ /\ (forall w i, i = 0 \/ i = 4 -> In (CEnd w i) full_ /\ In (CDone w i) full_) /\ (forall w, In (CX (XLeave w)) full_ /\ byes_said w (xs full_) <> []).
Proof.
  split; [apply promptb_right; vm_compute; reflexivity|]. split.
  - intros [] i [-> | ->]; vm_compute; tauto.
  - intros []; (split; [vm_compute; tauto|vm_compute; discriminate]).
Qed.
Theorem refuse_conf v r : Conf v r plain refuse_.
Proof. apply plain_conf; [vm_compute; reflexivity|exact refuse_plays|all_fit]. Qed.
(** Before either SETTINGS has been read there are executions too, which
    [HSH3Fit.H3Fit] has not. *)
Theorem unread_conf v r : Conf v r plain (ctl AtClient 2 ++ ctl AtServer 3) /\ forall c b d e, ~ (exists s, H3Fit (xs (ctl AtClient 2 ++ ctl AtServer 3)) s c b d e).
Proof.
  split; [pose proof (there_is v r) as C; unfold full_, greet in C; rewrite <- !app_assoc in C; rewrite app_assoc in C; exact (conf_front _ _ _ _ _ C)|].
  intros c b d e (s & [_ (_ & _ & _ & _ & _ & (sid & pairs & _ & _ & (x0 & x1 & N & _) & _) & _) _]). discriminate N.
Qed.

(** ** FS50: where two readings part *)
Definition mark (r : timing) : list cev := match r with StreamG => open_ | ByteG => come_ | ReadG => got_ | DecodeG => full_ end.
Theorem mark_conf v r : Conf v r plain (mark r).
Proof. destruct r; [apply plain_conf; [vm_compute; reflexivity|exact open_plays|all_fit]|apply plain_conf; [vm_compute; reflexivity|exact come_plays|all_fit]|apply plain_conf; [vm_compute; reflexivity|exact got_plays|all_fit]|apply there_is]. Qed.
Lemma need_at {ord : bool} v r cfg c a i txt u fs b : Conf_ ord v r cfg c -> own AtServer c = a ++ CX (XSay AtServer i txt u fs) :: b -> on_request i = true -> message_frame u = true -> opened i a = true /\ need r i a = true.
Proof.
  intros (_ & C) E Q M. destruct (end_parts _ _ _ _ _ (C AtServer)) as (m & k & _ & _ & _ & _ & S). rewrite E in S. apply each_at in S. cbn [step_ok_] in S. unfold say_ok in S. cbv zeta in S. rewrite Q, M, !andb_true_iff in S. tauto.
Qed.
Lemma leave_at {ord : bool} v r cfg c w a b : Conf_ ord v r cfg c -> v w = LShould -> own w c = a ++ CX (XLeave w) :: b -> byes_said w (xs a) <> [].
Proof.
  intros (_ & C) V E N. destruct (end_parts _ _ _ _ _ (C w)) as (m & k & _ & _ & _ & _ & S). rewrite V, E in S. apply each_at in S. cbn [step_ok_] in S. rewrite N in S. discriminate S.
Qed.
Theorem timing_apart {ord : bool} r r' : rle r r' = false -> forall v cfg, ~ Conf_ ord v r' cfg (mark r).
Proof.
  intros N v cfg C. assert (K : exists b, r <> DecodeG /\ own AtServer (mark r) = removelast (removelast (own AtServer (mark r))) ++ say_h 0 :: b) by (destruct r; try (exists [fin_ 0]; split; [discriminate|vm_compute; reflexivity]); destruct r'; discriminate N).
  destruct K as (b & Nd & E). pose proof (proj2 (need_at _ _ _ _ _ _ _ _ _ _ C E eq_refl eq_refl)) as Q. destruct r, r'; try discriminate N; vm_compute in Q; discriminate Q.
Qed.
Theorem leave_conf w v r : v w = LMust -> Conf v r plain (leave_ w).
Proof.
  intros V. apply plain_conf; [destruct w; vm_compute; reflexivity|exact (leave_plays w)|]. unfold fits. destruct w; rewrite V; [generalize (v AtServer)|generalize (v AtClient)]; intros a; destruct a, r; vm_compute; reflexivity.
Qed.
Theorem leave_apart {ord : bool} w v r cfg : v w = LShould -> ~ Conf_ ord v r cfg (leave_ w).
Proof. intros V C. refine (leave_at _ _ _ _ w (removelast (own w (leave_ w))) [] C V _ _); destruct w; vm_compute; reflexivity. Qed.
Lemma conf_part v r v' r' : ~ conf_le v r v' r' -> exists c, Conf v r plain c /\ forall cfg, ~ Conf v' r' cfg c.
Proof.
  intros N. destruct (rle r r') eqn:R.
  - assert (D : exists w, v w = LMust /\ v' w = LShould).
    { assert (X : forall w, lle (v w) (v' w) = true \/ v w = LMust /\ v' w = LShould) by (intros w; destruct (v w), (v' w); auto). destruct (X AtClient) as [A|A]; [|eauto]. destruct (X AtServer) as [B|B]; [|eauto]. destruct N. split; [|exact R]. intros []; assumption. }
    destruct D as (w & A & B). exists (leave_ w). split; [exact (leave_conf w _ _ A)|]. intros cfg. exact (leave_apart w _ _ _ B).
  - exists (mark r). split; [apply mark_conf|]. intros cfg. exact (timing_apart _ _ R _ _).
Qed.
Lemma conf_le_dec v r v' r' : conf_le v r v' r' \/ ~ conf_le v r v' r'.
Proof.
  unfold conf_le. destruct (rle r r') eqn:R, (lle (v AtClient) (v' AtClient)) eqn:A, (lle (v AtServer) (v' AtServer)) eqn:B; first [left; split; [intros []; assumption|reflexivity]|right; intros [X Y]; pose proof (X AtClient); pose proof (X AtServer); congruence].
Qed.
Theorem conf_exact v r v' r' : conf_le v r v' r' <-> forall cfg c, Conf v r cfg c -> Conf v' r' cfg c.
Proof.
  split; [intros L cfg c; now apply conf_mono|]. intros H. destruct (conf_le_dec v r v' r') as [L|N]; [exact L|]. destruct (conf_part _ _ _ _ N) as (c & C & X). destruct (X _ (H _ _ C)).
Qed.
Definition Runs (v : side -> level) (r : timing) (c : list cev) : Prop := exists cfg, Conf v r cfg c.
Theorem conf_exact_sets v r v' r' : conf_le v r v' r' <-> forall c, Runs v r c -> Runs v' r' c.
Proof.
  split; [intros L c (cfg & C); exists cfg; now apply (conf_mono v r)|]. intros H. destruct (conf_le_dec v r v' r') as [L|N]; [exact L|]. destruct (conf_part _ _ _ _ N) as (c & C & X). destruct (H c (ex_intro (fun g => Conf v r g c) plain C)) as (cfg & C'). destruct (X _ C').
Qed.
(** The four readings, from the narrowest, each one strictly in the next. *)
Corollary timing_chain v : (forall c, Runs v DecodeG c -> Runs v ReadG c) /\ (forall c, Runs v ReadG c -> Runs v ByteG c) /\ (forall c, Runs v ByteG c -> Runs v StreamG c) /\
  (Runs v ReadG got_ /\ ~ Runs v DecodeG got_) /\ (Runs v ByteG come_ /\ ~ Runs v ReadG come_) /\ (Runs v StreamG open_ /\ ~ Runs v ByteG open_).
Proof.
  assert (L : forall r r', rle r r' = true -> forall c, Runs v r c -> Runs v r' c) by (intros r r' R; apply conf_exact_sets; split; [intros w; apply lle_refl|exact R]).
  split; [now apply L|]. split; [now apply L|]. split; [now apply L|]. split; [|split]; (split; [exists plain|intros (cfg & C)]).
  - exact (mark_conf v ReadG). - exact (timing_apart ReadG DecodeG eq_refl _ _ C). - exact (mark_conf v ByteG). - exact (timing_apart ByteG ReadG eq_refl _ _ C). - exact (mark_conf v StreamG). - exact (timing_apart StreamG ByteG eq_refl _ _ C).
Qed.
