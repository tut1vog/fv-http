(** * HS670 (file HSH3Safe): the verdict for the four connections

    HS669-C-2 put the HS executions in front of SD 2.0's frozen
    equivalence.  This file answers the question that equivalence leaves:
    **is there a desync?**

    The route is entirely through frozen definitions:

    - [sound3_from_fit]: the domain gives [TRConn3.Sound3] for both ends
      (consistency from [HSH3Fit.fit_consistent_both], no empty unit from
      [HSH3Core.out_says_nonempty]);
    - [no_unsourced]: a reader never takes a message octet its peer did
      not put in a message, because on each lane what it heard is a prefix
      of what the peer said ([TRConn3.read_part]);
    - [verdict_from_domain]: with [HFXH3End.Prompted] and
      [TRConn3.In_turn] on top, [TRConn3.conn3_core] and
      [TRExact3.exact3] give no desync of the connection's deeds, and
      [TRUnits3.src3_core] turns that into the core of the extracted
      facts.

    The four verdicts are [fit_verdict], [part_verdict], [mix_verdict]
    and [cut_verdict]: each says [Core (Src3 c)] **YES** and
    [Desync3 c] **NO**.

    **Which domain this is.**  These are four concrete executions, each
    one compliant in the sense of [HSH3Fit.H3Fit], each with a declaration
    extension chosen here.  Nothing in this file is a statement about all
    of [H3Fit], and nothing about the standard. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core
  TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The domain gives soundness *)
Theorem sound3_from_fit t s c1 b1 d1 e1 :
  H3Fit t s c1 b1 d1 e1 -> forall w, Sound3 w t.
Proof.
  intros F w. split.
  - destruct (fit_consistent_both _ _ _ _ _ _ F) as (Cc & Cs). destruct w; assumption.
  - destruct (ft_client _ _ _ _ _ _ F) as ((pc & qc & oc & Oc) & _).
    destruct (ft_server _ _ _ _ _ _ F) as ((ps & qs & os & Os) & _).
    destruct w; [exact (out_says_nonempty _ _ _ _ _ _ _ Oc)|exact (out_says_nonempty _ _ _ _ _ _ _ Os)].
Qed.

(** ** No unsourced consumption

    On each lane, what the reader heard is a prefix of what the writer
    said ([TRConn3.read_part] with the whole connection as the prefix).
    An octet inside a message of the reader's list is therefore inside a
    message of the writer's list, so [TRUnits3.Unsent3] cannot hold of it. *)
Theorem no_unsourced c s :
  CRun c s -> (forall w, Sound3 w (xs c)) -> ~ D_unsourced (Took3 c) (Unsent3 c).
Proof.
  intros R Sd (l & p & n & (_ & _ & M) & (_ & N)). apply N.
  destruct (read_part c Sd (snd l) (fst l) c [] (eq_sym (app_nil_r c))) as (r & E).
  rewrite E. apply (in_message_app _ _ _ (in_message_low _ _ M)). exact M.
Qed.

(** ** The verdict, from the domain and the two acts' placement *)
Theorem verdict_from_domain c t s1 s c1 b1 d1 e1 :
  xs c = t -> CRun c s -> H3Fit t s1 c1 b1 d1 e1 ->
  Prompted c -> In_turn c -> Done_then c -> One_way c ->
  Core (Src3 c) /\ ~ Desync3 c.
Proof.
  intros E R F Pr Tu Dt Ow.
  assert (Sd : forall w, Sound3 w (xs c)) by (rewrite E; exact (sound3_from_fit _ _ _ _ _ _ F)).
  assert (Ff : Full_frames c) by exact (full_frames_from_fit _ _ _ _ _ _ _ F E).
  assert (ND : ~ Desync (deeds3 c))
    by (apply (exact3 c s R Ow Dt Ff); exact (conn3_core c s R Sd Pr Tu)).
  assert (NU : ~ D_unsourced (Took3 c) (Unsent3 c)) by exact (no_unsourced c s R Sd).
  assert (NDu : ~ Desync3 c).
  { intros D. apply (proj1 (desync_u_is _ _ _)) in D as [D|D]; [exact (ND D)|exact (NU D)]. }
  split; [apply (src3_core c s R Ff Ow Dt); exact NDu|exact NDu].
Qed.

(** ** The four verdicts

    Each reads: the core of the facts extracted from this connection
    holds - **YES** - and there is no desync - **NO**. *)

Theorem fit_verdict : Core (Src3 fit_c) /\ ~ Desync3 fit_c.
Proof.
  assert (INTURN : turnb [] fit_c = true) by (vm_compute; reflexivity).
  destruct fit_is_a_connection as (s & R & E & Pr & Dt).
  destruct fit_is_a_pair as (s1 & F).
  exact (verdict_from_domain fit_c fit_t s1 s 128 1 128 1 E R F Pr
          (in_turn _ INTURN) Dt fit_one_way).
Qed.

Theorem part_verdict : Core (Src3 part_c) /\ ~ Desync3 part_c.
Proof.
  assert (INTURN : turnb [] part_c = true) by (vm_compute; reflexivity).
  destruct part_is_a_connection as (s & R & E & Pr & Dt).
  destruct par_is_a_pair as (s1 & F).
  exact (verdict_from_domain part_c par_t s1 s 128 1 128 1 E R F Pr
          (in_turn _ INTURN) Dt part_one_way).
Qed.

Theorem mix_verdict : Core (Src3 mix_c) /\ ~ Desync3 mix_c.
Proof.
  assert (INTURN : turnb [] mix_c = true) by (vm_compute; reflexivity).
  destruct mix_is_a_connection as (s & R & E & Pr & Dt).
  destruct mix_is_a_pair as (s1 & F).
  exact (verdict_from_domain mix_c mix_t s1 s 128 1 128 1 E R F Pr
          (in_turn _ INTURN) Dt mix_one_way).
Qed.

Theorem cut_verdict : Core (Src3 cut_c) /\ ~ Desync3 cut_c.
Proof.
  assert (INTURN : turnb [] cut_c = true) by (vm_compute; reflexivity).
  destruct cut_is_a_connection as (s & R & E & Pr & Dt).
  destruct cut_is_a_pair as (s1 & F).
  exact (verdict_from_domain cut_c cut_t s1 s 128 1 128 1 E R F Pr
          (in_turn _ INTURN) Dt cut_one_way).
Qed.

(** ** The stages, and what an early declaration does to the premises

    At C the declaration is grounded: the transport has told the reader
    the lane is over and taken ([HSH3Core.stage_c_end_notice]), the acts
    of [HSH3Core.part_c] are exactly that, and [part_verdict] is its
    verdict.  At A and B no grounded declaration exists
    ([HSH3Core.stage_b_no_end_notice]), so a declaration there is an early
    one - and an early declaration leaves the frozen equivalence's
    premises. *)

(** The reader declares at B and reads on. *)
Definition part_early : list cev :=
  map CX par_b ++ CDone AtClient 0 :: map CX (skipn 45 par_t).

Lemma par_split : map CX par_b ++ map CX (skipn 45 par_t) = map CX par_t.
Proof. rewrite <- map_app. unfold par_b. now rewrite firstn_skipn. Qed.

Theorem part_early_run : exists s, CRun part_early s /\ xs part_early = par_t.
Proof.
  destruct (xgo ist0 par_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  assert (R : XRun par_t s) by exact (xgo_ok _ _ G).
  destruct (xrun_c _ _ R) as (CR & Ex).
  destruct (xgo ist0 par_b) as [s1|] eqn:G1; [|vm_compute in G1; discriminate G1].
  assert (R1 : XRun par_b s1) by exact (xgo_ok _ _ G1).
  assert (L : x_live s1 AtClient = true) by (vm_compute in G1; injection G1 as <-; reflexivity).
  exists s. unfold part_early.
  destruct (done_anywhere (map CX par_b) (map CX (skipn 45 par_t)) s1 s AtClient 0
              (proj1 (xrun_c _ _ R1)) ltac:(now rewrite par_split) L) as (D1 & D2).
  split; [exact D1|]. rewrite D2, par_split. exact Ex.
Qed.

(** It is not grounded, *)
Theorem part_early_not_prompted : ~ Prompted part_early.
Proof.
  intros P. specialize (P AtClient 0 (map CX par_b) (map CX (skipn 45 par_t)) eq_refl).
  apply in_map_iff in P as (x & E & _). discriminate E.
Qed.

(** and because the reader goes on reading that very lane, it also leaves
    [TRExact3.Done_then] - so neither [TRConn3.conn3_core] nor
    [TRUnits3.src3_core] applies to it.  Judging an early declaration
    therefore needs the deeds of [TRDesyncThree.deeds3] directly, as
    [TRExact3.ahead1_seen] does for a response made for none.  This file
    does not judge it. *)
Theorem part_early_not_done_then : ~ Done_then part_early.
Proof.
  intros D. specialize (D AtClient 0 (map CX par_b) (map CX (skipn 45 par_t)) eq_refl).
  vm_compute in D. discriminate D.
Qed.
