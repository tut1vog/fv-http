(** * HS672 (file HSH3Early): the verdict for the early declaration *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  HSH3Why TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** What the reader delivered is a decoding of what it read. *)
Lemma decodes_dlv w sid (t : list xev) : Decodes w sid t (dlv_of w sid t).
Proof. intros j fs D. exact (dlv_of_sound _ _ _ _ _ D). Qed.

Definition dB : nat -> option (list field) := dlv_of AtClient 0 (xs part_early).

(** ** The general form

    Declaring a message complete while the writer's message runs on past
    what the reader has taken is a desync, in any connection: the two ends
    disagree on where that message ends, which is the frozen
    [TRDesync.DM_short].  Nothing here is special to the execution below -
    the declaration's own rule [TRDesyncThree.T_done] is what turns the
    reader's part into a whole. *)
Theorem declare_short_desync (c : list cev) up i t1 t2 d f z l h z' l' :
  is_req i -> c = t1 ++ CDone (rdr up) i :: t2 ->
  Decodes (rdr up) i (xs c) d ->
  In (f, z, l, h) (msgs up false 0 (full3 c up i)) ->
  In (f, z', l', true) (msgs up true 0 (place 0 0 d (heard (rdr up) i (xs t1)))) ->
  f < z' -> z' < z -> Desync (deeds3 c).
Proof.
  intros Rq E D Iw Ir Lt Sh. left.
  eapply DM_short.
  - exact (T_put c up i f z l h Rq Iw).
  - exact (T_done c up i t1 t2 d f z' l' true Rq E D Ir Lt).
  - exact Sh.
Qed.

(** ** HS669-C-1's B stage, declared complete *)

(** The server's response on stream 0 is twelve octets. *)
Theorem part_early_put : deeds3 part_early (Put (0, false) 0 12 Open_).
Proof.
  eapply (T_put part_early false 0 0 12 true false).
  - reflexivity.
  - vm_compute. now left.
Qed.

(** At the early declaration the client had nine of them, and the
    declaration makes those nine a whole message. *)
Theorem part_early_got : deeds3 part_early (Got (0, false) 0 9 true).
Proof.
  eapply (T_done part_early false 0 (map CX par_b) (map CX (skipn 45 par_t)) dB 0 9 true true).
  - reflexivity.
  - reflexivity.
  - exact (decodes_dlv AtClient 0 (xs part_early)).
  - vm_compute. now left.
  - lia.
Qed.

(** So the two ends do not agree on where that message ends: the frozen
    [TRDesync.DM_short]. *)
Theorem part_early_message : D_message (deeds3 part_early).
Proof. eapply DM_short. - exact part_early_put. - exact part_early_got. - lia. Qed.

Theorem part_early_desync : Desync (deeds3 part_early).
Proof. left. exact part_early_message. Qed.

Theorem part_early_desync3 : Desync3 part_early.
Proof. apply desync_u_is. left. exact part_early_desync. Qed.

(** The domain gives the frames, so the forward half of the frozen
    equivalence applies even where [Done_then] fails. *)
Theorem part_early_full_frames : Full_frames part_early.
Proof.
  destruct par_is_a_pair as (s1 & F). destruct part_early_run as (s & _ & Exs).
  exact (full_frames_from_fit par_t s1 128 1 128 1 part_early F Exs).
Qed.

(** And so the early declaration is judged: the core of the extracted
    facts does **not** hold, by the frozen definitions alone.  No
    equivalence was needed - only [TRExact3.exact_no_desync], whose
    premises are [HFXH3End.CRun] and [TRExact3.Full_frames], both of
    which the domain gives. *)
Theorem part_early_not_core : ~ Core (Src3 part_early).
Proof.
  intros C. destruct part_early_run as (s & R & _).
  refine (exact_no_desync part_early s R part_early_full_frames _ part_early_desync).
  apply (re_core inl left_inj). exact (core_less _ _ (U_old _ _ _) C).
Qed.

Theorem part_early_verdict : ~ Core (Src3 part_early) /\ Desync3 part_early.
Proof. split; [exact part_early_not_core|exact part_early_desync3]. Qed.

(** ** F367: the cancelled stream carries no response span at all *)

(** HS671 proved that HS666's cancelled exchange has no [Answers] fact on
    its first stream, and said in passing that it has no [Stray] either.
    Here is that, and the reason for both: on that stream the server never
    put a message, so there is no span for either rule to speak of. *)
Theorem cut_zero_no_span : msgs false false 0 (full3 cut_c false 0) = [].
Proof. vm_compute. reflexivity. Qed.

Theorem cut_no_stray_zero f : ~ Conn3 cut_c (Stray ((0, false), f)).
Proof.
  intros H. apply conn3_stray in H as (i & f0 & z & l & h & _ & I & E & _).
  inversion E; subst. vm_compute in I. exact I.
Qed.

(** ** F363: [One_way] is not an extra condition either *)

Theorem one_way_from_fit t s c1 b1 d1 e1 (c : list cev) :
  H3Fit t s c1 b1 d1 e1 -> xs c = t -> One_way c.
Proof.
  intros [_ (_ & (p1 & q1 & i1 & I1) & _) (_ & (p2 & q2 & i2 & I2) & _)] E.
  exact (one_way_pair _ _ _ _ _ _ _ _ t i1 i2 c I1 I2 E).
Qed.
