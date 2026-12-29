(** * HFX109 to HFX112 (file HFXBudget): the blocking budget is the one
      announced (HS-F333)
    [HFXConform.H3Conforms] binds the QPACK table capacity of an end to the
    SETTINGS of the execution, but leaves the bound on blocked streams
    free: [exists b, Out p q c b w t o].  RFC 9204 §2.1.2: "An encoder MUST
    limit the number of streams that could become blocked to the value of
    SETTINGS_QPACK_BLOCKED_STREAMS at all times"; §5 gives that setting the
    identifier 0x07 and the default 0.  So an encoder may satisfy
    [H3Conforms] while it risks a blocked stream that its peer never
    allowed.  This file adds the missing duties and leaves [H3Conforms] and
    what is proved of it as they are.
    - [AnnouncesBoth r sid t m n]: the SETTINGS [r] writes give identifier 1
      the value [m] and identifier 7 the value [n], each 0 when left out;
    - [AdoptsBoth w sid t m n]: the view [w] installs from the SETTINGS it
      reads has [m] and [n] there;
    - [EarlyStatic w t]: until [w] has read SETTINGS on a control stream it
      writes as an encoder with both limits 0 (RFC 9114 §7.2.4.2 and RFC
      9204 §3.2.3, for connections without 0-RTT);
    - [H3Budgeted w t c b d e]: the duties of [H3Conforms], with [w]
      writing under capacity [c] and budget [b], both adopted, and reading
      under capacity [d] and allowance [e], both announced, and
      [EarlyStatic].
    Results: [budgeted_conforms], [budgeted_both] and [limits_agree]
    (HFX110); [writer_bounded], [reader_bounded] and [no_budget_no_block],
    [no_allowance_no_wait] (HFX111).  HFX112 is the file [HFXBudgetEx].
    Not covered: 0-RTT, where a client writes under remembered values; and
    [H3Budgeted], like [H3Conforms], speaks of executions in which both
    SETTINGS have been read. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3ControlSettings HFH3Transport
  HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3Static HFXConform.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The two QPACK settings of one SETTINGS frame (HFX109) *)
Definition announced_blocked (pairs : settings_list) (n : nat) : Prop :=
  values pairs 7 = [n] \/ (values pairs 7 = [] /\ n = 0).
Definition AnnouncesBoth (r : side) (sid : nat) (t : list xev) (m n : nat) : Prop :=
  exists pairs why, on_control (said r sid t) pairs /\ send_settings pairs why /\ announced pairs m /\ announced_blocked pairs n.
Definition AdoptsBoth (w : side) (sid : nat) (t : list xev) (m n : nat) : Prop :=
  exists pairs ext view, on_control (heard w sid t) pairs /\ process_settings ext default_value pairs (Applied view) /\
    view 1 = Some m /\ view 7 = Some n.

Lemma announces_both r sid t m n : AnnouncesBoth r sid t m n -> Announces r sid t m.
Proof. intros (pairs & why & C & S & A & _). exists pairs, why. auto. Qed.
Lemma adopts_both w sid t m n : AdoptsBoth w sid t m n -> Adopts w sid t m.
Proof. intros (pairs & ext & view & C & P & V & _). exists pairs, ext, view. auto. Qed.

Lemma installed_blocked pairs ext view n : NoDup (map fst pairs) ->
  process_settings ext default_value pairs (Applied view) -> view 7 = Some n -> announced_blocked pairs n.
Proof.
  intros N P V. inversion P as [| |? Fb Int]; subst. destruct (Int 7) as [Im _].
  assert (I7 : implemented ext 7) by (left; right; right; left; reflexivity).
  specialize (Im I7). pose proof (values_nodup _ 7 N) as L.
  destruct (values pairs 7) as [|v [|v' vs]] eqn:E; cbn in L.
  - right. rewrite V in Im. cbn in Im. injection Im as Im. split; [exact E|exact Im].
  - left. rewrite V in Im. cbn in Im. destruct Im as [Im|[]]. injection Im as ->. exact E.
  - lia.
Qed.
Lemma announced_blocked_unique pairs n n' : announced_blocked pairs n -> announced_blocked pairs n' -> n = n'.
Proof. unfold announced_blocked. intros [A|[A ->]] [B|[B ->]]; congruence. Qed.

(** Leaving identifier 7 out announces 0: no stream may block. *)
Theorem omitted_is_zero pairs n : ~ In 7 (map fst pairs) -> announced_blocked pairs n -> n = 0.
Proof.
  intros N [E|[_ E]]; [exfalso|exact E]. apply N, in_map_iff. exists (7, n). split; [reflexivity|].
  apply values_in. rewrite E. left. reflexivity.
Qed.

(** ** Before the peer's SETTINGS *)
Definition Unsettled (w : side) (t : list xev) : Prop := forall sid pairs, ~ on_control (heard w sid t) pairs.
Definition EarlyStatic (w : side) (t : list xev) : Prop :=
  forall t1 t2, t = t1 ++ t2 -> Unsettled w t1 -> exists p q o, Out p q 0 0 w t1 o.

Lemma on_control_app l l' pairs : on_control l pairs -> on_control (l ++ l') pairs.
Proof.
  intros (x0 & x1 & A & B). exists x0, x1.
  split; (rewrite nth_error_app1; [assumption|apply nth_error_Some; congruence]).
Qed.

(** It is enough to look at the point where the SETTINGS are read. *)
Lemma early_until w a e c p q o sid pairs : Out p q 0 0 w a o -> on_control (heard w sid (a ++ [e])) pairs -> EarlyStatic w (a ++ e :: c).
Proof.
  intros O C t1 t2 E U. assert (D : (exists u, a = t1 ++ u) \/ exists u, t1 = (a ++ [e]) ++ u).
  { clear O C U. revert t1 E. induction a as [|x a IH]; intros [|y t1] E; cbn in *.
    - left. exists []. reflexivity.
    - right. injection E as -> _. exists t1. reflexivity.
    - left. exists (x :: a). reflexivity.
    - injection E as -> E. destruct (IH _ E) as [[u ->]|[u ->]]; [left|right]; exists u; reflexivity. }
  destruct D as [[u ->]|[u ->]].
  - destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o' O']. eauto.
  - exfalso. apply (U sid pairs). rewrite heard_app. apply on_control_app. exact C.
Qed.

(** Under both defaults the encoder never leaves its first state: nothing
    is inserted and no section is outstanding. *)
Theorem early_empty p q w t o : Out p q 0 0 w t o -> o_enc o = fresh 0 0.
Proof. intros O. exact (proj1 (static_lifts _ _ _ _ _ _ 0 O)). Qed.

(** ** The strengthened condition *)
Definition H3Budgeted (w : side) (t : list xev) (c b d e : nat) : Prop :=
  (exists p q o, Out p q c b w t o) /\ (exists p q i, In_ p q d e w t i) /\
  Final w t /\ OneControl w t /\
  (exists sid, AnnouncesBoth w sid t d e) /\ (exists sid, AdoptsBoth w sid t c b) /\ EarlyStatic w t.

(** ** What carries over, and what is new (HFX110) *)
Theorem budgeted_conforms w t c b d e : H3Budgeted w t c b d e -> H3Conforms w t c d.
Proof.
  intros ((p & q & o & O) & (p2 & q2 & i & I) & F & One & (s1 & A) & (s2 & D) & _).
  split; [exists p, q, b, o; exact O|]. split; [exists p2, q2, e, i; exact I|].
  split; [exact F|]. split; [exact One|]. split; [exists s1; exact (announces_both _ _ _ _ _ A)|exists s2; exact (adopts_both _ _ _ _ _ D)].
Qed.

(** What one end writes under is what the other announced. *)
Lemma both_agree t st r sid p q m' b o p2 q2 m'' b2 i m1 n1 m2 n2 : XRun t st ->
  Out p q m' b r t o -> In_ p2 q2 m'' b2 (opposite r) t i ->
  AnnouncesBoth r sid t m2 n2 -> AdoptsBoth (opposite r) sid t m1 n1 -> m1 = m2 /\ n1 = n2.
Proof.
  intros R O I (pairs & why & Ca & [N _] & An & Bn) (pairs' & ext & view & Ch & P & V & V7).
  pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid) as U.
  pose proof (on_control_unique _ _ _ Ca (on_control_prefix _ _ _ U Ch)) as <-. split.
  - exact (announced_unique _ _ _ (installed _ _ _ _ N P V) An).
  - exact (announced_blocked_unique _ _ _ (installed_blocked _ _ _ _ N P V7) Bn).
Qed.

Lemma adopts_announced t st r c1 b1 d1 e1 c2 b2 d2 e2 : XRun t st ->
  H3Budgeted r t c1 b1 d1 e1 -> H3Budgeted (opposite r) t c2 b2 d2 e2 -> c2 = d1 /\ b2 = e1.
Proof.
  intros R ((p & q & o & O) & _ & _ & One & (s1 & A) & _) (_ & (p2 & q2 & i & I) & _ & _ & _ & (s2 & D) & _).
  pose proof (control_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O I One (adopts_both _ _ _ _ _ D) (announces_both _ _ _ _ _ A)) as ->.
  exact (both_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O I A D).
Qed.

Theorem limits_agree t st w c1 b1 d1 e1 c2 b2 d2 e2 : XRun t st ->
  H3Budgeted w t c1 b1 d1 e1 -> H3Budgeted (opposite w) t c2 b2 d2 e2 -> c1 = d2 /\ b1 = e2 /\ c2 = d1 /\ b2 = e1.
Proof.
  intros R H1 H2. destruct (adopts_announced _ _ _ _ _ _ _ _ _ _ _ R H1 H2) as [C2 B2].
  rewrite <- (opposite_twice w) in H1. destruct (adopts_announced _ _ _ _ _ _ _ _ _ _ _ R H2 H1) as [C1 B1]. auto.
Qed.

Theorem budgeted_both t st w c1 b1 d1 e1 c2 b2 d2 e2 : XRun t st ->
  H3Budgeted w t c1 b1 d1 e1 -> H3Budgeted (opposite w) t c2 b2 d2 e2 -> Consistent3 w t /\ Consistent3 (opposite w) t.
Proof. intros R H1 H2. exact (h3_both _ _ _ _ _ _ _ R (budgeted_conforms _ _ _ _ _ _ H1) (budgeted_conforms _ _ _ _ _ _ H2)). Qed.

(** ** The bound at every point (HFX111) *)
Theorem writer_bounded p q m b w t o : Out p q m b w t o ->
  budget (o_enc o) = b /\ blocked_count (known (o_enc o)) (outstanding (o_enc o)) <= b.
Proof.
  intros H. assert (G : budget (o_enc o) = b /\ bounded (o_enc o)).
  { induction H; cbn [o_enc]; try assumption.
    - split; [reflexivity|]. change (0 <= b). lia.
    - destruct IHOut as [E B]. split; [|exact (budget_step _ _ B (change _ _ _ H2))].
      destruct H2 as (_ & t' & _ & _ & ->). exact E.
    - destruct IHOut as [E B]. split; [|exact (budget_step _ _ B (fields _ _ _ _ H3))].
      destruct H3 as (_ & _ & _ & ->). exact E.
    - destruct IHOut as [E B]. split; [|exact (budget_step _ _ B (signal _ _ _ H2))].
      destruct (feedback_progress _ _ _ H2) as (_ & _ & _ & ->). exact E. }
  destruct G as [E B]. split; [exact E|]. unfold bounded, within_limit in B. rewrite E in B. exact B.
Qed.

Lemma allowance_step d op d' : decoder_step d op d' -> allowance d' = allowance d.
Proof.
  intros S. destruct S; try reflexivity.
  unfold enqueue in H. destruct (_ <=? _); [|discriminate]. injection H as <-. reflexivity.
Qed.
Theorem reader_bounded p q m b w t i : In_ p q m b w t i ->
  allowance (i_dec i) = b /\ blocked_count (actual (i_dec i)) (HFQpackDecode.pending (i_dec i)) <= b.
Proof.
  intros H. assert (G : allowance (i_dec i) = b /\ decoder_bound (i_dec i)).
  { induction H; cbn [i_dec]; try assumption;
      try (match goal with S : decoder_step _ _ _ |- _ => destruct IHIn_ as [E B];
        split; [rewrite (allowance_step _ _ _ S); exact E|exact (decoder_step_bound _ _ _ B S)] end).
    split; [reflexivity|]. change (0 <= b). lia. }
  destruct G as [E B]. split; [exact E|]. unfold decoder_bound, within_limit in B. rewrite E in B. exact B.
Qed.

(** No insertion is known to have arrived until feedback is read. *)
Definition NoFeedback (w : side) (t : list xev) : Prop := forall sid txt f, ~ In (XRead w sid txt (UFeed f)) t.
Lemma no_feedback_known p q m b w t o : Out p q m b w t o -> NoFeedback w t -> known (o_enc o) = 0.
Proof.
  intros H. induction H; intros N; cbn [o_enc];
    try (assert (N' : NoFeedback w t) by (intros ? ? ? Y; eapply N, in_or_app; left; exact Y); specialize (IHOut N')); try assumption.
  - reflexivity.
  - destruct H2 as (_ & t' & _ & _ & ->). exact IHOut.
  - destruct H3 as (_ & _ & _ & ->). exact IHOut.
  - exfalso. apply (N sid txt f), in_or_app. right. left. reflexivity.
Qed.

(** An encoder whose peer allows no blocked stream, and which has read no
    feedback, refers to no inserted entry. *)
Theorem no_budget_no_block p q m w t sid txt blk fs o : Out p q m 0 w (t ++ [XSay w sid txt (UFrame (FHeaders blk)) (Some fs)]) o ->
  NoFeedback w t -> exists u s, HFQpackWire.parse_section p u sid blk = Some s /\ ric s = 0.
Proof.
  intros H N. inversion H; try (destruct t; discriminate);
    match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [-> E] end; try discriminate.
  - match goal with E : XSay _ _ _ _ _ = _ |- _ => injection E as -> -> -> -> end.
    match goal with O : Out _ _ _ _ _ t ?o0, P : HFQpackWire.parse_section _ _ _ _ = Some ?s, M : emit _ _ _ _ |- _ =>
      exists (dynamic (o_enc o0)), s; split; [exact P|];
      destruct (writer_bounded _ _ _ _ _ _ _ O) as [B _]; pose proof (no_feedback_known _ _ _ _ _ _ _ O N) as K;
      destruct M as (_ & _ & W & _); rewrite B, K in W; unfold within_limit, blocked_count, remember in W;
      destruct (ric s =? 0) eqn:Z; [apply Nat.eqb_eq; exact Z|exfalso]; apply Nat.eqb_neq in Z;
      assert (Y : In (stream s) (blocked_ids 0 (outstanding (o_enc o0) ++ [s]))) by
        (apply blocked_iff; exists s; split; [apply in_elt|split; [reflexivity|lia]]);
      destruct (blocked_ids 0 (outstanding (o_enc o0) ++ [s])); [destruct Y|cbn in W; lia] end.
  - match goal with E : _ = XSay _ _ _ _ _, Q : quiet _ _ = true |- _ => rewrite E in Q; destruct w; discriminate Q end.
Qed.

(** The same for the reader: with no allowance, and before it has read an
    insertion, it accepts no section that refers to one. *)
Definition NoInstruction (w : side) (t : list xev) : Prop := forall sid txt c, ~ In (XRead w sid txt (UIns c)) t.
Lemma no_instruction_start p q m b w t i : In_ p q m b w t i -> NoInstruction w t -> resident_table (i_dec i) = start m.
Proof.
  intros H. induction H; intros N; cbn [i_dec];
    try (assert (N' : NoInstruction w t) by (intros ? ? ? Y; eapply N, in_or_app; left; exact Y); specialize (IHIn_ N')); try assumption;
    try (match goal with S : decoder_step _ _ _ |- _ => inversion S; subst; cbn [resident_table]; try assumption end).
  - reflexivity.
  - exfalso. eapply N, in_or_app. right. left. reflexivity.
  - match goal with Q : enqueue _ _ = Some _ |- _ => unfold enqueue in Q; destruct (_ <=? _); [injection Q as <-; assumption|discriminate Q] end.
Qed.
Lemma enqueue_none_waits d s d' : enqueue d s = Some d' -> allowance d = 0 -> actual d = 0 -> ric s = 0.
Proof.
  unfold enqueue. intros Q B K. rewrite B, K in Q.
  destruct (blocked_count 0 (HFQpackDecode.pending d ++ [s]) <=? 0) eqn:W; [|discriminate Q].
  apply Nat.leb_le in W. unfold blocked_count in W. destruct (Nat.eq_dec (ric s) 0) as [Z|Z]; [exact Z|exfalso].
  assert (Y : In (stream s) (blocked_ids 0 (HFQpackDecode.pending d ++ [s]))) by
    (apply blocked_iff; exists s; split; [apply in_elt|split; [reflexivity|lia]]).
  destruct (blocked_ids 0 (HFQpackDecode.pending d ++ [s])); [destruct Y|cbn in W; lia].
Qed.
Theorem no_allowance_no_wait p q m w t sid txt blk i : In_ p q m 0 w (t ++ [XRead w sid txt (UFrame (FHeaders blk))]) i ->
  NoInstruction w t -> exists u s, HFQpackWire.parse_section p u sid blk = Some s /\ ric s = 0.
Proof.
  intros H N. inversion H; try (destruct t; discriminate);
    match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [-> E] end; try discriminate.
  - match goal with E : XRead _ _ _ _ = XRead _ _ _ _ |- _ => injection E as -> -> -> end.
    match goal with O : In_ _ _ _ _ _ t ?i0, P : HFQpackWire.parse_section _ _ _ _ = Some ?s, M : decoder_step _ _ _ |- _ =>
      exists (resident_table (i_dec i0)), s; split; [exact P|];
      destruct (reader_bounded _ _ _ _ _ _ _ O) as [B _]; pose proof (no_instruction_start _ _ _ _ _ _ _ O N) as K;
      assert (G : exists d1, enqueue (i_dec i0) s = Some d1) by (inversion M; eauto);
      destruct G as [d1 G]; apply (enqueue_none_waits _ _ _ G B); unfold actual; rewrite K; reflexivity end.
  - match goal with E : XRead _ _ _ _ = _, Q : not_headers _ = true |- _ => injection E as _ _ ->; discriminate Q end.
  - match goal with E : _ = XRead _ _ _ _, Q : quiet _ _ = true |- _ => rewrite E in Q; destruct w; discriminate Q end.
Qed.
