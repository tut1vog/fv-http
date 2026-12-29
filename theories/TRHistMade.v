(** * SD-2.0-X-A: the register on the settled facts and deeds

    [TRMade] has the source of a response from its making, for good, and
    with the ends that the server is bound to: the facts are [Sourced_] and
    the deeds [deeds_o].  By the ruling on SD2-F54 what is taken of a
    message that was in none is a desync too ([TRUnits.Desync_u]).  What was
    fixed for the past units is looked at again with both.

    - [Alone_], [made_alone]: the four executions of PH-42.  Each is
      reachable, a desync, and only [k_answer] is broken;
    - [made_fine]: with each response to its own request, in whichever order
      they were made, the core holds and there is no desync;
    - [made_credited]: a response made for one request and credited to
      another, in any execution: the core does not hold and it is a desync;
    - [Taken], [Nowhere], [Taken_none]: a unit that a reader has in a
      message, and that its peer put in none;
    - [all_sourced], [desync_u_same]: on a connection of HTTP/1.1 there is
      no such unit, on either line, with any reading that is [Solid].  So
      the new part of the definition changes no verdict there;
      [order_u_same]: also where the responses come in any order;
    - [five_enough_u]: the five clauses without [k_life] also leave no
      desync by the wider definition. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXPairEx HFMultiEx QARead QAKeep QARecv QABound TREnds TRLine TRBook TRSafe TRCommon TRHop TRDesync TRPledge TRShape TRGate TRBreachVia TRUnits TRUnits1 HXWrite HXReply HXPledge HXOrder HXOrderEx TRHistPart TRHistOrder TRMade TRLife TRRelock TRTwice.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** Clause by clause *)
Definition Only_answer_of {E L : Type} (P : @fact E L -> Prop) : Prop := ~ P_answer P /\ P_line P /\ P_cross P /\ P_stray P /\ P_life P /\ P_out P.
Lemma only_same {E L : Type} (P Q : @fact E L -> Prop) : (forall f, P f <-> Q f) -> Only_answer_of P -> Only_answer_of Q.
Proof.
  intros H (N & A & B & C & D & F). split; [|split; [|split; [|split; [|split]]]].
  - intros K. apply N. intros m q c d x y U V W. apply (K m q c d x y); now apply H.
  - intros c d U V. apply A; now apply H.
  - intros m q r U V. destruct (B m q r) as [B1 B2]; [now apply H|now apply H|]. split; [now rewrite <- H|]. intros q' W. destruct (B2 q') as [B3 B4]; [now apply H|]. split; [now rewrite <- H|]. intros q0 X. apply B4. now apply H.
  - intros m c U V. apply C; now apply H.
  - intros c d x U V. apply D; now apply H.
  - intros m b b' U V. apply (F m); now apply H.
Qed.

(** ** PH-42 *)
Section Four.
Variables (g : rules) (c : ccfg) (d : scfg).
Lemma none_bound_g t a n : never_in t = true -> ~ Bound_g g c d t a n.
Proof.
  intros N (t1 & t2 & E & B). destruct (pg_in _ _ _ _ _ _ B) as [At _]. unfold never_in in N. rewrite forallb_forall in N. specialize (N (len t1) ltac:(apply in_seq; rewrite E, length_app; lia)).
  rewrite E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r, At in N. discriminate N.
Qed.
End Four.
Section Same_.
Variables (g : rules) (c : ccfg) (d : scfg) (t : list oev).
Hypothesis N : never_in (wire t) = true.
Lemma formal_facts f : Sourced t f <-> Sourced_ g c d t f.
Proof. split; [now left|]. intros [H|(a & n & B & _)]; [exact H|destruct (none_bound_g _ _ _ _ _ _ N B)]. Qed.
Lemma formal_deeds e : deeds_s t e <-> deeds_o g c d t e.
Proof. split; [now left|]. intros [H|(a & n & B & _)]; [exact H|destruct (none_bound_g _ _ _ _ _ _ N B)]. Qed.
End Same_.
Definition Alone_ (g : rules) (c : ccfg) (d : scfg) (t : list oev) : Prop := (exists x, ORun hstd g0 each_once cl2 origin2 t x) /\ Desync (deeds_o g c d t) /\ Only_answer_of (Sourced_ g c d t).
Lemma alone_formal g c d t : never_in (wire t) = true -> Alone t -> Alone_ g c d t.
Proof.
  intros N (R & D & O). split; [exact R|]. split; [exact (proj1 (desync_same _ _ (formal_deeds g c d t N)) D)|]. apply (only_same _ _ (formal_facts g c d t N)).
  destruct O as (A & L & F1 & F2 & F3 & F4). exact (conj A (conj L (conj F1 (conj F2 (conj F3 F4))))).
Qed.
(** Whatever rules the pledges are taken with. *)
Theorem made_alone g c d : Alone_ g c d crossed_half /\ Alone_ g c d crossed /\ Alone_ g c d alike_half /\ Alone_ g c d alike.
Proof.
  destruct order_desync as (A1 & A2 & A3 & A4). assert (N : never_in (wire crossed_half) = true /\ never_in (wire crossed) = true /\ never_in (wire alike_half) = true /\ never_in (wire alike) = true) by (vm_compute; auto). destruct N as (N1 & N2 & N3 & N4).
  exact (conj (alone_formal _ _ _ _ N1 A1) (conj (alone_formal _ _ _ _ N2 A2) (conj (alone_formal _ _ _ _ N3 A3) (alone_formal _ _ _ _ N4 A4)))).
Qed.
Definition Calm_ (g : rules) (c : ccfg) (d : scfg) (t : list oev) : Prop := Core (Sourced_ g c d t) /\ ~ Desync (deeds_o g c d t).
Theorem made_fine g c d : Calm_ g c d straight /\ Calm_ g c d ahead /\ Calm_ g c d alike_own.
Proof.
  destruct turn_core as (C1 & C2 & C3), order_fine as (D1 & D2 & D3). assert (N : never_in (wire straight) = true /\ never_in (wire ahead) = true /\ never_in (wire alike_own) = true) by (vm_compute; auto). destruct N as (N1 & N2 & N3).
  assert (K : forall t, never_in (wire t) = true -> Core (Sourced t) -> ~ Desync (deeds_s t) -> Calm_ g c d t).
  { intros t N C D. split; [exact (proj1 (core_same _ _ (formal_facts g c d t N)) C)|]. intros X. apply D. exact (proj2 (desync_same _ _ (formal_deeds g c d t N)) X). }
  auto.
Qed.
Theorem made_credited gr c d t g j i k y : Made t g (Some j) -> Credited t g i -> ri_text g <> [] -> i <> j ->
  nth_error (takes (wire t)) j = Some k -> nth_error (begun (wire t)) j = Some y -> qi_text y <> [] -> qi_at y = tk_from k -> ~ Core (Sourced_ gr c d t) /\ Desync (deeds_o gr c d t).
Proof.
  intros M C T N K Y U E. split.
  - intros X. exact (credited _ _ _ _ _ _ M C T N K Y U E (formal_less _ _ _ _ X)).
  - refine (desync_more _ _ (fun e H => or_introl H) _). right. right. left. exact (credited_d _ _ _ _ _ _ M C T N K Y E).
Qed.

(** ** What is taken and was in no message *)
Section Units_.
Context {L : Type}.
Variable D : deed L -> Prop.
Definition Taken (l : L) (p : nat) : Prop := (exists n, D (Used (l, p) n)) \/ exists a z v, D (Got l a z v) /\ a <= p < z.
Definition Nowhere (l : L) (p : nat) : Prop := forall a z e, D (Put l a z e) -> ~ a <= p < z.
Definition Taken_none : Prop := exists l p, Taken l p /\ Nowhere l p.
Lemma taken_none_is : Taken_none <-> D_unsourced (fun l p (_ : nat) => Taken l p) Nowhere.
Proof. split; [intros (l & p & T & N); now exists l, p, 0|intros (l & p & _ & T & N); now exists l, p]. Qed.
End Units_.
Section H1.
Variables (g : rules) (c : ccfg) (d : scfg).
Hypothesis So : Solid (R_read g).
Hypothesis Wr : forall q u, R_write g q u -> u <> [].
Theorem taken_req t b a n f p : GRun g c d t b -> (exists t1 t2, t = t1 ++ t2 /\ In (a, n, f) (bk_got (book_of t1))) -> a <= p < a + n -> exists y, In y (begun t) /\ qi_at y <= p < qi_at y + len (qi_text y).
Proof.
  intros R (t1 & t2 & -> & I) Lp. destruct (reply_split _ _ _ _ _ _ R) as (b1 & R1). pose proof (grun_kept _ _ _ So _ _ R1) as K. destruct (kt_got _ _ K _ _ _ I) as [Q _]. unfold in_reach in Q. cbn [fst snd] in Q. rewrite (kt_in _ _ K) in Q.
  destruct (reply_lies _ _ _ ToServer _ _ R1) as [T1 X1]. rewrite <- begun_mades in T1, X1. destruct (reply_octets _ _ _ ToServer _ _ R1) as (_ & O1 & (z & B1)). cbn [r_side] in O1.
  destruct (tile_at _ _ p T1) as (m & Im & Om & _); [rewrite X1, B1, <- O1, !length_app; lia|]. apply in_map_iff in Im as (y & <- & Iy). exists y. split; [|exact Om]. unfold begun. rewrite flat_map_app. apply in_or_app. now left.
Qed.
Theorem all_sourced t b : GRun g c d t b -> (forall x, In x (gens t) -> ri_text x <> []) -> ~ Taken_none (deeds1 t).
Proof.
  intros R Nt (l & p & T & N). pose proof (grun_shape _ _ _ So Wr _ _ R Nt) as Sh.
  assert (Us : forall n, deeds1 t (Used (l, p) n) -> False).
  { intros n U. assert (l = false) as -> by (inversion U; reflexivity). destruct (sourced1 _ _ _ Sh U) as (a & z & Pu & Lp). exact (N _ _ _ Pu Lp). }
  destruct T as [(n & U)|(a & z & v & G & Lp)]; [exact (Us _ U)|]. inversion G as [| |t1 t2 a0 n f E I| | | | | | |i a0 z0 f s J Lz| |]; subst.
  - destruct (taken_req _ _ _ _ _ _ R (ex_intro _ _ (ex_intro _ _ (conj eq_refl I))) Lp) as (y & Iy & Ly). apply In_nth_error in Iy as (i & Y). exact (N _ _ _ (H_ask _ _ _ Y) Ly).
  - exact (Us _ (H_used _ _ _ _ _ _ _ J Lp)).
Qed.
Corollary desync_u_same t b : GRun g c d t b -> (forall x, In x (gens t) -> ri_text x <> []) -> (Desync_u (deeds1 t) (fun l p (_ : nat) => Taken (deeds1 t) l p) (Nowhere (deeds1 t)) <-> Desync (deeds1 t)).
Proof. intros R Nt. rewrite desync_u_is, <- taken_none_is. pose proof (all_sourced _ _ R Nt). tauto. Qed.
End H1.
Corollary order_u_same hd g o c d t x : Plain_ g -> ORun hd g o c d t x -> (Desync_u (deeds_o g c d t) (fun l p (_ : nat) => Taken (deeds_s t) l p) (Nowhere (deeds_s t)) <-> Desync (deeds_o g c d t)).
Proof.
  intros Pl R. rewrite desync_u_is, <- taken_none_is. enough (N : ~ Taken_none (deeds_s t)) by tauto. intros (l & p & T & N).
  apply (all_sourced (loosen g) c d (pn_read _ Pl) (pn_write _ Pl) _ _ (order_wire _ _ _ _ _ _ _ R) (order_text _ _ _ _ _ Pl _ _ R)). exists l, p. split.
  - destruct T as [(n & U)|(a & z & v & G & Lp)]; [left; exists n; now inversion U|right; exists a, z, v; split; [now inversion G|exact Lp]].
  - intros a z e Pu. apply (N a z e). now apply E_wire.
Qed.

(** ** The five clauses and the wider definition *)
Section Wider.
Context {L : Type}.
Variables (P : @fact nat L -> Prop) (D : deed L -> Prop) (Took : L -> nat -> nat -> Prop) (Unsent : L -> nat -> Prop).
Lemma five_down : Core_less (With_units P Took Unsent) -> Core_less P.
Proof.
  intros (A & B & C & S & O).
  assert (Sa : forall c, P (Says c) -> With_units P Took Unsent (Says (re_claim inl c))) by (intros c H; apply U_old; now apply R_says).
  assert (An : forall m q, P (Answers m q) -> With_units P Took Unsent (Answers (re_at inl m) (re_at inl q))) by (intros m q H; apply U_old; now apply R_answers).
  assert (Rl : forall m q, P (Relays m q) -> With_units P Took Unsent (Relays (re_at inl m) (re_at inl q))) by (intros m q H; apply U_old; now apply R_relays).
  split; [|split; [|split; [|split]]].
  - intros c d U V [Li M]. destruct (A _ _ (Sa _ U) (Sa _ V)) as (X1 & X2 & X3 & X4 & X5); [split; [cbn; now rewrite Li|exact M]|]. repeat split; assumption || (now apply X4) || (now apply X5).
  - intros m q c d x y U V W Ec Ed Sc Sd X Y. refine (B _ _ _ _ x y (An _ _ U) (Sa _ V) (Sa _ W) _ _ Sc Sd X Y); [rewrite <- Ec|rewrite <- Ed]; reflexivity.
  - intros m q r U V. destruct (C _ _ _ (An _ _ U) (Rl _ _ V)) as [C1 C2]. split; [intros X; apply C1; apply U_old; now apply R_stray|]. intros q' W. destruct (C2 _ (An _ _ W)) as [C3 C4]. split; [intros X; apply C3; apply U_old; now apply R_own|].
    intros q0 X. specialize (C4 _ (Rl _ _ X)). destruct q0, q. unfold re_at in C4. cbn in C4. congruence.
  - intros m c U V Ec Sc. refine (S (re_at inl m) _ _ (Sa _ V) _ Sc); [apply U_old; now apply R_stray|rewrite <- Ec; reflexivity].
  - intros m b b' U V. apply (O (re_at inl m)); apply U_old; now apply R_exits.
Qed.
Theorem five_enough_u : Backed P D -> Core_less (With_units P Took Unsent) -> ~ Desync_u D Took Unsent.
Proof.
  intros B F. rewrite desync_u_is. intros [X|(l & p & n & T & U)]; [exact (five_enough P D B (five_down F) X)|].
  destruct F as (_ & _ & _ & S & _). assert (E : c_who (unit_claim l p n) = None); [|discriminate E].
  refine (S _ _ (U_none _ _ _ _ _ U) (U_took _ _ _ _ _ _ T) eq_refl _). unfold Some_unit. cbn. lia.
Qed.
End Wider.
