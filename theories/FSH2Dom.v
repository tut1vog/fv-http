(** * FS-II-A, FS31 and FS32: the domain of HTTP/2 executions in which
      both ends conform, and the layer at which sources are registered

    [HFXH2Wire.WRun] is a run of a connection whose two ends keep to HF's
    machine; [HFXH2Free.IRun] is a run of any two ends, and
    [TRMade2.RRun] is an [IRun] with a source registered for each
    response.  HS-F387 asked how the first and the last correspond.

    FS31, the exact correspondence:

    - [Both]: each end behaves, by itself, with a policy and a limit of
      its own; [Wired]: the events are those of a [WRun], but for the
      refusals, which [WRun] has none of;
    - [exact_own]: with one policy and one limit for both ends, a run of
      any two ends is [Both] if and only if it is [Wired], with the same
      policy and the same limit;
    - [exact_any]: with policies and limits of their own the same holds,
      for some policy and some limit of the [WRun].

    FS32, that each condition is needed, or is not:

    - [wire_lines]: from [WRun] to [IRun] nothing at all is asked;
    - [conform_needed]: there is a run of two ends that is no [WRun],
      whatever the policy and the limit;
    - [size_needed]: there is a [WRun] of which the ends do not behave: it
      applies a table size that no SETTINGS frame can say, being larger
      than 32 bits hold.  So [sized] takes no real connection away;
    - [refusal_needed], [refusals_off]: a run with a refusal is itself the
      image of no [WRun], and what is left without the refusal is still a
      run.

    FS33, with sources, is in [FSH2Src].  No axiom, and no definition of
    HF is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Refuse HFXH2Ex HFXH2FreeEx.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.
Local Abbreviation Free := HFHpack.arbitrary.

Set Default Goal Selector "!".

(** ** Refusals *)
Lemma behaves_kept pol limit who t : forall l, Behaves pol limit who (filter no_refusal t) l <-> Behaves pol limit who t l.
Proof.
  induction t as [|e t IH] using rev_ind; intros l; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (no_refusal e) eqn:N.
  - split; intros B.
    + inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [destruct (filter no_refusal t); discriminate E|..];
        apply app_inj_tail in E as [-> <-]; apply IH in B0; econstructor; eassumption.
    + inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [destruct t; discriminate E|..];
        apply app_inj_tail in E as [-> <-]; apply IH in B0; econstructor; eassumption.
  - rewrite app_nil_r, IH. destruct e; try discriminate N. split; intros B; [apply Be_else; [exact B|reflexivity]|].
    apply behaves_last in B as (l0 & B & D). cbn in D. subst l0. exact B.
Qed.
Lemma shape_kept h : filter no_refusal (map shape h) = map shape h.
Proof. induction h as [|e h IH]; [reflexivity|]. cbn [map filter]. rewrite IH. destruct e; reflexivity. Qed.

(** Without the refusal an end goes on hearing. *)
Record Hears_more (s s' : ist) : Prop := {
  hm_txt : i_txt s' = i_txt s; hm_put : i_put s' = i_put s; hm_come : i_come s' = i_come s; hm_took : i_took s' = i_took s;
  hm_says : i_says s' = i_says s; hm_net : i_net s' = i_net s; hm_hears : forall e, i_hears s e = true -> i_hears s' e = true }.
Lemma more_step s e s1 s' : IStep s e s1 -> no_refusal e = true -> Hears_more s s' -> exists s1', IStep s' e s1' /\ Hears_more s1 s1'.
Proof.
  intros S N [A B C D E F G]. destruct s' as [x1 x2 x3 x4 x5 x6 x7]. cbn in *. subst.
  destruct S as [who txt x P|who m P M L|who m P Nt M L|who txt x kept P L Fr|who why P|who P|who clean P Nt Q|who P]; try discriminate N.
  1-6: eexists; split; [constructor; cbn; auto|constructor; cbn; auto].
  eexists; split; [apply IS_leave; cbn; destruct P as [P|P]; auto|]. constructor; cbn; auto. intros e. unfold at_end. destruct (is_end e who); auto.
Qed.
Theorem refusals_off t s : IRun t s -> exists s', IRun (filter no_refusal t) s' /\ Hears_more s s'.
Proof.
  induction 1 as [|t s e s1 R (s' & R' & M) S]; [exists ist0; split; [constructor|constructor; auto]|]. rewrite filter_app. cbn [filter]. destruct (no_refusal e) eqn:N.
  - destruct (more_step _ _ _ _ S N M) as (s1' & S' & M'). exists s1'. split; [econstructor; eassumption|exact M'].
  - rewrite app_nil_r. exists s'. split; [exact R'|]. destruct S; try discriminate N. destruct M as [A B C D E F G]. constructor; cbn; auto. intros e. unfold at_end. destruct (is_end e who); [discriminate|auto].
Qed.

(** ** FS31: the correspondence *)
Definition Both (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (t : list iev) : Prop := exists L, forall e, Behaves (pol e) (limit e) e t (L e).
Definition Wired (pol : HFHpack.policy) (limit : Z) (t : list iev) : Prop :=
  exists h w, WRun pol limit h w /\ Forall (fun e => sized (choice_of e)) h /\ map shape h = filter no_refusal t.
Theorem wired_both pol limit t : Wired pol limit t -> Both (fun _ => pol) (fun _ => limit) t.
Proof.
  intros (h & w & R & Sz & E). destruct (from_wire _ _ _ _ R Sz) as (s & _ & _ & B). exists (loc_of w). intros e. apply behaves_kept. rewrite <- E. exact (B e).
Qed.

(** The execution that [HFXH2Into.into_wire] gives is of a decoder with no
    limits.  Of the same events, with the sizes, the policy and the limit
    that the ends had themselves: *)
Section Own.
Variables (pol : HFHpack.policy) (limit big : Z).
Theorem own_choices h w : WRun Free big h w -> forall L, (forall e, Behaves pol limit e (map shape h) (L e)) ->
  exists h' w', WRun pol limit h' w' /\ Forall (fun e => sized (choice_of e)) h' /\ map shape h' = map shape h /\
    w_u w' = w_u w /\ w_txt w' = w_txt w /\ w_put w' = w_put w /\ w_come w' = w_come w /\ w_got w' = w_got w /\ w_net w' = w_net w /\
    (forall e, w_out w' e = l_out (L e)) /\ forall e, w_in w' e = l_in (L e).
Proof.
  induction 1 as [|h w ev w1 R IH S]; intros L B.
  - assert (E : forall e, L e = Loc peer0 dec0 dec0) by (intros a; specialize (B a); inversion B as [E|? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? E|? ? ? E|? ? ? ? ? E]; try (symmetry in E; destruct (app_cons_not_nil _ _ _ E)); reflexivity).
    exists [], wst0. split; [constructor|]. split; [constructor|]. repeat (split; [reflexivity|]). split; intros e; rewrite (E e); reflexivity.
  - rewrite map_app in B. cbn [map] in B. destruct (behaves_last _ _ _ _ _ _ (B Client)) as (lc & Bc & Dc). destruct (behaves_last _ _ _ _ _ _ (B Server)) as (ls & Bs & Ds).
    set (L0 := fun e => match e with Client => lc | Server => ls end). assert (B0 : forall e, Behaves pol limit e (map shape h) (L0 e)) by (intros []; assumption). assert (D : forall e, Did pol limit e (shape ev) (L0 e) (L e)) by (intros []; assumption). clearbody L0. clear lc ls Bc Bs Dc Ds B.
    destruct (IH _ B0) as (h' & w' & R' & Sz & Es & Eu & Et & Ep & Ec & Eg & En & Eo & Ei). clear IH B0. destruct w' as [v1 v2 v3 v4 v5 v6 v7 v8]. cbn in Eu, Et, Ep, Ec, Eg, En, Eo, Ei. subst v1 v2 v3 v4 v5 v8. pose proof (records _ _ _ _ R) as K.
    assert (Quiet : forall e' w2, WStep pol limit (Wst (w_u w) (w_txt w) (w_put w) (w_come w) (w_got w) v6 v7 (w_net w)) e' w2 -> sized (choice_of e') -> shape e' = shape ev ->
      w_u w2 = w_u w1 -> w_txt w2 = w_txt w1 -> w_put w2 = w_put w1 -> w_come w2 = w_come w1 -> w_got w2 = w_got w1 -> w_net w2 = w_net w1 -> (forall e, w_out w2 e = l_out (L e)) -> (forall e, w_in w2 e = l_in (L e)) ->
      exists h' w', WRun pol limit h' w' /\ Forall (fun e => sized (choice_of e)) h' /\ map shape h' = map shape (h ++ [ev]) /\ w_u w' = w_u w1 /\ w_txt w' = w_txt w1 /\ w_put w' = w_put w1 /\ w_come w' = w_come w1 /\ w_got w' = w_got w1 /\ w_net w' = w_net w1 /\ (forall e, w_out w' e = l_out (L e)) /\ forall e, w_in w' e = l_in (L e)).
    { intros e' w2 S' Sz' Sh; intros. exists (h' ++ [e']), w2. split; [econstructor; eassumption|]. split; [apply Forall_app; auto|]. split; [rewrite !map_app, Es; cbn; now rewrite Sh|]. auto 12. }
    destruct S as [who p k x c u F U Sy|who m P M Le|who m P N M Le|who p k x c kept u N Le U Hy|who u St|who clean P N Q|who u St].
    + pose proof (D who) as D1. cbn [shape Did] in D1. rewrite is_end_same in D1. destruct D1 as (pc & k' & c' & q & Tx & F' & Sz' & U' & _ & EL).
      assert (EO : forall a, is_end a who = false -> L a = L0 a) by (intros a E; specialize (D a); cbn [shape Did] in D; replace (is_end who a) with false in D by (destruct who, a; cbn in *; congruence); exact D).
      destruct (same_piece _ _ p pc [] [] F F' ltac:(now rewrite Tx)) as [<- _]. rewrite <- Eo in U'.
      eapply (Quiet (WSay who (length (w_txt w who)) p k' x)); [eapply (WS_say _ _ (Wst _ _ _ _ _ _ _ _) who p k' x c' u); [exact F'|exact U'|exact Sy]|exact Sz'|reflexivity..| |]; intros a; cbn [w_out w_in].
      * unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; now rewrite EL|now rewrite (EO _ E)].
      * destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; now rewrite EL|now rewrite (EO _ E)].
    + eapply (Quiet (WWrite who m)); [apply WS_write; eassumption|discriminate|reflexivity..| |]; intros a; cbn; rewrite (D a : L a = L0 a); auto.
    + eapply (Quiet (WArrive who m)); [apply WS_arrive; eassumption|discriminate|reflexivity..| |]; intros a; cbn; rewrite (D a : L a = L0 a); auto.
    + pose proof (D who) as D1. cbn [shape Did] in D1. rewrite is_end_same in D1. destruct D1 as (pc & k' & c' & q & Tx & F' & Sz' & U' & _ & EL).
      assert (EO : forall a, is_end a who = false -> L a = L0 a) by (intros a E; specialize (D a); cbn [shape Did] in D; replace (is_end who a) with false in D by (destruct who, a; cbn in *; congruence); exact D).
      pose proof (proj1 (Forall_forall _ _) (kp_framed _ _ _ _ _ (K (other who))) _ (nth_error_In _ _ N)) as F.
      destruct (same_piece _ _ p pc [] [] F F' ltac:(now rewrite Tx)) as [<- _]. rewrite <- Ei in U'.
      eapply (Quiet (WRead who (w_got w who) p k' x kept)); [eapply (WS_read _ _ (Wst _ _ _ _ _ _ _ _) who p k' x c' kept u); [exact N|exact Le|exact U'|exact Hy]|exact Sz'|reflexivity..| |]; intros a; cbn [w_out w_in].
      * destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; now rewrite EL|now rewrite (EO _ E)].
      * unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; now rewrite EL|now rewrite (EO _ E)].
    + eapply (Quiet (WStop who)); [apply WS_stop; eassumption|discriminate|reflexivity..| |]; intros a; cbn; rewrite (D a : L a = if is_end who a then _ else L0 a); destruct (is_end who a); cbn; auto.
    + eapply (Quiet (WEnd who clean)); [apply WS_end; eassumption|discriminate|reflexivity..| |]; intros a; cbn; rewrite (D a : L a = L0 a); auto.
    + eapply (Quiet (WLeave who)); [apply WS_leave; eassumption|discriminate|reflexivity..| |]; intros a; cbn; rewrite (D a : L a = if is_end who a then _ else L0 a); destruct (is_end who a); cbn; auto.
Qed.
End Own.

Theorem exact_own pol limit t s : IRun t s -> (Both (fun _ => pol) (fun _ => limit) t <-> Wired pol limit t).
Proof.
  intros R. split; [|apply wired_both]. intros (L & B). destruct (into_run (fun _ => pol) (fun _ => limit) limit (fun _ => Z.le_refl _) _ _ _ R B) as (h & w & W & E).
  destruct (own_choices pol limit limit _ _ W L) as (h' & w' & W' & Sz & E' & _); [intros e; rewrite E; apply behaves_kept; exact (B e)|].
  exists h', w'. split; [exact W'|]. split; [exact Sz|]. rewrite E'. exact E.
Qed.

(** What a machine takes, one that has no limits takes. *)
Lemma sizes_top h : (forall e, Forall (fun r => snd (fst r) = Some HFXH2Into.top) (said_ e h) /\ Forall (fun r => snd (fst r) = Some HFXH2Into.top) (read_by e h)) -> Forall (fun e => sized (choice_of e)) h.
Proof.
  induction h as [|e h IH]; intros H; [constructor|]. constructor.
  - assert (T : forall k, k = Some HFXH2Into.top -> sized k) by (intros k -> n [= <-]; lia).
    destruct e as [w n p k x|w m|w m|w n p k x kept|w|w c|w]; try discriminate; destruct (H w) as [A B]; apply T; cbn in A, B; rewrite is_end_same in *; cbn in *; [now inversion A|now inversion B].
  - apply IH. intros a. destruct (H a) as [A B]. change (e :: h) with ([e] ++ h) in A, B. rewrite said_app in A. rewrite read_app in B. apply Forall_app in A, B. tauto.
Qed.
Lemma wide_max (limit : endpoint -> Z) : forall e, (limit e <= Z.max (limit Client) (limit Server))%Z.
Proof. intros []; lia. Qed.
Theorem both_wired pol limit t s : IRun t s -> Both pol limit t -> Wired Free (Z.max (limit Client) (limit Server)) t.
Proof.
  intros R (L & B). destruct (into_wire pol limit _ (wide_max limit) _ _ _ R B) as (h & w & M). exists h, w. split; [exact (ma_run _ _ _ _ _ _ M)|]. split; [exact (sizes_top _ (ma_sizes _ _ _ _ _ _ M))|exact (ma_same _ _ _ _ _ _ M)].
Qed.
Definition Conforming (t : list iev) : Prop := exists pol limit, Both pol limit t.
Definition OnWire (t : list iev) : Prop := exists pol limit, Wired pol limit t.
Theorem exact_any t s : IRun t s -> (Conforming t <-> OnWire t).
Proof.
  intros R. split; intros (pol & limit & H); [eexists _, _; exact (both_wired _ _ _ _ R H)|eexists _, _; exact (wired_both _ _ _ H)].
Qed.

(** ** FS32: the conditions *)
(** Nothing is asked for this direction. *)
Theorem wire_lines pol limit h w : WRun pol limit h w -> exists s, IRun (map shape h) s /\ Seen_ w s.
Proof.
  induction 1 as [|h w ev w' R (s & I & Se) S]; [exists ist0; split; [constructor|constructor; intros []; reflexivity]|]. pose proof (records _ _ _ _ R) as K. rewrite map_app. cbn [map]. destruct Se as [T1 T2 T3 T4 T5 T6 T7].
  destruct S as [who p k x c u F U Sy|who m P M L|who m P N M L|who p k x c kept u N L U Hy|who u St|who clean P N Q|who u St]; cbn [shape] in *.
  - destruct (says_back _ _ _ _ Sy) as (q & _ & Eq & Eo & P1 & P2). eexists. split; [econstructor; [exact I|apply IS_say; rewrite T5; exact (proj1 Sy)]|].
    constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto.
    + unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite whole_snoc, T1; reflexivity|apply T1].
    + rewrite T4. unfold at_end. destruct (is_end (other a) who) eqn:E; [apply is_end_eq in E as <-|reflexivity]. symmetry. apply start_more. exact (kp_few _ _ _ _ _ (K a)).
    + rewrite T5. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
    + rewrite T6. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
  - eexists. split; [econstructor; [exact I|apply IS_write; [rewrite T5; exact P|exact M|rewrite T1, T2; exact L]]|].
    constructor; intros a; cbn; auto. rewrite T2. unfold at_end. rewrite T2. reflexivity.
  - eexists. split; [econstructor; [exact I|apply IS_arrive; [rewrite T6; exact P|rewrite T7; exact N|exact M|rewrite T2, T3; exact L]]|].
    constructor; intros a; cbn; auto. rewrite T3. unfold at_end. rewrite T3. reflexivity.
  - destruct (hears_back _ _ _ _ _ Hy) as (q & _ & Eq & Eo & P1 & P2). destruct (frame_there (other who) _ _ _ N) as (F1 & F2 & _). eexists. split; [econstructor; [exact I|apply IS_read; [rewrite T6; exact (proj1 Hy)|rewrite T3, T4, <- F2; exact L|rewrite T1, T4; exact F1]]|].
    constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto.
    + unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite F2, T4; reflexivity|apply T4].
    + rewrite T5. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
    + rewrite T6. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
  - inversion St as [| | | | |w0 P E|]; subst. eexists. split; [econstructor; [exact I|apply IS_stop; rewrite T5; exact P]|].
    constructor; intros a; cbn; auto; unfold now_, at_end; destruct (is_end a who) eqn:E; auto; apply is_end_eq in E as ->; cbn; auto.
  - eexists. split; [econstructor; [exact I|apply IS_end; [rewrite T6; exact P|rewrite T7; exact N|rewrite T5, T3, T2; exact Q]]|].
    constructor; intros a; cbn; auto. unfold at_end. rewrite T7. reflexivity.
  - inversion St as [| | | | | |w0 P E]; subst. eexists. split; [econstructor; [exact I|apply IS_leave; right; rewrite T6; exact P]|].
    constructor; intros a; cbn; auto; unfold now_, at_end; destruct (is_end a who) eqn:E; auto; apply is_end_eq in E as ->; cbn; auto.
Qed.

(** [HFXH2FreeEx.skipped]: a server that does not decode a field block it
    drops.  Its connection is that of no [WRun]. *)
Theorem conform_needed : exists t s, IRun t s /\ forall pol limit, ~ Wired pol limit t.
Proof.
  destruct skipped as (s & R & _ & _ & _ & _ & _ & _ & N). exists misled, s. split; [exact R|]. intros pol limit W. destruct (wired_both _ _ _ W) as (L & B). exact (N (proj2 (behaves_conforms _ _ _ _ _ (B Server)))).
Qed.

(** The client applies, at its acknowledgement, a table size of 2^33, and
    uses 2^32 of it. *)
Definition ack_ := HFXH2Ex.frame_ 4 1 0 [].
Definition vast : option N := Some 8589934592%N.
Definition uses_ := HFXH2Ex.head_ 1 5 (map HFXH2Ex.o [63; 225; 255; 255; 255; 15] ++ HFXH2Ex.get_ ++ HFXH2Ex.auth (map HFXH2Ex.o [97])).
Definition piece_ (b : bytes) : piece := match HFXH2Ex.piece_from b with Some p => p | None => Piece (HFH2Envelope.Header 0 0 0 0) [] [] end.
Definition after_ack : dec := match understand Free (piece_ ack_) vast dec0 with Some (c, _) => c | None => dec0 end.
Definition after_top : dec := match understand Free (piece_ ack_) (Some HFXH2Into.top) dec0 with Some (c, _) => c | None => dec0 end.
Definition use_means : meaning := match understand Free (piece_ uses_) None after_ack with Some (_, x) => x | None => None end.
Definition vast_run : list wev := [WSay Client 0 (piece_ ack_) vast None; WSay Client 1 (piece_ uses_) None use_means].
Lemma ack_framed : framed HFXH2Ex.top (piece_ ack_). Proof. vm_compute. reflexivity. Qed.
Lemma uses_framed : framed HFXH2Ex.top (piece_ uses_). Proof. vm_compute. reflexivity. Qed.
Theorem size_needed : (exists w, WRun Free HFXH2Ex.top vast_run w) /\ ~ Conforming (map shape vast_run).
Proof.
  split.
  - assert (U1 : understand Free (piece_ ack_) vast dec0 = Some (after_ack, None)) by (vm_compute; reflexivity).
    assert (U2 : exists c, understand Free (piece_ uses_) None after_ack = Some (c, use_means)) by (eexists; vm_compute; reflexivity). destruct U2 as (c2 & U2).
    destruct (say1 ust0 Client 1 (match use_means with Some (_, y) => y | None => Rst end)) as [u|] eqn:Sy; [|vm_compute in Sy; discriminate Sy]. apply say1_step in Sy.
    assert (Em : exists y, use_means = Some (1, y)) by (eexists; vm_compute; reflexivity). destruct Em as (y & Em). rewrite Em in Sy.
    pose proof (WS_say Free HFXH2Ex.top wst0 Client (piece_ ack_) vast None after_ack ust0 ack_framed U1 (conj eq_refl eq_refl)) as S1.
    match type of S1 with WStep _ _ _ _ ?w => set (w1 := w) in S1 end.
    assert (Sa : Says (w_u w1) Client use_means u) by (rewrite Em; split; [reflexivity|exact Sy]).
    assert (U2' : understand Free (piece_ uses_) None (w_out w1 Client) = Some (c2, use_means)) by exact U2.
    pose proof (WS_say Free HFXH2Ex.top w1 Client (piece_ uses_) None use_means c2 u uses_framed U2' Sa) as S2.
    eexists. change vast_run with (([] ++ [WSay Client 0 (piece_ ack_) vast None]) ++ [WSay Client (length (w_txt w1 Client)) (piece_ uses_) None use_means]).
    exact (WR_step _ _ _ _ _ _ (WR_step _ _ _ _ _ _ (WR_here _ _) S1) S2).
  - intros (pol & limit & L & B). specialize (B Client). change (map shape vast_run) with (([] ++ [ISay Client (pc_text (piece_ ack_)) None]) ++ [ISay Client (pc_text (piece_ uses_)) use_means]) in B.
    apply behaves_last in B as (l1 & B & D2). apply behaves_last in B as (l0 & B & D1). inversion B as [E|? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? E|? ? ? E|? ? ? ? ? E]; try (destruct (app_cons_not_nil _ _ _ (eq_sym E))). subst l0. clear B.
    destruct D1 as (p1 & k1 & c1 & q1 & T1 & F1 & Z1 & U1 & _ & ->). destruct D2 as (p2 & k2 & c2 & q2 & T2 & F2 & Z2 & U2 & _ & _). cbn [l_out] in *.
    destruct (same_piece _ _ _ _ [] [] ack_framed F1 ltac:(now rewrite T1)) as [<- _]. destruct (same_piece _ _ _ _ [] [] uses_framed F2 ltac:(now rewrite T2)) as [<- _].
    assert (L0 : Looser HFXH2Into.top (fst dec0) (fst dec0) /\ snd dec0 = snd dec0) by (split; [apply looser_start; unfold HFXH2Into.top; lia|reflexivity]).
    destruct (looser_dec _ _ _ _ _ _ _ L0 Z1 U1) as (d1 & V1 & L1). assert (V1' : understand Free (piece_ ack_) (Some HFXH2Into.top) dec0 = Some (after_top, None)) by (vm_compute; reflexivity). rewrite V1' in V1. injection V1 as <-.
    destruct (looser_dec _ _ _ _ _ _ _ L1 Z2 U2) as (d2 & V2 & _). vm_compute in V2. discriminate V2.
Qed.

(** An end that refuses is within its rights; [WRun] has no such event. *)
Theorem refusal_needed : exists t s, IRun t s /\ Conforming t /\ forall pol limit h w, WRun pol limit h w -> map shape h <> t.
Proof.
  exists ([] ++ [IRefuse Server TooMuch]). eexists. split; [econstructor; [constructor|constructor; reflexivity]|]. split.
  - exists (fun _ => Free), (fun _ => HFXH2Ex.top), (fun _ => Loc peer0 dec0 dec0). intros e. apply Be_else; [constructor|reflexivity].
  - intros pol limit h w _ E. pose proof (shape_kept h) as K. rewrite E in K. discriminate K.
Qed.

Lemma conforming_kept t : Conforming (filter no_refusal t) <-> Conforming t.
Proof. unfold Conforming, Both. split; intros (pol & limit & L & B); exists pol, limit, L; intros e; now apply behaves_kept. Qed.
Lemma conforming_consistent t s : IRun t s -> Conforming t -> forall who, Consistent who t.
Proof. intros R (pol & limit & L & B) who. apply (consistent _ _ _ R); [exact (proj1 (behaves_conforms _ _ _ _ _ (B (other who))))|exact (proj2 (behaves_conforms _ _ _ _ _ (B who)))]. Qed.
