(** * DA07-DA09 (file DACompare): the alternative definitions against SD v1.0

    SD v1.0 on one hop: [HopSI H /\ Exclusive (hr H)], the negation of
    [SDAudit.BoundaryViolation].  For each alternative of [DADefs], both
    directions are proved or refuted separately, and where a premise on
    the sends is needed, its exact form is given: a sufficiency theorem
    and a necessity theorem (a hop on the same sends where the premise
    fails and the two definitions disagree).

    DA07, comparison:
    - [srcauth_si]: [SrcAuth] is [HopSI]; [si_halves], [halves_not_si]:
      its two halves are weaker (a receive that straddles two sends).
    - [dtoken_iff]: [DToken] is [HopSI /\ Exclusive], no premise.
    - [nobv_dauth], [dauth_nobv], [dauth_needs_cover]: [DAuth] follows
      from SD; the converse holds exactly when sends on one start point are
      covered pairwise ([PairCover]).
    - [nobv_dunit], [dunit_excl], [maxat_iff], [dunit_iff]: [DUnit] follows
      from SD and gives [Exclusive] with no premise; it gives [HopSI]
      exactly when each start point has a send covering all sends on it
      ([MaxAt]).
    - [matched_si], [nobv_matched], [matched_excl], [matched_needs_inj]:
      [Matched] lies between; the converse needs distinct sends (as list
      positions) to have distinct start points ([AnchorInj]).
    - [nobv_resource], [resource_needs_disjoint], [resource_excl],
      [resource_not_si]: [ResourceSafe] follows from SD exactly when sends
      sharing a unit share their start ([WDisjoint]); it gives [Exclusive]
      when receives contain their start ([AnchorIn]); it never gives
      [HopSI], even with every premise above.

    DA08, the premises: [inj_wa], [wa_maxat], [maxat_cover] ([AnchorInj]
    -> [WellAnchored] -> [MaxAt] -> [PairCover]), and the first two
    strict ([wa_not_inj]: a send listed twice; [maxat_not_wa]).
    [h1_premises]: well-formed HTTP/1.1 hops meet [AnchorInj],
    [WDisjoint], [AnchorIn], so there every alternative but
    [ResourceSafe] coincides with SD ([h1_coincide]).

    DA09, separating examples: [h1_resource_misses]: a well-formed
    HTTP/1.1 hop with a K3 [MsgViolation] (a receive straddling two
    requests) that is [ResourceSafe].  [chain_dtoken]: on a finite chain
    [DToken] at every hop is [SDCore.ChainBoundary]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDControls SDAudit SDConsolidate SDCore DADefs.
Import ListNotations.

Section Cmp.
  Variable U : Type.

  Lemma auth_owns (s : wmsg U) r : Authorises s r <-> Owns r s.
  Proof. unfold Authorises, StartsAt, Within, Owns. split; intros [A B]; split; auto. Qed.

  (** ** DA07: source authenticity *)
  Theorem srcauth_si (H : hop U) : SrcAuth H <-> HopSI H.
  Proof.
    split; intros S r I; destruct (S r I) as (s & Is & A); exists s; split; auto; apply auth_owns; exact A.
  Qed.

  Theorem si_halves (H : hop U) : HopSI H -> StartAuth H /\ UnitAuth H.
  Proof.
    intros S. split.
    - intros r I. destruct (S r I) as (s & Is & [A _]). exists s. split; [exact Is|]. symmetry. exact A.
    - intros r u I F. destruct (S r I) as (s & Is & [_ W]). exists s. auto.
  Qed.

  (** ** DA07: token uniqueness *)
  Theorem dtoken_iff (H : hop U) : DToken H <-> HopSI H /\ Exclusive (hr H).
  Proof.
    split.
    - intros (S & T). split; [apply srcauth_si, S|]. intros j k a b Ej Ek E.
      destruct (S a (nth_error_In _ _ Ej)) as (s & Is & [A _]).
      apply (T s j k a b Is Ej Ek A). unfold StartsAt in *. congruence.
    - intros (S & X). split; [apply srcauth_si, S|]. intros s j k a b _ Ej Ek A B.
      apply (X j k a b Ej Ek). unfold StartsAt in *. congruence.
  Qed.

  Corollary dtoken_bv (H : hop U) : BoundaryViolation H -> ~ DToken H.
  Proof. intros [N|N] D; apply N; apply dtoken_iff in D; tauto. Qed.

  (** ** DA07: authorisation uniqueness *)
  Theorem nobv_dauth (H : hop U) : HopSI H -> Exclusive (hr H) -> DAuth H.
  Proof.
    intros S X. split; [apply srcauth_si, S|]. intros s j k a b _ Ej Ek [A _] [B _].
    apply (X j k a b Ej Ek). unfold StartsAt in *. congruence.
  Qed.

  Theorem dauth_nobv (H : hop U) : PairCover (hw H) -> DAuth H -> HopSI H /\ Exclusive (hr H).
  Proof.
    intros PC (S & AU). split; [apply srcauth_si, S|]. intros j k a b Ej Ek E.
    destruct (S a (nth_error_In _ _ Ej)) as (s & Is & [A Wa]).
    destruct (S b (nth_error_In _ _ Ek)) as (s' & Is' & [B Wb]).
    unfold StartsAt in A, B.
    destruct (PC s s' Is Is' ltac:(congruence)) as (t & It & At & Ct & Ct').
    apply (AU t j k a b It Ej Ek); split; unfold StartsAt, Within in *; [congruence|auto|congruence|auto].
  Qed.

  Theorem dauth_needs_cover (S : list (wmsg U)) s s' : In s S -> In s' S -> w_anchor _ s = w_anchor _ s' ->
    (forall t, In t S -> w_anchor _ t = w_anchor _ s -> (forall u, w_foot _ s u -> w_foot _ t u) ->
       (forall u, w_foot _ s' u -> w_foot _ t u) -> False) ->
    DAuth (Hop S [RM (w_anchor _ s) (w_foot _ s); RM (w_anchor _ s') (w_foot _ s')]) /\
    ~ Exclusive (hr (Hop S [RM (w_anchor _ s) (w_foot _ s); RM (w_anchor _ s') (w_foot _ s')])).
  Proof.
    intros Is Is' E NC. split; [split|].
    - intros r [<-|[<-|[]]]; [exists s|exists s']; unfold Authorises, StartsAt, Within; repeat split; auto.
    - intros t j k a b It Ej Ek [A Wa] [B Wb].
      destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try reflexivity; try (destruct j; discriminate);
        try (destruct k; discriminate); injection Ej as <-; injection Ek as <-; cbn in *; unfold StartsAt in *; cbn in *;
        exfalso; apply (NC t It); auto; congruence.
    - intros X. pose proof (X 0 1 _ _ eq_refl eq_refl E). discriminate.
  Qed.

  (** ** DA07: per-unit authorisation *)
  Theorem nobv_dunit (H : hop U) : HopSI H -> Exclusive (hr H) -> DUnit H.
  Proof.
    intros S X. destruct (si_halves H S) as (SA & _). split; [exact SA|]. split.
    - intros r u I F. destruct (S r I) as (s & Is & [A W]). exists s. split; [exact Is|]. split; [symmetry; exact A|auto].
    - intros s j k a b _ Ej Ek A B. apply (X j k a b Ej Ek). unfold StartsAt in *. congruence.
  Qed.

  Theorem dunit_excl (H : hop U) : DUnit H -> Exclusive (hr H).
  Proof.
    intros (SA & _ & T) j k a b Ej Ek E. destruct (SA a (nth_error_In _ _ Ej)) as (s & Is & A).
    apply (T s j k a b Is Ej Ek A). unfold StartsAt in *. congruence.
  Qed.

  Theorem maxat_sufficient (H : hop U) : MaxAt (hw H) -> StartAuth H -> PerUnit H -> SrcAuth H.
  Proof.
    intros M SA PU r I. destruct (SA r I) as (s & Is & A). destruct (M s Is) as (t & It & At & C).
    exists t. split; [exact It|]. split; [unfold StartsAt in *; congruence|].
    intros u F. destruct (PU r u I F) as (s' & Is' & A' & F'). apply (C s' u Is'); [unfold StartsAt in *; congruence|exact F'].
  Qed.

  Theorem maxat_iff (S : list (wmsg U)) :
    (forall R, StartAuth (Hop S R) -> PerUnit (Hop S R) -> SrcAuth (Hop S R)) <-> MaxAt S.
  Proof.
    split; [|intros M R; exact (maxat_sufficient (Hop S R) M)].
    intros All s Is.
    set (r := RM (w_anchor _ s) (fun u => exists s', In s' S /\ w_anchor _ s' = w_anchor _ s /\ w_foot _ s' u)).
    assert (SR : SrcAuth (Hop S [r])).
    { apply All.
      - intros r' [<-|[]]. exists s. split; [exact Is|reflexivity].
      - intros r' u [<-|[]] (s' & Is' & A & F). exists s'. auto. }
    destruct (SR r (or_introl eq_refl)) as (t & It & [At Wt]). exists t. split; [exact It|]. split; [exact At|].
    intros s' u Is' A F. apply Wt. exists s'. auto.
  Qed.

  Corollary dunit_iff (H : hop U) : MaxAt (hw H) -> (DUnit H <-> HopSI H /\ Exclusive (hr H)).
  Proof.
    intros M. split; [|intros (S & X); exact (nobv_dunit H S X)].
    intros D. split; [|exact (dunit_excl H D)]. destruct D as (SA & PU & _). apply srcauth_si.
    exact (maxat_sufficient H M SA PU).
  Qed.

  (** ** DA07: event matching *)
  Theorem matched_si (H : hop U) : Matched H -> HopSI H.
  Proof.
    intros (m & Mt & _). apply srcauth_si. intros r I. destruct (In_nth_error _ _ I) as (j & Ej).
    destruct (Mt j r Ej) as (s & Es & A). exists s. split; [exact (nth_error_In _ _ Es)|exact A].
  Qed.

  Lemma choose (S : list (wmsg U)) (R : list (rmsg U)) :
    (forall r, In r R -> exists i s, nth_error S i = Some s /\ Authorises s r) ->
    exists l, forall j a, nth_error R j = Some a -> exists s, nth_error S (nth j l 0) = Some s /\ Authorises s a.
  Proof.
    induction R as [|r R IH]; intros C; [exists []; intros j a E; destruct j; discriminate|].
    destruct (C r (or_introl eq_refl)) as (i & s & Es & A).
    destruct IH as (l & Hl); [intros r' I; apply C; right; exact I|].
    exists (i :: l). intros [|j] a E; cbn in E |- *; [injection E as <-; eauto|exact (Hl j a E)].
  Qed.

  Theorem nobv_matched (H : hop U) : HopSI H -> Exclusive (hr H) -> Matched H.
  Proof.
    intros S X. destruct (choose (hw H) (hr H)) as (l & Hl).
    { intros r I. destruct (S r I) as (s & Is & O). destruct (In_nth_error _ _ Is) as (i & Ei).
      exists i, s. split; [exact Ei|apply auth_owns, O]. }
    exists (fun j => nth j l 0). split; [exact Hl|]. intros j k Lj Lk E.
    destruct (nth_error (hr H) j) as [a|] eqn:Ej; [|apply nth_error_None in Ej; lia].
    destruct (nth_error (hr H) k) as [b|] eqn:Ek; [|apply nth_error_None in Ek; lia].
    destruct (Hl j a Ej) as (s & Es & [A _]). destruct (Hl k b Ek) as (s' & Es' & [B _]).
    rewrite E in Es. rewrite Es in Es'. injection Es' as <-.
    apply (X j k a b Ej Ek). unfold StartsAt in *. congruence.
  Qed.

  Theorem matched_excl (H : hop U) : AnchorInj (hw H) -> Matched H -> Exclusive (hr H).
  Proof.
    intros AI (m & Mt & Mi) j k a b Ej Ek E.
    destruct (Mt j a Ej) as (s & Es & [A _]). destruct (Mt k b Ek) as (s' & Es' & [B _]).
    apply Mi; [apply nth_error_Some; congruence|apply nth_error_Some; congruence|].
    apply (AI _ _ s s' Es Es'). unfold StartsAt in *. congruence.
  Qed.

  Theorem matched_needs_inj (S : list (wmsg U)) i i' s s' :
    nth_error S i = Some s -> nth_error S i' = Some s' -> w_anchor _ s = w_anchor _ s' -> i <> i' ->
    Matched (Hop S [RM (w_anchor _ s) (w_foot _ s); RM (w_anchor _ s') (w_foot _ s')]) /\
    ~ Exclusive (hr (Hop S [RM (w_anchor _ s) (w_foot _ s); RM (w_anchor _ s') (w_foot _ s')])).
  Proof.
    intros Es Es' E N. split.
    - exists (fun j => match j with 0 => i | _ => i' end). split.
      + intros [|[|j]] a Ea; cbn in Ea; [injection Ea as <-; exists s|injection Ea as <-; exists s'|destruct j; discriminate];
          (split; [assumption|split; [reflexivity|intros u F; exact F]]).
      + intros [|[|j]] [|[|k]] Lj Lk M; cbn in Lj, Lk, M; try lia; congruence.
    - intros X. pose proof (X 0 1 _ _ eq_refl eq_refl E). discriminate.
  Qed.

  (** ** DA07: resource consumption *)
  Theorem nobv_resource (H : hop U) : WDisjoint (hw H) -> HopSI H -> Exclusive (hr H) -> ResourceSafe H.
  Proof.
    intros WD S X. destruct (si_halves H S) as (SA & UA). split; [exact SA|]. split; [exact UA|].
    intros j k a b u Ej Ek Fa Fb.
    destruct (S a (nth_error_In _ _ Ej)) as (s & Is & [A Wa]). destruct (S b (nth_error_In _ _ Ek)) as (s' & Is' & [B Wb]).
    pose proof (WD s s' u Is Is' (Wa u Fa) (Wb u Fb)) as E. apply (X j k a b Ej Ek). congruence.
  Qed.

  Theorem resource_needs_disjoint (S : list (wmsg U)) s s' u :
    In s S -> In s' S -> w_foot _ s u -> w_foot _ s' u -> w_anchor _ s <> w_anchor _ s' ->
    let H := Hop S [RM (w_anchor _ s) (fun x => x = u); RM (w_anchor _ s') (fun x => x = u)] in
    HopSI H /\ Exclusive (hr H) /\ ~ UnitLinear H.
  Proof.
    intros Is Is' F F' N H. split; [|split].
    - intros r [<-|[<-|[]]]; [exists s|exists s']; (split; [assumption|split; [reflexivity|intros x ->; assumption]]).
    - intros j k a b Ej Ek E. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try reflexivity;
        try (destruct j; discriminate); try (destruct k; discriminate); injection Ej as <-; injection Ek as <-;
        cbn in E; exfalso; apply N; congruence.
    - intros L. pose proof (L 0 1 _ _ u eq_refl eq_refl eq_refl eq_refl). discriminate.
  Qed.

  Theorem resource_excl (H : hop U) : AnchorIn (hr H) -> ResourceSafe H -> Exclusive (hr H).
  Proof.
    intros AIn (_ & _ & L) j k a b Ej Ek E. apply (L j k a b (r_anchor _ a) Ej Ek).
    - exact (AIn a (nth_error_In _ _ Ej)).
    - rewrite E. exact (AIn b (nth_error_In _ _ Ek)).
  Qed.

  (** ** DA08: the premises *)
  Theorem inj_wa (S : list (wmsg U)) : AnchorInj S -> WellAnchored _ S.
  Proof.
    intros AI w w' I I' E. destruct (In_nth_error _ _ I) as (i & Ei). destruct (In_nth_error _ _ I') as (i' & Ei').
    pose proof (AI i i' w w' Ei Ei' E) as <-. congruence.
  Qed.

  Theorem wa_maxat (S : list (wmsg U)) : WellAnchored _ S -> MaxAt S.
  Proof.
    intros WA s Is. exists s. split; [exact Is|]. split; [reflexivity|].
    intros s' u Is' E F. rewrite (WA s' s Is' Is E) in F. exact F.
  Qed.

  Theorem maxat_cover (S : list (wmsg U)) : MaxAt S -> PairCover S.
  Proof.
    intros M s s' Is Is' E. destruct (M s Is) as (t & It & At & C). exists t. split; [exact It|]. split; [exact At|].
    split; intros u F; [apply (C s u Is eq_refl F)|apply (C s' u Is' (eq_sym E) F)].
  Qed.

  Corollary wa_coincide (H : hop U) : WellAnchored _ (hw H) ->
    (DAuth H <-> HopSI H /\ Exclusive (hr H)) /\ (DUnit H <-> HopSI H /\ Exclusive (hr H)).
  Proof.
    intros WA. pose proof (wa_maxat _ WA) as M. split; [|exact (dunit_iff H M)].
    split; [exact (dauth_nobv H (maxat_cover _ M))|intros (S & X); exact (nobv_dauth H S X)].
  Qed.

  Corollary inj_coincide (H : hop U) : AnchorInj (hw H) -> (Matched H <-> HopSI H /\ Exclusive (hr H)).
  Proof.
    intros AI. split; [intros M; split; [exact (matched_si H M)|exact (matched_excl H AI M)]|].
    intros (S & X). exact (nobv_matched H S X).
  Qed.
End Cmp.

(** ** DA07, DA08: examples on units [nat] *)
Definition fu2 (u : nat) : Prop := u = 0 \/ u = 1.

Theorem halves_not_si : StartAuth (Hop (hw Hna) [RM 0 fu2]) /\ UnitAuth (Hop (hw Hna) [RM 0 fu2]) /\ ~ HopSI (Hop (hw Hna) [RM 0 fu2]).
Proof.
  split; [|split].
  - intros r [<-|[]]. exists (WM 0 0 (fu 0)). split; [left; reflexivity|reflexivity].
  - intros r u [<-|[]] [->| ->]; [exists (WM 0 0 (fu 0))|exists (WM 1 1 (fu 1))]; cbn; split; auto; reflexivity.
  - intros S. destruct (S (RM 0 fu2) (or_introl eq_refl)) as (w & [<-|[<-|[]]] & [A F]); cbn in A; [|discriminate A].
    specialize (F 1 (or_intror eq_refl)). cbn in F. unfold fu in F. discriminate F.
Qed.

Theorem resource_not_si :
  let H := Hop (hw Hna) [RM 0 fu2] in
  AnchorInj (hw H) /\ WellAnchored _ (hw H) /\ WDisjoint (hw H) /\ AnchorIn (hr H) /\
  ResourceSafe H /\ Exclusive (hr H) /\ ~ HopSI H.
Proof.
  intros H. destruct halves_not_si as (SA & UA & N).
  assert (AI : AnchorInj (hw H)).
  { intros [|[|i]] [|[|i']] s s' E E' A; cbn in E, E'; try reflexivity; try (destruct i; discriminate);
      try (destruct i'; discriminate); injection E as <-; injection E' as <-; discriminate A. }
  split; [exact AI|]. split; [exact (inj_wa _ _ AI)|]. split.
  { intros s s' u [<-|[<-|[]]] [<-|[<-|[]]] F F'; cbn in *; unfold fu in *; congruence. }
  split; [intros r [<-|[]]; left; reflexivity|].
  assert (L : UnitLinear H) by (intros [|j] [|k] a b u Ej Ek _ _; cbn in Ej, Ek; try reflexivity;
                                 try (destruct j; discriminate); destruct k; discriminate).
  split; [split; [exact SA|split; [exact UA|exact L]]|]. split; [|exact N].
  intros [|j] [|k] a b Ej Ek _; cbn in Ej, Ek; try reflexivity; try (destruct j; discriminate); destruct k; discriminate.
Qed.

Theorem wa_not_inj : WellAnchored _ [WM 0 0 (fu 0); WM 0 0 (fu 0)] /\ ~ AnchorInj [WM 0 0 (fu 0); WM 0 0 (fu 0)].
Proof.
  split; [intros w w' [<-|[<-|[]]] [<-|[<-|[]]] _; reflexivity|].
  intros AI. pose proof (AI 0 1 _ _ eq_refl eq_refl eq_refl). discriminate.
Qed.

Theorem matched_wa_insufficient :
  let S := [WM 0 0 (fu 0); WM 0 0 (fu 0)] in
  WellAnchored _ S /\ Matched (Hop S [RM 0 (fu 0); RM 0 (fu 0)]) /\ ~ Exclusive [RM 0 (fu 0); RM 0 (fu 0)].
Proof.
  intros S. split; [exact (proj1 wa_not_inj)|].
  exact (matched_needs_inj _ S 0 1 (WM 0 0 (fu 0)) (WM 0 0 (fu 0)) eq_refl eq_refl eq_refl ltac:(lia)).
Qed.

Theorem maxat_not_wa : MaxAt [WM 0 0 (fu 0); WM 1 0 (fu 0)] /\ ~ WellAnchored _ [WM 0 0 (fu 0); WM 1 0 (fu 0)].
Proof.
  split.
  - intros s Is. exists (WM 0 0 (fu 0)). split; [left; reflexivity|]. split; [destruct Is as [<-|[<-|[]]]; reflexivity|].
    intros s' u [<-|[<-|[]]] _ F; exact F.
  - intros WA. pose proof (WA (WM 0 0 (fu 0)) (WM 1 0 (fu 0)) ltac:(left; reflexivity) ltac:(right; left; reflexivity) eq_refl).
    discriminate.
Qed.

Theorem auth_needs_cover_ex :
  let S := [WM 0 0 (fu 0); WM 1 0 (fu 1)] in
  DAuth (Hop S [RM 0 (fu 0); RM 0 (fu 1)]) /\ ~ Exclusive [RM 0 (fu 0); RM 0 (fu 1)] /\ HopSI (Hop S [RM 0 (fu 0); RM 0 (fu 1)]).
Proof.
  intros S. destruct (dauth_needs_cover _ S (WM 0 0 (fu 0)) (WM 1 0 (fu 1)) ltac:(left; reflexivity) ltac:(right; left; reflexivity)
                       eq_refl) as (D & N).
  - intros t [<-|[<-|[]]] _ C C'; cbn in C, C'; unfold fu in C, C';
      [specialize (C' 1 eq_refl)|specialize (C 0 eq_refl)]; discriminate.
  - split; [exact D|]. split; [exact N|]. apply srcauth_si. exact (proj1 D).
Qed.

(** ** DA08: well-formed HTTP/1.1 hops meet the premises *)
Lemma h1_w_nth cs i s : nth_error (h1_w cs) i = Some s -> i < length cs /\ s = WM i (prev cs i) (iv (prev cs i) (nth i cs 0)).
Proof.
  unfold h1_w. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec i (length cs)); [|discriminate].
  intros E. injection E as <-. auto.
Qed.

Theorem h1_premises cs ce me gs : Incr cs -> DWF ce me gs ->
  AnchorInj (h1_w cs) /\ WDisjoint (h1_w cs) /\ AnchorIn (h1_r ce me).
Proof.
  intros I D. split; [|split].
  - intros i i' s s' E E' A. apply h1_w_nth in E as (L & ->). apply h1_w_nth in E' as (L' & ->). cbn in A.
    destruct (lt_eq_lt_dec i i') as [[H|H]|H]; [|exact H|];
      [pose proof (prev_lt cs i i' I H L')|pose proof (prev_lt cs i' i I H L)]; lia.
  - intros s s' u Is Is' F F'. destruct (In_nth_error _ _ Is) as (i & Ei). destruct (In_nth_error _ _ Is') as (i' & Ei').
    apply h1_w_nth in Ei as (L & ->). apply h1_w_nth in Ei' as (L' & ->). cbn in *. unfold iv in F, F'.
    destruct (lt_eq_lt_dec i i') as [[H|H]|H]; [| subst; reflexivity|]; exfalso.
    + assert (P : nth i cs 0 <= prev cs i') by
        (destruct (Nat.eq_dec (S i) i') as [<-|N]; [cbn; lia|pose proof (prev_lt cs (S i) i' I ltac:(lia) L'); cbn in *; lia]).
      lia.
    + assert (P : nth i' cs 0 <= prev cs i) by
        (destruct (Nat.eq_dec (S i') i) as [<-|N]; [cbn; lia|pose proof (prev_lt cs (S i') i I ltac:(lia) L); cbn in *; lia]).
      lia.
  - intros r Ir. destruct (In_nth_error _ _ Ir) as (j & Ej). destruct (h1_r_nth _ _ _ _ Ej) as (Lj & A).
    unfold h1_r in Ej. rewrite nth_error_map, nth_error_seq in Ej. destruct (Nat.ltb_spec j (length me)); [|discriminate].
    injection Ej as <-. cbn. destruct D as (_ & _ & D). destruct (D j Lj) as (D1 & D2 & _). unfold iv. lia.
Qed.

Theorem h1_coincide cs hs ce me gs : UWF cs hs -> DWF ce me gs ->
  let H := Hop (h1_w cs) (h1_r ce me) in
  (DToken H <-> HopSI H /\ Exclusive (hr H)) /\ (DAuth H <-> HopSI H /\ Exclusive (hr H)) /\
  (DUnit H <-> HopSI H /\ Exclusive (hr H)) /\ (Matched H <-> HopSI H /\ Exclusive (hr H)) /\
  (HopSI H /\ Exclusive (hr H) -> ResourceSafe H) /\ (ResourceSafe H -> Exclusive (hr H)).
Proof.
  intros U D H. destruct U as (I & _). destruct (h1_premises cs ce me gs I D) as (AI & WD & AIn).
  destruct (wa_coincide _ H (inj_wa _ _ AI)) as (C1 & C2).
  split; [apply dtoken_iff|]. split; [exact C1|]. split; [exact C2|]. split; [exact (inj_coincide _ H AI)|].
  split; [intros (S & X); exact (nobv_resource _ H WD S X)|exact (resource_excl _ H AIn)].
Qed.

(** ** DA09: a well-formed HTTP/1.1 smuggling that the resource view accepts *)
Theorem h1_resource_misses :
  let cs := [5; 9] in let hs := [3; 7] in let ce := [7] in let me := [7] in let gs := [3] in
  UWF cs hs /\ DWF ce me gs /\ InRange cs me /\ MsgViolation cs ce me /\ ResourceSafe (Hop (h1_w cs) (h1_r ce me)).
Proof.
  intros cs hs ce me gs.
  assert (U : UWF cs hs).
  { split; [intros j L; destruct j as [|[|j]]; cbn in *; lia|]. split; [reflexivity|].
    intros i L. destruct i as [|[|i]]; cbn in *; lia. }
  assert (D : DWF ce me gs).
  { split; [reflexivity|]. split; [reflexivity|]. intros j L. destruct j as [|j]; cbn in *; [unfold ms; cbn; lia|lia]. }
  assert (R : InRange cs me) by (intros j L; destruct j as [|j]; cbn in *; lia).
  split; [exact U|]. split; [exact D|]. split; [exact R|]. split.
  - apply (h1_msg_boundary cs hs ce me gs U D R). left. intros S.
    destruct (S (RM 0 (iv 0 7)) (or_introl eq_refl)) as (w & Iw & [A F]).
    destruct Iw as [<-|[<-|[]]]; cbn in A; [|discriminate A].
    assert (X : iv 0 7 6) by (unfold iv; lia). specialize (F 6 X). cbn in F. unfold iv in F. lia.
  - split; [|split].
    + intros r [<-|[]]. exists (WM 0 0 (iv 0 5)). split; [left; reflexivity|reflexivity].
    + intros r u [<-|[]] F. cbn in F. unfold iv in F. destruct (Nat.ltb_spec u 5).
      * exists (WM 0 0 (iv 0 5)). split; [left; reflexivity|cbn; unfold iv; lia].
      * exists (WM 1 5 (iv 5 9)). split; [right; left; reflexivity|cbn; unfold iv; lia].
    + intros [|j] [|k] a b u Ej Ek _ _; cbn in Ej, Ek; try reflexivity; try (destruct j; discriminate); destruct k; discriminate.
Qed.

(** ** Chain level *)
Theorem chain_dtoken {U : nat -> Type} (H : forall k, hop (U k)) n :
  (forall k, k <= n -> DToken (H k)) <-> ChainBoundary H n.
Proof. split; intros A k Lk; apply dtoken_iff, A, Lk. Qed.
