(** * SD173-SD174 (file SDCore): request smuggling on a finite chain, and the full lifecycle

    SD173, any finite chain [H 0 ... H n] (each hop over its own carrier):
    - [ChainSmuggling H n]: some hop [k <= n] has a [BoundaryViolation];
      [ChainBoundary H n]: every hop has [HopSI] and [Exclusive].
    - [boundary_no_smuggling], [no_smuggling_iff], [smuggling_S],
      [smuggling_mono]: the definition is the existential over hops, it
      grows with the chain and splits at the last hop.
    - [h1_smuggling_chain]: on a chain of well-formed HTTP/1.1 hops it is
      the existence of a hop with the frozen K3 [MsgViolation].
    - [boundary_strong_premises]: [ChainBoundary] with well-anchored
      middle writes gives the boundary premises of
      [SDTransStrong.chain_e2e_strong]; [strong_premises_first_hop]: the
      converse fails, those premises leave hop 0 free to be non-exclusive.
    - [ci3_no_smuggling]: [SDChainInt.ChainIntegrity3] excludes
      [ChainSmuggling] on its three hops.

    SD174, [ChainLife3]: the lifecycle part of [SDTransJointH.E2E3]
    ([GlobalCoherence], [LifeSafe] of both shared streams, each structural
    commit owned and once, each final commit after its source commit with
    a [Back] path).  [ChainIntegrityFull] := [ChainIntegrity3 /\ ChainLife3].
    [ci3_not_life]: [ChainIntegrity3] does not give [ChainLife3];
    [life_not_ci3]: [ChainLife3] does not give [ChainIntegrity3];
    [full_nonvacuous]: both on one abstract chain.  The joint runs:
    [SDCoreJoint]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SDGeneric SDGenericH1 SDTrans SDTransMulti SDTransStrong SDTransJoint SDTransJointH
  SDSemPolicy SDSyntax SDControls SDAudit SDConsolidate SDChainInt.
Import ListNotations.

(** ** SD173 *)
Section Chain.
  Variable U : nat -> Type.
  Variable H : forall k, hop (U k).

  Definition ChainBoundary (n : nat) : Prop := forall k, k <= n -> HopSI (H k) /\ Exclusive (hr (H k)).
  Definition ChainSmuggling (n : nat) : Prop := exists k, k <= n /\ BoundaryViolation (H k).

  Theorem boundary_no_smuggling n : ChainBoundary n -> ~ ChainSmuggling n.
  Proof. intros B (k & Lk & [V|V]); apply V, (B k Lk). Qed.

  Theorem no_smuggling_iff n : ~ ChainSmuggling n <-> forall k, k <= n -> ~ BoundaryViolation (H k).
  Proof. split; [intros N k Lk V; exact (N (ex_intro _ k (conj Lk V)))|intros A (k & Lk & V); exact (A k Lk V)]. Qed.

  Theorem smuggling_S n : ChainSmuggling (S n) <-> ChainSmuggling n \/ BoundaryViolation (H (S n)).
  Proof.
    split.
    - intros (k & Lk & V). destruct (le_lt_eq_dec k (S n) Lk) as [L|E]; [left; exists k; split; [lia|exact V]|subst k; right; exact V].
    - intros [(k & Lk & V)|V]; [exists k; split; [lia|exact V]|exists (S n); auto].
  Qed.

  Theorem smuggling_mono n m : n <= m -> ChainSmuggling n -> ChainSmuggling m.
  Proof. intros L (k & Lk & V). exists k. split; [lia|exact V]. Qed.

  Theorem boundary_anti n m : n <= m -> ChainBoundary m -> ChainBoundary n.
  Proof. intros L B k Lk. apply B. lia. Qed.
End Chain.

Arguments ChainBoundary {U}. Arguments ChainSmuggling {U}.

Theorem h1_smuggling_chain (cs hs ce me gs : nat -> list nat) n :
  (forall k, k <= n -> UWF (cs k) (hs k) /\ DWF (ce k) (me k) (gs k) /\ InRange (cs k) (me k)) ->
  (ChainSmuggling (fun k => Hop (h1_w (cs k)) (h1_r (ce k) (me k))) n <-> exists k, k <= n /\ MsgViolation (cs k) (ce k) (me k)).
Proof.
  intros W. split.
  - intros (k & Lk & V). destruct (W k Lk) as (U & D & R). exists k. split; [exact Lk|].
    apply (h1_msg_boundary _ _ _ _ _ U D R). exact V.
  - intros (k & Lk & M). destruct (W k Lk) as (U & D & R). exists k. split; [exact Lk|].
    apply (h1_msg_boundary _ _ _ _ _ U D R). exact M.
Qed.

Theorem boundary_strong_premises {U : nat -> Type} (H : forall k, hop (U k)) n :
  ChainBoundary H (S n) -> (forall k, 1 <= k <= n -> WellAnchored _ (hw (H k))) ->
  Bridges H n /\ HopSI (H 0) /\ HopSI (H (S n)) /\ Exclusive (hr (H (S n))).
Proof.
  intros B WA. split; [intros k Lk; destruct (B k ltac:(lia)) as (S & X); split; [exact S|split; [exact X|exact (WA k Lk)]]|].
  split; [exact (proj1 (B 0 ltac:(lia)))|]. exact (B (S n) (le_n _)).
Qed.

Definition Hfam (k : nat) : hop nat := match k with 0 => Hx | _ => Hna end.

Theorem strong_premises_first_hop :
  Bridges Hfam 0 /\ HopSI (Hfam 0) /\ HopSI (Hfam 1) /\ Exclusive (hr (Hfam 1)) /\ ChainSmuggling Hfam 1.
Proof.
  destruct exclusive_needs_anchored as (SX & _ & _ & _ & NX).
  split; [intros k Lk; lia|]. split; [exact SX|]. split; [exact hna_si|]. split; [exact hna_excl|].
  exists 0. split; [lia|]. right. exact NX.
Qed.

Theorem ci3_no_smuggling {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol tr :
  ChainIntegrity3 H0 H1 H2 s c0 cf Pol tr -> ChainBoundary (H3f H0 H1 H2) 2 /\ ~ ChainSmuggling (H3f H0 H1 H2) 2.
Proof. intros (B & _). split; [exact B|exact (boundary_no_smuggling _ _ 2 B)]. Qed.

(** ** SD174 *)
Definition ChainLife3 {A} (H0 : hop A) (H1 H2 : hop nat) (s0 s1 own : nat -> option nat) (tr : list gev) : Prop :=
  GlobalCoherence (H3f H0 H1 H2) (src3 s0 s1) tr /\ LifeSafe (local 0 tr) /\ LifeSafe (local 1 tr) /\
  (forall k p, k <= 2 -> p < length (hr (H3f H0 H1 H2 k)) ->
     exists t j, nth_error tr t = Some (GCommit k p j) /\ Own (H3f H0 H1 H2 k) p j /\
       forall t' j', nth_error tr t' = Some (GCommit k p j') -> t' = t /\ j' = j) /\
  forall p, p < length (hr H2) ->
    exists t j i t0 j0, nth_error tr t = Some (GCommit 2 p j) /\ srcN (src3 s0 s1) (fun _ => own) 1 j = Some i /\
      t0 < t /\ nth_error tr t0 = Some (GCommit 0 i j0) /\ Back tr 1 j t i /\
      forall t1 j1, nth_error tr t1 = Some (GCommit 0 i j1) -> t1 = t0.

Definition ChainIntegrityFull {A CA CF} (H0 : hop A) (H1 H2 : hop nat) (s0 s1 own : nat -> option nat)
  (c0 : nat -> option CA) (cf : nat -> option CF) (Pol : CA -> CF -> Prop) (tr : list gev) : Prop :=
  ChainIntegrity3 H0 H1 H2 (srcN (src3 s0 s1) (fun _ => own) 1) c0 cf Pol tr /\ ChainLife3 H0 H1 H2 s0 s1 own tr.

(** [RequestIntegrity] depends on the source map only pointwise. *)
Lemma ri_ext {UA CA CF} (H0 : hop UA) (Hn : hop nat) s s' (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  (forall j, s j = s' j) -> RequestIntegrity H0 Hn s c0 cf Pol -> RequestIntegrity H0 Hn s' c0 cf Pol.
Proof.
  intros E (SI & X & EX & I). split; [exact SI|]. split; [exact X|]. split.
  - intros k k' m m' i Ek Ek' (w & Iw & Ow & S) (w' & Iw' & Ow' & S'). rewrite <- E in S, S'.
    apply (EX k k' m m' i Ek Ek'); [exists w|exists w']; auto.
  - intros p Lp. destruct (I p Lp) as (j & i & a & c & O & S & L & Ea & Ec & P & Un).
    exists j, i, a, c. rewrite <- E. split; [exact O|]. split; [exact S|]. split; [exact L|]. split; [exact Ea|].
    split; [exact Ec|]. split; [exact P|]. intros j' i' O' S'. rewrite <- E in S'. auto.
Qed.

(** One-message hops, a trace with every start and commit. *)
Definition s1h (j : nat) : option nat := if j <? 1 then Some j else None.
Definition tr5 : list gev := [GCommit 0 0 0; GStart 1 0 0; GCommit 1 0 0; GStart 2 0 0; GCommit 2 0 0].
Definition c1 (i : nat) : option request := match i with 0 => Some r_get | _ => None end.
Definition c1_bad (p : nat) : option request := match p with 0 => Some r_post | _ => None end.

Lemma own_h0a p j : Own H0a p j <-> p = 0 /\ j = 0.
Proof.
  split.
  - intros (m & w & E & Iw & <- & _). destruct p as [|p]; cbn in E; [|destruct p; discriminate E].
    destruct Iw as [<-|[]]. auto.
  - intros (-> & ->). exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). repeat split; cbn; auto.
Qed.

Lemma h0a_boundary : HopSI H0a /\ Exclusive (hr H0a).
Proof.
  split.
  - intros m [<-|[]]. exists (WM 0 0 (fu 0)). split; [left; reflexivity|]. split; auto.
  - intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; congruence.
Qed.

Lemma life_tr5 : ChainLife3 H0a H0a H0a s1h s1h (idown 1) tr5.
Proof.
  split.
  { split.
    - intros t k p j E. destruct t as [|[|[|[|[|[|t]]]]]]; cbn in E; try (destruct t); try discriminate E;
        injection E as <- <- <-; apply own_h0a; auto.
    - intros t k j i E. destruct t as [|[|[|[|[|[|t]]]]]]; cbn in E; try (destruct t); try discriminate E;
        injection E as <- <- <-; reflexivity. }
  split.
  { intros p j A. unfold At in A. destruct p as [|[|[|[|p]]]]; cbn in A; try (destruct p); try discriminate A.
    injection A as <-. exists 0, 1, 0. repeat split; reflexivity || lia. }
  split.
  { intros p j A. unfold At in A. destruct p as [|[|[|[|p]]]]; cbn in A; try (destruct p); try discriminate A.
    injection A as <-. exists 0, 1, 0. repeat split; reflexivity || lia. }
  split.
  - intros k p Lk Lp. exists (2 * k), 0. destruct k as [|[|[|k]]]; [| | |lia]; cbn in Lp; (destruct p; [|lia]);
      (split; [reflexivity|]); (split; [apply own_h0a; auto|]);
      intros t' j' E'; destruct t' as [|[|[|[|[|[|t']]]]]]; cbn in E'; try (destruct t'); try discriminate E';
      injection E' as <-; auto.
  - intros p Lp. cbn in Lp. destruct p; [|lia]. exists 4, 0, 0, 0, 0. split; [reflexivity|]. split; [reflexivity|].
    split; [lia|]. split; [reflexivity|]. split.
    + exists 0, 3, 2, 0. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|].
      exists 1, 0, 0. repeat split; reflexivity || lia.
    + intros t1 j1 E. destruct t1 as [|[|[|[|[|[|t1]]]]]]; cbn in E; try (destruct t1); try discriminate E; reflexivity.
Qed.

Lemma ci3_tr5 cf : (forall p, p < 1 -> exists c, cf p = Some c /\ Preserve Kreq r_get c) ->
  ChainIntegrity3 H0a H0a H0a (srcN (src3 s1h s1h) (fun _ => idown 1) 1) c1 cf (Preserve Kreq) tr5.
Proof.
  intros G. destruct h0a_boundary as (S & X).
  split; [intros [|[|[|k]]] Lk; [| | |lia]; cbn; auto|]. split; [|split].
  - split; [exact S|]. split; [exact X|]. split.
    + intros k k' m m' i Ek Ek' _ _. apply (X k k' m m' Ek Ek').
      apply nth_error_In in Ek, Ek'. destruct Ek as [<-|[]], Ek' as [<-|[]]. reflexivity.
    + intros p Lp. cbn in Lp. destruct p; [|lia]. destruct (G 0 ltac:(lia)) as (c & Ec & Pc).
      exists 0, 0, r_get, c. split; [apply own_h0a; auto|]. split; [reflexivity|]. split; [cbn; lia|].
      split; [reflexivity|]. split; [exact Ec|]. split; [exact Pc|].
      intros j' i' O E. apply own_h0a in O as (_ & ->). cbn in E. injection E as <-. auto.
  - intros t t' k p j j' E E'. destruct t as [|[|[|[|[|[|t]]]]]]; cbn in E; try (destruct t); try discriminate E;
      destruct t' as [|[|[|[|[|[|t']]]]]]; cbn in E'; try (destruct t'); try discriminate E'; congruence.
  - intros k p Lk Lp. exists (2 * k), 0. destruct k as [|[|[|k]]]; [| | |lia]; cbn in Lp; (destruct p; [|lia]); reflexivity.
Qed.

Theorem full_nonvacuous :
  ChainIntegrityFull H0a H0a H0a s1h s1h (idown 1) c1 c1 (Preserve Kreq) tr5 /\ length (hr H0a) = 1.
Proof.
  split; [|reflexivity]. split; [|exact life_tr5]. apply ci3_tr5. intros p Lp. destruct p; [|lia].
  exists r_get. split; [reflexivity|apply preserve_refl].
Qed.

Theorem life_not_ci3 :
  ChainLife3 H0a H0a H0a s1h s1h (idown 1) tr5 /\
  ~ ChainIntegrity3 H0a H0a H0a (srcN (src3 s1h s1h) (fun _ => idown 1) 1) c1 c1_bad (Preserve Kreq) tr5.
Proof.
  split; [exact life_tr5|]. intros (_ & (_ & _ & _ & I) & _).
  destruct (I 0 ltac:(cbn; lia)) as (j & i & a & c & O & S & _ & Ea & Ec & P & _).
  apply own_h0a in O as (_ & ->). cbn in S. injection S as <-. cbn in Ea, Ec. injection Ea as <-. injection Ec as <-.
  exact (post_not_get _ (preserve_sym _ _ _ P)).
Qed.

Theorem ci3_not_life :
  ChainIntegrity3 Hna Hna Hna (srcN (src3 s2 s2) (fun _ => idown 2) 1) c0r cf_good (Preserve Kreq) tr6 /\
  ~ ChainLife3 Hna Hna Hna s2 s2 (idown 2) tr6.
Proof.
  destruct local_not_e2e as (_ & O & C & _). split.
  - split; [intros [|[|[|k]]] Lk; [| | |lia]; cbn; exact (conj hna_si hna_excl)|]. split; [|exact (conj O C)].
    destruct corruption_strict as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R & _).
    apply (ri_ext _ _ s2); [|exact R]. intros j. destruct j as [|[|j]]; reflexivity.
  - intros (_ & L & _). destruct (L 2 0 ltac:(reflexivity)) as (i & q & q' & Aq & Lq & _).
    unfold At in Aq. destruct q as [|[|q]]; cbn in Aq; [discriminate|discriminate|lia].
Qed.
