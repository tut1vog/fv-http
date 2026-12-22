(** * MT33–MT37, MT39–MT40 (file MTHttpCompose): contextual exactness in the H1 universe

    The general decomposition of [MTPortTrace] read in the H1 contexts.
    A component's port trace is [AloneTr c] (its alone [FinTrace] on
    [bev]); a profile's is [PTr mr].

    - MT33–MT34 [front_iff], [pfront_iff]: a trace in the [CFront f]
      context is exactly an interleaving [t] with [PortOK], a front-end
      trace [fproj t] and a port trace [cproj t] of the component
      (profile).  [CFront] is [Par] with the alone and synchronisation
      conditions read on the port label, which is what [MTPortTrace]
      needs; the component's environment ([hstepE]) is the same in both
      contexts, so it is kept by the composition.
    - MT35 [alone_le_ctx]: port-trace inclusion between two components
      gives inclusion in every H1 context.
    - MT36 [ice_iff_traceeq]: two domain components are [ICE] exactly when
      their port traces are equal.  [ICE] is a quantification over all
      contexts; port-trace equality is a property of each component
      alone.  [stutter_ice] and [silent_move_visible] (MTHttp) are both
      instances: the first adds a silent self-loop and keeps the port
      traces, the second adds a state-changing silent step and changes
      them.
    - MT37 [traceeqp_ctx], [rev_ctx]: the implementation–profile version:
      equal port traces give equal observations in every context;
      reverse port-trace inclusion gives the reverse inclusion in every
      context ([rev_under]: [CompUnder] in [CFront], the obligation left
      open by MT29).  No simulation relation is needed.
    - MT39 [ExactOn Ev c mr]: equality of port traces restricted to the
      traces in [Ev], an environment fixed on port traces before any
      criterion.  [exacton_all]: [ExactOn] on all traces is exactness;
      [exacton_front]: [ExactOn Ev] gives exactness behind [f] when [f]
      guarantees [Ev] on the component side of its interleavings
      ([Guar f Ev]); [exacton_not_wider]: a component that never moves is
      exact with every profile on the empty trace and with none on all
      traces; [exacton_wider]: [ExactOn Ev] widens to exactness when both
      sides stay in [Ev]; [exacton_false]: the empty environment makes
      any pair [ExactOn], so an environment chosen after the fact (for
      example, the traces satisfying the criterion) proves nothing.
      Between components, [EqOn Ev] (a common environment) is an
      equivalence ([eqon_equiv], [eqon_eqon2]); [EqOn2 Ea Eb] (different
      environments on the two sides) is not symmetric ([eqon2_not_sym]).
    - MT40 [traceeqp_secrel]: [TraceEqP] is a security relation of
      [P3B]; [seceq_iff_traceeqp]: a domain component is security
      equivalent to a profile exactly when their port traces are equal;
      [Representable c] ([TraceEqP] with some reader); [H1X] (the
      representable subdomain) is exactly expressive ([h1x_expressive])
      and it is the largest such subdomain ([h1_seceq_iff_repr]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd INVCore INVEvent PCCore PCComp
  MTUniverse MTSemantics MTContext MTExpressiveness MTEquivalence MTPortTrace MTHttp.
Import ListNotations.

Definition AloneTr (c : HComp) (t0 : list bev) : Prop := FinTrace (hs c) (he c) bev (hinit c) (hstepE c) (hlab c) t0.
Definition PTr (mr : rdr) (t0 : list bev) : Prop := FinTrace pst bev bev SInit (BStep mr) (@Some bev) t0.

Definition FTr (f : FrontPar) (u : list nev) : Prop := FinTrace pst nev nev SInit (fstep f) (@Some nev) u.
Definition fpj (t : hobs) : list nev := fproj nev bev t.
Definition cpj (t : hobs) : list bev := cproj nev bev t.
Definition POK (f : FrontPar) : pev nev bev -> Prop := PortOK nev bev (AlP f) AlB (SyB f).

(** ** MT33–MT34 in H1 *)
Theorem front_iff c f t : ctrace c (CFront f) t <-> Forall (POK f) t /\ FTr f (fpj t) /\ AloneTr c (cpj t).
Proof. exact (par_fintrace pst nev (hs c) (he c) bev SInit (fstep f) (hinit c) (hstepE c) (hlab c) (AlP f) AlB (SyB f) t). Qed.

Lemma fintrace_obs_ext (S E O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o1 o2 : E -> option O) :
  (forall e, o1 e = o2 e) -> forall t, FinTrace S E O Init Step o1 t <-> FinTrace S E O Init Step o2 t.
Proof.
  intros H t. assert (P : forall l, proj O o1 l = proj O o2 l).
  { intros l. unfold proj. induction l as [|e l IH]; [reflexivity|cbn; rewrite H, IH; reflexivity]. }
  split; intros (h & s & R & Eh); exists h, s; split; [exact R| rewrite <- P; exact Eh|exact R|rewrite P; exact Eh].
Qed.

Theorem pfront_iff mr f t : ptrace mr (CFront f) t <-> Forall (POK f) t /\ FTr f (fpj t) /\ PTr mr (cpj t).
Proof.
  unfold ptrace. rewrite (fintrace_obs_ext _ _ _ _ _ (@Some (pev nev bev)) (par_oCR nev bev bev (@Some bev)));
    [|intros [p|e|p e]; reflexivity].
  exact (par_fintrace pst nev pst bev bev SInit (fstep f) SInit (BStep mr) (@Some bev) (AlP f) AlB (SyB f) t).
Qed.

(** ** MT35 *)
Theorem alone_le_ctx c d : (forall t0, AloneTr c t0 -> AloneTr d t0) -> forall C t, ctrace c C t -> ctrace d C t.
Proof.
  intros H [|f] t.
  - intros (t0 & F & ->). exists t0. split; [exact (H t0 F)|reflexivity].
  - rewrite !front_iff. intros (P & F & A). auto.
Qed.

Definition TraceEq (c d : HComp) : Prop := forall t0, AloneTr c t0 <-> AloneTr d t0.

Theorem traceeq_ctx c d : TraceEq c d -> forall C t, ctrace c C t <-> ctrace d C t.
Proof. intros H C t. split; apply alone_le_ctx; intros t0; apply H. Qed.

(** ** MT36 *)
Section Ice.
  Variable Q : hobs -> Prop.

  Theorem ice_iff_traceeq c d : ICE (U := H1 Q) c d <-> HDom c /\ HDom d /\ TraceEq c d.
  Proof.
    split.
    - intros I. pose proof I as (Dc & Dd & _). split; [exact Dc|split; [exact Dd|]]. intros t0.
      unfold AloneTr. rewrite <- !alone_iff. exact (ice_alone Q c d I (map PR t0)).
    - intros (Dc & Dd & T). split; [exact Dc|split; [exact Dd|]]. intros C l r e L o.
      apply h1_legal in L as (c0 & E & _). destruct l as [|x [|y l]]; [|discriminate E|discriminate E].
      cbn in E. injection E as E1 E2. subst r c0. cbn.
      split; intros (t & Tt & <-); exists t; (split; [|reflexivity]); apply (traceeq_ctx c d T C t); exact Tt.
  Qed.

  (** [stutter_ice] again, through port traces. *)
  Theorem stutter_traceeq c : TraceEq c (stutter c).
  Proof. intros t0. unfold AloneTr. rewrite <- !alone_iff. apply stutter_alone. Qed.
End Ice.

(** ** MT37: implementation and profile *)
Definition TraceEqP (c : HComp) (mr : rdr) : Prop := forall t0, AloneTr c t0 <-> PTr mr t0.

Theorem over_ctx c mr : (forall t0, AloneTr c t0 -> PTr mr t0) -> forall C t, ctrace c C t -> ptrace mr C t.
Proof.
  intros H [|f] t.
  - intros (t0 & F & ->). exists t0. split; [exact (H t0 F)|reflexivity].
  - rewrite front_iff, pfront_iff. intros (P & F & A). auto.
Qed.

Theorem rev_ctx c mr : (forall t0, PTr mr t0 -> AloneTr c t0) -> forall C t, ptrace mr C t -> ctrace c C t.
Proof.
  intros H [|f] t.
  - intros (t0 & F & ->). exists t0. split; [exact (H t0 F)|reflexivity].
  - rewrite front_iff, pfront_iff. intros (P & F & A). auto.
Qed.

Theorem traceeqp_ctx c mr : TraceEqP c mr -> forall C t, ctrace c C t <-> ptrace mr C t.
Proof. intros H C t. split; [apply over_ctx|apply rev_ctx]; intros t0; apply H. Qed.

Section Rev.
  Variable Q : hobs -> Prop.

  Theorem rev_under C c mr o : (forall t0, PTr mr t0 -> AloneTr c t0) ->
    PObs (U := H1 Q) (PS := P3B Q) C [mr] tt o -> IObs (U := H1 Q) C [c] tt o.
  Proof. intros H (t & T & <-). exists t. split; [exact (rev_ctx c mr H C t T)|reflexivity]. Qed.

  Lemma h1_exact_one C cs ps e : @LegalI (H1 Q) C cs e -> Forall2 TraceEqP cs ps ->
    forall o, IObs (U := H1 Q) C cs e o <-> PObs (U := H1 Q) (PS := P3B Q) C ps e o.
  Proof.
    intros L F o. destruct L as (_ & _ & Len & _). cbn in Len.
    destruct cs as [|c [|c' cs]]; try discriminate Len.
    inversion F as [|? p ? ps' Tq Fr]; subst. inversion Fr; subst. destruct e. cbn.
    split; intros (t & T & <-); exists t; (split; [|reflexivity]);
      [exact (proj1 (traceeqp_ctx c p Tq C t) T)|exact (proj2 (traceeqp_ctx c p Tq C t) T)].
  Qed.

  (** MT40: [TraceEqP] is a security relation. *)
  Theorem traceeqp_secrel : SecRel (U := H1 Q) (PS := P3B Q) TraceEqP.
  Proof.
    split; [intros c p _ _; exact Logic.I|].
    intros C cs ps e L F o. exact (h1_exact_one C cs ps e L F o).
  Qed.

  Theorem seceq_iff_traceeqp c mr : HDom c -> (SecEq (U := H1 Q) (PS := P3B Q) c mr <-> TraceEqP c mr).
  Proof.
    intros D. split.
    - intros (R & (_ & X) & Rc). intros t0. unfold AloneTr, PTr. rewrite <- alone_iff, <- palone_iff.
      assert (L : @LegalI (H1 Q) CAlone [c] tt) by (apply h1_legal; exists c; auto).
      pose proof (X CAlone [c] [mr] tt L (Forall2_cons _ _ Rc (Forall2_nil _)) (map PR t0)) as H. cbn in H.
      split.
      + intros T. destruct (proj1 H (ex_intro _ _ (conj T eq_refl))) as (u & U & E). cbn in E. subst u. exact U.
      + intros T. destruct (proj2 H (ex_intro _ _ (conj T eq_refl))) as (u & U & E). cbn in E. subst u. exact U.
    - intros T. exists TraceEqP. split; [exact traceeqp_secrel|exact T].
  Qed.
End Rev.

(** ** MT40: the representable subdomain *)
Definition Representable (c : HComp) : Prop := exists mr, TraceEqP c mr.
Definition H1X (Q : hobs -> Prop) : Universe := restrict (H1 Q) Representable.
Definition P3BX (Q : hobs -> Prop) : ProfileSpace (H1X Q) :=
  Build_ProfileSpace (H1X Q) rdr (fun _ => True) hobs
    (fun C ps _ t => match ps with [p] => ptrace p C t | _ => False end) (fun t => t).

Theorem h1x_expressive Q : Expressive (U := H1X Q) (PS := P3BX Q).
Proof.
  exists TraceEqP. split; [intros c (_ & R); exact R|split; [intros c p _ _; exact Logic.I|]].
  intros C cs ps e L F o. destruct L as (_ & _ & Len & _). cbn in Len.
  destruct cs as [|c [|c' cs]]; try discriminate Len.
  inversion F as [|? p ? ps' Tq Fr]; subst. inversion Fr; subst. destruct e. cbn.
  split; intros (t & T & <-); exists t; (split; [|reflexivity]);
    [exact (proj1 (traceeqp_ctx c p Tq C t) T)|exact (proj2 (traceeqp_ctx c p Tq C t) T)].
Qed.

Theorem h1_seceq_iff_repr Q c : HDom c -> ((exists mr, SecEq (U := H1 Q) (PS := P3B Q) c mr) <-> Representable c).
Proof.
  intros D. split; intros (mr & H); exists mr; apply (seceq_iff_traceeqp Q c mr D); exact H.
Qed.

(** ** MT39: environment-relative exactness *)
Definition ExactOn (Ev : list bev -> Prop) (c : HComp) (mr : rdr) : Prop :=
  forall t0, Ev t0 -> (AloneTr c t0 <-> PTr mr t0).

Theorem exacton_all c mr : TraceEqP c mr <-> ExactOn (fun _ => True) c mr.
Proof. split; [intros H t0 _; apply H|intros H t0; exact (H t0 Logic.I)]. Qed.

Theorem exacton_mono (Ev Ev' : list bev -> Prop) c mr : (forall t0, Ev' t0 -> Ev t0) -> ExactOn Ev c mr -> ExactOn Ev' c mr.
Proof. intros S H t0 E. exact (H t0 (S t0 E)). Qed.

Theorem exacton_false c mr : ExactOn (fun _ => False) c mr.
Proof. intros t0 []. Qed.

(** The front end [f] guarantees [Ev]: every component-side trace of an
    interleaving that [f] can take part in is in [Ev]. *)
Definition Guar (f : FrontPar) (Ev : list bev -> Prop) : Prop :=
  forall t, Forall (POK f) t -> FTr f (fpj t) -> Ev (cpj t).

Theorem exacton_front Ev c mr f : ExactOn Ev c mr -> Guar f Ev -> forall t, ctrace c (CFront f) t <-> ptrace mr (CFront f) t.
Proof.
  intros H G t. rewrite front_iff, pfront_iff. split; intros (P & F & A); (split; [exact P|split; [exact F|]]);
    apply (H (cpj t) (G t P F)); exact A.
Qed.

Theorem exacton_wider Ev c mr : ExactOn Ev c mr ->
  (forall t0, AloneTr c t0 -> Ev t0) -> (forall t0, PTr mr t0 -> Ev t0) -> TraceEqP c mr.
Proof.
  intros H Hc Hp t0. split; intros T; [apply (H t0 (Hc t0 T))|apply (H t0 (Hp t0 T))]; exact T.
Qed.

Lemma cidle_tr t0 : AloneTr cidle t0 <-> t0 = [].
Proof.
  unfold AloneTr. rewrite fintrace_vrun. split.
  - intros (s0 & s & _ & R). destruct R as [|? ? ? ? ? (St & _)|? ? ? ? ? ? (St & _)]; [reflexivity|destruct St|destruct St].
  - intros ->. exists tt, tt. split; [exact Logic.I|apply VNil].
Qed.

Lemma ptr_nil mr : PTr mr [].
Proof. apply fintrace_nil. exists (init byte qwrite request). reflexivity. Qed.

Lemma ptr_close mr : PTr mr [BClose].
Proof.
  unfold PTr. rewrite fintrace_vrun. exists (init byte qwrite request), (CompTrace.St byte qwrite request [] [] false 0 [] 0 true).
  split; [reflexivity|]. refine (VVis _ BClose BClose _ [] _ _ eq_refl (VNil _)).
  apply BSClose. constructor.
Qed.

(** An equivalence on the empty trace does not widen. *)
Theorem exacton_not_wider mr : ExactOn (fun t0 => t0 = []) cidle mr /\ ~ TraceEqP cidle mr.
Proof.
  split.
  - intros t0 ->. split; intros _; [exact (ptr_nil mr)|exact (proj2 (cidle_tr []) eq_refl)].
  - intros H. pose proof (proj1 (cidle_tr [BClose]) (proj2 (H [BClose]) (ptr_close mr))) as E. discriminate E.
Qed.

(** Common and different environments, between components. *)
Definition EqOn (Ev : list bev -> Prop) (c d : HComp) : Prop := forall t0, Ev t0 -> (AloneTr c t0 <-> AloneTr d t0).
Definition EqOn2 (Ea Eb : list bev -> Prop) (c d : HComp) : Prop :=
  forall t0, (AloneTr c t0 /\ Ea t0) <-> (AloneTr d t0 /\ Eb t0).

Theorem eqon_equiv Ev c d e : EqOn Ev c c /\ (EqOn Ev c d -> EqOn Ev d c) /\ (EqOn Ev c d -> EqOn Ev d e -> EqOn Ev c e).
Proof.
  split; [intros t0 _; reflexivity|split].
  - intros H t0 E. symmetry. exact (H t0 E).
  - intros H1 H2 t0 E. etransitivity; [exact (H1 t0 E)|exact (H2 t0 E)].
Qed.

Theorem eqon_eqon2 Ev c d : EqOn Ev c d <-> EqOn2 Ev Ev c d.
Proof.
  split.
  - intros H t0. split; intros (A & E); (split; [|exact E]); apply (H t0 E); exact A.
  - intros H t0 E. split; intros A; [exact (proj1 (proj1 (H t0) (conj A E)))|exact (proj1 (proj2 (H t0) (conj A E)))].
Qed.

Theorem eqon2_not_sym : EqOn2 (fun t0 => t0 = []) (fun _ => True) (cmv true) cidle /\
  ~ EqOn2 (fun t0 => t0 = []) (fun _ => True) cidle (cmv true).
Proof.
  assert (Tc : AloneTr (cmv true) [BClose]) by (apply (alone_iff (cmv true) [BClose]); exact (proj1 (proj2 (proj2 (silent_move_visible (fun _ => True)))))).
  split.
  - intros t0. rewrite cidle_tr. split; [intros (_ & ->); split; [reflexivity|exact Logic.I]|].
    intros (-> & _). split; [|reflexivity]. unfold AloneTr. apply fintrace_nil. exists 0. reflexivity.
  - intros H. destruct (proj2 (H [BClose]) (conj Tc Logic.I)) as (_ & E). discriminate E.
Qed.

(** ** MT-F11: maximality of [H1X]

    Contexts, environment, observations and the profile semantics of
    [H1] and [P3B] are fixed; only membership of implementations is
    restricted, by an arbitrary [W].  [h1w_expressive_iff]: the
    restriction is exactly expressive iff every domain component in [W]
    is representable; [h1w_sub_h1x]: so every exactly expressive
    restriction lies inside [H1X].  Changing the criterion's observation,
    the contexts or the profile space is outside this statement. *)
Definition H1W (Q : hobs -> Prop) (W : HComp -> Prop) : Universe := restrict (H1 Q) W.
Definition P3BW (Q : hobs -> Prop) (W : HComp -> Prop) : ProfileSpace (H1W Q W) :=
  Build_ProfileSpace (H1W Q W) rdr (fun _ => True) hobs
    (fun C ps _ t => match ps with [p] => ptrace p C t | _ => False end) (fun t => t).

Lemma alone_eq_traceeqp c mr : (forall t, ctrace c CAlone t <-> ptrace mr CAlone t) -> TraceEqP c mr.
Proof. intros H t0. unfold AloneTr, PTr. rewrite <- alone_iff, <- palone_iff. apply H. Qed.

Theorem h1w_expressive_iff Q W :
  Expressive (U := H1W Q W) (PS := P3BW Q W) <-> forall c, HDom c -> W c -> Representable c.
Proof.
  split.
  - intros (R & T & (_ & X)) c D Wc. destruct (T c (conj D Wc)) as (p & Rp). exists p. apply alone_eq_traceeqp.
    assert (L : @LegalI (H1W Q W) CAlone [c] tt).
    { refine (conj Logic.I (conj (le_n 1) (conj eq_refl (conj _ Logic.I)))). constructor; [exact (conj D Wc)|constructor]. }
    intros t. pose proof (X CAlone [c] [p] tt L (Forall2_cons _ _ Rp (Forall2_nil _)) t) as H. cbn in H.
    split.
    + intros Tt. destruct (proj1 H (ex_intro _ t (conj Tt eq_refl))) as (u & U & E). cbn in E. subst. exact U.
    + intros Tt. destruct (proj2 H (ex_intro _ t (conj Tt eq_refl))) as (u & U & E). cbn in E. subst. exact U.
  - intros Hr. exists TraceEqP. split; [intros c (D & Wc); exact (Hr c D Wc)|split; [intros c p _ _; exact Logic.I|]].
    intros C cs ps e L F o. destruct L as (_ & _ & Len & _). cbn in Len.
    destruct cs as [|c [|c' cs]]; try discriminate Len.
    inversion F as [|? p ? ps' Tq Fr]; subst. inversion Fr; subst. destruct e. cbn.
    split; intros (t & T & <-); exists t; (split; [|reflexivity]);
      [exact (proj1 (traceeqp_ctx c p Tq C t) T)|exact (proj2 (traceeqp_ctx c p Tq C t) T)].
Qed.

Theorem h1w_sub_h1x Q W : Expressive (U := H1W Q W) (PS := P3BW Q W) ->
  forall c, InDom (H1W Q W) c -> InDom (H1X Q) c.
Proof. intros E c (D & Wc). split; [exact D|exact (proj1 (h1w_expressive_iff Q W) E c D Wc)]. Qed.

Theorem h1x_maximal Q : Expressive (U := H1W Q Representable) (PS := P3BW Q Representable) /\
  forall W, Expressive (U := H1W Q W) (PS := P3BW Q W) -> forall c, HDom c -> W c -> Representable c.
Proof.
  split; [apply h1w_expressive_iff; intros c _ R; exact R|].
  intros W E. exact (proj1 (h1w_expressive_iff Q W) E).
Qed.
