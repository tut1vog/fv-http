(** * SD-II-V-6 (F270-F275): the faithfulness recheck of L1 and L2

    The fourteen units (L1: PH-01, 05, 06, 08, 10, 19, 20, 23, 24, 32, 33,
    39, 40; L2: PH-03) rest on interval relations stated over arbitrary
    observations ([SHist1], [SHist2], [SHist3], [UHist1], [UHist1F],
    [UHist2]), carried to HCC-X1 by [XOneH1Hist].  None of them places a
    record by a re-serialized length (V-15 does not apply), and every route
    goes through a boundary clause or a view split of one hop: none rests
    on [XTwo.Dangling] or [XTwo.Unrelayed].

    The truth used for the independent errors: [ExactFrame b gen], the
    writer's record is complete and its intervals are exactly the messages
    the writer generated (stronger than [UErr3.FaithfulFrame], which does
    not exclude invented intervals).  For the two view splits, also
    [UErr.Faithful] for the request direction.  Then each route gives an
    error stated without HCC-X's conflict clauses:

    | unit           | route                                  | error            |
    | PH-01          | [ph01_err]                             | EFrame / EPartFrame |
    | PH-23          | [ph23_err]                             | the same         |
    | PH-05          | [body_err]                             | the same         |
    | PH-08          | [starts_err]                           | the same         |
    | PH-19          | [cut_err]                              | the same         |
    | PH-20          | [early_err]                            | the same         |
    | PH-06          | [crossesX_err]                         | the same         |
    | PH-33          | [startsX_err]                          | the same         |
    | PH-32          | [facts32_err]                          | the same         |
    | PH-39          | [ph39_err] (responses)                 | the same         |
    | PH-40          | [record_err] (responses)               | the same         |
    | PH-03          | [other_err]                            | the same         |
    | PH-10, PH-24   | [field_err], [role_err]                | [EView]: misattribution, altered view, duplicate, sourceless, or a framing error |
    *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHop4 RField5 RResp5 RHccI RHop5.
From FvHttp Require Import XOne XOneH1B UErr UErr3 UHist1 UHist1F UHist2.
From FvHttp Require HCCv1 SHist1 SHist2 SHist3 RHist5 SLHist H1Joint XOneH1Hist RHop4 RField5.
Import ListNotations.

Definition ExactFrame (b : bdir) (gen : list (nat * nat)) : Prop := bwc b = true /\ map bsp (bw b) = gen.

Lemma exact_faithful b gen : ExactFrame b gen -> FaithfulFrame b gen.
Proof. intros (_ & E) _ g G. rewrite E. exact G. Qed.

Theorem boundary_exact b gen : ExactFrame b gen -> Boundary b -> EFrame b gen \/ EPartFrame b gen.
Proof. intros X B. exact (boundary_err b gen (exact_faithful b gen X) B). Qed.

(** ** Routes on HCC v1 observations *)
Section V1.
  Variable e : HCCv1.Observation.
  Hypothesis W : HCCv1.WF e.
  Let o := XOneH1Hist.alpha_e e.
  Let up := SHist3.up_obswf e W.

  Theorem ph01_err x gen : RHist5.Rep x (SHist1.up_of e) -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) ->
    ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
  Proof. intros R F X. apply (boundary_exact _ _ X). apply XOneH1Hist.starts_inside_x; [exact up|exact (XOneH1Hist.start_inside_starts _ x R F)]. Qed.

  Theorem ph23_err x gen : RHist5.Rep x (SHist1.up_of e) -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) ->
    ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
  Proof. intros R F X. apply (boundary_exact _ _ X). apply XOneH1Hist.starts_inside_x; [exact up|exact (XOneH1Hist.two_in_one_starts _ x up R F)]. Qed.

  Theorem starts_err gen : SHist3.StartsInside e -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
  Proof. intros F X. apply (boundary_exact _ _ X). exact (XOneH1Hist.starts_inside_x _ _ _ up F). Qed.

  Theorem body_err gen : SHist2.BodyAsNext e -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
  Proof. intros F. apply starts_err. apply SHist3.read_inside_starts. exact (SHist2.body_inside RField5.qs _ F). Qed.

  Theorem cut_err gen : SHist2.EarlyCut e -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
  Proof. intros F. apply starts_err. apply SHist3.read_inside_starts. exact (SHist2.cut_inside _ F). Qed.

  Theorem crosses_err gen : SHist3.Crosses e -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
  Proof. intros F X. apply (boundary_exact _ _ X). exact (XOneH1Hist.crosses_x _ _ _ up F). Qed.

  Theorem record_err gen : SHist3.CrossRecord e -> ExactFrame (hr o) gen -> EFrame (hr o) gen \/ EPartFrame (hr o) gen.
  Proof. intros F X. apply (boundary_exact _ _ X). exact (XOneH1Hist.cross_record_x _ _ _ up F). Qed.

  Theorem ph39_err gen : SHist3.OverReadNext e -> ExactFrame (hr o) gen -> EFrame (hr o) gen \/ EPartFrame (hr o) gen.
  Proof. intros F. apply record_err. exact (SHist3.over_next_cross e F). Qed.

  (** One request read with another view: an error against the writer's
      instances, or a framing error. *)
  Definition EView (g : @gt hv) (gen : list (nat * nat)) : Prop :=
    EMisattr (rqs (xone o)) g \/ EAlter (rqs (xone o)) g \/ EDup (rqs (xone o)) g \/ ESourceless (rqs (xone o)) g \/
    EFrame (hq o) gen \/ EPartFrame (hq o) gen.

  Lemma split_err wl j sp v sp' v' g gen : iw (SHist1.up_of e) = Some wl -> nth_error wl j = Some (sp, v) ->
    nth_error (ir (SHist1.up_of e)) j = Some (sp', v') -> ~ qok1 v v' ->
    Faithful (rqs (xone o)) g -> ExactFrame (hq o) gen -> EView g gen.
  Proof.
    intros Ew Nw Nr N F X. destruct (XOneH1Hist.view_split_x (SHist1.up_of e) (uvw e) (ux (hx e)) wl j sp v sp' v' Ew Nw Nr N) as [C|B].
    - destruct (dirconflict_err hok hok_refl _ _ F C) as [A|[A|[A|A]]]; unfold EView; tauto.
    - destruct (boundary_exact _ _ X B) as [A|A]; unfold EView; tauto.
  Qed.

  Theorem field_err g gen : SHist2.FieldSplit e -> Faithful (rqs (xone o)) g -> ExactFrame (hq o) gen -> EView g gen.
  Proof.
    intros (wl & j & sp & v & sp' & v' & f & f' & Ew & Nw & Nr & Fv & Fv' & D).
    apply (split_err wl j sp v sp' v'); [exact Ew|exact Nw|exact Nr|]. intros (_ & _ & A & _). exact (D (A f f' Fv Fv')).
  Qed.

  Theorem role_err g gen : SHist1.RoleSplit e -> Faithful (rqs (xone o)) g -> ExactFrame (hq o) gen -> EView g gen.
  Proof.
    intros (wl & j & sp & v & sp' & v' & n & n' & Ew & Nw & Nr & S & S' & D).
    apply (split_err wl j sp v sp' v'); [exact Ew|exact Nw|exact Nr|]. intros (_ & _ & _ & _ & _ & A). exact (D (A n n' S S')).
  Qed.
End V1.

(** ** Routes on HCC-X1 observations *)
Lemma same_start_boundary o x y : HWF o -> bwc (hq o) = true -> In y (bw (hq o)) -> In x (br (hq o)) ->
  fst (bsp x) = fst (bsp y) -> snd (bsp x) <> snd (bsp y) -> Boundary (hq o).
Proof.
  intros (_ & (Sw & _) & _) C Y X F N. split; [exact C|left]. exists x. split; [exact X|]. intros I.
  assert (E : bsp x = bsp y) by exact (seq_same_start _ _ _ Sw I (in_map _ _ _ Y) F). rewrite E in N. exact (N eq_refl).
Qed.

Theorem early_err o gen : HWF o -> EarlyEnd o -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
Proof. intros W (C & y & x & Y & X & F & L) Xf. apply (boundary_exact _ _ Xf). apply (same_start_boundary o x y W C Y X F). lia. Qed.

Theorem other_err o gen : HWF o -> OtherEnd o -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
Proof. intros W (C & y & x & Y & X & F & L) Xf. apply (boundary_exact _ _ Xf). exact (same_start_boundary o x y W C Y X F L). Qed.

Lemma crossesX_boundary o : HWF o -> CrossesX o -> Boundary (hq o).
Proof.
  intros W (C & y & Y & H). split; [exact C|].
  destruct W as (_ & (Sw & _) & _). destruct H as [(x & X & R)|(p & P & R)].
  - left. exists x. split; [exact X|]. intros M. apply in_map_iff in M as (z & E & Z).
    apply (seq_start_inside _ (bsp z) (bsp y) Sw (in_map _ _ _ Z) (in_map _ _ _ Y)). rewrite E. exact R.
  - right. exists p. split; [exact P|]. intros (z & Z & F & L).
    apply (seq_start_inside _ (bsp z) (bsp y) Sw (in_map _ _ _ Z) (in_map _ _ _ Y)). lia.
Qed.

Lemma startsX_boundary o : HWF o -> StartsInsideX o -> Boundary (hq o).
Proof.
  intros W (C & y & Y & H). split; [exact C|].
  destruct W as (_ & (Sw & _) & _). destruct H as [(x & X & R)|(p & P & R)].
  - left. exists x. split; [exact X|]. exact (seq_inside _ _ _ Sw (in_map _ _ _ Y) R).
  - right. exists p. split; [exact P|]. intros (z & Z & F & L).
    apply (seq_start_inside _ (bsp y) (bsp z) Sw (in_map _ _ _ Y) (in_map _ _ _ Z)). lia.
Qed.

Theorem crossesX_err o gen : HWF o -> CrossesX o -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
Proof. intros W F X. exact (boundary_exact _ _ X (crossesX_boundary o W F)). Qed.

Theorem startsX_err o gen : HWF o -> StartsInsideX o -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
Proof. intros W F X. exact (boundary_exact _ _ X (startsX_boundary o W F)). Qed.

Theorem facts32_err o gen : HWF o -> Facts32 o -> ExactFrame (hq o) gen -> EFrame (hq o) gen \/ EPartFrame (hq o) gen.
Proof.
  intros W (C & y & x & h & Y & X & L & E & S). apply (startsX_err o gen W). split; [exact C|].
  exists y. split; [exact Y|]. left. exists x. split; [exact X|lia].
Qed.
