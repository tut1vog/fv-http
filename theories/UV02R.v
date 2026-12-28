(** * SD-II-VI-5 (file UV02R): the frozen violation proofs under the
      integrated v0.2 candidate

    The 21 Kettle units that SD-II-V froze with a violation (12 L1, 2 L2,
    7 L3, F283) rest on these HCC-X v0.1 results:

    - one hop, L1 and L2: the boundary clause on the request side
      ([UHist1], [UHist1F], [UHist2], [XOneH1Hist]: [StartInside],
      [TwoInOne], same start with another end, crossing, [Facts32]), the
      boundary clause on the response side ([XOneH1Hist.x_cross_record],
      PH-39, PH-40), a request-direction view split (role, target, field,
      method: [XOneH1Hist.view_split_x]), and the component clause;
    - one hop, L3: [UFaith2.f02_viol] (PH-02), [UFaith2.f21_viol] (PH-21);
    - two hops, L3: [UFaith.f30_two] (PH-30), [UFaith.f29_two] (PH-29),
      [UFaith2.f21_two] (PH-21), [UFaith2.f28_reparse] (PH-28);
    - HCC-X1 views, L3: [UFaith2.f25], [UFaith2.f26] (PH-25, PH-26), on
      [XOne.obs] of [view1], which v0.2 does not change.

    The only way out of a one-hop v0.1 violation under v0.2 is V-C8's
    connection-level 408 ([UV02.viol_out]), and the only way out of a
    two-hop one is V-C9's record check.  Here:

    - [req_Q], [boundary_Q], [comp_Q], [overlap_Q]: a request-direction
      conflict, a boundary conflict in either direction, a component or an
      overlap conflict is a v0.2 violation ([QViol]) on every well-formed
      observation: V-C8's 408 never excuses it ([boundary_stripC]: the
      408 is the last read of the response side and is at a written
      interval, so a misplaced response read is still there without it);
    - the predicate-level regressions [early_end_Q] to [x_component_Q]:
      each v0.1 theorem of the list above, with the same premises, now
      concluding [QViol];
    - [f02_Q], [f21_Q]; [f30_Q], [f29_Q], [f21two_Q], [f28_Q]: the L3
      rebuilds stay violations ([QViol], [UV02.QTViol]).

    So all 21 keep their violation under v0.2, with the same premises. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneH1B UViewC UV02.
From FvHttp Require UHist1 UHist1F UHist2 XOneH1Hist UFaith UFaith2 UCand2 UMech XTwoHF XTwo HCCv1 RHist5 SHist1 SHist2 SHist3 SLHist H1Joint.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Clauses V-C8 cannot touch *)
Lemma boundary_stripC o k : Res408C o k -> Boundary (hr o) -> Boundary (hr (strip o)).
Proof.
  intros (pre & z & prew & y & Er & Pn & _ & Ew & _ & Sy & _) (T & [(x & X & N)|(p & P & N)]).
  - split; [exact T|left]. cbn. rewrite Er in X |- *. rewrite removelast_last. apply in_app_or in X as [X|[<-|[]]]; [exists x; auto|].
    exfalso. apply N. rewrite Ew, map_app. apply in_or_app. right. left. exact Sy.
  - rewrite Pn in P. discriminate P.
Qed.

Lemma qviol_of o : HWF o -> HConflict0 o -> (forall k, Res408C o k -> HConflict0 (strip o)) -> QViol o.
Proof. intros W C S. split; [exact W|left; exact (conj C S)]. Qed.

Theorem req_Q o : HWF o -> DirConflict hok (rqs (xone o)) -> QViol o.
Proof. intros W C. apply (qviol_of o W); [left; left; exact C|intros k _; left; left; exact C]. Qed.

Theorem boundary_Q o : HWF o -> Boundary (hq o) \/ Boundary (hr o) -> QViol o.
Proof.
  intros W [B|B]; apply (qviol_of o W).
  - right. left. exact B.
  - intros k _. right. left. exact B.
  - right. right. left. exact B.
  - intros k R. right. right. left. exact (boundary_stripC o k R B).
Qed.

Theorem comp_Q o : HWF o -> CompConflict (hq o) (hcomp o) -> QViol o.
Proof. intros W C. apply (qviol_of o W); [right; right; right; right; right; exact C|intros k _; right; right; right; right; right; exact C]. Qed.

Theorem overlap_Q o : HWF o -> Overlap (hq o) -> QViol o.
Proof. intros W C. apply (qviol_of o W); [right; right; right; left; exact C|intros k _; right; right; right; left; exact C]. Qed.

(** ** One hop, request boundary ([UHist1], [UHist1F], [UHist2]) *)
Lemma unmatched_Q o x : HWF o -> bwc (hq o) = true -> In x (br (hq o)) -> ~ In (bsp x) (map bsp (bw (hq o))) -> QViol o.
Proof. intros W C X N. apply (boundary_Q o W). left. split; [exact C|left; exists x; auto]. Qed.

Lemma same_start_Q o x y : HWF o -> bwc (hq o) = true -> In y (bw (hq o)) -> In x (br (hq o)) ->
  fst (bsp x) = fst (bsp y) -> snd (bsp x) <> snd (bsp y) -> QViol o.
Proof.
  intros W C Y X F D. apply (unmatched_Q o x W C X). intros M. pose proof W as (_ & (Sw & _) & _).
  assert (Ey : bsp y = bsp x) by (apply (UHist1.seq_same_start _ _ _ Sw); [apply in_map; exact Y|exact M|congruence]).
  apply D. rewrite Ey. reflexivity.
Qed.

Lemma starts_inside_Q o x y : HWF o -> bwc (hq o) = true -> In y (bw (hq o)) -> In x (br (hq o)) ->
  fst (bsp y) < fst (bsp x) < snd (bsp y) -> QViol o.
Proof.
  intros W C Y X R. apply (unmatched_Q o x W C X). pose proof W as (_ & (Sw & _) & _).
  exact (UHist1.seq_inside _ _ _ Sw (in_map _ _ _ Y) R).
Qed.

Theorem early_end_Q o : HWF o -> UHist1.EarlyEnd o -> QViol o.
Proof. intros W (C & y & x & Y & X & F & L). apply (same_start_Q o x y W C Y X F). lia. Qed.
Theorem late_end_Q o : HWF o -> UHist1.LateEnd o -> QViol o.
Proof. intros W (C & y & x & Y & X & F & L). apply (same_start_Q o x y W C Y X F). lia. Qed.
Theorem other_end_Q o : HWF o -> UHist1.OtherEnd o -> QViol o.
Proof. intros W (C & y & x & Y & X & F & L). exact (same_start_Q o x y W C Y X F L). Qed.
Theorem rest_as_new_Q o : HWF o -> UHist1.RestAsNew o -> QViol o.
Proof. intros W (C & y & x & Y & X & R). exact (starts_inside_Q o x y W C Y X R). Qed.

Theorem crossesX_Q o : HWF o -> UHist1F.CrossesX o -> QViol o.
Proof.
  intros W (C & y & Y & H). apply (boundary_Q o W). left. split; [exact C|].
  pose proof W as (_ & (Sw & _) & _). destruct H as [(x & X & R)|(p & P & R)].
  - left. exists x. split; [exact X|]. intros M. apply in_map_iff in M as (z & E & Z).
    apply (UHist1F.seq_start_inside _ (bsp z) (bsp y) Sw (in_map _ _ _ Z) (in_map _ _ _ Y)). rewrite E. exact R.
  - right. exists p. split; [exact P|]. intros (z & Z & F & L).
    apply (UHist1F.seq_start_inside _ (bsp z) (bsp y) Sw (in_map _ _ _ Z) (in_map _ _ _ Y)). lia.
Qed.

Theorem startsX_Q o : HWF o -> UHist1F.StartsInsideX o -> QViol o.
Proof.
  intros W (C & y & Y & H). apply (boundary_Q o W). left. split; [exact C|].
  pose proof W as (_ & (Sw & _) & _). destruct H as [(x & X & R)|(p & P & R)].
  - left. exists x. split; [exact X|]. exact (UHist1.seq_inside _ _ _ Sw (in_map _ _ _ Y) R).
  - right. exists p. split; [exact P|]. intros (z & Z & F & L).
    apply (UHist1F.seq_start_inside _ (bsp y) (bsp z) Sw (in_map _ _ _ Y) (in_map _ _ _ Z)). lia.
Qed.

Theorem facts32_Q o : HWF o -> UHist2.Facts32 o -> QViol o.
Proof.
  intros W (C & y & x & h & Y & X & L & E & S). apply (startsX_Q o W). split; [exact C|].
  exists y. split; [exact Y|]. left. exists x. split; [exact X|lia].
Qed.

(** ** One hop, from HCC v1 histories ([XOneH1Hist]) *)
Section Hist.
Import XOneH1Hist.

Lemma req_side_Q o : HWF o -> DirConflict hok (rqs (xone o)) \/ Boundary (hq o) -> QViol o.
Proof. intros W [C|B]; [exact (req_Q o W C)|exact (boundary_Q o W (or_introl B))]. Qed.

Theorem x_ph01_Q e x : HCCv1.WF e -> RHist5.Rep x (SHist1.up_of e) -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) -> QViol (alpha_e e).
Proof. intros W R F. apply boundary_Q; [exact (wf_e e W)|left]. apply starts_inside_x; [exact (SHist3.up_obswf e W)|exact (start_inside_starts _ x R F)]. Qed.

Theorem x_ph23_Q e x : HCCv1.WF e -> RHist5.Rep x (SHist1.up_of e) -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> QViol (alpha_e e).
Proof.
  intros W R F. apply boundary_Q; [exact (wf_e e W)|left].
  apply starts_inside_x; [exact (SHist3.up_obswf e W)|exact (two_in_one_starts _ x (SHist3.up_obswf e W) R F)].
Qed.

Theorem x_starts_inside_Q e : HCCv1.WF e -> SHist3.StartsInside e -> QViol (alpha_e e).
Proof. intros W F. apply boundary_Q; [exact (wf_e e W)|left]. exact (starts_inside_x _ _ _ (SHist3.up_obswf e W) F). Qed.

Theorem x_body_next_Q e : HCCv1.WF e -> SHist2.BodyAsNext e -> QViol (alpha_e e).
Proof. intros W F. apply x_starts_inside_Q; [exact W|]. apply SHist3.read_inside_starts. exact (SHist2.body_inside RField5.qs _ F). Qed.

Theorem x_early_cut_Q e : HCCv1.WF e -> SHist2.EarlyCut e -> QViol (alpha_e e).
Proof. intros W F. apply x_starts_inside_Q; [exact W|]. apply SHist3.read_inside_starts. exact (SHist2.cut_inside _ F). Qed.

Theorem x_crosses_Q e : HCCv1.WF e -> SHist3.Crosses e -> QViol (alpha_e e).
Proof. intros W F. apply boundary_Q; [exact (wf_e e W)|left]. exact (crosses_x _ _ _ (SHist3.up_obswf e W) F). Qed.

Theorem x_cross_record_Q e : HCCv1.WF e -> SHist3.CrossRecord e -> QViol (alpha_e e).
Proof. intros W F. apply boundary_Q; [exact (wf_e e W)|right]. exact (cross_record_x _ _ _ (SHist3.up_obswf e W) F). Qed.

Theorem x_ph39_next_Q e : HCCv1.WF e -> SHist3.OverReadNext e -> QViol (alpha_e e).
Proof. intros W F. exact (x_cross_record_Q e W (SHist3.over_next_cross e F)). Qed.

Theorem x_role_split_Q e : HCCv1.WF e -> SHist1.RoleSplit e -> QViol (alpha_e e).
Proof.
  intros W (w & j & sp & v & sp' & v' & n & n' & Ew & Nw & Nr & S & S' & D). apply req_side_Q; [exact (wf_e e W)|].
  apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (_ & _ & _ & _ & _ & A). exact (D (A n n' S S')).
Qed.

Theorem x_target_split_Q e : HCCv1.WF e -> SHist1.TargetSplit e -> QViol (alpha_e e).
Proof.
  intros W (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & T & T' & I & I' & D). apply req_side_Q; [exact (wf_e e W)|].
  apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (_ & A & _). exact (D (A t t' T T' x x' I I')).
Qed.

Theorem x_field_split_Q e : HCCv1.WF e -> SHist2.FieldSplit e -> QViol (alpha_e e).
Proof.
  intros W (w & j & sp & v & sp' & v' & f & f' & Ew & Nw & Nr & F & F' & D). apply req_side_Q; [exact (wf_e e W)|].
  apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (_ & _ & A & _). exact (D (A f f' F F')).
Qed.

Theorem x_method_split_Q e w j sp v sp' v' m m' : HCCv1.WF e -> RHccI.iw (SHist1.up_of e) = Some w -> nth_error w j = Some (sp, v) ->
  nth_error (RHccI.ir (SHist1.up_of e)) j = Some (sp', v') -> RField5.qm v = Some m -> RField5.qm v' = Some m' -> m <> m' -> QViol (alpha_e e).
Proof.
  intros W Ew Nw Nr M M' D. apply req_side_Q; [exact (wf_e e W)|]. apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (A & _). exact (D (A m m' M M')).
Qed.

Theorem x_component_Q e : HCCv1.WF e -> SHist2.ComponentSplit e -> QViol (alpha_e e).
Proof. intros W F. apply comp_Q; [exact (wf_e e W)|exact (comp_x _ _ _ F)]. Qed.
End Hist.

(** ** L3 rebuilds *)
Lemma no_res408 o : bw (hr o) = [] -> forall k, ~ Res408C o k.
Proof. intros E k (pre & z & prew & y & _ & _ & _ & Ew & _). rewrite E in Ew. destruct prew; discriminate Ew. Qed.

Theorem f02_Q : QViol UFaith2.f02.
Proof.
  destruct UFaith2.f02_viol as (W & (_ & C & _) & _). apply (qviol_of _ W C).
  intros k R. destruct (no_res408 UFaith2.f02 eq_refl k R).
Qed.

Theorem f21_Q : QViol UFaith2.f21.
Proof.
  destruct UFaith2.f21_viol as (W & (_ & C & _) & _). apply (qviol_of _ W C).
  intros k R. destruct (no_res408 UFaith2.f21 eq_refl k R).
Qed.

Theorem f30_Q : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq)).
Proof. exact UCand2.f30_kept. Qed.
Theorem f29_Q : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq)).
Proof. exact UCand2.f29_kept. Qed.
Theorem f21two_Q : QTViol XTwoHF.J21 UFaith2.f21two.
Proof. exact UCand2.f21_kept. Qed.
Theorem f28_Q : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq)).
Proof.
  destruct UFaith2.f28_reparse as (V & _). apply (UCand2.tviol_V _ _ V).
  - intros (_ & y & i & Y & _). cbn in Y. destruct Y.
  - intros (kA & kB & I & D). cbn in I. destruct I as [E|[]]. injection E as <- <-.
    destruct D as [(_ & N)|(_ & N)]; apply N; vm_compute; auto.
Qed.

(** ** L3 mechanism verdicts of SD-II-U ([UMech]) *)
Theorem m02_Q : QViol UMech.o02.
Proof.
  assert (W : HWF UMech.o02) by (split; [apply XOneDec.wfb_ok; vm_compute; reflexivity|split; XOneH1Ex.excl]).
  apply (startsX_Q _ W). split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|].
  left. eexists. split; [vm_compute; right; left; reflexivity|vm_compute; lia].
Qed.

Theorem m21_Q : QTViol XTwoHF.J21 UMech.t21 /\ QViol (XTwo.tb UMech.t21).
Proof.
  destruct UMech.m21 as (V & (W & C & _)). split.
  - apply (UCand2.tviol_V _ _ V).
    + intros (_ & y & i & Y & _). cbn in Y. destruct Y.
    + intros (kA & kB & I & D). cbn in I. destruct I as [E|[]]. injection E as <- <-.
      destruct D as [(_ & N)|(_ & N)]; apply N; vm_compute; auto.
  - apply (qviol_of _ W C). intros k R. destruct (no_res408 (XTwo.tb UMech.t21) ltac:(vm_compute; reflexivity) k R).
Qed.

Theorem m28_Q : QTViol XTwoHF.J21 UMech.t28.
Proof.
  destruct UMech.m28 as (V & _). apply (UCand2.tviol_V _ _ V).
  - intros (_ & y & i & Y & _). cbn in Y. destruct Y.
  - intros (kA & kB & I & D). cbn in I. destruct I as [E|[]]. injection E as <- <-.
    destruct D as [(_ & N)|(_ & N)]; apply N; vm_compute; auto.
Qed.

(** PH-29 and PH-30's mechanism observations forward to an exchange that
    is not on hop B: V-C9 calls them ill-recorded (the user's ruling,
    F278), and their violations are carried by the faithful rebuilds
    [f29_Q], [f30_Q]. *)
Theorem m30_ill : UV02.QTIll XTwoHF.J21 UMech.t30 /\ UCand2.TConflictV XTwoHF.J21 UMech.t30.
Proof. destruct UCand2.mixed_kept as (_ & _ & N & _ & _ & C). exact (conj N C). Qed.
Theorem m29_ill : UV02.QTIll XTwoHF.J21 UMech.t29.
Proof. destruct UMech.m29_viol as (_ & _ & _ & D). intros (_ & _ & N). exact (N D). Qed.
