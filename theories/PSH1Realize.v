(** * PS-II-C (PS39): which PS-II-B conclusions about #82 depend on which
      contexts being realizable

    Protocol Security branch, phase PS-II-C ([docs/ps-v4.md]).  PS-II-B
    ([PSH1Adequacy]) paired every [xbeh] with every annotation [xctx]
    freely.  Here the realizable full behaviours are a parameter
    [W : xu -> Prop]; no protocol execution is modelled and no [W] is
    claimed to be the true one.  Each conclusion is restated with the
    realizability hypothesis it needs.

    - [r82_unrep_w]: #82 is unrepresentable on [xbeh] for every [W] that
      contains [xb_abort] with both the quiet and the loud annotation;
      [r82_const_quiet], [r82_const_triggered]: it is representable for
      a [W] in which no response ever arrives during sending, or in
      which every request is triggered with no indication.  These need
      the universal hypotheses; excluding the two behaviours above does
      not give representability (PS-F09).
    - [ob82_boxw], [boxw_ob82]: [ob82] is always inside the realizable
      necessity image, and equals it at every [b] whose loud annotation
      is realizable; [r82_diaw]: the possibility image is total where
      the quiet annotation is realizable.
    - [expect_rfc82_not_intrinsic_w]: one realizable full behaviour,
      [xb_abort] with the quiet annotation, is enough for the PS-II-B
      failure of the Expect guarantee under #82 as stated (a sufficient
      condition, not a necessary one: excluding it only removes this
      witness);
      [expect_intrinsic_triggered_w]: for a [W] in which every request
      is triggered with no indication, the guarantee holds on all of
      [W]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Spec ExpectTiming PFTrace PFTransfer PFExpress.
From FvHttp Require Import PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize.
Import ListNotations.

Section W.
Variable W : xu -> Prop.

Theorem r82_unrep_w :
  W (xb_abort, ctx_quiet) -> W (xb_abort, ctx_loud) -> UnrepW W xpi R82.
Proof.
  intros Hq Hl. exists (xb_abort, ctx_quiet), (xb_abort, ctx_loud).
  repeat split; [exact Hq|exact Hl|apply r82_quiet|].
  intros H. apply r82_loud in H. exact (xb_abort_not_ob82 H).
Qed.

Corollary r82_unrep_w_not_expressible :
  W (xb_abort, ctx_quiet) -> W (xb_abort, ctx_loud) ->
  ~ Expressible (R := rsys W) (M := osys) xpi R82.
Proof. intros Hq Hl. exact (unrepw_not_expressible W xpi R82 (r82_unrep_w Hq Hl)). Qed.

(** No response ever arrives while a request is being sent: #82 never
    applies, and is representable (by [True]). *)
Theorem r82_const_quiet :
  (forall u, W u -> forall i, xc_resp (snd u) i = false) -> ConstW W xpi R82.
Proof.
  intros H u v Hu Hv _. split; intros _ i T.
  - change (xc_resp (snd v) i = true) in T. rewrite (H v Hv i) in T. discriminate.
  - change (xc_resp (snd u) i = true) in T. rewrite (H u Hu i) in T. discriminate.
Qed.

Lemma r82_triggered u : Triggered u -> (R82 u <-> ob_holds ob82 (fst u)).
Proof.
  intros T. destruct u as [b c]. split.
  - intros H. cbn [ob_holds ob82 fst]. apply ob82_nth. intros i wa E.
    destruct (T i) as [Tr Ti]. apply (H i Tr); [cbn in *; congruence|exact E].
  - intros H. exact (ob82_r82 (b, c) H).
Qed.

Theorem r82_const_triggered : (forall u, W u -> Triggered u) -> ConstW W xpi R82.
Proof.
  intros H u v Hu Hv E. rewrite (r82_triggered u (H u Hu)), (r82_triggered v (H v Hv)).
  unfold xpi in E. rewrite E. reflexivity.
Qed.

Theorem ob82_boxw b : ob_holds ob82 b -> BoxW W xpi R82 b.
Proof. intros H u _ E. apply ob82_r82. unfold xpi in E. rewrite E. exact H. Qed.

Theorem boxw_ob82 b : W (b, ctx_loud) -> BoxW W xpi R82 b -> ob_holds ob82 b.
Proof. intros Hl H. apply r82_loud. exact (H (b, ctx_loud) Hl eq_refl). Qed.

Theorem r82_diaw b : W (b, ctx_quiet) -> DiaW W xpi R82 b.
Proof. intros Hq. exists (b, ctx_quiet). split; [exact Hq|split; [reflexivity|apply r82_quiet]]. Qed.

Theorem expect_rfc82_not_intrinsic_w :
  W (xb_abort, ctx_quiet) ->
  ~ (forall u, W u -> SysConf LFull xoblsU u -> XSafe strict (fst u)).
Proof. intros Hq H. exact (xb_abort_unsafe (H _ Hq xb_abort_quiet_full)). Qed.

Theorem expect_intrinsic_triggered_w q :
  (forall u, W u -> Triggered u) ->
  forall u, W u -> SysConf LFull xoblsU u -> XSafe q (fst u).
Proof. intros H u Hu Hc. exact (expect_conditional_triggered q u Hc (H u Hu)). Qed.

End W.

(** The PS-II-B statements are the free case. *)
Theorem r82_free : UnrepW (fun _ => True) xpi R82.
Proof. exact (r82_unrep_w (fun _ => True) I I). Qed.
