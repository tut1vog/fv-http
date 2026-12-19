(** * ES33, ES36-ES39 (file ESCloseTrace): terminal traces of closed executions

    Generic part (any levelled run, [Section XG]): the lifecycle bundle of
    ES29 ([ESAbortTrace.XIntegrity]) needs of the run only that its
    counters form a levelled run and that the back end has not committed
    more than was written; [es_xintegrity_gen].

    ES37/ES38, the write projection: [wtrace] is the trace with the abort
    and cancel events removed ([es_wtrace_filter]: it is [filter keepW] of
    [xtrace]): it keeps only whole writes.  On it the lifecycle part of
    [ChainIntegrityFull] holds with the original source map [srcw (s_fwd)]
    ([es_wlife]).  On the full trace [xtrace], an aborted request's
    [GStart 2 j j] has no source under [srcw (s_fwd)] ([es_abort_unsourced]),
    so the original [StartSourced] fails exactly when a request was
    aborted; with the source map extended by the aborted request
    ([srcx]) it holds ([es_x_sourced]); [srcx] agrees with [srcw (s_fwd)]
    on every written request and equals it when nothing was aborted.

    [YStep] part: [ytrace] (the trace of a run of [ESClose.YStep]) is
    [xtrace] of its extended states; [es_y_integrity] (ES29 with clean
    close); [es_y_cleanup] (a clean-up path exists from every closed
    state) and [es_y_idle] (but none is forced: the run can be extended
    by any number of steps that change no request's state).

    ES33 [ctrace]: the connection's own events, separate from the
    requests' -- [CWAbort j] (write side closed by aborting [j]),
    [CWClean] (closed cleanly), [CRClose] (read side closed);
    [es_ctrace]: each side's event occurs at most once, iff that side is
    closed, and says how.

    ES39: [es_ytrace_prefix] (prefix stability with clean close);
    [es_xtrace_gtrace]: on an asynchronous run (ES-I/ES-II), [xtrace] of
    the embedded run is [ESTrace.gtrace]: nothing of ES-II changes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompRefine CompTrace SDMsg SDObsJoint SDTrans SDTransMulti
  SDTransH23 SDTransJoint SDTransJointH ESAsync ESBlocks ESTrace ESAbort ESPrefix ESAbortTrace ESClose.
Import ListNotations.

Section XG.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Variable ncm : X -> nat.
  Hypothesis FInit : ncm x0 = 0.
  Variable o : nat -> nat.

  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation xst := (xst X).
  Local Abbreviation lvx := (lvx X s1 ncm).
  Local Abbreviation kind := (kind X).
  Local Abbreviation evX := (evX X o).
  Local Abbreviation xtrace := (xtrace X s1 ncm o).
  Local Abbreviation xblk := (xblk X s1 ncm).
  Local Abbreviation kspec := (kind_spec X x0 ncm FInit).
  Local Abbreviation kwr := (kind_wr X x0 ncm FInit).

  (** The events of the write projection: whole writes only. *)
  Definition evW (a : xst) (b : nat * nat) : list gev :=
    match b with
    | (3, j) => match kind a j with KWr => [GStart 2 j j; GFin 2 j] | _ => [] end
    | _ => evX a b
    end.

  Definition wtrace (hs : list (xst * list (obs X))) (a : xst) : list gev := flat_map (evW a) (xblk hs a).

  Definition keepW (w : nat) (g : gev) : bool :=
    match g with GStart 2 j _ => j <? w | GAbort _ _ => false | GCancel _ _ => false | _ => true end.

  (** The source map of hop 2 extended by the aborted request. *)
  Definition srcx (a : xst) : nat -> option nat := srcw (fwds (xb X a) ++ map fwd (olist (xa X a))).

  Lemma evW_inv a b r g : nth_error (evW a b) r = Some g ->
    nth_error (evX a b) r = Some g /\ match g with GStart 2 j _ => kind a j = KWr | GAbort _ _ => False | GCancel _ _ => False | _ => True end.
  Proof.
    destruct b as [k j]. intros E. destruct k as [|[|[|[|[|k]]]]]; cbn in E |- *;
      [| | | destruct (kind a j) eqn:Ek | |];
      destruct r as [|[|[|r]]]; cbn in E; try discriminate E; try (destruct r; discriminate E);
      injection E as <-; cbn; try rewrite Ek; auto.
  Qed.

  Lemma filter_flat_map' {T U} (f : U -> bool) (g : T -> list U) l :
    filter f (flat_map g l) = flat_map (fun x => filter f (g x)) l.
  Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite filter_app, IH. reflexivity. Qed.

  Section XPG.
    Variables (a : xst) (hs : list (xst * list (obs X))).
    Hypothesis LR : LRun xst 5 lvx (map fst hs) a.
    Hypothesis GF : length (got (xb X a)) <= length (fwds (xb X a)).
    Let Bk := xblk hs a.
    Let ND : NoDup Bk := blk_nodup _ _ _ _ _ LR.
    Local Abbreviation HasX' g := (HasX X s1 ncm o a hs g).

    Lemma gbk_in k j : In (k, j) Bk <-> k < 5 /\ j < lvx k a.
    Proof. exact (blk_in _ _ _ _ _ LR k j). Qed.

    Lemma gbk_before k k' j : k' < k -> In (k, j) Bk -> Before Bk (k', j) (k, j).
    Proof. exact (blk_before _ _ _ _ _ LR k k' j). Qed.

    Lemma gtr_g (f : nat * nat -> list gev) t g : nth_error (flat_map f Bk) t = Some g -> exists b r, In b Bk /\ nth_error (f b) r = Some g.
    Proof. intros E. destruct (tr_inv _ _ f Bk t g E) as (p & b & s & r & Eb & _ & Er). exists b, r. split; [exact (xin_split _ _ _ _ Eb)|exact Er]. Qed.

    Lemma g4_wr j : In (4, j) Bk -> kind a j = KWr.
    Proof. intros I. apply gbk_in in I as (_ & L). cbn [ESAbortTrace.lvx] in L. apply kwr. lia. Qed.

    Lemma wlocal0 b : local 0 (evW a b) =
      match b with (0, c) => [ACommit c; BStart c c; BFin c] | (1, g) => [BCommit g] | _ => [] end.
    Proof. destruct b as [k j]. destruct k as [|[|[|[|[|k]]]]]; try reflexivity. cbn. destruct (kind a j); reflexivity. Qed.

    Lemma wlocal1 b : local 1 (evW a b) =
      match b with
      | (1, g) => [ACommit g]
      | (3, j) => match kind a j with KWr => [BStart j j; BFin j] | _ => [] end
      | (4, g) => [BCommit g]
      | _ => []
      end.
    Proof. destruct b as [k j]. destruct k as [|[|[|[|[|k]]]]]; try reflexivity. cbn. destruct (kind a j); reflexivity. Qed.

    (** *** ES29 on any levelled run *)
    Theorem glife0 : LifeSafe (local 0 (xtrace hs a)).
    Proof.
      unfold ESAbortTrace.xtrace. rewrite local_flat_map. intros p j A. unfold At in A.
      assert (P : forall x r, nth_error (local 0 (evX a x)) r = Some (BCommit j) -> x = (1, j)).
      { intros x r E. rewrite xlocal0 in E. destruct x as [k jj]. destruct k as [|[|k]]; destruct r as [|[|[|r]]]; cbn in E;
          try discriminate E; try (destruct r; discriminate E); try (destruct k as [|[|[|k]]]; destruct r; discriminate E);
          injection E as ->; reflexivity. }
      destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
      pose proof (gbk_before 1 0 j ltac:(lia) (xin_split _ _ _ _ Eb)) as Bf.
      destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 1 (BStart j j) ND A P Bf ltac:(reflexivity)) as (q & Lq & Eq).
      destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 0 (ACommit j) ND A P Bf ltac:(reflexivity)) as (q' & Lq' & Eq').
      exists j, q, q'. unfold At. auto.
    Qed.

    Theorem glife1 : LifeSafe (local 1 (xtrace hs a)) /\ BReaderOK (local 1 (xtrace hs a)).
    Proof.
      unfold ESAbortTrace.xtrace. rewrite local_flat_map.
      assert (Ab : forall r j, At (flat_map (fun x => local 1 (evX a x)) Bk) r (BAbort j) -> kind a j = KAb).
      { intros r j A. destruct (tr_inv _ _ _ Bk r _ A) as (pp & x & s & r' & _ & _ & Ex). exact (proj2 (proj1 (proj2 (xprod1 X o a x r' _ j Ex)) eq_refl)). }
      split; intros p j A; unfold At in A;
        (assert (P : forall x r, nth_error (local 1 (evX a x)) r = Some (BCommit j) -> x = (4, j))
           by (intros x r E; exact (proj1 (xprod1 X o a x r _ j E) eq_refl)));
        destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex); pose proof (P _ _ Ex) as ->;
        pose proof (xin_split _ _ _ _ Eb) as I4; pose proof (g4_wr j I4) as Kw.
      - destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 0 (BStart j j) ND A P (gbk_before 4 3 j ltac:(lia) I4)
                    ltac:(cbv beta; rewrite xlocal1, Kw; reflexivity)) as (q & Lq & Eq).
        destruct (tr_before _ _ _ Bk p _ (4, j) (1, j) 0 (ACommit j) ND A P (gbk_before 4 1 j ltac:(lia) I4)
                    ltac:(reflexivity)) as (q' & Lq' & Eq').
        exists j, q, q'. unfold At. auto.
      - destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 1 (BFin j) ND A P (gbk_before 4 3 j ltac:(lia) I4)
                    ltac:(cbv beta; rewrite xlocal1, Kw; reflexivity)) as (q & Lq & Eq).
        exists q. split; [exact Lq|]. split; [exact Eq|]. intros r' _ Ar. rewrite (Ab r' j Ar) in Kw. discriminate Kw.
    Qed.

    Theorem gcommit_once : CommitOnce (xtrace hs a).
    Proof.
      intros t t' k p j j' E E'.
      assert (P : forall jj x r, nth_error (evX a x) r = Some (GCommit k p jj) -> x = xcprod k p /\ r = 0).
      { intros jj x r Ex. pose proof (evX_inv X o _ _ _ _ Ex) as I. destruct k as [|[|[|k]]]; cbn; try tauto; destruct I as (-> & -> & _); auto. }
      exact (tr_unique _ _ _ Bk t t' _ _ (xcprod k p) 0 ND E E' (P j) (P j')).
    Qed.

    Lemma ghas_in j r g : In (3, j) Bk -> nth_error (evX a (3, j)) r = Some g -> HasX' g.
    Proof. intros I E. exact (tr_in _ _ _ Bk _ r g I E). Qed.

    Theorem gterm j :
      (HasX' (GFin 2 j) <-> j < length (fwds (xb X a))) /\
      (HasX' (GAbort 2 j) <-> xa X a <> None /\ j = length (fwds (xb X a))) /\
      (HasX' (GCancel 1 j) <-> length (fwds (xb X a)) + length (olist (xa X a)) <= j < lvx 3 a).
    Proof.
      destruct (kspec a j) as (Kw & Ka & Kc).
      split; [|split]; split.
      - intros (t & E). destruct (gtr_g _ _ _ E) as (b & r & _ & Eb). apply evX_inv in Eb as (_ & _ & K). apply Kw. exact K.
      - intros L. apply (ghas_in j 1); [apply gbk_in; cbn [ESAbortTrace.lvx]; split; lia|]. cbn. rewrite (proj2 Kw L). reflexivity.
      - intros (t & E). destruct (gtr_g _ _ _ E) as (b & r & _ & Eb). apply evX_inv in Eb as (_ & _ & K). apply Ka. exact K.
      - intros D. pose proof (proj2 Ka D) as K. apply (ghas_in j 1); [apply gbk_in; cbn [ESAbortTrace.lvx]; split; [lia|]|cbn; rewrite K; reflexivity].
        destruct D as (N & ->). destruct (xa X a); [cbn; lia|contradiction].
      - intros (t & E). destruct (gtr_g _ _ _ E) as (b & r & Ib & Eb). apply evX_inv in Eb as (-> & _ & K).
        apply gbk_in in Ib as (_ & L). apply Kc in K as (G & N). split; [|exact L].
        destruct (xa X a) eqn:Ea; cbn; [|lia]. destruct (Nat.eq_dec j (length (fwds (xb X a)))) as [E'|E']; [exfalso; apply N; split; [discriminate|exact E']|lia].
      - intros (G & L). assert (K : kind a j = KCa).
        { apply Kc. split; [lia|]. intros (N & E'). destruct (xa X a); [cbn in G; lia|contradiction]. }
        apply (ghas_in j 0); [apply gbk_in; split; [lia|exact L]|cbn; rewrite K; reflexivity].
    Qed.

    Theorem gterm_unique j t t' g g' : nth_error (xtrace hs a) t = Some g -> nth_error (xtrace hs a) t' = Some g' ->
      Terminal j g -> Terminal j g' -> t = t' /\ g = g'.
    Proof.
      intros E E' Tg Tg'.
      set (r0 := match kind a j with KCa => 0 | _ => 1 end).
      assert (P : forall g0, Terminal j g0 -> forall x r, nth_error (evX a x) r = Some g0 -> x = (3, j) /\ r = r0).
      { intros g0 T x r Ex. pose proof (evX_inv X o _ _ _ _ Ex) as I. unfold r0.
        destruct T as [ -> | [ -> | -> ] ]; destruct I as (-> & -> & K); rewrite K; auto. }
      assert (Et : t = t') by exact (tr_unique _ _ _ Bk t t' _ _ (3, j) r0 ND E E' (P g Tg) (P g' Tg')).
      subst t'. split; [reflexivity|congruence].
    Qed.

    Theorem gpending j : lvx 3 a <= j < lvx 1 a -> HasX' (GCommit 1 j j) /\ forall g, Terminal j g -> ~ HasX' g.
    Proof.
      intros L. split; [apply (tr_in _ _ _ Bk (1, j) 0); [apply gbk_in; split; lia|reflexivity]|].
      destruct (gterm j) as (T1 & T2 & T3). intros g [ -> | [ -> | -> ] ] Hg.
      - apply T1 in Hg. cbn [ESAbortTrace.lvx] in L. lia.
      - apply T2 in Hg as (N & ->). cbn [ESAbortTrace.lvx] in L. destruct (xa X a); [cbn in L; lia|contradiction].
      - apply T3 in Hg. lia.
    Qed.

    Theorem es_xintegrity_gen : XIntegrity X s1 ncm o hs a.
    Proof.
      unfold XIntegrity. split; [exact glife0|]. destruct glife1 as (L1 & R1).
      split; [exact L1|]. split; [exact R1|]. split; [exact gcommit_once|].
      split; [exact gterm|]. split; [intros j t t' g g'; exact (gterm_unique j t t' g g')|]. exact gpending.
    Qed.

    (** *** Shapes and cover of the full trace *)
    Theorem gshapes t g : nth_error (xtrace hs a) t = Some g ->
      match g with
      | GCommit 0 p j => p < lvx 0 a /\ j = o p
      | GCommit 1 p j => p < lvx 1 a /\ j = p
      | GCommit 2 p j => p < lvx 4 a /\ j = p
      | GCommit _ _ _ => False
      | GStart 1 j i => i = j /\ j < lvx 0 a
      | GStart 2 j i => i = j /\ j < length (fwds (xb X a)) + length (olist (xa X a))
      | GStart _ _ _ => False
      | _ => True
      end.
    Proof.
      intros E. destruct (gtr_g _ _ _ E) as (b & r & Ib & Eb). pose proof (evX_inv X o _ _ _ _ Eb) as Hv.
      destruct g as [k p j|k p|k j i|k j|k j]; [|exact Logic.I| |exact Logic.I|exact Logic.I].
      - destruct k as [|[|[|k]]]; try exact Hv; destruct Hv as (-> & _ & ->); apply gbk_in in Ib as (_ & L);
          cbn [ESAbortTrace.lvx] in L; split; (exact L || reflexivity).
      - destruct k as [|[|[|k]]]; try exact Hv.
        + destruct Hv as (-> & _ & ->). apply gbk_in in Ib as (_ & L). cbn [ESAbortTrace.lvx] in L. split; [reflexivity|exact L].
        + destruct Hv as (-> & _ & -> & K). split; [reflexivity|]. destruct (kspec a j) as (Kw & Ka & Kc).
          assert (K' : kind a j = KWr \/ kind a j = KAb) by (destruct (kind a j); auto; contradiction).
          destruct K' as [K'|K']; [apply Kw in K'; lia|].
          apply Ka in K' as (N & ->). destruct (xa X a); [cbn; lia|contradiction].
    Qed.

    Theorem gcover :
      (forall p, p < lvx 0 a -> HasX' (GCommit 0 p (o p))) /\ (forall p, p < lvx 1 a -> HasX' (GCommit 1 p p)) /\
      (forall p, p < lvx 4 a -> HasX' (GCommit 2 p p)).
    Proof.
      split; [|split]; intros p L.
      - apply (tr_in _ _ _ Bk (0, p) 0); [apply gbk_in; split; [lia|exact L]|reflexivity].
      - apply (tr_in _ _ _ Bk (1, p) 0); [apply gbk_in; split; [lia|exact L]|reflexivity].
      - apply (tr_in _ _ _ Bk (4, p) 0); [apply gbk_in; split; [lia|exact L]|reflexivity].
    Qed.

    (** ES37: an aborted request's start has no source among the whole writes ... *)
    Theorem es_abort_unsourced r : xa X a = Some r ->
      HasX' (GStart 2 (length (fwds (xb X a))) (length (fwds (xb X a)))) /\ srcw (fwds (xb X a)) (length (fwds (xb X a))) = None.
    Proof.
      intros Ea. split.
      - destruct (kspec a (length (fwds (xb X a)))) as (_ & Ka & _).
        assert (K : kind a (length (fwds (xb X a))) = KAb) by (apply Ka; split; [congruence|reflexivity]).
        apply (ghas_in (length (fwds (xb X a))) 0); [apply gbk_in; cbn [ESAbortTrace.lvx]; rewrite Ea; cbn; split; lia|cbn; rewrite K; reflexivity].
      - unfold srcw. destruct (Nat.ltb_spec (length (fwds (xb X a))) (length (fwds (xb X a)))); [lia|reflexivity].
    Qed.

    (** ... and the original [StartSourced] fails exactly then; with [srcx] it holds. *)
    Theorem es_x_sourced (s0 : nat -> option nat) : (forall j, j < lvx 0 a -> s0 j = Some j) ->
      StartSourced (src3 s0 (srcx a)) (xtrace hs a) /\
      (StartSourced (src3 s0 (srcw (fwds (xb X a)))) (xtrace hs a) <-> xa X a = None).
    Proof.
      intros S0. assert (Gen : forall s1', (forall j, j < length (fwds (xb X a)) + length (olist (xa X a)) -> s1' j = Some j) ->
                                StartSourced (src3 s0 s1') (xtrace hs a)).
      { intros s1' S1 t k j i E. pose proof (gshapes t _ E) as Sh. destruct k as [|[|k]]; cbn [src3].
        - destruct Sh as (-> & L). exact (S0 j L).
        - destruct Sh as (-> & L). exact (S1 j L).
        - destruct k; exact (False_ind _ Sh). }
      split; [|split].
      - apply Gen. intros j L. unfold srcx, srcw. rewrite length_app, length_map. destruct (Nat.ltb_spec j (length (fwds (xb X a)) + length (olist (xa X a)))); [reflexivity|lia].
      - intros SS. destruct (xa X a) as [r|] eqn:Ea; [|reflexivity]. exfalso.
        destruct (es_abort_unsourced r Ea) as ((t & E) & N). pose proof (SS t 1 _ _ E) as Sx. cbn [src3] in Sx. congruence.
      - intros Ea. apply Gen. rewrite Ea. intros j L. unfold srcw. destruct (Nat.ltb_spec j (length (fwds (xb X a)))); [reflexivity|cbn in L; lia].
    Qed.

    (** *** ES38: the write projection *)
    Lemma es_wtrace_filter : wtrace hs a = filter (keepW (length (fwds (xb X a)))) (xtrace hs a).
    Proof.
      unfold wtrace, ESAbortTrace.xtrace. rewrite filter_flat_map'. apply flat_map_ext_in'. intros (k, j) I.
      apply gbk_in in I as (Lk & Lj).
      destruct k as [|[|[|[|[|k]]]]]; try reflexivity; try lia.
      pose proof (kspec a j) as (Kw & Ka & Kc). unfold evW, ESAbortTrace.evX.
      destruct (kind a j) eqn:Ek; cbn [filter keepW].
      - pose proof (proj1 Kw eq_refl) as Ek'. rewrite (proj2 (Nat.ltb_lt _ _) Ek'). reflexivity.
      - destruct (proj1 Ka eq_refl) as (_ & Ej). rewrite Ej, Nat.ltb_irrefl. reflexivity.
      - reflexivity.
    Qed.

    Theorem wlife : LifeSafe (local 0 (wtrace hs a)) /\ LifeSafe (local 1 (wtrace hs a)) /\ BReaderOK (local 1 (wtrace hs a)) /\
      CommitOnce (wtrace hs a).
    Proof.
      split; [|split; [|split]].
      - unfold wtrace. rewrite local_flat_map. intros p j A. unfold At in A.
        assert (P : forall x r, nth_error (local 0 (evW a x)) r = Some (BCommit j) -> x = (1, j)).
        { intros x r E. rewrite wlocal0 in E. destruct x as [k jj]. destruct k as [|[|k]]; destruct r as [|[|[|r]]]; cbn in E;
            try discriminate E; try (destruct r; discriminate E); try (destruct k as [|[|[|k]]]; destruct r; discriminate E);
            injection E as ->; reflexivity. }
        destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
        pose proof (gbk_before 1 0 j ltac:(lia) (xin_split _ _ _ _ Eb)) as Bf.
        destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 1 (BStart j j) ND A P Bf ltac:(reflexivity)) as (q & Lq & Eq).
        destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 0 (ACommit j) ND A P Bf ltac:(reflexivity)) as (q' & Lq' & Eq').
        exists j, q, q'. unfold At. auto.
      - unfold wtrace. rewrite local_flat_map. intros p j A. unfold At in A.
        assert (P : forall x r, nth_error (local 1 (evW a x)) r = Some (BCommit j) -> x = (4, j)).
        { intros x r E. rewrite wlocal1 in E. destruct x as [k jj]. destruct k as [|[|[|[|[|k]]]]];
            try (destruct (kind a jj)); destruct r as [|[|r]]; cbn in E; try discriminate E; try (destruct r; discriminate E);
            injection E as ->; reflexivity. }
        destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
        pose proof (xin_split _ _ _ _ Eb) as I4. pose proof (g4_wr j I4) as Kw.
        destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 0 (BStart j j) ND A P (gbk_before 4 3 j ltac:(lia) I4)
                    ltac:(cbv beta; rewrite wlocal1, Kw; reflexivity)) as (q & Lq & Eq).
        destruct (tr_before _ _ _ Bk p _ (4, j) (1, j) 0 (ACommit j) ND A P (gbk_before 4 1 j ltac:(lia) I4)
                    ltac:(reflexivity)) as (q' & Lq' & Eq').
        exists j, q, q'. unfold At. auto.
      - unfold wtrace. rewrite local_flat_map. intros p j A. unfold At in A.
        assert (P : forall x r, nth_error (local 1 (evW a x)) r = Some (BCommit j) -> x = (4, j)).
        { intros x r E. rewrite wlocal1 in E. destruct x as [k jj]. destruct k as [|[|[|[|[|k]]]]];
            try (destruct (kind a jj)); destruct r as [|[|r]]; cbn in E; try discriminate E; try (destruct r; discriminate E);
            injection E as ->; reflexivity. }
        destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
        pose proof (xin_split _ _ _ _ Eb) as I4. pose proof (g4_wr j I4) as Kw.
        destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 1 (BFin j) ND A P (gbk_before 4 3 j ltac:(lia) I4)
                    ltac:(cbv beta; rewrite wlocal1, Kw; reflexivity)) as (q & Lq & Eq).
        exists q. split; [exact Lq|]. split; [exact Eq|]. intros r' _ Ar.
        destruct (tr_inv _ _ _ Bk r' _ Ar) as (pp' & x' & s' & r'' & _ & _ & Ex'). rewrite wlocal1 in Ex'.
        destruct x' as [k jj]. destruct k as [|[|[|[|[|k]]]]]; try (destruct (kind a jj)); destruct r'' as [|[|r'']]; cbn in Ex';
          try discriminate Ex'; destruct r''; discriminate Ex'.
      - intros t t' k p j j' E E'.
        assert (P : forall jj x r, nth_error (evW a x) r = Some (GCommit k p jj) -> x = xcprod k p /\ r = 0).
        { intros jj x r Ex. apply evW_inv in Ex as (Ex & _). pose proof (evX_inv X o _ _ _ _ Ex) as I.
          destruct k as [|[|[|k]]]; cbn; try tauto; destruct I as (-> & -> & _); auto. }
        exact (tr_unique _ _ _ Bk t t' _ _ (xcprod k p) 0 ND E E' (P j) (P j')).
    Qed.

    Theorem wshapes t g : nth_error (wtrace hs a) t = Some g ->
      match g with
      | GCommit 0 p j => p < lvx 0 a /\ j = o p
      | GCommit 1 p j => p < lvx 1 a /\ j = p
      | GCommit 2 p j => p < lvx 4 a /\ j = p
      | GCommit _ _ _ => False
      | GStart 1 j i => i = j /\ j < lvx 0 a
      | GStart 2 j i => i = j /\ j < length (fwds (xb X a))
      | GStart _ _ _ => False
      | GAbort _ _ => False
      | GCancel _ _ => False
      | _ => True
      end.
    Proof.
      intros E. destruct (gtr_g _ _ _ E) as (b & r & Ib & Eb).
      apply evW_inv in Eb as (Eb & Kb). pose proof (evX_inv X o _ _ _ _ Eb) as Hv.
      destruct g as [k p j|k p|k j i|k j|k j]; [|exact Kb| |exact Logic.I|exact Kb].
      - destruct k as [|[|[|k]]]; try exact Hv; destruct Hv as (-> & _ & ->); apply gbk_in in Ib as (_ & L);
          cbn [ESAbortTrace.lvx] in L; split; (exact L || reflexivity).
      - destruct k as [|[|[|k]]]; try exact Hv.
        + destruct Hv as (-> & _ & ->). apply gbk_in in Ib as (_ & L). cbn [ESAbortTrace.lvx] in L. split; [reflexivity|exact L].
        + destruct Hv as (-> & _ & -> & _). split; [reflexivity|]. destruct (kspec a j) as (Kw & _). apply Kw. exact Kb.
    Qed.

    Theorem wcover :
      (forall p, p < lvx 0 a -> exists t, nth_error (wtrace hs a) t = Some (GCommit 0 p (o p))) /\
      (forall p, p < lvx 1 a -> exists t, nth_error (wtrace hs a) t = Some (GCommit 1 p p)) /\
      (forall p, p < lvx 4 a -> exists t, nth_error (wtrace hs a) t = Some (GCommit 2 p p)).
    Proof.
      split; [|split]; intros p L.
      - apply (tr_in _ _ _ Bk (0, p) 0); [apply gbk_in; split; [lia|exact L]|reflexivity].
      - apply (tr_in _ _ _ Bk (1, p) 0); [apply gbk_in; split; [lia|exact L]|reflexivity].
      - apply (tr_in _ _ _ Bk (4, p) 0); [apply gbk_in; split; [lia|exact L]|reflexivity].
    Qed.
  End XPG.
End XG.

(** ** Runs with clean close *)
Inductive cev := CWAbort (j : nat) | CWClean | CRClose.

Section YT.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variable ncm : X -> nat.
  Hypothesis FInit : ncm x0 = 0.
  Hypothesis NMono : forall x x', StpX x x' -> ncm x <= ncm x'.
  Variable o : nat -> nat.

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation xst := (xst X).
  Local Abbreviation yst := (yst X).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YStep := (YStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YInv := (YInv X s1 fwd wb3 P3 mr3).
  Local Abbreviation lvx := (lvx X s1 ncm).
  Local Abbreviation C a := (got (s1 (xx X a))).
  Local Abbreviation rst := (rst X wb3).

  Definition ymap (hs : list (yst * list (obs X))) : list (xst * list (obs X)) := map (fun p => (ya X (fst p), snd p)) hs.
  Definition ytrace (hs : list (yst * list (obs X))) (y : yst) : list gev := xtrace X s1 ncm o (ymap hs) (ya X y).
  Definition ywtrace (hs : list (yst * list (obs X))) (y : yst) : list gev := wtrace X s1 ncm o (ymap hs) (ya X y).
  Definition YBd (hs : list (yst * list (obs X))) (y : yst) : Prop := XBd X s1 ncm (ymap hs) (ya X y).

  Lemma ylv_mono y l y' : YStep y l y' -> forall k, lvx k (ya X y) <= lvx k (ya X y').
  Proof.
    intros St k. destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn [ya].
    - exact (xlv_mono X x0 StpX s1 fwd wb3 P3 mr3 ncm FInit NMono a l a' Sx k).
    - exact (xlv_mono X x0 StpX s1 fwd wb3 P3 mr3 ncm FInit NMono a l a' Sx k).
    - lia.
    - destruct k as [|[|[|[|[|k]]]]]; cbn [ESAbortTrace.lvx xx xn xb xa xc]; rewrite ?length_app; cbn; lia.
  Qed.

  Lemma ychn y hs : YRunH y hs -> length (got (s1 (xx X (ya X y)))) <= ncm (xx X (ya X y)) -> Chn xst 5 lvx (ya X y).
  Proof.
    intros H B. pose proof (es_yinv _ _ _ _ _ _ _ _ _ _ H) as I. pose proof (yinv_lg X s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y I) as Lg.
    destruct I as (_ & (W & E & F) & Ln & _).
    pose proof (f_equal (@length _) E) as LE. rewrite length_firstn, !length_app in LE.
    assert (Lw : length (fwds (xb X (ya X y))) = length W) by (rewrite F, length_map; reflexivity).
    intros k Lk. destruct k as [|[|[|[|k]]]]; cbn [ESAbortTrace.lvx]; lia.
  Qed.

  Theorem ylrun y hs : YRunH y hs -> YBd hs y -> LRun xst 5 lvx (map fst (ymap hs)) (ya X y).
  Proof.
    induction 1 as [|y y' hs l H IH St]; intros B.
    - apply LR0.
      + intros k. destruct k as [|[|[|[|[|k]]]]]; cbn; rewrite ?FInit, ?X0; reflexivity.
      + intros k Lk. destruct k as [|[|[|[|k]]]]; cbn; rewrite ?FInit, ?X0; cbn; lia.
    - assert (Em : map fst (ymap (hs ++ [(y, l)])) = map fst (ymap hs) ++ [ya X y]) by (unfold ymap; rewrite !map_app; reflexivity).
      assert (Bp : YBd hs y).
      { intros Y I. apply B. rewrite Em, <- app_assoc. apply in_app_or in I as [I|I]; apply in_or_app; [left; exact I|].
        right. destruct I as [<-|[]]. left. reflexivity. }
      rewrite Em. apply LRS; [exact (IH Bp)|exact (ylv_mono _ _ _ St)|].
      apply (ychn _ _ (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H St)). apply B. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma ygf y hs : YRunH y hs -> length (got (xb X (ya X y))) <= length (fwds (xb X (ya X y))).
  Proof. intros H. exact (yinv_lg X s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y (es_yinv _ _ _ _ _ _ _ _ _ _ H)). Qed.

  (** ES29 with clean close. *)
  Theorem es_y_integrity y hs : YRunH y hs -> YBd hs y -> XIntegrity X s1 ncm o (ymap hs) (ya X y).
  Proof. intros H B. exact (es_xintegrity_gen X x0 StpX s1 ncm FInit o _ _ (ylrun y hs H B) (ygf y hs H)). Qed.

  (** ** Clean-up: a path exists from every closed state *)
  Lemma ycancel x r q n s ab c z hs : YRunH (YS X (XS X x (r :: q) n s ab c) z) hs -> fcl s || z = true ->
    YRunH (YS X (XS X x q n s ab (c ++ [r])) z) (hs ++ [(YS X (XS X x (r :: q) n s ab c) z, [])]).
  Proof.
    intros H W. destruct z.
    - exact (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H (YK X StpX s1 fwd wb3 P3 mr3 x r q n s ab c)).
    - rewrite orb_false_r in W. exact (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H (YN _ _ _ _ _ _ _ _ _ _ (XK X StpX s1 fwd wb3 P3 mr3 x r q n s ab c W))).
  Qed.

  Lemma yenq x q n s ab c z hs r : YRunH (YS X (XS X x q n s ab c) z) hs -> nth_error (got (s1 x)) n = Some r ->
    YRunH (YS X (XS X x (q ++ [r]) (S n) s ab c) z) (hs ++ [(YS X (XS X x q n s ab c) z, [])]).
  Proof.
    intros H E. pose proof (XE X StpX s1 fwd wb3 P3 mr3 x q n s ab c r E) as St. destruct z.
    - refine (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H (YC _ _ _ _ _ _ _ _ _ _ St _)). intros e [].
    - exact (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H (YN _ _ _ _ _ _ _ _ _ _ St)).
  Qed.

  Lemma ycancel_all q : forall x n s ab c z hs, YRunH (YS X (XS X x q n s ab c) z) hs -> fcl s || z = true ->
    exists ext, YRunH (YS X (XS X x [] n s ab (c ++ q)) z) (hs ++ ext) /\ length ext = length q.
  Proof.
    induction q as [|r q IH]; intros x n s ab c z hs H W.
    - exists []. rewrite !app_nil_r. auto.
    - pose proof (ycancel x r q n s ab c z hs H W) as H1.
      destruct (IH x n s ab (c ++ [r]) z _ H1 W) as (ext & H2 & L). rewrite <- !app_assoc in H2.
      exists ([(YS X (XS X x (r :: q) n s ab c) z, [])] ++ ext). split; [exact H2|]. cbn. lia.
  Qed.

  Lemma yenq_cancel m : forall x n s ab c z hs, YRunH (YS X (XS X x [] n s ab c) z) hs -> fcl s || z = true ->
    length (got (s1 x)) - n = m -> n <= length (got (s1 x)) ->
    exists ext, YRunH (YS X (XS X x [] (length (got (s1 x))) s ab (c ++ skipn n (got (s1 x)))) z) (hs ++ ext) /\ length ext = 2 * m.
  Proof.
    induction m as [|m IH]; intros x n s ab c z hs H W Em Ln.
    - assert (n = length (got (s1 x))) as -> by lia. rewrite skipn_all, !app_nil_r. exists []. rewrite app_nil_r. auto.
    - destruct (nth_error (got (s1 x)) n) as [r|] eqn:Er; [|apply nth_error_None in Er; lia].
      pose proof (yenq x [] n s ab c z hs r H Er) as H1. cbn [app] in H1.
      pose proof (ycancel x r [] (S n) s ab c z _ H1 W) as H2.
      destruct (IH x (S n) s ab (c ++ [r]) z _ H2 W ltac:(lia) ltac:(lia)) as (ext & H3 & L).
      rewrite <- !app_assoc in H3. rewrite (skipn_nth_cons' _ n r Er). cbn [app] in H3 |- *.
      eexists. split; [exact H3|]. cbn. lia.
  Qed.

  (** From a state whose write side is closed, enqueue and cancel steps alone resolve every committed request. *)
  Theorem es_y_cleanup y hs : YRunH y hs -> wcl X y = true ->
    exists ext y', YRunH y' (hs ++ ext) /\ length ext = length (xq X (ya X y)) + 2 * (length (C (ya X y)) - xn X (ya X y)) /\
      xx X (ya X y') = xx X (ya X y) /\ xb X (ya X y') = xb X (ya X y) /\ xa X (ya X y') = xa X (ya X y) /\ yz X y' = yz X y /\
      xq X (ya X y') = [] /\ xn X (ya X y') = length (C (ya X y)) /\
      xc X (ya X y') = xc X (ya X y) ++ xq X (ya X y) ++ skipn (xn X (ya X y)) (C (ya X y)) /\
      forall j, j < length (C (ya X y')) -> rst y' j <> SQueued /\ rst y' j <> SUnenq.
  Proof.
    intros H W. destruct (es_yinv _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Ln & _).
    destruct y as [[x q n s ab c] z]. unfold wcl in W. cbn [ya yz xx xq xn xb xa xc] in *.
    destruct (ycancel_all q x n s ab c z hs H W) as (e1 & H1 & L1).
    destruct (yenq_cancel _ x n s ab (c ++ q) z _ H1 W eq_refl Ln) as (e2 & H2 & L2).
    rewrite <- (app_assoc hs e1 e2) in H2. exists (e1 ++ e2). eexists. split; [exact H2|]. rewrite length_app, L1, L2.
    cbn [ya yz xx xq xn xb xa xc].
    split; [lia|]. do 6 (split; [reflexivity|]). split; [rewrite <- app_assoc; reflexivity|]. intros j Lj.
    destruct (es_rst_spec X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 _ _ j H2) as (_ & _ & _ & _ & _ & Q & U).
    pose proof (yinv_qn X s1 fwd wb3 P3 mr3 _ (es_yinv _ _ _ _ _ _ _ _ _ _ H2)) as Qn. cbn [ya xn xq length] in Qn, Q, U.
    split; [intros E; apply Q in E; unfold Queued in E; cbn [ya xn] in E; lia|intros E; apply U in E; cbn [xx] in Lj; lia].
  Qed.

  (** ... but no clean-up is forced: any number of steps can follow that change no request's state. *)
  Definition bcs (s : St) : St := CompTrace.St _ _ _ (fwds s) (s_tail _ _ _ s) (fcl s) (s_dlv _ _ _ s) (got s) (s_pos _ _ _ s) true.

  Lemma ybclose x q n s ab c z hs : YRunH (YS X (XS X x q n s ab c) z) hs ->
    YRunH (YS X (XS X x q n (bcs s) ab c) z) (hs ++ [(YS X (XS X x q n s ab c) z, [OH (EBClose qwrite)])]).
  Proof.
    intros H. pose proof (XB X StpX s1 fwd wb3 P3 mr3 x q n s (bcs s) ab c (EBClose qwrite) I (SBClose _ _ _ wb3 P3 mr3 s)) as St.
    destruct z.
    - refine (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H (YC _ _ _ _ _ _ _ _ _ _ St _)). intros e [E|[]]. injection E as <-. exact I.
    - exact (YRHS _ _ _ _ _ _ _ _ _ _ _ _ H (YN _ _ _ _ _ _ _ _ _ _ St)).
  Qed.

  Theorem es_y_idle y hs m : YRunH y hs ->
    exists ext y', YRunH y' (hs ++ ext) /\ length ext = S m /\ (forall j, rst y' j = rst y j) /\
      xx X (ya X y') = xx X (ya X y) /\ wcl X y' = wcl X y.
  Proof.
    intros H. destruct y as [[x q n s ab c] z].
    assert (G : forall k, exists ext, YRunH (YS X (XS X x q n (bcs s) ab c) z) (hs ++ ext) /\ length ext = S k).
    { induction k as [|k (ext & Hk & Lk)].
      - eexists. split; [exact (ybclose x q n s ab c z hs H)|reflexivity].
      - pose proof (ybclose x q n (bcs s) ab c z _ Hk) as H'. rewrite <- app_assoc in H'.
        eexists. split; [exact H'|]. rewrite length_app, Lk. cbn. lia. }
    destruct (G m) as (ext & Hm & Lm). exists ext, (YS X (XS X x q n (bcs s) ab c) z). split; [exact Hm|]. split; [exact Lm|].
    split; [intros j; reflexivity|]. split; reflexivity.
  Qed.
End YT.

(** ** ES33: the connection's events; ES39: prefix stability and compatibility *)
Section YT2.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variable ncm : X -> nat.
  Hypothesis FInit : ncm x0 = 0.
  Hypothesis NMono : forall x x', StpX x x' -> ncm x <= ncm x'.
  Variable o : nat -> nat.

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation bclosed s := (s_bclosed byte qwrite request s).
  Local Abbreviation xst := (xst X).
  Local Abbreviation yst := (yst X).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YStep := (YStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation lvx := (lvx X s1 ncm).
  Local Abbreviation wcl := (wcl X).
  Local Abbreviation bcl := (bcl X).

  (** The write side's event: how it closed. *)
  Definition wev (y : yst) : cev := match xa X (ya X y) with Some _ => CWAbort (length (fwds (xb X (ya X y)))) | None => CWClean end.

  Definition cevs (y y' : yst) : list cev :=
    (if negb (wcl y) && wcl y' then [wev y'] else []) ++ (if negb (bcl y) && bcl y' then [CRClose] else []).

  Fixpoint cpairs (l : list yst) : list cev :=
    match l with
    | Y :: r => match r with Y' :: _ => cevs Y Y' ++ cpairs r | [] => [] end
    | [] => []
    end.

  (** The connection trace of a run. *)
  Definition ctrace (hs : list (yst * list (obs X))) (y : yst) : list cev := cpairs (map fst hs ++ [y]).

  Definition isR (c : cev) : bool := match c with CRClose => true | _ => false end.

  Lemma isR_wev y : isR (wev y) = false.
  Proof. unfold wev. destruct (xa X (ya X y)); reflexivity. Qed.

  Lemma cpairs_cc a b r : cpairs (a :: b :: r) = cevs a b ++ cpairs (b :: r).
  Proof. reflexivity. Qed.

  Lemma cpairs_snoc l Y Y' : cpairs (l ++ [Y; Y']) = cpairs (l ++ [Y]) ++ cevs Y Y'.
  Proof.
    induction l as [|a l IH]; [cbn; rewrite !app_nil_r; reflexivity|].
    destruct l as [|b l].
    - cbn. rewrite !app_nil_r. reflexivity.
    - change ((a :: b :: l) ++ [Y; Y']) with (a :: b :: (l ++ [Y; Y'])).
      change ((a :: b :: l) ++ [Y]) with (a :: b :: (l ++ [Y])).
      rewrite !cpairs_cc. change (b :: l ++ [Y; Y']) with ((b :: l) ++ [Y; Y']).
      change (b :: l ++ [Y]) with ((b :: l) ++ [Y]). rewrite IH, app_assoc. reflexivity.
  Qed.

  Lemma ctrace_snoc hs y l y' : ctrace (hs ++ [(y, l)]) y' = ctrace hs y ++ cevs y y'.
  Proof. unfold ctrace. rewrite map_app, <- app_assoc. cbn. exact (cpairs_snoc _ y y'). Qed.

  Lemma step3_bclosed s e s' : Step3 s e s' -> bclosed s = true -> bclosed s' = true.
  Proof. intros St B. inversion St; subst; cbn in *; congruence. Qed.

  Lemma bcl_mono y l y' : YStep y l y' -> bcl y = true -> bcl y' = true.
  Proof.
    intros St B. unfold ESClose.bcl in *.
    destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn [ya] in *; [| |exact B|exact B];
      destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn [xb] in *; try exact B; eapply step3_bclosed; eassumption.
  Qed.

  Lemma yinit_open : wcl (yinit X x0) = false /\ bcl (yinit X x0) = false.
  Proof. split; reflexivity. Qed.

  (** Each side's closing event occurs at most once, exactly when that side is closed, and says how. *)
  Theorem es_ctrace y hs : YRunH y hs ->
    filter isR (ctrace hs y) = (if bcl y then [CRClose] else []) /\
    filter (fun c => negb (isR c)) (ctrace hs y) = (if wcl y then [wev y] else []) /\
    (wcl y = true -> (wev y = CWClean <-> yz X y = true) /\
                     (forall j, wev y = CWAbort j <-> xa X (ya X y) <> None /\ j = length (fwds (xb X (ya X y))))).
  Proof.
    intros H. split; [|split].
    - induction H as [|y y' hs l H IH St]; [reflexivity|].
      rewrite ctrace_snoc, filter_app, IH. unfold cevs. rewrite filter_app.
      destruct (bcl y) eqn:B.
      + rewrite (bcl_mono _ _ _ St B). cbn. destruct (negb (wcl y) && wcl y'); cbn; rewrite ?isR_wev; reflexivity.
      + destruct (bcl y'); cbn; destruct (negb (wcl y) && wcl y'); cbn; rewrite ?isR_wev; reflexivity.
    - induction H as [|y y' hs l H IH St]; [reflexivity|].
      rewrite ctrace_snoc, filter_app, IH. unfold cevs. rewrite filter_app.
      pose proof (es_yinv _ _ _ _ _ _ _ _ _ _ H) as I.
      destruct (wcl y) eqn:W.
      + destruct (es_wclosed_frozen X StpX s1 fwd wb3 P3 mr3 y l y' I St W) as (W' & Fw & Ea & _).
        rewrite W'. cbn. destruct (negb (bcl y) && bcl y'); cbn; unfold wev; rewrite Ea, Fw; reflexivity.
      + destruct (wcl y'); cbn; destruct (negb (bcl y) && bcl y'); cbn; rewrite ?isR_wev; reflexivity.
    - intros W. destruct (es_yinv _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & Cl). unfold ESClose.wcl in W. unfold wev.
      destruct Cl as [(Ea & Fc & _)|(Z & r & k & Ea & _)]; rewrite Ea.
      + rewrite Fc in W. cbn in W. split; [split; auto|]. intros j. split; [discriminate|intros (N & _); contradiction].
      + split; [split; [discriminate|congruence]|]. intros j. split; [intros E; injection E as <-; split; [discriminate|reflexivity]|].
        intros (_ & ->). reflexivity.
  Qed.

  (** *** ES39: prefix stability *)
  Lemma ykind_step y hs l y' j : YRunH y hs -> YStep y l y' -> j < lvx 3 (ya X y) -> kind X (ya X y') j = kind X (ya X y) j.
  Proof.
    intros H St Lj. destruct (es_yinv _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & Cl).
    destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn [ya yz] in *; [| |reflexivity|reflexivity].
    - destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; try reflexivity; cbn [xb xa xc ESAbortTrace.lvx] in *.
      + assert (Fo : fcl s = false) by (inversion Wr; subst; assumption).
        destruct Cl as [(-> & _ & _ & Hc)|(_ & r' & k & _ & D & _)]; [|cbn [xb] in D; congruence]. rewrite (Hc eq_refl) in Lj. cbn in Lj.
        rewrite !(kind_wr X x0 ncm FInit); [reflexivity|cbn; lia|]. cbn. rewrite (proj1 (write_fwds _ _ _ _ _ _ Wr)), length_app. lia.
      + unfold kind. cbn [xb xa]. rewrite (proj1 (bev_fwds _ _ _ _ _ _ Bv Wr)). reflexivity.
      + assert (Fo : fcl s = false) by (inversion Ab; subst; assumption).
        destruct Cl as [(_ & _ & _ & Hc)|(_ & r' & k' & D & _)]; [|discriminate D]. rewrite (Hc eq_refl) in Lj. cbn in Lj.
        rewrite !(kind_wr X x0 ncm FInit); [reflexivity|cbn; lia|]. cbn. rewrite (proj2 (abort_got _ _ _ _ _ _ _ Ab)). lia.
    - destruct Cl as [(Ea & Fc & _)|(D & _)]; [|discriminate D].
      destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; try reflexivity; cbn [xb xa xc ESAbortTrace.lvx] in *.
      + exfalso. exact (nowa_write X _ Nw).
      + unfold kind. cbn [xb xa]. rewrite (proj1 (bev_fwds _ _ _ _ _ _ Bv Wr)). reflexivity.
      + exfalso. exact (nowa_abort X _ _ Nw).
  Qed.

  Lemma ykind_run y' H : YRunH y' H -> forall y, In y (map fst H ++ [y']) ->
    lvx 3 (ya X y) <= lvx 3 (ya X y') /\ forall j, j < lvx 3 (ya X y) -> kind X (ya X y') j = kind X (ya X y) j.
  Proof.
    induction 1 as [|b y' H0 l HH IH St]; intros y I.
    - destruct I as [<-|[]]. split; [lia|reflexivity].
    - rewrite map_app in I. cbn in I. rewrite <- app_assoc in I. cbn in I.
      apply in_app_or in I as [I|[<-|[<-|[]]]].
      + destruct (IH y (in_or_app _ _ _ (or_introl I))) as (Le & K). pose proof (ylv_mono X x0 StpX s1 fwd wb3 P3 mr3 ncm FInit NMono _ _ _ St 3) as M.
        split; [lia|]. intros j Lj. rewrite (ykind_step b H0 l y' j HH St ltac:(lia)). exact (K j Lj).
      + pose proof (ylv_mono X x0 StpX s1 fwd wb3 P3 mr3 ncm FInit NMono _ _ _ St 3) as M. split; [exact M|].
        intros j Lj. exact (ykind_step _ _ _ _ j HH St Lj).
      + split; [lia|reflexivity].
  Qed.

  Lemma yrunh_prefix y' H : YRunH y' H -> forall hs y l ext, H = hs ++ (y, l) :: ext -> YRunH y hs.
  Proof.
    induction 1 as [|b b' H0 l0 HH IH St]; intros hs y l ext E.
    - destruct hs; discriminate E.
    - induction ext as [|z ext' _] using rev_ind.
      + apply app_inj_tail in E as (-> & E). injection E as -> ->. exact HH.
      + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as (E & _). exact (IH _ _ _ _ E).
  Qed.

  Theorem es_ytrace_prefix y' hs y l ext : YRunH y' (hs ++ (y, l) :: ext) -> YBd X s1 ncm (hs ++ (y, l) :: ext) y' ->
    YRunH y hs /\ exists R, ytrace X s1 ncm o (hs ++ (y, l) :: ext) y' = ytrace X s1 ncm o hs y ++ R.
  Proof.
    intros H B. pose proof (yrunh_prefix _ _ H hs y l ext eq_refl) as H'.
    assert (E : map fst (ymap X (hs ++ (y, l) :: ext)) ++ [ya X y'] = map fst (ymap X hs) ++ ya X y :: (map fst (ymap X ext) ++ [ya X y'])).
    { unfold ymap. rewrite !map_app. cbn. rewrite <- app_assoc. reflexivity. }
    assert (B' : YBd X s1 ncm hs y).
    { intros Y I. apply B. rewrite E. apply in_app_or in I as [I|[<-|[]]]; apply in_or_app; [left; exact I|right; left; reflexivity]. }
    split; [exact H'|]. unfold ytrace, ESAbortTrace.xtrace, xblk.
    rewrite E, blk_app, flat_map_app. eexists. f_equal.
    apply flat_map_ext_in'. intros (k, j) I.
    apply (blk_in _ _ _ _ _ (ylrun X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono y hs H' B')) in I as (Lk & Lj).
    destruct k as [|[|[|[|[|k]]]]]; try reflexivity. cbn [evX].
    assert (Ia : In y (map fst (hs ++ (y, l) :: ext) ++ [y'])) by (rewrite map_app; cbn; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
    rewrite (proj2 (ykind_run y' _ H y Ia) j Lj). reflexivity.
  Qed.

  (** *** ES39: on an asynchronous run (ES-I/ES-II), [xtrace] is [gtrace] *)
  Lemma lvx_xl k a : lvx k (xl X a) = ESTrace.lv X s1 ncm k a.
  Proof. destruct k as [|[|[|[|[|k]]]]]; cbn; lia. Qed.

  Lemma blk_xl l : blk xst 5 lvx (map (xl X) l) = blk (ast X) 5 (ESTrace.lv X s1 ncm) l.
  Proof.
    induction l as [|a l IH]; [reflexivity|]. destruct l as [|b l]; [reflexivity|].
    change (map (xl X) (a :: b :: l)) with (xl X a :: xl X b :: map (xl X) l).
    rewrite !blk_cc. change (xl X b :: map (xl X) l) with (map (xl X) (b :: l)). rewrite IH. f_equal.
    unfold sblk, lvl. apply flat_map_ext'. intros k. rewrite !lvx_xl. reflexivity.
  Qed.

  Theorem es_xtrace_gtrace a hs : ARunH X x0 StpX s1 fwd wb3 P3 mr3 a hs -> Bd X s1 ncm hs a ->
    xtrace X s1 ncm o (map (fun p => (xl X (fst p), snd p)) hs) (xl X a) = gtrace X s1 ncm o hs a /\
    wtrace X s1 ncm o (map (fun p => (xl X (fst p), snd p)) hs) (xl X a) = gtrace X s1 ncm o hs a.
  Proof.
    intros H B. pose proof (arunh_lrun X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono a hs H B) as LR.
    assert (Eb : xblk X s1 ncm (map (fun p => (xl X (fst p), snd p)) hs) (xl X a) = ablk X s1 ncm hs a).
    { unfold xblk, ablk. rewrite map_map. cbn. change (xl X a :: []) with (map (xl X) [a]).
      rewrite <- map_map with (f := fst) (g := xl X), <- map_app. apply blk_xl. }
    assert (Ex : forall b, In b (ablk X s1 ncm hs a) -> evX X o (xl X a) b = evG o b /\ evW X o (xl X a) b = evG o b).
    { intros (k, j) I. apply (blk_in _ _ _ _ _ LR) in I as (Lk & Lj).
      destruct k as [|[|[|[|[|k]]]]]; try (split; reflexivity); try lia.
      cbn [ESTrace.lv] in Lj.
      assert (K : kind X (xl X a) j = KWr) by (unfold kind; cbn [xl xb xa]; destruct (Nat.ltb_spec j (length (fwds (ab X a)))); [reflexivity|lia]).
      unfold ESAbortTrace.evX, evW. rewrite K. split; reflexivity. }
    unfold ESAbortTrace.xtrace, wtrace, gtrace. rewrite Eb. split; apply flat_map_ext_in'; intros b I; apply Ex; exact I.
  Qed.
End YT2.
