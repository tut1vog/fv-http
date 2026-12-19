(** * ES56 (file ESRetryExec): ES-III-B runs are runs of the identity model

    ES48 ([ESRetryEmbed.es_y_retry_embed]) is a statement about states:
    every reachable state of ES-III-B, read as a state of the identity
    model ([yemb]), satisfies its invariants.  This file proves the
    execution-level statement.

    Forward ([es_y_rrun]): for every run of ES-III-B ([ESClose.YRunH])
    there is a run of the identity model ([ESRetry.RRun]) that ends in
    [yemb y] and contains no retry, so it is authorized under [NoRetry].
    One step of ES-III-B is matched by a path of the identity model: a
    front commit by [RFront], an enqueue by [RFirst], a back-end read by
    [RBack], and every other change of the requests' states (a delivery
    covering several requests, a close of the read side affecting every
    request on the connection) by single [RAdv] and [RClose] steps
    ([ESRetrySim.es_sync]).

    Backward: not every run of the identity model without retries comes
    from ES-III-B.  [es_y_image_shape] lists what every image [yemb y]
    has and the identity model does not impose: all attempts share one
    read side (one connection), the commits are the attempts
    [0, 1, ..., g-1] in this order (one FIFO connection), and the
    states are ordered along the queue.  [ESRetryWitness2.w_not_image]
    is a run without retries that violates them.  So the forward
    direction holds unconditionally, the backward direction only for
    abstract runs of this shape, and even then the abstract model does
    not record bytes, so the shape is necessary, not sufficient. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompRefine CompTrace SDTransJoint ESAsync ESAbort ESClose ESCloseTrace
  ESRetry ESRetryEmbed ESRetrySim.
Import ListNotations.

(** What every image of ES-III-B has and the identity model does not impose. *)
Definition ImageShape {Q Q'} (s : rs Q Q') : Prop :=
  (forall i x, nth_error (ra _ _ s) i = Some x -> a_lid x = i /\ a_kind x = AFirst) /\
  (forall i j x x', nth_error (ra _ _ s) i = Some x -> nth_error (ra _ _ s) j = Some x' -> a_rcl x = a_rcl x') /\
  (forall k e, nth_error (rk _ _ s) k = Some e -> fst e = k) /\
  (forall i x, nth_error (ra _ _ s) i = Some x -> (a_st x = SCommitted <-> i < length (rk _ _ s))).

Section Exec.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].

  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation dlv s := (s_dlv byte qwrite request s).
  Local Abbreviation bcls s := (s_bclosed byte qwrite request s).
  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation C a := (got (s1 (xx X a))).
  Local Abbreviation RStarN := (RStarN request request).
  Local Abbreviation NoRetryH := (NoRetryH request request).

  Definition xatt (a : xst X) (j : nat) : att := At j AFirst (rstx X wb3 a j) (bcls (xb X a)).
  Definition xemb (a : xst X) : rs request request :=
    RS _ _ (C a) (map (xatt a) (seq 0 (xn X a))) (combine (seq 0 (length (got (xb X a)))) (got (xb X a))).

  Lemma yemb_xemb y : yemb X s1 wb3 y = xemb (ya X y).
  Proof. reflexivity. Qed.

  Lemma nth_xatt a n i : nth_error (map (xatt a) (seq 0 n)) i = if Nat.ltb i n then Some (xatt a i) else None.
  Proof.
    rewrite nth_error_map. destruct (Nat.ltb_spec i n).
    - rewrite nth_error_seq. destruct (Nat.ltb_spec i n); [reflexivity|lia].
    - rewrite (proj2 (nth_error_None (seq 0 n) i)) by (rewrite length_seq; lia). reflexivity.
  Qed.

  Lemma rstx_committed a j : rstx X wb3 a j = SCommitted <-> j < length (got (xb X a)).
  Proof.
    unfold rstx, rstp, rrest. destruct (Nat.ltb_spec j (length (got (xb X a)))); [tauto|].
    split; [|lia]. intros E. exfalso.
    destruct (Nat.ltb_spec j (length (fwds (xb X a)))); [destruct (Nat.leb _ _); discriminate E|].
    destruct (_ && _); [discriminate E|]. destruct (Nat.ltb_spec j (nres X a)); [discriminate E|].
    destruct (Nat.ltb_spec j (xn X a)); discriminate E.
  Qed.

  Lemma combine_seq_snoc_gen {A} (l : list A) q b :
    combine (seq b (length (l ++ [q]))) (l ++ [q]) = combine (seq b (length l)) l ++ [(b + length l, q)].
  Proof.
    revert b. induction l as [|z l IH]; intros b; cbn; [rewrite Nat.add_0_r; reflexivity|].
    f_equal. rewrite IH, Nat.add_succ_r. reflexivity.
  Qed.

  Lemma combine_seq_snoc {A} (l : list A) q :
    combine (seq 0 (length (l ++ [q]))) (l ++ [q]) = combine (seq 0 (length l)) l ++ [(length l, q)].
  Proof. exact (combine_seq_snoc_gen l q 0). Qed.

  Definition Adv (a a' : xst X) : Prop := forall j, adv (rstx X wb3 a j) (rstx X wb3 a' j).

  (** Same requests enqueued, same commits: only states and read sides move. *)
  Lemma sync_gen a a' c : Adv a a' -> xn X a' = xn X a -> got (xb X a') = got (xb X a) ->
    (bcls (xb X a) = true -> bcls (xb X a') = true) ->
    exists h, RStarN (RS _ _ c (ra _ _ (xemb a)) (rk _ _ (xemb a))) h (RS _ _ c (ra _ _ (xemb a')) (rk _ _ (xemb a'))) /\ NoRetryH h.
  Proof.
    intros A En Eg B. apply es_sync. split; [reflexivity|]. split; [cbn [rk xemb]; rewrite Eg; reflexivity|].
    split; [cbn [ra xemb]; rewrite !length_map, !length_seq; exact En|].
    intros i x x' E E'. cbn [ra xemb] in E, E'. rewrite nth_xatt in E, E'. rewrite En in E'.
    destruct (Nat.ltb_spec i (xn X a)); [|discriminate E]. injection E as <-. injection E' as <-.
    unfold SyncOK, xatt. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [exact B|]. split; [apply A|].
    intros Cm. apply rstx_committed. apply rstx_committed in Cm. rewrite <- Eg. exact Cm.
  Qed.

  Lemma path_cat s h1 s1' h2 s' : RStarN s h1 s1' -> NoRetryH h1 -> RStarN s1' h2 s' -> NoRetryH h2 ->
    exists h, RStarN s h s' /\ NoRetryH h.
  Proof. intros P1 N1 P2 N2. exists (h1 ++ h2). split; [exact (rstar_trans _ _ _ _ _ _ _ P1 P2)|exact (noretry_app _ _ _ _ N1 N2)]. Qed.

  Lemma nr_front x q : NoRetryH [(x, RFront request request q)].
  Proof. apply noretry_one. intros l E. discriminate E. Qed.
  Lemma nr_first x i : NoRetryH [(x, RFirst request request i)].
  Proof. apply noretry_one. intros l E. discriminate E. Qed.
  Lemma nr_back x i q : NoRetryH [(x, RBack request request i q)].
  Proof. apply noretry_one. intros l E. discriminate E. Qed.

  (** Facts of a reachable extended state used below. *)
  Definition Facts (a : xst X) : Prop :=
    xn X a = nres X a + length (xq X a) /\ length (got (xb X a)) <= length (fwds (xb X a)) /\
    Reach byte qwrite request wb3 P3 mr3 (xb X a).

  Lemma xstep_path a l a' : XStep X StpX s1 fwd wb3 P3 mr3 a l a' -> Adv a a' -> Facts a -> Facts a' ->
    (bcls (xb X a) = true -> bcls (xb X a') = true) ->
    exists h, RStarN (xemb a) h (xemb a') /\ NoRetryH h.
  Proof.
    intros Xs A (Qn & Lg & Ra) (Qn' & Lg' & Ra') B.
    destruct Xs as [x x' q n s ab c Sx Eg|x x' q n s ab c r Sx Eg|x q n s ab c r En|x r q n s s' ab c Sw
                   |x q n s s' ab c e Be Sb|x r q n s s' k c Sa|x r q n s ab c Fc].
    - (* front step, no commit *)
      change (xemb (XS X x' q n s ab c)) with (RS _ _ (got (s1 x')) (ra _ _ (xemb (XS X x' q n s ab c))) (rk _ _ (xemb (XS X x' q n s ab c)))).
      change (xemb (XS X x q n s ab c)) with (RS _ _ (got (s1 x)) (ra _ _ (xemb (XS X x q n s ab c))) (rk _ _ (xemb (XS X x q n s ab c)))).
      rewrite Eg. exact (sync_gen _ _ _ A eq_refl eq_refl (fun b => b)).
    - (* front commit *)
      destruct (sync_gen (XS X x q n s ab c) (XS X x' q n s ab c) (got (s1 x')) A eq_refl eq_refl (fun b => b)) as (h & P & N).
      change (xemb (XS X x' q n s ab c)) with (RS _ _ (got (s1 x')) (ra _ _ (xemb (XS X x' q n s ab c))) (rk _ _ (xemb (XS X x' q n s ab c)))).
      rewrite Eg. rewrite Eg in P.
      exact (path_cat _ _ _ _ _ (rstar_one _ _ _ _ _ (SFront _ _ _ _ _ r)) (nr_front _ _) P N).
    - (* enqueue: the first attempt of request n *)
      assert (Ln : n < length (got (s1 x))) by exact (nth_some_lt _ _ _ En).
      assert (F : RStep request request (xemb (XS X x q n s ab c)) (RFirst _ _ n)
                    (RS _ _ (got (s1 x)) (map (xatt (XS X x q n s ab c)) (seq 0 n) ++ [At n AFirst SQueued false])
                        (combine (seq 0 (length (got s))) (got s)))).
      { apply SFirst; [exact Ln|]. intros y Iy. apply in_map_iff in Iy as (j & <- & Ij). apply in_seq in Ij. cbn. lia. }
      match type of F with RStep _ _ _ _ ?t => assert (S2 : exists h, RStarN t h (xemb (XS X x (q ++ [r]) (S n) s ab c)) /\ NoRetryH h) end.
      { apply es_sync. split; [reflexivity|]. split; [reflexivity|].
           split; [cbn [ra xemb xn]; rewrite length_app, !length_map, !length_seq; cbn; lia|].
           intros i y y' E E'. cbn [ra xemb xn] in E, E'. rewrite nth_xatt in E'.
           destruct (Nat.ltb_spec i (S n)); [|discriminate E']. injection E' as <-.
           destruct (Nat.ltb_spec i n).
           - rewrite nth_error_app1 in E by (rewrite length_map, length_seq; exact H0). rewrite nth_xatt in E.
             destruct (Nat.ltb_spec i n); [|lia]. injection E as <-. unfold SyncOK, xatt. cbn.
             split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. split; [apply A|].
             intros Cm. apply rstx_committed in Cm. apply rstx_committed. exact Cm.
           - assert (i = n) as -> by lia. rewrite nth_error_app2 in E by (rewrite length_map, length_seq; lia).
             rewrite length_map, length_seq, Nat.sub_diag in E. cbn in E. injection E as <-.
             unfold xatt. cbn in Qn', Lg' |- *. unfold ESClose.nres in Qn'. cbn in Qn'.
             assert (Rq : rstx X wb3 (XS X x (q ++ [r]) (S n) s ab c) n = SQueued).
             { unfold ESClose.nres in Qn. cbn [xn xq xb xa xc] in Qn, Lg.
               unfold rstx, rstp, rrest, ESClose.nres. cbn [xb xa xn xc].
               destruct (Nat.ltb_spec n (length (got s))); [lia|]. destruct (Nat.ltb_spec n (length (fwds s))); [lia|].
               destruct ab; cbn [obool olist length] in *.
               + destruct (Nat.eqb_spec n (length (fwds s))); [lia|]. cbn [andb].
                 destruct (Nat.ltb_spec n (length (fwds s) + 1 + length c)); [lia|]. destruct (Nat.ltb_spec n (S n)); [reflexivity|lia].
               + cbn [andb]. destruct (Nat.ltb_spec n (length (fwds s) + 0 + length c)); [lia|].
                 destruct (Nat.ltb_spec n (S n)); [reflexivity|lia]. }
             unfold SyncOK. cbn. rewrite Rq. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|].
             split; [apply adv_refl|discriminate]. }
      destruct S2 as (h2 & P2 & N2). exact (path_cat _ _ _ _ _ (rstar_one _ _ _ _ _ F) (nr_first _ _) P2 N2).
    - (* write *)
      assert (Eg : got s' = got s) by (inversion Sw; reflexivity).
      assert (Bs : bcls s' = bcls s) by (inversion Sw; reflexivity).
      exact (sync_gen _ _ _ A eq_refl Eg (fun b => eq_trans Bs b)).
    - (* back-end event *)
      destruct Sb as [s0 w Pw Fc|s0 w k Pw Fc Lk|s0 d L1 L2|s0 q0 r0 c0 Bc Mr|s0 Bc Mr|s0|s0 Bc Mr]; try destruct Be.
      + exact (sync_gen _ _ _ A eq_refl eq_refl (fun b => b)).
      + (* a read accepts: commit of attempt g *)
        set (g := length (got s0)).
        cbn [xb] in Lg, Lg', Qn, Qn'. cbn [got fwds] in Lg'. rewrite length_app in Lg'. cbn [length] in Lg'.
        unfold ESClose.nres in Qn. cbn [xb xa xc xq xn] in Qn.
        assert (Lgn : g < n) by (unfold g; destruct ab; cbn [olist length] in Qn; lia).
        assert (Lf : g < length (fwds s0)) by (cbn in Lg'; unfold g; lia).
        assert (Dg : rstx X wb3 (XS X x q n s0 ab c) g = SDelivered).
        { pose proof (committed_delivered _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ g Ra') as D.
          specialize (D ltac:(cbn; rewrite length_app; cbn; unfold g; lia)). cbn [xb s_fwd s_dlv s_got] in D.
          unfold rstx, rstp. cbn [xb]. rewrite Nat.ltb_irrefl. destruct (Nat.ltb_spec g (length (fwds s0))); [|lia].
          destruct (Nat.leb_spec (length (carrier wb3 (firstn (S g) (fwds s0)))) (dlv s0)); [reflexivity|lia]. }
        assert (Bk : RStep request request (xemb (XS X x q n s0 ab c)) (RBack _ _ g q0)
                       (RS _ _ (got (s1 x)) (upd (map (xatt (XS X x q n s0 ab c)) (seq 0 n)) g (At g AFirst SCommitted false))
                           (combine (seq 0 g) (got s0) ++ [(g, q0)]))).
        { replace (At g AFirst SCommitted false) with (At (a_lid (xatt (XS X x q n s0 ab c) g)) (a_kind (xatt (XS X x q n s0 ab c) g))
                                                         SCommitted false) by reflexivity.
          apply SBack; [rewrite nth_xatt; destruct (Nat.ltb_spec g n); [reflexivity|lia]|exact Dg|exact Bc]. }
        match goal with |- exists h, RStarN _ h ?tg /\ _ =>
          match type of Bk with RStep _ _ _ _ ?t => assert (S2 : exists h, RStarN t h tg /\ NoRetryH h) end end.
        { apply es_sync. split; [reflexivity|].
             split; [cbn [rk xemb xb got]; rewrite combine_seq_snoc; reflexivity|].
             split; [cbn [ra xemb xn]; rewrite upd_length, !length_map, !length_seq; [reflexivity|rewrite length_map, length_seq; lia]|].
             intros i y y' E E'. cbn [ra xemb xn] in E, E'. rewrite nth_xatt in E'.
             rewrite nth_upd in E by (rewrite length_map, length_seq; lia).
             destruct (Nat.ltb_spec i n); [|discriminate E']. injection E' as <-.
             destruct (Nat.eqb_spec i g).
             - subst i. injection E as <-. unfold SyncOK, xatt. cbn.
               assert (Cg : rstx X wb3 (XS X x q n (St byte qwrite request (fwds s0) (s_tail _ _ _ s0) (s_fclosed _ _ _ s0) (dlv s0)
                                (got s0 ++ [q0]) (s_pos _ _ _ s0 + (length (avail _ _ _ wb3 s0) - length r0)) c0) ab c) g = SCommitted)
                 by (apply rstx_committed; cbn; rewrite length_app; cbn; unfold g; lia).
               rewrite Cg. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [apply adv_refl|auto].
             - rewrite nth_xatt in E. destruct (Nat.ltb_spec i n); [|lia]. injection E as <-. unfold SyncOK, xatt. cbn.
               split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Bc; discriminate|]. split; [apply A|].
               intros Cm. apply rstx_committed in Cm. apply rstx_committed. cbn in Cm |- *. rewrite length_app in Cm. cbn in Cm.
               unfold g in n0. lia. }
        destruct S2 as (h2 & P2 & N2). exact (path_cat _ _ _ _ _ (rstar_one _ _ _ _ _ Bk) (nr_back _ _ _) P2 N2).
      + exact (sync_gen _ _ _ A eq_refl eq_refl (fun _ => eq_refl)).
      + exact (sync_gen _ _ _ A eq_refl eq_refl (fun _ => eq_refl)).
      + exact (sync_gen _ _ _ A eq_refl eq_refl (fun b => b)).
    - (* abort *)
      assert (Eg : got s' = got s) by (inversion Sa; reflexivity).
      assert (Bs : bcls s' = bcls s) by (inversion Sa; reflexivity).
      exact (sync_gen _ _ _ A eq_refl Eg (fun b => eq_trans Bs b)).
    - (* cancel *)
      exact (sync_gen _ _ _ A eq_refl eq_refl (fun b => b)).
  Qed.
  Lemma facts_y y : YInv X s1 fwd wb3 P3 mr3 y -> Facts (ya X y).
  Proof.
    intros I. split; [exact (yinv_qn _ _ _ _ _ _ _ I)|]. split; [exact (yinv_lg _ _ _ _ _ _ _ _ Hf3 Hs3 _ I)|exact (proj1 I)].
  Qed.

  Lemma yemb_init : yemb X s1 wb3 (yinit X x0) = @rinit request request.
  Proof. unfold yemb, yinit, xinit. cbn. rewrite X0. reflexivity. Qed.

  (** ES56, forward: every run of ES-III-B is matched by a run of the identity model without retries. *)
  Theorem es_y_rrun y hs : YRunH y hs -> exists h, RRun request request (yemb X s1 wb3 y) h /\ NoRetryH h.
  Proof.
    induction 1 as [|y y' hs l R IH St].
    - exists []. split; [rewrite yemb_init; exact (RR0 _ _)|exact (noretry_nil _ _)].
    - destruct IH as (h & Rr & N).
      pose proof (es_yinv _ _ _ _ _ _ _ _ _ _ R) as I. pose proof (yinv_step _ _ _ _ _ _ _ _ _ _ I St) as I'.
      assert (A : Adv (ya X y) (ya X y')) by (intros j; exact (ystep_adv _ _ _ _ _ _ _ _ _ Hf3 Hs3 _ _ _ j I St)).
      assert (B : bcls (xb X (ya X y)) = true -> bcls (xb X (ya X y')) = true) by exact (bcl_mono _ _ _ _ _ _ _ _ _ _ St).
      assert (P : exists h', RStarN (xemb (ya X y)) h' (xemb (ya X y')) /\ NoRetryH h').
      { pose proof (facts_y _ I) as F. pose proof (facts_y _ I') as F'.
        destruct St as [a l a' Xs|a l a' Xs _|a _ _ _|x r q n s ab c]; cbn [ya] in *.
        - exact (xstep_path _ _ _ Xs A F F' B).
        - exact (xstep_path _ _ _ Xs A F F' B).
        - exists []. split; [exact (RN0 _ _ _)|exact (noretry_nil _ _)].
        - exact (sync_gen _ _ _ A eq_refl eq_refl B). }
      destruct P as (h' & P & N'). exists (h ++ h'). split.
      + exact (rrun_ext _ _ _ _ _ _ Rr P).
      + exact (noretry_app _ _ _ _ N N').
  Qed.

  (** Hence the matching run is authorized under every policy, [NoRetry] included. *)
  Corollary es_y_rrun_auth y hs : YRunH y hs ->
    exists h, RRun request request (yemb X s1 wb3 y) h /\ forall Pol, Authorized request request Pol h.
  Proof.
    intros R. destruct (es_y_rrun y hs R) as (h & Rr & N). exists h. split; [exact Rr|].
    intros Pol. exact (authorized_noretry _ _ Pol h N).
  Qed.
  (** ES56, backward (necessary condition): every image is one FIFO connection. *)
  Theorem es_y_image_shape y : ImageShape (yemb X s1 wb3 y).
  Proof.
    rewrite yemb_xemb. set (a := ya X y). unfold ImageShape. cbn [ra rk xemb].
    split; [|split; [|split]].
    - intros i x E. rewrite nth_xatt in E. destruct (Nat.ltb i (xn X a)); [|discriminate E]. injection E as <-. split; reflexivity.
    - intros i j x x' E E'. rewrite nth_xatt in E, E'.
      destruct (Nat.ltb i (xn X a)); [|discriminate E]. destruct (Nat.ltb j (xn X a)); [|discriminate E'].
      injection E as <-. injection E' as <-. reflexivity.
    - intros k e E. destruct e as [i v]. apply nth_combine_seq in E. destruct E as (-> & _). reflexivity.
    - intros i x E. rewrite nth_xatt in E. destruct (Nat.ltb i (xn X a)); [|discriminate E]. injection E as <-. cbn [a_st xatt].
      rewrite rstx_committed, length_combine, length_seq, Nat.min_id. reflexivity.
  Qed.
End Exec.
