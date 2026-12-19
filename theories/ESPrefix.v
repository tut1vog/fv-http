(** * ES22 (file ESPrefix): prefix stability of the asynchronous trace, and non-drained H2/H3 instances

    [es_trace_prefix]: if a run with history [hs] ending in [a] is a prefix
    of one with history [hs'] ending in [a'] ([Pre]), then [atrace hs a]
    and [gtrace hs a] are prefixes of [atrace hs' a'] and [gtrace hs' a']:
    extending a run never changes the events already emitted, their order
    or their identities.  [arunh_prefix]: every point of a run history is
    itself a run with the earlier part of the history, and is a [Pre] of it.

    The commit label [o] of the H2/H3 theorems is computed from the final
    front state ([nth c (h_cm S) 0]).  [gtrace_o_ext]: the trace depends on
    [o] only below the front commit counter; [es_h2_prefix], [es_h3_prefix]:
    since the front's commit log only grows, the trace of an earlier point
    with its own label is a prefix of the trace of the later point with the
    later label.  So the final-state label does not rewrite the identity of
    an earlier event.

    [es_h2_interleaved], [es_h3_interleaved]: on the real H2 and H3 front
    models (the runs of [JointRun]), an asynchronous run reaching a state
    that is not drained, with one request written and one still queued,
    with [rt_ok] -- the premises of [ESChainAsync.es_h2_async] /
    [es_h3_async] on a non-drained state. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDObsJoint SDObsH23 SDTransRun SDTransChain SDTransH23
  SDTransMulti SDTransJoint SDTransJointH H2Run H3Run JointRun ESAsync ESBlocks ESTrace ESCore ESChainAsync.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg.
Import ListNotations.

Lemma blk_app {Z} (L : nat) (lv : nat -> Z -> nat) l a m : blk Z L lv (l ++ a :: m) = blk Z L lv (l ++ [a]) ++ blk Z L lv (a :: m).
Proof.
  induction l as [|b l IH]; [reflexivity|]. destruct l as [|c l].
  - cbn [app]. rewrite !blk_cc. cbn. rewrite app_nil_r. reflexivity.
  - change ((b :: c :: l) ++ a :: m) with (b :: c :: (l ++ a :: m)). change ((b :: c :: l) ++ [a]) with (b :: c :: (l ++ [a])).
    rewrite !blk_cc. change (c :: l ++ a :: m) with ((c :: l) ++ a :: m). change (c :: l ++ [a]) with ((c :: l) ++ [a]).
    rewrite IH, app_assoc. reflexivity.
Qed.

Lemma flat_map_ext_in' {A B} (f g : A -> list B) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof. induction l as [|x l IH]; intros E; [reflexivity|]. cbn. rewrite (E x (or_introl eq_refl)), IH; [reflexivity|]. intros y I. apply E. right. exact I. Qed.

Section Gen.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variable ncm : X -> nat.
  Hypothesis FInit : ncm x0 = 0.
  Hypothesis NMono : forall x x', StpX x x' -> ncm x <= ncm x'.

  Local Abbreviation ARunH := (ARunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation hist := (list (ast X * list (obs X))).

  (** [Pre hs a hs' a']: the run [(hs, a)] is a prefix of the run [(hs', a')]. *)
  Definition Pre (hs : hist) (a : ast X) (hs' : hist) (a' : ast X) : Prop :=
    exists m, map fst hs' ++ [a'] = map fst hs ++ a :: m.

  Theorem es_trace_prefix o hs a hs' a' : Pre hs a hs' a' ->
    (exists R, atrace X s1 ncm o hs' a' = atrace X s1 ncm o hs a ++ R) /\
    (exists R, gtrace X s1 ncm o hs' a' = gtrace X s1 ncm o hs a ++ R).
  Proof.
    intros (m & E). unfold atrace, gtrace, ablk. rewrite E, blk_app, !flat_map_app. split; eexists; reflexivity.
  Qed.

  Lemma arunh_prefix a' H : ARunH a' H -> forall hs a l ext, H = hs ++ (a, l) :: ext -> ARunH a hs.
  Proof.
    induction 1 as [|b b' H0 l0 HH IH St]; intros hs a l ext E.
    - destruct hs; discriminate E.
    - induction ext as [|y ext' _] using rev_ind.
      + apply app_inj_tail in E as (-> & E). injection E as -> ->. exact HH.
      + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as (E & _). exact (IH _ _ _ _ E).
  Qed.

  Lemma pre_of hs a l ext a' : Pre hs a (hs ++ (a, l) :: ext) a'.
  Proof. exists (map fst ext ++ [a']). rewrite map_app. cbn. rewrite <- app_assoc. reflexivity. Qed.

  (** The trace depends on the label [o] only below the front commit counter. *)
  Theorem gtrace_o_ext o o' a hs : ARunH a hs -> Bd X s1 ncm hs a -> (forall c, c < lv X s1 ncm 0 a -> o c = o' c) ->
    gtrace X s1 ncm o hs a = gtrace X s1 ncm o' hs a /\ atrace X s1 ncm o hs a = atrace X s1 ncm o' hs a.
  Proof.
    intros H B Eo. unfold gtrace, atrace. split; apply flat_map_ext_in'; intros (k, j) I;
      apply (bk_in X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono a hs H B) in I as (Lk & Lj);
      destruct k as [|k]; [|reflexivity| |reflexivity]; unfold evG, evA; rewrite (Eo j Lj); reflexivity.
  Qed.

  (** A front run, with no forwarding yet, is an asynchronous run. *)
  Lemma front_arunh (Hg : forall y y', StpX y y' -> s_got _ _ _ (s1 y') = s_got _ _ _ (s1 y) \/ exists q, s_got _ _ _ (s1 y') = s_got _ _ _ (s1 y) ++ [q])
    x hx : ReachH X x0 StpX x hx -> exists hs, ARunH (AS x [] 0 (CompTrace.init byte qwrite request)) hs.
  Proof.
    induction 1 as [|y y' hx H (hs & IH) St]; [exists []; constructor|].
    destruct (Hg y y' St) as [G|(q & G)]; eexists; (eapply ARHS; [exact IH|]); [apply AF|eapply AC]; eassumption.
  Qed.
End Gen.

Section H2P.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation ARunH := (ARunH hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3).

  Lemma h2_cm x x' : Stp x x' -> exists d, h_cm x' = h_cm x ++ d.
  Proof.
    intros St. destruct St as [Y f res c' hst' I' nw _ _ _ _ _|Y e s2' _ S2]; cbn;
      eexists; first [reflexivity|rewrite app_nil_r; reflexivity].
  Qed.

  (** ES22 for H2: the trace at an earlier point of a run, with that point's own label, is a prefix of the later trace. *)
  Theorem es_h2_prefix a' hs a l ext : ARunH a' (hs ++ (a, l) :: ext) -> rt_ok (h_ws (ax hj a')) ->
    let o := fun c => nth c (h_cm (ax hj a)) 0 in let o' := fun c => nth c (h_cm (ax hj a')) 0 in
    ARunH a hs /\ exists R, gtrace hj h_s2 ncm2 o' (hs ++ (a, l) :: ext) a' = gtrace hj h_s2 ncm2 o hs a ++ R.
  Proof.
    intros H Rt o o'. set (big := hs ++ (a, l) :: ext) in *.
    pose proof (arunh_prefix _ _ _ _ _ _ _ _ a' big H hs a l ext eq_refl) as H'.
    assert (Ia : In a (map fst big ++ [a'])) by (unfold big; rewrite map_app; cbn; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
    pose proof (arunh_fin _ _ _ _ _ _ _ _ a' big H a Ia) as IF.
    destruct (es_front_proj _ _ _ _ _ _ _ _ ncm2 o' a' big H) as (Rf & _).
    destruct (hist_prefix (hinit hp) Stp h_cm h2_cm (ax hj a') (fhist hj big) Rf (ax hj a) IF) as (_ & d & Ecm).
    destruct (hist_prefix (hinit hp) Stp h_ws (h2_ws p r limit early hostv buffering part hp ch wb mr2) (ax hj a') (fhist hj big) Rf (ax hj a) IF)
      as (_ & dw & Ews).
    assert (Rta : rt_ok (h_ws (ax hj a))) by (unfold rt_ok in *; rewrite Ews in Rt; apply Forall_app in Rt; tauto).
    pose proof (h2_bd p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 fwd wb3 P3 mr3 a hs H' Rta) as B.
    destruct (es_trace_prefix hj h_s2 ncm2 o' hs a big a' (pre_of _ hs a l ext a')) as (_ & R & ER).
    destruct (gtrace_o_ext _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) (h2_nmono p r limit early hostv buffering part hp ch wb mr2)
                o o' a hs H' B) as (Eo & _).
    { intros c Lc. cbn [lv] in Lc. unfold ncm2 in Lc. unfold o, o'. rewrite Ecm, app_nth1 by exact Lc. reflexivity. }
    split; [exact H'|]. exists R. rewrite ER, Eo. reflexivity.
  Qed.
End H2P.

Section H3P.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation ARunH := (ARunH g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3).
  Local Abbreviation cm X := (t_cm (j_h3 (g_s X))).

  Lemma h3_cm x x' : Stp3 x x' -> exists d, cm x' = cm x ++ d.
  Proof.
    intros St. destruct St as [Z t' nw ev L _|Z e s2' _ _]; cbn; [|exists []; rewrite app_nil_r; reflexivity].
    destruct L as [|t1 t' nw Hs _]; cbn; [exists []; rewrite app_nil_r; reflexivity|].
    destruct Hs; cbn; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity].
  Qed.

  Theorem es_h3_prefix a' hs a l ext : ARunH a' (hs ++ (a, l) :: ext) -> rt_ok (gw (ax g3 a')) ->
    let o := fun c => nth c (cm (ax g3 a)) 0 in let o' := fun c => nth c (cm (ax g3 a')) 0 in
    ARunH a hs /\ exists R, gtrace g3 gs2 ncm3 o' (hs ++ (a, l) :: ext) a' = gtrace g3 gs2 ncm3 o hs a ++ R.
  Proof.
    intros H Rt o o'. set (big := hs ++ (a, l) :: ext) in *.
    pose proof (arunh_prefix _ _ _ _ _ _ _ _ a' big H hs a l ext eq_refl) as H'.
    assert (Ia : In a (map fst big ++ [a'])) by (unfold big; rewrite map_app; cbn; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
    pose proof (arunh_fin _ _ _ _ _ _ _ _ a' big H a Ia) as IF.
    destruct (es_front_proj _ _ _ _ _ _ _ _ ncm3 o' a' big H) as (Rf & _).
    destruct (hist_prefix (g3init t0) Stp3 (fun X => cm X) h3_cm (ax g3 a') (fhist g3 big) Rf (ax g3 a) IF) as (_ & d & Ecm).
    destruct (hist_prefix (g3init t0) Stp3 gw (h3_ws lim early reject mp qpf sget promised hostv buffering part wb mr2)
                (ax g3 a') (fhist g3 big) Rf (ax g3 a) IF) as (_ & dw & Ews).
    assert (Rta : rt_ok (gw (ax g3 a))) by (unfold rt_ok in *; rewrite Ews in Rt; apply Forall_app in Rt; tauto).
    pose proof (h3_bd lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 fwd wb3 P3 mr3 a hs H' Rta) as B.
    destruct (es_trace_prefix g3 gs2 ncm3 o' hs a big a' (pre_of _ hs a l ext a')) as (_ & R & ER).
    destruct (gtrace_o_ext _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl (h3_nmono lim early reject mp qpf sget promised hostv buffering part wb mr2)
                o o' a hs H' B) as (Eo & _).
    { intros c Lc. cbn [lv] in Lc. unfold ncm3 in Lc. unfold o, o'. rewrite Ecm, app_nth1 by exact Lc. reflexivity. }
    split; [exact H'|]. exists R. rewrite ER, Eo. reflexivity.
  Qed.
End H3P.

(** ** Non-drained, interleaved runs on the real H2 and H3 front models *)
Local Abbreviation ini := (CompTrace.init byte qwrite request).

Theorem es_h2_interleaved :
  let fw := ChainTrace.fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists a hs, ARunH hj (hinit Hpack.p_std) Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) a hs /\
    rt_ok (h_ws (ax hj a)) /\ ~ Drained hj h_s2 a /\
    length (s_got _ _ _ (h_s2 (ax hj a))) = 2 /\ length (s_fwd _ _ _ (ab hj a)) = 1 /\ length (aq hj a) = 1.
Proof.
  intros fw Stp. destruct h2_joint_run as (S & s3 & HS & Rt & Ok & _ & L1 & _ & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  pose proof (run_d_reach S HS) as HR. apply h2_joint_iff in HR as (hx0 & Hx0).
  destruct (front_arunh hj (hinit Hpack.p_std) Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)
              (h2_fgot _ _ _ _ _ _ _ _ _ ReqFwdSp.qw_bytes_sp (spec_full_mr strict)) S hx0 Hx0) as (hs & H0).
  destruct (s_got _ _ _ (h_s2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. fold fw in Q1.
  set (sa := CompTrace.St byte qwrite request [fw r1] [] false 0 [] 0 false).
  assert (Wa : CompTrace.Step _ _ _ ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) ini (EWrite qwrite (fw r1)) sa)
    by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H0 (AE hj Stp h_s2 fw _ _ _ S [] 0 ini r1 ltac:(rewrite EG; reflexivity))) as H1.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (AE hj Stp h_s2 fw _ _ _ S [r1] 1 ini r2 ltac:(rewrite EG; reflexivity))) as H2.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H2 (AD hj Stp h_s2 fw _ _ _ S r1 [r2] 2 ini sa Wa)) as H3.
  eexists; eexists. split; [exact H3|]. cbn [ESAsync.ax ESAsync.ab ESAsync.aq]. split; [exact Rt|].
  split; [intros (D & _); discriminate D|]. rewrite EG. auto.
Qed.

Theorem es_h3_interleaved :
  let fw := ChainTrace.fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists a hs, ARunH g3 (g3init QpackH3.ex_t0) Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) a hs /\
    rt_ok (gw (ax g3 a)) /\ ~ Drained g3 gs2 a /\
    length (s_got _ _ _ (gs2 (ax g3 a))) = 2 /\ length (s_fwd _ _ _ (ab g3 a)) = 1 /\ length (aq g3 a) = 1.
Proof.
  intros fw Stp3. destruct h3_joint_run as (S & s3 & HS & Rt & Ok & _ & L1 & _ & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  pose proof (run3_reach S HS) as HR. apply h3_joint_iff in HR as (Y & hx0 & <- & Hx0).
  destruct (front_arunh g3 (g3init QpackH3.ex_t0) Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)
              (h3_fgot _ _ _ _ _ _ _ _ _ _ ReqFwdSp.qw_bytes_sp (spec_full_mr strict)) Y hx0 Hx0) as (hs & H0).
  change (j_s2 (g_s Y)) with (gs2 Y) in *.
  destruct (s_got _ _ _ (gs2 Y)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. fold fw in Q1.
  set (sa := CompTrace.St byte qwrite request [fw r1] [] false 0 [] 0 false).
  assert (Wa : CompTrace.Step _ _ _ ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) ini (EWrite qwrite (fw r1)) sa)
    by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H0 (AE g3 Stp3 gs2 fw _ _ _ Y [] 0 ini r1 ltac:(rewrite EG; reflexivity))) as H1.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (AE g3 Stp3 gs2 fw _ _ _ Y [r1] 1 ini r2 ltac:(rewrite EG; reflexivity))) as H2.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H2 (AD g3 Stp3 gs2 fw _ _ _ Y r1 [r2] 2 ini sa Wa)) as H3.
  eexists; eexists. split; [exact H3|]. cbn [ESAsync.ax ESAsync.ab ESAsync.aq]. split; [exact Rt|].
  split; [intros (D & _); discriminate D|]. rewrite EG. auto.
Qed.
