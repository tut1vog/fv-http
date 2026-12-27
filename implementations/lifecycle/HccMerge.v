(** * IV737: from one response per request to several events

    [base] is an observation of a run without informational responses, as
    [HccClose.hcc_ctl]: message [i] has instance 0 alone.  [HccExpand.obs5]
    is one with a list of events on either connection.  Here the second is
    put together from the first:
    - the final event with number [i] has the views that response [i] has
      in [base];
    - an event for a 100 has [iview]: status 100, the method of the request,
      "informational", no content, and not the end of the connection;
    - requests, readings in progress and forwardings are those of [base].

    [merged]: if [base] is well-formed and consistent, and the events have
    the [Shape] of [HccExpand], then so is [obs5]; and if [base] is complete,
    [obs5] is.  Nothing of HCC v1 is changed or chosen here: that no request
    has both a relayed and an own response is asked by [Shape].

    General: it names no program.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Spec Response RHccI RHop4 RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop3 HCCv1.
From IVLife Require Import HapFwdObs HapRespObs HccConn RespEvents HccExpand.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R4 := RHop4.

Definition iview (m : bytes) : rview := RV (Some 100) (Some m) (Some Interim) (Some NoBody) (Some false).
Definition nil_view : rview := RV None None None None None.
Definition ex_view (mt : nat -> bytes) (V : list rview) (x : ev) : rview := if ev_fin x then nth (ev_no x) V nil_view else iview (mt (ev_no x)).
Definition code_of (r : rview) : nat := match rs r with Some s => s | None => 0 end.
Lemma ex_nth mt V l p r : nth_error (map (ex_view mt V) l) p = Some r -> exists x, nth_error l p = Some x /\ r = ex_view mt V x.
Proof. rewrite nth_error_map. destruct (nth_error l p) as [x|]; [|discriminate]. intros E. injection E as <-. eauto. Qed.
Lemma ex_fin mt V x r : ev_fin x = true -> nth_error V (ev_no x) = Some r -> ex_view mt V x = r.
Proof. intros F E. unfold ex_view. rewrite F. exact (nth_error_nth _ _ nil_view E). Qed.
Lemma ex_int mt V x : ev_fin x = false -> ex_view mt V x = iview (mt (ev_no x)).
Proof. intros F. unfold ex_view. rewrite F. reflexivity. Qed.
Lemma iview_full m : rfullc (iview m). Proof. repeat split; discriminate. Qed.
Lemma last_ends (l : list ev) x : Counted l -> (exists l0 z, l = l0 ++ [z] /\ ev_fin z = true) -> forall p, nth_error l p = Some x -> ev_fin x = true -> (S (ev_no x) = length (finals l) <-> S p = length l).
Proof.
  intros C (l0 & z & E & Fz) p Ep F. assert (Ez : nth_error l (length l0) = Some z) by (rewrite E; apply nth_new). assert (Nz : S (ev_no z) = length (finals l)).
  { rewrite (C _ _ Ez), E, firstn_old, firstn_all, finals_app, length_app by lia. cbn. rewrite Fz. cbn. lia. }
  assert (Ll : length l = S (length l0)) by (rewrite E, length_app; cbn; lia). split; intros Q.
  - pose proof (counted_one l C p (length l0) x z Ep Ez F Fz ltac:(lia)). lia.
  - assert (p = length l0) as -> by lia. congruence.
Qed.

Section MERGE.
Variables (o u : @iobs qview) (fqs : list ((nat * nat) * nat)) (fr0 : list ((nat * nat) * nat * (nat * nat))) (own0 : list (nat * nat)) (st0 : list ((nat * nat) * nat)).
Variables (cpl upl : list RHccI.span) (c nr : nat) (Wc Rc Wu Ru : list rview) (b1 b2 : bool).
Definition base : HCCv1.Observation := RH (Hop5 (R4.Hop4 [(o, [])] u [] fqs [] fr0 own0 [] st0 true true []) [(b1, [])] (b2, [])) [views_of cpl c Wc Rc] (views_of upl nr Wu Ru).
Hypotheses (Wf : HCCv1.WF base) (Cs : HCCv1.Consistent base).
Hypotheses (Go : ig o = made_for cpl) (Co : ic o = taken_as (firstn c cpl)) (Gu : ig u = made_for upl) (Cu : ic u = taken_as (firstn nr upl)).
Hypotheses (Lw : length Wc = length cpl) (Lc : length Rc = length (firstn c cpl)) (Lu : length Wu = length upl) (Lr : length Ru = length (firstn nr upl)).
(** The events. *)
Variables (who : list nat) (U : list ev) (cu : nat) (W : list wev) (cd : nat) (mth mtu : nat -> bytes).
Local Abbreviation R := (firstn cu U).
Hypotheses (Sh : Shape who U cu W) (Nw : length (finals (evs W)) = length cpl) (Nc : length (finals (firstn cd (evs W))) = length (firstn c cpl)).
Hypotheses (Nu : length (finals U) = length upl) (Nr : length (finals R) = length (firstn nr upl)).
Hypotheses (Ew : b1 = true -> exists l z, evs W = l ++ [z] /\ ev_fin z = true) (Eu' : b2 = true -> exists l z, U = l ++ [z] /\ ev_fin z = true).
Hypotheses (So : Seq (map ev_at (evs W))) (Su : Seq (map ev_at U)).
Variables (wo wu : list (RHccI.span * qview)).
Hypotheses (Eo : iw o = Some wo) (Eu : iw u = Some wu).
Hypotheses (Bo : forall x, In x (evs W) -> ev_no x < length wo) (Bu : forall x, In x U -> ev_no x < length wu).
Hypothesis Fq : forall k i, nth_error who k = Some i -> k < length wu -> In ((0, i), k) fqs.
Hypothesis Pr : forall r sp v, In r R -> nth_error wu (ev_no r) = Some (sp, v) -> @RHop3.Proc qview u (ev_no r) sp.
Hypotheses (Mp : forall i sp v, nth_error (ir o) i = Some (sp, v) -> magree (Some (mth i)) (qm v)) (Mc : forall i sp v, nth_error wo i = Some (sp, v) -> magree (Some (mth i)) (qm v)).
Hypotheses (Mu : forall i sp v, nth_error (ir u) i = Some (sp, v) -> magree (Some (mtu i)) (qm v)) (Mr : forall i sp v, nth_error wu i = Some (sp, v) -> magree (Some (mtu i)) (qm v)).
Hypothesis Mt : forall k i, nth_error who k = Some i -> k < length wu -> mtu k = mth i.
Hypothesis Fr0 : forall p e s r, nth_error W p = Some (e, Some s) -> nth_error U s = Some r -> ev_fin e = true -> In ((0, ev_no e), 0, (ev_no r, 0)) fr0.

Definition Wv := map (ex_view mth Wc) (evs W).
Definition Cv := map (ex_view mth Rc) (firstn cd (evs W)).
Definition Uv := map (ex_view mtu Wu) U.
Definition Rv := map (ex_view mtu Ru) R.
Definition merge : HCCv1.Observation := obs5 o u fqs U cu W cd (map code_of Rv) Uv Rv Wv Cv b1 b2.

Lemma conn_c : ConnWF qm rmeth o (views_of cpl c Wc Rc) /\ EndWF rclose o (combine cpl Wc) b1.
Proof. destruct Wf as ((_ & _ & X & _) & _). exact (X 0 o [] eq_refl). Qed.
Lemma conn_u : ConnWF qm rmeth u (views_of upl nr Wu Ru) /\ EndWF rclose u (combine upl Wu) b2.
Proof. destruct Wf as ((_ & _ & _ & X & _) & _). exact X. Qed.
Lemma at_w (pl : list RHccI.span) (V : list rview) i r : length V = length pl -> nth_error V i = Some r -> exists s, nth_error pl i = Some s /\ In (s, r) (combine pl V).
Proof.
  intros L E. destruct (nth_some pl i ltac:(rewrite <- L; exact (nth_lt _ _ _ E))) as (s & Es). exists s. split; [exact Es|]. destruct (views_in pl V i s L Es) as (r' & E' & I). congruence.
Qed.
Lemma fin_view (l : list ev) (n : nat) mt (V : list rview) p x : Counted l -> length (finals l) = n -> length V = n -> nth_error l p = Some x -> ev_fin x = true -> exists r, nth_error V (ev_no x) = Some r /\ ex_view mt V x = r.
Proof.
  intros Cl N L E F. pose proof (proj2 (counted_below l Cl p x E) F) as B. destruct (nth_some V (ev_no x) ltac:(lia)) as (r & Er). exists r. split; [exact Er|exact (ex_fin _ _ _ _ F Er)].
Qed.
Lemma cut_at {T : Type} (l : list T) n i x : nth_error (firstn n l) i = Some x -> nth_error l i = Some x.
Proof. rewrite nth_error_firstn. destruct (i <? n); [auto|discriminate]. Qed.
Lemma last_made' pl s i : Seq pl -> nth_error pl i = Some s -> forall oo : @iobs qview, ig oo = made_for pl -> last_resp oo = Some s <-> S i = length pl.
Proof.
  intros Sq E oo Q0. assert (N : pl <> []) by (intros ->; destruct i; discriminate E). pose proof (last_made (V := qview) pl N s) as X. unfold last_resp in *. cbn [ig] in *. rewrite Q0, X. pose proof (nth_lt _ _ _ E). split.
  - intros E'. pose proof (seq_nth pl _ _ _ Sq E E'). lia.
  - intros Q. replace (length pl - 1) with i by lia. exact E.
Qed.
Lemma base_wf4 : R4.WF4 (hx base). Proof. destruct Wf as (((X & _) & _) & _). exact X. Qed.
Lemma obswf_o : ObsWF o. Proof. destruct base_wf4 as (X & _). exact (proj1 (X 0 o [] eq_refl)). Qed.
Lemma obswf_u : ObsWF u. Proof. destruct base_wf4 as (_ & X & _). exact (proj1 X). Qed.
Lemma seq_cpl : Seq cpl. Proof. destruct obswf_o as (_ & _ & X & _). rewrite Go, fst_made in X. exact X. Qed.
Lemma seq_upl : Seq upl. Proof. destruct obswf_u as (_ & _ & X & _). rewrite Gu, fst_made in X. exact X. Qed.
Lemma endw : forall i r b, nth_error Wc i = Some r -> rclose r = Some b -> (b = true <-> b1 = true /\ S i = length cpl).
Proof.
  intros i r b E Q. destruct (at_w cpl Wc i r Lw E) as (s & Es & I). destruct conn_c as (_ & X). specialize (X s (Some i) r b ltac:(rewrite Go; apply made_in; exact Es) I Q). rewrite X.
  rewrite (last_made' cpl s i seq_cpl Es o Go). tauto.
Qed.
Lemma endu : forall i r b, nth_error Wu i = Some r -> rclose r = Some b -> (b = true <-> b2 = true /\ S i = length upl).
Proof.
  intros i r b E Q. destruct (at_w upl Wu i r Lu E) as (s & Es & I). destruct conn_u as (_ & X). specialize (X s (Some i) r b ltac:(rewrite Gu; apply made_in; exact Es) I Q). rewrite X.
  rewrite (last_made' upl s i seq_upl Es u Gu). tauto.
Qed.
Lemma ends (l : list ev) n mt (V : list rview) bb : Counted l -> length (finals l) = n -> length V = n -> (bb = true -> exists l0 z, l = l0 ++ [z] /\ ev_fin z = true) ->
  (forall i r b, nth_error V i = Some r -> rclose r = Some b -> (b = true <-> bb = true /\ S i = n)) -> forall p r b, nth_error (map (ex_view mt V) l) p = Some r -> rclose r = Some b -> (b = true <-> bb = true /\ S p = length l).
Proof.
  intros Cl N L Ee H p r b E Q. apply ex_nth in E as (x & Ex & ->). destruct (ev_fin x) eqn:F.
  - destruct (fin_view l n mt V p x Cl N L Ex F) as (r & Er & Q'). rewrite Q' in Q. rewrite (H _ _ _ Er Q). split; intros (B & Z); (split; [exact B|]); pose proof (last_ends l x Cl (Ee B) p Ex F) as Y; rewrite N in Y; tauto.
  - rewrite ex_int in Q by exact F. injection Q as <-. split; [discriminate|]. intros (B & Z). destruct (Ee B) as (l0 & z & El & Fz). assert (z = x) as ->; [|congruence]. rewrite El in Ex, Z. rewrite length_app in Z. cbn in Z. replace p with (length l0) in Ex by lia. rewrite nth_new in Ex. congruence.
Qed.
Lemma counted_U : Counted U. Proof. exact (sh_up _ _ _ _ Sh). Qed.
Lemma counted_W : Counted (evs W). Proof. exact (sh_cl _ _ _ _ Sh). Qed.
Lemma viewed : Viewed o u U cu W cd (map code_of Rv) Uv Rv Wv Cv b1 b2 wo wu.
Proof.
  pose proof counted_U as CU. pose proof counted_W as CW. destruct conn_c as ((_ & _ & _ & _ & M1 & M2) & _), conn_u as ((_ & _ & _ & _ & M3 & M4) & _). split.
  - unfold Wv, Cv, Uv, Rv, evs. rewrite !length_map, !length_firstn, !length_map. auto.
  - intros p e r sp v Ep Er Ev. apply ex_nth in Er as (x & Ex & ->). rewrite Ep in Ex. injection Ex as <-. destruct (ev_fin e) eqn:F; [|rewrite ex_int by exact F; exact (Mp _ _ _ Ev)].
    destruct (fin_view _ _ mth Wc p e CW Nw Lw Ep F) as (r & Er & ->). destruct (at_w _ _ _ _ Lw Er) as (s & Es & I). exact (M1 s (ev_no e) r sp v ltac:(rewrite Go; apply made_in; exact Es) Ev I).
  - intros p e r sp v Ep Er Ev. apply ex_nth in Er as (x & Ex & ->). pose proof (cut_at _ _ _ _ Ex) as Ex'. rewrite Ep in Ex'. injection Ex' as <-. destruct (ev_fin e) eqn:F; [|rewrite ex_int by exact F; exact (Mc _ _ _ Ev)].
    destruct (fin_view _ _ mth Rc p e (counted_firstn _ cd CW) Nc Lc Ex F) as (r & Er & ->). destruct (at_w _ _ _ _ Lc Er) as (s & Es & I). exact (M2 (ev_no e) s r wo sp v ltac:(rewrite Co; apply taken_in; exact Es) Eo Ev I).
  - intros p e r sp v Ep Er Ev. apply ex_nth in Er as (x & Ex & ->). rewrite Ep in Ex. injection Ex as <-. destruct (ev_fin e) eqn:F; [|rewrite ex_int by exact F; exact (Mu _ _ _ Ev)].
    destruct (fin_view _ _ mtu Wu p e CU Nu Lu Ep F) as (r & Er & ->). destruct (at_w _ _ _ _ Lu Er) as (s & Es & I). exact (M3 s (ev_no e) r sp v ltac:(rewrite Gu; apply made_in; exact Es) Ev I).
  - intros p e r sp v Ep Er Ev. apply ex_nth in Er as (x & Ex & ->). pose proof (cut_at _ _ _ _ Ex) as Ex'. rewrite Ep in Ex'. injection Ex' as <-. destruct (ev_fin e) eqn:F; [|rewrite ex_int by exact F; exact (Mr _ _ _ Ev)].
    destruct (fin_view _ _ mtu Ru p e (counted_firstn _ cu CU) Nr Lr Ex F) as (r & Er & ->). destruct (at_w _ _ _ _ Lr Er) as (s & Es & I). exact (M4 (ev_no e) s r wu sp v ltac:(rewrite Cu; apply taken_in; exact Es) Eu Ev I).
  - unfold Wv. intros p r b. replace (length W) with (length (evs W)) by (unfold evs; apply length_map). revert p r b. exact (ends (evs W) _ mth Wc b1 CW Nw Lw Ew endw).
  - exact (ends U _ mtu Wu b2 CU Nu Lu Eu' endu).
  - intros m r s Er Es. rewrite nth_error_map, Er in Es. injection Es as <-. intros st' E. unfold code_of. rewrite E. reflexivity.
Qed.
Lemma agreeing : Agreeing W Uv Rv Wv Cv.
Proof.
  pose proof counted_U as CU. pose proof counted_W as CW. destruct Cs as ((_ & Ac & Au & Ar) & _). specialize (Ac 0). cbn [base RResp5.cvw_at cvw nth] in Ac. split.
  - intros p a b Ea Eb. apply ex_nth in Ea as (e & Ee & ->), Eb as (e' & Ee' & ->). pose proof (cut_at _ _ _ _ Ee') as X. rewrite Ee in X. injection X as <-. destruct (ev_fin e) eqn:F; [|rewrite !ex_int by exact F; apply rokc_refl].
    destruct (fin_view _ _ mth Wc p e CW Nw Lw Ee F) as (r & Er & ->), (fin_view _ _ mth Rc p e (counted_firstn _ cd CW) Nc Lc Ee' F) as (r' & Er' & ->). destruct (at_w _ _ _ _ Lw Er) as (s & Es & I), (at_w _ _ _ _ Lc Er') as (s' & Es' & I').
    apply cut_at in Es'. rewrite Es in Es'. injection Es' as <-. exact (Ac s r r' I I').
  - intros p a b Ea Eb. apply ex_nth in Ea as (e & Ee & ->), Eb as (e' & Ee' & ->). pose proof (cut_at _ _ _ _ Ee') as X. rewrite Ee in X. injection X as <-. destruct (ev_fin e) eqn:F; [|rewrite !ex_int by exact F; apply rokc_refl].
    destruct (fin_view _ _ mtu Wu p e CU Nu Lu Ee F) as (r & Er & ->), (fin_view _ _ mtu Ru p e (counted_firstn _ cu CU) Nr Lr Ee' F) as (r' & Er' & ->). destruct (at_w _ _ _ _ Lu Er) as (s & Es & I), (at_w _ _ _ _ Lr Er') as (s' & Es' & I').
    apply cut_at in Es'. rewrite Es in Es'. injection Es' as <-. exact (Au s r r' I I').
  - intros p e s a b Ep Ea Eb. apply ex_nth in Ea as (r & Er & ->), Eb as (e' & Ee & ->). pose proof (proj2 (evs_nth W p e) (ex_intro _ _ Ep)) as X. rewrite Ee in X. injection X as ->.
    destruct (sh_src _ _ _ _ Sh p e s Ep) as (r' & Er' & Fe & Wh). rewrite Er in Er'. injection Er' as <-. destruct (ev_fin e) eqn:F.
    + destruct (fin_view _ _ mth Wc p e CW Nw Lw Ee F) as (v & Ev & ->), (fin_view _ _ mtu Ru s r (counted_firstn _ cu CU) Nr Lr Er Fe) as (v' & Ev' & ->). destruct (at_w _ _ _ _ Lw Ev) as (q & Es & I), (at_w _ _ _ _ Lr Ev') as (q' & Es' & I').
      refine (Ar (0, ev_no e) 0 (ev_no r) 0 q' q v' v (Fr0 p e s r Ep (cut_at _ _ _ _ Er) F) _ _ I' I).
      * change (nth_error (recs_at (ic u) (ev_no r)) 0 = Some q'). rewrite Cu, recs_taken, Es'. reflexivity.
      * change (nth_error (inst_at (ig o) (ev_no e)) 0 = Some q). rewrite Go, inst_made, Es. reflexivity.
    + rewrite !ex_int by assumption. rewrite (Mt _ _ Wh); [apply rfwdc_refl|]. apply Bu. exact (nth_error_In _ _ (cut_at _ _ _ _ Er)).
Qed.
Lemma none_mf pl s : ~ In (s, None) (made_for pl).
Proof. unfold made_for. intros I. apply in_combine_r in I. apply in_map_iff in I as (x & Q & _). discriminate Q. Qed.
Lemma refs_a a k : In (a, k) fqs -> fst a = 0 /\ snd a < length wo /\ k < length wu.
Proof.
  intros I. destruct base_wf4 as (_ & _ & _ & _ & F1 & _). destruct (F1 a k I) as ((A1 & A2) & A3). cbn in A1, A3. assert (fst a = 0) as Z by lia. split; [exact Z|]. split; [|exact (A3 wu Eu)]. rewrite Z in A2. exact (A2 o [] wo eq_refl Eo).
Qed.
Lemma refs_k k : k < length wu -> exists a, In (a, k) fqs.
Proof. intros L. destruct base_wf4 as (_ & _ & F2 & _). destruct (F2 eq_refl k) as [[]|X]; [|exact X]. unfold RHop3.wof. cbn. rewrite Eu. exact L. Qed.
Theorem merge_wf : HCCv1.WF merge.
Proof.
  destruct Wf as ((_ & _ & _ & _ & Io & Iu) & _).
  apply (ev_wf o u fqs who U cu W cd (map code_of Rv) Uv Rv Wv Cv b1 b2 Sh wo wu Eo Eu Bo Bu So Su Fq Pr obswf_o obswf_u).
  - exact refs_a.
  - exact refs_k.
  - exact viewed.
  - exact (Io 0 o [] eq_refl).
  - exact Iu.
Qed.
Theorem merge_consistent : HCCv1.Consistent merge.
Proof.
  destruct Cs as (((H1 & H2 & H3 & _) & _) & Tie).
  apply (ev_consistent o u fqs who U cu W cd (map code_of Rv) Uv Rv Wv Cv b1 b2 Sh wo wu Eo Eu Bo Bu So Su Fq Pr obswf_o obswf_u).
  - exact refs_a.
  - exact refs_k.
  - exact viewed.
  - apply hccix_nil. refine (proj1 (hccixr_no_conn _ _ _ _ _ _) (H1 0 o [] eq_refl)). intros s. rewrite Go. apply none_mf.
  - apply hccix_nil. refine (proj1 (hccixr_no_conn _ _ _ _ _ _) H2). intros s. cbn. rewrite Gu. apply none_mf.
  - exact agreeing.
  - intros i k sp sp' v v' I E E'. assert (X : R4.cval (hx base) 0 i = Some v) by (unfold R4.cval, RHop3.wof; cbn; rewrite Eo, E; reflexivity). assert (X' : R4.pval (hx base) k = Some v') by (unfold R4.pval, RHop3.wof; cbn; rewrite Eu, E'; reflexivity).
    split; [exact (H3 0 i k v v' I X X')|]. intros N. destruct (proj1 (Tie 0 i k v v' I X X') N).
Qed.
Lemma all_ex mt V (l : list ev) n : Counted l -> length (finals l) = n -> length V = n -> Forall rfullc V -> Forall rfullc (map (ex_view mt V) l).
Proof.
  intros Cl N L A. apply Forall_forall. intros r I. apply In_nth_error in I as (p & E). apply ex_nth in E as (x & Ex & ->). destruct (ev_fin x) eqn:F; [|rewrite ex_int by exact F; apply iview_full].
  destruct (fin_view l n mt V p x Cl N L Ex F) as (r & Er & ->). rewrite Forall_forall in A. exact (A r (nth_error_In _ _ Er)).
Qed.
Lemma base_views : HCCv1.Complete base -> (R4.Views qfull o /\ R4.Views qfull u) /\ Forall rfullc Wc /\ Forall rfullc Rc /\ Forall rfullc Wu /\ Forall rfullc Ru.
Proof.
  intros (((C4 & _) & Kc & Ku) & _). destruct C4 as (V1 & _ & V2 & _). split; [split; [exact (proj2 (V1 0 o [] eq_refl))|exact V2]|]. specialize (Kc 0 o [] eq_refl). destruct Kc as (K1 & _ & K2), Ku as (K3 & _ & K4). cbn [base cvw_at cvw nth uvw hx h5 h4 R4.up] in *.
  assert (G : forall pl V, Seq pl -> length V = length pl -> (forall s i, nth_error pl i = Some s -> exists r, In (s, r) (combine pl V) /\ rfullc r) -> Forall rfullc V).
  { intros pl V Sq L H. apply Forall_forall. intros r I. apply In_nth_error in I as (i & E). destruct (at_w pl V i r L E) as (s & Es & I). destruct (H s i Es) as (r' & I' & A). apply in_views in I' as (i' & E1 & E2). rewrite (seq_nth pl _ _ _ Sq E1 Es) in E2. congruence. }
  split; [|split; [|split]].
  - apply (G cpl); [exact seq_cpl|exact Lw|]. intros s i E. apply (K1 s i). rewrite Go. apply made_in. exact E.
  - apply (G (firstn c cpl)); [apply seq_cut, seq_cpl|exact Lc|]. intros s i E. apply (K2 i s). rewrite Co. apply taken_in. exact E.
  - apply (G upl); [exact seq_upl|exact Lu|]. intros s i E. apply (K3 s i). rewrite Gu. apply made_in. exact E.
  - apply (G (firstn nr upl)); [apply seq_cut, seq_upl|exact Lr|]. intros s i E. apply (K4 i s). rewrite Cu. apply taken_in. exact E.
Qed.
Theorem merge_complete : HCCv1.Complete base -> HCCv1.Complete merge.
Proof.
  intros Cm. destruct (base_views Cm) as ((V1 & V2) & A1 & A2 & A3 & A4).
  apply (ev_complete o u fqs who U cu W cd (map code_of Rv) Uv Rv Wv Cv b1 b2 Sh wo wu Eo Eu Bo Bu So Su Fq Pr obswf_o obswf_u refs_a refs_k viewed V1 V2).
  - unfold Rv. rewrite !length_map. reflexivity.
  - exact (all_ex _ _ _ _ counted_W Nw Lw A1).
  - exact (all_ex _ _ _ _ (counted_firstn _ _ counted_W) Nc Lc A2).
  - exact (all_ex _ _ _ _ counted_U Nu Lu A3).
  - exact (all_ex _ _ _ _ (counted_firstn _ _ counted_U) Nr Lr A4).
Qed.
Theorem merged : HCCv1.WF merge /\ HCCv1.Consistent merge /\ (HCCv1.Complete base -> HCCv1.Safe merge).
Proof. split; [exact merge_wf|]. split; [exact merge_consistent|]. intros Cm. split; [exact merge_wf|]. split; [exact (merge_complete Cm)|exact merge_consistent]. Qed.
End MERGE.
