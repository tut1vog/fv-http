(** * SD-TR-II: the new verdicts are right over all executions (TR15, TR16)

    [TRBegun] speaks of misdelivery and of what is owed.  [UObsD]'s
    verdicts also ask that the observation is valid and that no other
    conflict of HCC-X is in it.  Here that is settled for every gateway of
    the first round's domain, right or wrong:

    - [valid_any]: the observation is valid;
    - [conflict_any]: a conflict of HCC-X is a misdelivery.  A wrong
      gateway of this domain chooses the wrong response, but converts what
      it chose rightly, so there is no other kind.

    [Plain_names]: no response on either hop has a field Host, Max-Forwards
    or Proxy-Authorization.  [UConvR.fwd1r] asks a gateway to keep those in
    responses and RT's gateway drops them; without the condition a right
    gateway may be found in conflict.  It is a condition on the
    observation.

    [dsafe_iff], [dviol_iff], [dgap_iff]: so the verdicts are those of
    [TRBegun].  [verdict_sound]: Safe and Viol are right about every
    execution that looks the same.  [verdict_right]: for a right gateway,
    Safe if and only if settled, and never Viol.  [final_runs]: the runs of
    [TRBegun.regression] and [regression_more] under the full verdicts. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn XOne XOneView XOneH1B XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTGen RTConv RTHops RTRight RTProxy RTAbort RTAbortObs RTAbortEx RTSettled RTCutEx RTOver RTOverEx SpRun TRObs TRMach TRRun TRSettle TRSource TREx TRHcc TRBegun.
From FvHttp Require RTEx RTRightEx RField5 SNField HFProxy H2Trans Proxy UCand UCand2 UViewC UConvR UV02 UV02T UObsD.
Import ListNotations.
Local Abbreviation J := UV02T.J21q.
Local Abbreviation cut := UObsD.od_cut.
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).

(** ** Any gateway *)
Section Any.
Variables (jobs : list job) (p : list commit) (s : desk).
Hypothesis W : Walk jobs p s.
Hypothesis Sg : Single (k_t s).
Hypothesis Fin : Finals (k_x s).
Local Abbreviation t := (k_t s).
Local Abbreviation x := (k_x s).
Local Abbreviation y := (x_core x).
Let A : At jobs s := walk_at _ _ _ W.
Let Rn : Run jobs t (k_u s) x := desk_run _ _ A.
Let X : Reach jobs t y := run_reach _ _ _ _ Rn.
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let Ak : Asked jobs y := run_asked _ _ _ _ Rn.
Let En : Ends jobs (answer_of x) y := ends_any _ _ _ W Fin.
Theorem wf_any : TWF J21 (seen s).
Proof.
  split; [refine (statuses_wf (hopA y) (hopA_cut y) eq_refl eq_refl _ _ _ _ (hop_a_wf _ _ _ En)); apply keys_closing|]. split; [exact (cut_b_wf _ _ _ X)|]. split; [exact (sources_nodup y (source_cut t x))|exact (NoDup_map_inv _ _ Sg)].
Qed.
Theorem valid_any : UObsD.DValid (UObsD.obsD_of s).
Proof. destruct (none_unread _ _ _ W) as [N1 N2]. exact (conj wf_any (conj N1 N2)). Qed.
(** The two ends of hop B never read one start with two ends. *)
Lemma same_start_none : ~ UCand.SameStartD (tb (seen s)).
Proof.
  intros (v & v' & I & I' & E1 & E2). change (In v (sentq t (g_up (y_g y)))) in I. change (In v' (tookq t (y_o y))) in I'.
  assert (K : forall z q, In z (sentq t q) -> exists j, In (j, bsp z) (fwds t)).
  { intros z q Q. unfold sentq in Q. apply in_flat_map in Q as (e & Ie & Q). destruct e as [i j a b| | | | | |]; try (now destruct Q). destruct (nth_error _ j); [|destruct Q]. destruct Q as [<-|[]]. exists j. unfold fwds. apply in_flat_map. eexists. split; [exact Ie|now left]. }
  assert (K' : forall z q, In z (tookq t q) -> exists j, In (j, bsp z) (takes t)).
  { intros z q Q. unfold tookq in Q. apply in_flat_map in Q as (e & Ie & Q). destruct e as [|j a b| | | | |]; try (now destruct Q). destruct (nth_error _ j) as [[]|]; try (now destruct Q). destruct Q as [<-|[]]. exists j. unfold takes. apply in_flat_map. eexists. split; [exact Ie|now left]. }
  destruct (K _ _ I) as (j & P). destruct (K' _ _ I') as (j' & P'). destruct (lv_q _ _ (same_places _ _ _ X)) as (z & Z). assert (P2 : In (j', bsp v') (fwds t)) by (rewrite Z; apply in_or_app; now left).
  destruct (bsp v) as [a b], (bsp v') as [a' b']. cbn [fst snd] in E1, E2. subst a'. pose proof (proj2 (fa_fwds _ _ F)) as C. pose proof (fwds_full _ _ F _ _ _ P). pose proof (fwds_full _ _ F _ _ _ P2).
  apply In_nth_error in P as (n & N). apply In_nth_error in P2 as (n' & N'). destruct (Nat.lt_trichotomy n n') as [L|[->|L]].
  - pose proof (chain_apart _ _ _ C _ _ _ _ L N N') as Q. cbn in Q. lia.
  - congruence.
  - pose proof (chain_apart _ _ _ C _ _ _ _ L N' N) as Q. cbn in Q. lia.
Qed.
Lemma relay_kept i n : In (ERelay i n) t -> exists q r a, down_of (req_method q) r = Some a /\ slot (y_g y) i = Some (i, a) /\ nth_error (c_got (g_up (y_g y))) n = Some (n, r) /\ nth_error (c_sent (g_up (y_g y))) n = Some q /\ fwd1 (h1rsp r) (fnview (fst a) (snd a) []).
Proof.
  intros I. pose proof (fa_true _ _ F _ I) as (q & r & [fs b] & Fe & Dn & Sl). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & Sq & Er & _). cbn [fst snd] in *. subst r'.
  destruct (got_same _ _ _ X Ak _ _ _ G) as (_ & q' & w0 & _ & Sq' & _ & Re & _). rewrite Sq in Sq'. injection Sq' as <-.
  assert (Rf : rsp_sim r r) by (unfold rsp_sim; repeat split; apply fs_sim_refl). destruct (relay_fit _ _ _ _ _ _ Re Rf Dn) as (_ & _ & Pl). exists q, r, (fs, b). repeat (split; [assumption|]). exact (proj1 (rsp_kept _ _ _ _ Dn Pl)).
Qed.
Lemma relayed_kept v b z : In v (w (rsp (ta (seen s)))) -> In (wi v, Relayed b) (fr (seen s)) -> In z (r (rsp (ob J21 (seen s)))) -> rs z = Some b -> fwdr J21 (rv z) (wv v).
Proof.
  intros Iv Ip Ix Sx. pose proof (cut_rel _ _ _ _ Ip) as Ip0. destruct (source_relay _ _ _ _ _ X Ip0 (gate_write _ _ Iv)) as (i & n & R & Wi & Wk & -> & _).
  destruct (relay_kept _ _ R) as (q & r & a & _ & So & G & Sq & K). destruct (b_got _ _ _ X Ak _ _ Ix Sx) as (_ & q' & w0 & r' & G' & Sq' & _ & _ & Vx). rewrite G in G'. injection G' as <-.
  apply (a_wr _ _ _ En) in Iv as (i' & fs & bd & Sv & _ & ->). injection Wi as ->. unfold RTAbort.answer_of in Sv. rewrite So in Sv. injection Sv as ->. rewrite Vx. exists (h1rsp r), (fnview fs bd []). split; [reflexivity|]. split; [reflexivity|exact K].
Qed.
(** Every conflict of v0.1 is one of association, *)
Theorem kinds_any : TConflict J21 (seen s) -> KAssoc J21 (seen s).
Proof.
  rewrite tconflict_kinds. intros [[Z|Z]|[[Z|Z]|Z]]; [exfalso|exfalso|exfalso|exfalso|exact Z].
  - apply (hop_a_consistent _ _ _ En). refine (statuses_conflict vok1 final1 (hopA y) (hopA_cut y) eq_refl eq_refl _ _ Z); apply closing_ends.
  - exact (cut_b_consistent _ _ _ X Ak Z).
  - destruct Z as (i & n & z & v & I & Ix & Kx & Iv & Kv & N & _). exact (N (asked_same _ _ _ X Ak _ En _ _ _ _ I Ix Kx Iv Kv)).
  - destruct Z as (v & b & z & Iv & Ip & Ix & Sx & N). exact (N (relayed_kept _ _ _ Iv Ip Ix Sx)).
Qed.
End Any.

(** ** The response conversion of the new judge *)
Definition three := [H2Trans.s_host; Proxy.s_max_forwards; HFProxy.s_proxy_authorization].
Definition no_three (v : view1) : Prop := forall n, In n three -> (forall fs, vf v = Some fs -> field_values n fs = []) /\ (forall fs, vtr v = Some fs -> field_values n fs = []).
Definition Plain_names (o : two (@obs view1) hobs) : Prop :=
  (forall v, In v (w (rsp (ta o))) -> no_three (wv v)) /\ (forall z v, In z (r (rsp (ob J o))) -> v1of (rv z) = Some v -> no_three v).
Lemma listed n : SNField.memb n three = false -> SNField.memb n HFProxy.remade_resp = false -> SNField.memb n HFProxy.remade_req = false.
Proof.
  intros A B. apply Bool.not_true_iff_false. intros M. apply SNField.memb_in in M. cbn [HFProxy.remade_req In] in M.
  repeat destruct M as [<-|M]; try (vm_compute in A; discriminate A); try (vm_compute in B; discriminate B). exact M.
Qed.
Lemma kept_r opts f g : (forall n, In n three -> field_values n f = []) -> (forall n, In n three -> field_values n g = []) -> RField5.fkept opts f g -> UConvR.fkept_r opts f g.
Proof.
  intros Nf Ng K n E. destruct (SNField.memb n three) eqn:M.
  - apply SNField.memb_in in M. apply SNField.fkeep_eq. now rewrite (Nf _ M), (Ng _ M).
  - apply K. unfold UConvR.e2e_r in E. unfold SNField.e2e. rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3]. rewrite E1, E2. cbn [andb].
    rewrite negb_true_iff in *. exact (listed _ M E3).
Qed.
Lemma fwd_r a b : no_three a -> no_three b -> fwd1 a b -> UConvR.fwd1r a b.
Proof.
  intros Na Nb (H1 & H2 & H3 & H4 & H5 & H6). split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|split; [exact H5|]].
  - intros f g Ef Eg. apply kept_r; [intros n I; exact (proj1 (Na n I) _ Ef)|intros n I; exact (proj1 (Nb n I) _ Eg)|exact (H4 _ _ Ef Eg)].
  - intros f g Ef Eg. destruct (H6 _ _ Ef Eg) as [E|K]; [now left|right]. apply kept_r; [intros n I; exact (proj2 (Na n I) _ Ef)|intros n I; exact (proj2 (Nb n I) _ Eg)|exact K].
Qed.

(** ** The verdicts *)
Section Verdicts.
Variables (jobs : list job) (e : exe).
Hypothesis D : FDom jobs e.
Local Abbreviation o := (new_view e).
Lemma wf_e : UObsD.DValid o.
Proof. destruct D as [[W Sg] Fi]. exact (valid_any _ _ _ W Sg Fi). Qed.
Theorem conflict_any : Plain_names (cut o) -> UCand2.TConflictV J (cut o) -> UObsD.DMis o.
Proof.
  destruct D as [[W Sg] Fi]. intros [P1 P2] C. apply (mis_exactly _ _ (proj1 D)). change (~ OK (fst e)).
  assert (T : TConflict J21 (seen (snd e)) \/ ConvR J (seen (snd e))).
  { unfold UCand2.TConflictV in C. destruct C as [[Z|[Z|Z]]|[Z|[Z|[Z|[Z|Z]]]]]; try (now right).
    - left. left. left. exact Z.
    - left. left. right. exact (UViewC.conflictC_conflict _ Z).
    - destruct (same_start_none _ _ _ W Z).
    - left. right. left. exact Z.
    - left. unfold TConflict. do 3 right. left. exact Z.
    - left. unfold TConflict. do 6 right. left. exact Z.
    - left. unfold TConflict. do 7 right. exact Z. }
  destruct T as [T|T]; [exact (assoc_not_ok _ _ _ W (kinds_any _ _ _ W Fi T))|exfalso].
  destruct T as (v & b & z & Iv & Ip & Ix & Sx & N). destruct (relayed_kept _ _ _ W Fi _ _ _ Iv Ip Ix Sx) as (a1 & a2 & E1 & E2 & K). apply N. exists a1, a2. split; [exact E1|]. split; [exact E2|]. injection E2 as <-. exact (fwd_r _ _ (P2 _ _ Ix E1) (P1 _ Iv) K).
Qed.
Lemma conf_iff : Plain_names (cut o) -> (UObsD.DConf o <-> UObsD.DMis o).
Proof. intros P. split; [intros [C|M]; [exact (conflict_any P C)|exact M]|now right]. Qed.
Theorem dviol_iff : Plain_names (cut o) -> (UObsD.DViol o <-> UObsD.DMis o).
Proof. intros P. unfold UObsD.DViol. rewrite (conf_iff P). pose proof wf_e. tauto. Qed.
Theorem dsafe_iff : Plain_names (cut o) -> (UObsD.DSafe o <-> ~ UObsD.DMis o /\ UObsD.DDone o).
Proof. intros P. unfold UObsD.DSafe. rewrite (conf_iff P). pose proof wf_e. tauto. Qed.
Theorem dgap_iff : Plain_names (cut o) -> (UObsD.DGap o <-> ~ UObsD.DMis o /\ ~ UObsD.DDone o).
Proof. intros P. unfold UObsD.DGap. rewrite (conf_iff P). pose proof wf_e. tauto. Qed.
Theorem verdict_right : Plain_names (cut o) -> RightDesk (snd e) -> ~ UObsD.DViol o /\ (UObsD.DSafe o <-> st e).
Proof. intros P C. destruct (new_exactly _ _ D C) as [N S]. rewrite (dviol_iff P), (dsafe_iff P). tauto. Qed.
End Verdicts.
Theorem verdict_sound jobs o : Some_ (FDom jobs) new_view o -> (UObsD.DSafe o -> Safe (FDom jobs) ok st new_view o) /\ (Plain_names (cut o) -> UObsD.DViol o -> Viol (FDom jobs) ok new_view o).
Proof.
  intros S. destruct (new_right _ _ S) as [Rs Rv]. split.
  - intros (_ & N & T). apply Rs; [intros M; apply N; now right|exact T].
  - intros P V. apply Rv. destruct S as [e0 [D0 E0]]. subst o. exact (proj1 (dviol_iff _ _ D0 P) V).
Qed.

(** ** The runs, all 21 *)
Definition nob (v : view1) : bool := forallb (fun n => match vf v with Some fs => is_nil_list (field_values n fs) | None => true end && match vtr v with Some fs => is_nil_list (field_values n fs) | None => true end) three.
Lemma nob_ok v : nob v = true -> no_three v.
Proof.
  unfold nob. rewrite forallb_forall. intros H n I. apply H in I. apply andb_true_iff in I as [I1 I2]. split; intros fs E; [rewrite E in I1; clear I2; rename I1 into K|rewrite E in I2; rename I2 into K]; destruct (field_values n fs); [reflexivity|discriminate K|reflexivity|discriminate K].
Qed.
Definition namesb (o : two (@obs view1) hobs) : bool := forallb (fun v => nob (wv v)) (w (rsp (ta o))) && forallb (fun z => match v1of (rv z) with Some v => nob v | None => true end) (r (rsp (ob J o))).
Lemma namesb_ok o : namesb o = true -> Plain_names o.
Proof.
  unfold namesb. rewrite andb_true_iff, !forallb_forall. intros [H1 H2]. split; [intros v I; exact (nob_ok _ (H1 _ I))|]. intros z v I E. apply H2 in I. rewrite E in I. exact (nob_ok _ I).
Qed.
(** The full verdict of the run's observation; Safe and Viol are the right
    ones over all executions that look the same. *)
Definition Final jobs ps ls (v : verdict) : Prop := Judged jobs ps ls v /\ exists s, end_of jobs ps ls = Some s /\
  match v with VSafe => UObsD.DSafe (UObsD.obsD_of s) | VViol => UObsD.DViol (UObsD.obsD_of s) | VGap => UObsD.DGap (UObsD.obsD_of s) end.
Definition names_run jobs ps ls : bool := match end_of jobs ps ls with Some s => namesb (cut (UObsD.obsD_of s)) | None => false end.
Lemma final_by jobs ps ls v : Judged jobs ps ls v -> names_run jobs ps ls = true -> Final jobs ps ls v.
Proof.
  intros Ju Na. split; [exact Ju|]. destruct Ju as (e & E & D & V & T). exists (snd e). split; [exact E|]. unfold names_run in Na. rewrite E in Na. apply namesb_ok in Na. change (UObsD.obsD_of (snd e)) with (new_view e) in *.
  unfold judged in V. destruct (misb (new_view e)) eqn:M; [|assert (N : ~ UObsD.DMis (new_view e)) by (intros Z; apply misb_ok in Z; congruence); destruct (doneb (new_view e)) eqn:Dn]; subst v.
  - apply (dviol_iff _ _ D Na). now apply misb_ok.
  - apply (dsafe_iff _ _ D Na). split; [exact N|exact (doneb_ok _ Dn)].
  - apply (dgap_iff _ _ D Na). split; [exact N|]. intros Z. exact (proj2 T (done_settled _ _ D Z)).
Qed.
Local Abbreviation one := RTRightEx.one.
Local Abbreviation post := RTRightEx.post.
Theorem final_runs :
  (Final RTEx.twice half_right [] VSafe /\ Final RTEx.twice half_wrong [] VViol /\ Final RTEx.twice begun_wrong [] VViol /\
   Final RTEx.twice right_begun [] VGap /\ Final RTEx.twice crossed_unsent [] VSafe /\
   Final post cancel_half [] VSafe /\ Final post (firstn 5 cancel_half) [] VGap /\ Final one cancel_unsent [1] VSafe /\ Final one cancel_unsent [] VGap /\
   Final one cancel_reading [] VSafe /\ Final one closed_untaken [] VSafe) /\
  Final RTEx.twice right_two [] VSafe /\ Final RTEx.twice crossed_two [] VViol /\ Final RTEx.twice doubled_two [] VViol /\ Final RTEx.twice misrouted [] VViol /\
  Final one cancel_sent [] VSafe /\ Final one cancel_settled [] VSafe /\ Final one cancel_late [] VSafe /\ Final one closed_early [] VSafe /\ Final one closed_reset [] VSafe /\ Final one closed_half [] VSafe.
Proof.
  destruct regression as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11). destruct regression_more as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  repeat match goal with |- _ /\ _ => split end; (apply final_by; [assumption|vm_compute; reflexivity]).
Qed.
