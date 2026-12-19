(** * Profile v2: lifecycle safety for extended contracts (BU07–BU10)

    ImplLifecycle.v proves [contract_life_secure]: a v1 contract makes
    every reachable state of an implementation's connection safe with
    respect to [spec b] ([SafeLife b]).  Here the reference may be any
    [WellFormedPlus] parser [M], in particular the extended reference
    [ExtContract.ext_model b G Mr] (v1 on the core, a residual reader on
    the chosen classes).

    - BU07 [sim_life_fsim]: [SRefinesSim I (rel_of M)] gives EA3's
      forward simulation [FSimStd] into [lstep M], for ImplLifecycle's
      relation [lrel] (one-way status).
    - BU08 [SafeLifeM M]: the requests are [M]'s readings of consecutive
      pieces of the client's bytes, and none but the last closes;
      [life_inv_m], [sim_life_secure]: with [M] well formed the property
      transfers to the implementation; [ext_life_secure]: an extended
      contract with a legal, compatible residual reader.
    - BU09 [safelife_m_spec]: [SafeLifeM (spec b)] is [SafeLife b];
      [safelife_ext_empty]: with no class the extended property is the v1
      one; [ext_life_v1]: and the theorem is [contract_life_secure].
    - BU10 [zp_life_secure], [zp_beyond_v1]: the parser [zp] is safe for
      its extended reference, and a reachable state of it (one residual
      request read) satisfies the extended property but not [SafeLife]
      for any profile; [fam_life_ext]: the independent family, with no
      class.

    Profile v1, ImplLifecycle.v and ImplContractEA.v are unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun CloseExec SpecStructure Coverage H1Infer ImplContract
  ParserSpace PrefixSufficient ResidualDomain StreamRealize ExtContract.
From FvHttp Require IndepFamily.
From FvNgxBridge Require ImplEA2 ImplEA3 ImplContractEA ImplLifecycle.
Import ListNotations.

Module E2 := FvNgxBridge.ImplEA2.
Module E3 := FvNgxBridge.ImplEA3.
Module CE := FvNgxBridge.ImplContractEA.
Module L := FvNgxBridge.ImplLifecycle.

(** ** BU07 *)

Theorem sim_life_fsim I M :
  SRefinesSim I (rel_of M) -> E3.FSimStd L.lst L.lst L.lrel L.linit (L.lstep I) L.linit (L.lstep M).
Proof.
  intros R. split.
  - exists L.linit. split; [apply E3.MS0|]. repeat split; auto.
  - intros x x' s _ _ (Ew & Ep & Er & Es) St. destruct s as [ws ps rss ss].
    destruct St as [w p rs y|w p rs r rest c E|w p rs st E|w p rs]; cbn in Ew, Ep, Er, Es; subst ws ps ss.
    + exists (L.LS (w ++ y) (p ++ y) rss L.Open). split; [eapply E3.MS1; [apply L.L_in|apply E3.MS0]|repeat split; auto].
    + destruct (R p r rest c E) as (r2 & c1 & E2 & S2 & C1).
      exists (L.LS w rest (rss ++ [r2]) (if c1 then L.Closed else L.Open)). split.
      * eapply E3.MS1; [apply L.L_read; exact E2|apply E3.MS0].
      * cbn. split; [reflexivity|split; [reflexivity|split]].
        -- apply Forall2_app; [exact Er|]. constructor; [exact S2|constructor].
        -- destruct c1; [rewrite (C1 eq_refl); left; reflexivity|]. destruct c; cbn; auto.
    + exists (L.LS w p rss L.Open). split; [apply E3.MS0|]. cbn. repeat split; auto.
    + exists (L.LS w p rss L.Ended). split; [eapply E3.MS1; [apply L.L_eof|apply E3.MS0]|repeat split; auto].
Qed.

(** ** BU08 *)

Definition SafeLifeM (M : parser) (o : CE.cobs) : Prop :=
  exists segs rcs, CE.o_wire o = concat segs ++ CE.o_pend o /\ map CE.rview (map fst rcs) = CE.o_reqs o /\
    Forall2 (fun seg rc => M seg = OAccept (fst rc) [] (snd rc)) segs rcs /\
    Forall (fun rc => snd rc = false) (removelast rcs).

Lemma life_inv_m M s : Suffix M -> ConsumedPrefixSufficient M -> E3.MR L.lst L.linit (L.lstep M) s ->
  exists segs rcs, L.l_wire s = concat segs ++ L.l_pend s /\ map fst rcs = L.l_reqs s /\
    Forall2 (fun seg rc => M seg = OAccept (fst rc) [] (snd rc)) segs rcs /\
    Forall (fun rc => snd rc = false) (removelast rcs) /\
    (L.l_status s = L.Open -> Forall (fun rc => snd rc = false) rcs).
Proof.
  intros Su Cp. induction 1 as [|s s' _ IH St].
  - exists [], []. cbn. repeat split; constructor.
  - destruct IH as (segs & rcs & Ew & Er & F & Fl & Fo).
    destruct St as [w p rs y|w p rs r rest c E|w p rs st E|w p rs]; cbn in *.
    + exists segs, rcs. repeat split; auto. rewrite Ew, app_assoc. reflexivity.
    + destruct (Su _ _ _ _ E) as [pre Ep]. pose proof (Cp _ _ _ _ _ E Ep) as Rq.
      exists (segs ++ [pre]), (rcs ++ [(r, c)]). split; [|split; [|split; [|split]]].
      * rewrite Ew, Ep, concat_app. cbn. rewrite app_nil_r, app_assoc. reflexivity.
      * rewrite map_app, Er. reflexivity.
      * apply Forall2_app; [exact F|]. constructor; [exact Rq|constructor].
      * rewrite L.removelast_snoc. exact (Fo eq_refl).
      * intros Hc. destruct c; [discriminate|]. apply Forall_app. split; [exact (Fo eq_refl)|]. repeat constructor.
    + exists segs, rcs. repeat split; auto; discriminate.
    + exists segs, rcs. repeat split; auto; discriminate.
Qed.

Theorem life_model_secure_m M : WellFormedPlus M ->
  E2.ModelSecure L.lst CE.cobs (E3.MR L.lst L.linit (L.lstep M)) L.ol (SafeLifeM M) (fun _ => True).
Proof.
  intros [[Su _] Cp] s Rs _. destruct (life_inv_m M s Su Cp Rs) as (segs & rcs & Ew & Er & F & Fl & _).
  exists segs, rcs. unfold L.ol. cbn. rewrite Er. repeat split; assumption.
Qed.

Theorem life_obs_preserved_m I M :
  E2.ObsPreserved L.lst L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) (E3.MR L.lst L.linit (L.lstep M)) L.lrel L.ol L.ol.
Proof. intros x s _ _ (Ew & Ep & Er & _). unfold L.ol. rewrite Ew, Ep, (CE.reqs_view _ _ Er). reflexivity. Qed.

Theorem sim_life_secure I M : WellFormedPlus M -> SRefinesSim I (rel_of M) ->
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) L.ol (SafeLifeM M) (fun _ => True).
Proof.
  intros W R.
  exact (E3.ea3_transfer L.lst L.lst CE.cobs L.lrel L.ol L.ol (SafeLifeM M) (fun _ => True) (fun _ => True)
           L.linit (L.lstep I) L.linit (L.lstep M) (sim_life_fsim I M R) (life_obs_preserved_m I M)
           (life_model_secure_m M W) (fun _ _ _ _ _ _ => Logic.I)).
Qed.

Theorem ext_life_secure D S Mr I b :
  WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr -> ExtContract D S Mr I b ->
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) L.ol (SafeLifeM (ext_model b (gamma D S) Mr))
    (fun _ => True).
Proof.
  intros W C K. apply sim_life_secure; [exact (ext_model_wfp b _ Mr W C)|exact (ext_contract_sim D S Mr I b K)].
Qed.

(** ** BU09: conservative extension *)

Lemma safelife_m_ext M M' o : (forall x, M x = M' x) -> SafeLifeM M o -> SafeLifeM M' o.
Proof.
  intros E (segs & rcs & Ew & Er & F & Fl). exists segs, rcs. split; [exact Ew|split; [exact Er|split; [|exact Fl]]].
  revert F. apply Forall2_impl. intros seg rc H. rewrite <- E. exact H.
Qed.

Lemma spec_req_forall2 b segs rcs : Forall2 (fun seg rc => Req b seg (fst rc) [] (snd rc)) segs rcs ->
  exists rcs', Forall2 (fun seg rc => spec b seg = OAccept (fst rc) [] (snd rc)) segs rcs' /\
    Forall2 (fun rc rc' => req_sim (fst rc) (fst rc') /\ (snd rc' = true -> snd rc = true)) rcs rcs'.
Proof.
  induction 1 as [|seg rc segs rcs H _ IH]; [exists []; split; constructor|].
  destruct IH as (rcs' & F1 & F2). destruct (spec_complete_close _ _ _ _ _ H) as (r' & c' & E & Sm & Cc).
  exists ((r', c') :: rcs'). split; constructor; auto.
Qed.

Lemma removelast_forall2 {A B} (P : A -> B -> Prop) l l' : Forall2 P l l' -> Forall2 P (removelast l) (removelast l').
Proof.
  induction 1 as [|a b l l' H F IH]; [constructor|]. destruct F; [constructor|]. cbn. constructor; [exact H|exact IH].
Qed.

Theorem safelife_m_spec b o : SafeLifeM (spec b) o <-> L.SafeLife b o.
Proof.
  split.
  - intros (segs & rcs & Ew & Er & F & Fl). exists segs, rcs. split; [exact Ew|split; [exact Er|split; [|exact Fl]]].
    revert F. apply Forall2_impl. intros seg rc H. exact (spec_accept _ _ _ _ _ H).
  - intros (segs & rcs & Ew & Er & F & Fl). destruct (spec_req_forall2 b segs rcs F) as (rcs' & F1 & F2).
    exists segs, rcs'. split; [exact Ew|split; [|split; [exact F1|]]].
    + rewrite <- Er. clear -F2. induction F2 as [|a1 a2 l1 l2 [Sm _] _ IH]; [reflexivity|].
      cbn. rewrite IH, (CE.req_sim_view _ _ Sm). reflexivity.
    + pose proof (removelast_forall2 _ _ _ F2) as R. clear -R Fl. induction R as [|a1 a2 l1 l2 [_ Hc] _ IH];
        [constructor|]. inversion Fl as [|a l Ha Hl]; subst. constructor; [|exact (IH Hl)].
      destruct (snd a2) eqn:E; [rewrite (Hc eq_refl) in Ha; discriminate|reflexivity].
Qed.

Theorem safelife_ext_empty b D Mr o : SafeLifeM (ext_model b (gamma D empty) Mr) o <-> L.SafeLife b o.
Proof.
  rewrite <- safelife_m_spec. split; apply safelife_m_ext; intros x; [|symmetry]; apply ext_model_empty.
Qed.

Theorem ext_life_v1 D Mr I b : ExtContract D empty Mr I b ->
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) L.ol (L.SafeLife b) (fun _ => True).
Proof. intros K. exact (L.contract_life_secure I b (proj1 (ext_contract_v1 D Mr I b) K)). Qed.

(** ** BU10: instances *)

Theorem zp_life_secure :
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep zp)) L.ol (SafeLifeM zp) (fun _ => True).
Proof.
  intros x Rx Dx. apply (safelife_m_ext (ext_model lenient (gamma rd_nul s0) nul_par)); [exact zp_ext_model|].
  exact (ext_life_secure rd_nul s0 nul_par zp lenient nul_par_wfp nul_compatible zp_ext_contract x Rx Dx).
Qed.

(** One residual request read: [zp] reads the NUL byte and closes. *)
Definition zp_state : L.lst := L.LS [x00; x41] [x41] [req_b] L.Closed.

Lemma zp_state_reach : E2.IR L.lst L.linit (L.lstep zp) zp_state.
Proof.
  eapply E2.IR1; [eapply E2.IR1; [apply E2.IR0|apply (L.L_in zp [] [] [] [x00; x41])]|].
  apply (L.L_read zp [x00; x41] [x00; x41] [] req_b [x41] true). reflexivity.
Qed.

Theorem zp_beyond_v1 : SafeLifeM zp (L.ol zp_state) /\ forall b, ~ L.SafeLife b (L.ol zp_state).
Proof.
  split; [exact (zp_life_secure _ zp_state_reach Logic.I)|].
  intros b (segs & rcs & Ew & Er & F & _). cbn in Ew, Er.
  destruct rcs as [|rc [|rc2 rcs]]; try discriminate. inversion F as [|seg rc' segs' rcs' H F' Hs Hr]; subst.
  inversion F'; subst. cbn in Ew. rewrite app_nil_r in Ew.
  change [x00; x41] with ([x00] ++ [x41]) in Ew. apply app_inv_tail in Ew. subst seg.
  destruct (spec_complete_close _ _ _ _ _ H) as (r' & c' & E & _).
  assert (Fb : facc b [x00] = true) by (unfold facc; rewrite E; reflexivity).
  pose proof (facc_mono b lenient [x00] (Mono.profile_le_lenient b) Fb) as Fl.
  rewrite facc_nul in Fl. discriminate.
Qed.

Theorem fam_life_ext D Mr theta :
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep (IndepFamily.fam theta))) L.ol
    (SafeLifeM (ext_model (IndepFamily.ptheta theta) (gamma D empty) Mr)) (fun _ => True).
Proof.
  intros x Rx Dx. apply safelife_ext_empty. exact (ext_life_v1 D Mr _ _ (fam_ext_contract D Mr theta) x Rx Dx).
Qed.
