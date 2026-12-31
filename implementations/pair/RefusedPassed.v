(** * IV1285 to IV1287 (file RefusedPassed): the client reads what the proxy
      gave it, also when the origin refuses

    [PassOn.all_passed] and [ClientOwn.reads_all] are for executions in which
    the origin refuses nothing.  Here they are shown for [RefusedFacts.RDom].
    The page of a refusal is a response as any other to the proxy: it is read
    by its length and passed on, or it is cut, and the client is given the
    text of a response to its own request.

    - [r_all_passed] (IV1285): what the proxy passes on is, text for text, a
      response that the origin gave to the request sent for it, the page of a
      refusal too;
    - [r_fine_step] (IV1286): so each text that the client is given is one of
      a response to a request that the client itself made, by its method;
    - [r_reads_all] (IV1287): the client reads it message by message, and
      counts it for the request that the proxy gave it for.  The two counts
      are compared here; neither is a premise.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require PassOn RoleRun.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts Refused RefusedReads.
From IVPair Require Import ClientRun GoodText ClientOwn RefusedFacts JoinLined FrontRun.
From IVPair Require RefusedLined.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation len := List.length.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl).
Local Abbreviation RDom := (RDom cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
(** IV1285 *)
Theorem r_all_passed (j : Jt) : RDom j -> PO.AllPassed hostv (jo_px j) (D.s_resp (jo_or j)).
Proof.
  intros [J Rc]. revert Rc. induction J as [p o Ip Io _|j j' J IH S]; [cbn in Ip; subst; intros _ i k m []|]. intros Rc.
  pose proof (rdom_front _ _ _ _ _ _ _ J S (mkRDom _ _ _ _ _ _ (JoStep _ _ _ _ _ _ J S) Rc)) as Do. specialize (IH (rd_reach _ _ _ _ _ _ Do)).
  pose proof (rd_px _ _ _ _ _ _ Do) as R1. pose proof (rd_fed _ _ _ _ _ _ Do) as Fd. pose proof (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) as Gv. pose proof (rd_reads _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) as Rd.
  destruct S as [c p r o x H|c p r o p' H _ _|c p r o x H|c p r o o' H _]; cbn [jo_px jo_or] in *; try exact IH.
  - refine (proj2 (PO.pass_step cd1 hostv _ _ _ (PO.old_good _ _ _ R1) (XL.px_turns _ _ _ R1) H _ Fd Gv Rd IH)). intros (y & v & Ey & Hy & P) _. exact (PO.W.run_versioned _ _ _ R1 y v Ey Hy P).
  - destruct (wide_more _ _ _ H) as (x & ->). intros i k m I. destruct (IH _ _ _ I) as (K & q & r0 & r' & P). split; [exact K|]. exists q, r0, r'. apply PO.asked_more. exact P.
Qed.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Lemma r_passed_fine (j : Jt) z : RDom j -> octz (concat os) = D.s_got (X.p_n (jo_px j)) ++ z -> forall i k m e, In (i, Some (k, m)) (X.p_src (jo_px j)) -> nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e ->
  D.e_upto e = D.Whole \/ (D.e_upto e = D.Open /\ exists x k0 f c cl, X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.TBody k0 f c cl) -> Fine qs e.
Proof.
  intros Do Ew i k m e I E. destruct (r_all_passed j Do _ _ _ I) as (-> & q & r & r' & Pa). exact (pass_fine cd1 hostv Ct1 os qs Os _ _ z (rd_px _ _ _ _ _ _ Do) (rd_reach _ _ _ _ _ _ Do) (rd_reads _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) Ew i m q r r' e I Pa E).
Qed.
(** IV1286 *)
Theorem r_fine_step (j j' : Jt) z : RDom j -> RDom j' -> octz (concat os) = D.s_got (X.p_n (jo_px j)) ++ z -> (exists z', octz (concat os) = D.s_got (X.p_n (jo_px j')) ++ z') ->
  X.pstep cd1 (zs hostv) (jo_px j) (jo_px j') -> AllFine qs (X.p_n (jo_px j)) -> AllFine qs (X.p_n (jo_px j')).
Proof. intros Do Do' Ew (z' & Ew') S. exact (fine_pstep cd1 hostv Ct1 os qs Os _ _ z (rd_px _ _ _ _ _ _ Do) Ew S (r_passed_fine j' z' Do' Ew')). Qed.
End PAIR.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Definition nginx_steps : X.pst -> X.pst -> Prop := X.pstep cd1 (zs hostv).
Definition refusing_steps : D.st -> D.st -> Prop := NR.wide cd2 (sized_step cd2).
Local Abbreviation seen := (seen nginx_steps refusing_steps).
Local Abbreviation fstep := (front_step c nginx_steps refusing_steps).
Local Abbreviation fhist := (front_hist c nginx_steps refusing_steps).
Local Abbreviation Owned := (Owned nginx_steps refusing_steps).
(** The domain: that of DELTA-III-B, for a client that may send anything that
    the proxy can pass on.  Nothing is asked of the client's account. *)
Definition FDom (w : seen) : Prop := RDom cd1 cd2 hostv Free [] (f_j w).
Local Abbreviation nx w := (X.p_n (jo_px (f_j (w : seen)))).
Definition FReads (w : seen) : Prop := Reads (f_t w) (f_k w) (nx w).
Lemma fdom_all h M : fhist h M -> FDom (h M) -> forall k, k <= M -> FDom (h k).
Proof. intros H Do k K. exact (RefusedLined.r_dom_at cd1 cd2 hostv Free [] (fun i => f_j (h i)) M (front_joint _ _ _ h M H) Do k K). Qed.
Lemma f_texts w : Owned w -> Forall2 (fun o a => exists cl, ReqOctets strict o a cl) (map text_at (starts_of (f_t w))) (c_sent (f_k w)).
Proof. intros [_ [_ S T _ _]]. rewrite <- S. clear S. induction T as [|x l H _ IH]; cbn; constructor; [exact H|exact IH]. Qed.
Lemma f_got w : Owned w -> FDom w -> exists z, octz (c_out (f_k w)) = D.s_got (nx w) ++ z.
Proof.
  intros [Jo _] Do. destruct (joint_order _ _ _ _ _ (RoleRun.fit_nginx_proxy cd1 (zs hostv)) (fit_refusing cd2) (rd_run _ _ _ _ _ _ Do)) as (((z & Ez) & _) & _). cbn [jo_client jo_px] in Ez. rewrite <- Jo. exists z. exact Ez.
Qed.
Lemma f_octets w : Owned w -> FDom w -> exists z, octz (concat (map text_at (starts_of (f_t w)))) = D.s_got (nx w) ++ z.
Proof. intros Jo Do. destruct (f_got w Jo Do) as (z & Ez). rewrite (ow_line _ _ (fo_own _ _ _ Jo)). unfold D.octz in *. rewrite map_app, Ez, <- app_assoc. eauto. Qed.
Lemma f_reads_start w : front_start nginx_steps refusing_steps w -> FReads w.
Proof.
  intros (A & B & (p & o & Ip & _ & _ & E)). cbn in Ip. subst p. unfold FReads. rewrite A, B, E. cbn [jo_px X.p_n X.p0]. split; try discriminate; try reflexivity; try contradiction.
  - exists []. reflexivity.
  - exact (fine_start _).
  - intros [|i] x Q; discriminate Q.
  - exists []. split; reflexivity.
Qed.
Lemma f_reads_step w w' : Owned w -> fstep w w' -> FDom w -> FDom w' -> FReads w -> FReads w'.
Proof.
  intros Jo S Do Do' R. pose proof (rd_px _ _ _ _ _ _ Do) as Rp. pose proof (rows_proxy _ _ _ Rp) as Ro. destruct (f_octets _ Jo Do) as (z & Oz). pose proof (f_texts _ Jo) as Tx. pose proof (ow_waits _ _ (fo_own _ _ _ Jo)) as Wt. unfold FReads in *.
  pose proof (owned_step _ _ _ _ _ S Jo) as Jo'. destruct S as [e k' K Fr _|j' S].
  - exact (reads_client c _ _ _ e R Ro (ex_intro _ _ (XF.px_text _ _ _ Rp)) Wt K Fr).
  - pose proof (f_octets _ Jo' Do') as Oz'. cbn [f_t f_k f_j] in *. destruct (r_px_step cd1 cd2 hostv Nobody (f_j w) j' S) as [Q|P]; [|change (X.pstep cd1 (zs hostv) (jo_px (f_j w)) (jo_px j')) in P].
    { assert (Q' : jo_px j' = jo_px (f_j w)) by exact Q. rewrite Q'. exact R. }
    destruct (XF.pstep_onward _ _ _ _ P) as (On & _).
    refine (reads_server _ _ _ _ _ (NgxFacts.on_wire _ _ On) _ R).
    + destruct (XL.pstep_moves _ _ _ _ P) as [->|M]; [apply resp_refl|exact (moves_resp _ _ _ M)].
    + exact (r_fine_step cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ _ Tx (f_j w) j' z Do Do' Oz Oz' P (rr_fine _ _ _ R)).
Qed.
(** IV1287 *)
Theorem r_reads_all h M : fhist h M -> FDom (h M) -> forall k, k <= M -> FReads (h k).
Proof.
  intros H Do. pose proof (fdom_all h M H Do) as Da. induction k as [|k IH]; intros L; [exact (f_reads_start _ (hi_start _ _ _ _ H))|].
  exact (f_reads_step _ _ (front_owns _ _ _ h M k H ltac:(lia)) (hi_step _ _ _ _ H k ltac:(lia)) (Da k ltac:(lia)) (Da _ L) (IH ltac:(lia))).
Qed.
End FRONT.
