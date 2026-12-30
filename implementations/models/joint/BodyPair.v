(** * DELTA71 to DELTA74: the joint system with bodies in chunks, and its invariant

    The proxy [NgxProxyChunk.nginx_proxy_body] and the origin
    [NgxChunk.nginx_body]: the client may send a body with a length or in
    chunks, and both programs may refuse a request.  [BodyDomain] is what the
    theorems of [BodyAgree] and [BodyFacts] need of a state:

    - it is reached in the joint system;
    - [ChunkPass.Sent]: each request that was sent to the origin has a version
      and a head in the strict grammar, and if its body came in chunks, the
      length of the content can be held in an [off_t].  Nothing is asked of
      the octets of a connection (DELTA-O13-B, O13-C).  Nothing is said of
      the client's other requests, so one may be refused, unfinished or not in
      the grammar.

    If a state is in the domain, each earlier one is ([body_domain_front]).

    What is found of the roles, and not assumed:
    - [body_counted]: the length of each body that the origin gave can be held
      in an [off_t] ([Counted]).  It is a rule of the origin, and was a
      condition of the domain before (DELTA-F30);
    - [sent_no_chunk]: this origin never has a body in chunks, since the proxy
      writes a length.  This is of the two together, not of the origin;
    - [refusal_sent]: a refusal of the origin is the answer to the request that
      the proxy sent last, and it ends the connection;
    - [pair_inv]: at each state the origin is one of the older model or has
      ended behind a refusal ([Stand]); [body_linked]: its responses are those
      of the proxy's requests, in order, which is what [RespAgree.Linked]
      asks for.  So the older proofs are used again as they are.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxBodies NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint.
From IVLife Require Import RespEvents NgxPlace.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead RefusedReads NoChunk PassOn BothRefuse ChunkPass.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module NE := DMNginx.NgxEnds.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The line of a request of the client *)
Section PX.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Theorem client_line s n l lo : NB.client_run (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> Forall ST.isb (D.s_got s) -> nth_error (D.s_lives s) n = Some l -> D.whole (D.l_end l) -> LineShown (c_rq (D.l_end l)) lo ->
  exists t, FromLine t /\ Forall ST.isb (got (c_ph t)) /\ LineShown (c_rq t) lo.
Proof.
  intros R Bg El Wh Ln. pose proof (CR.chain_run V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm s R) as L.
  assert (In1 : forall P ls, CR.Chained V Call Disp PCall KR K0 (D.s_got s) ls P -> In l ls -> exists K R1 q d W pos out, Q.Fresh q /\ CStar Q.conf_default V Call Disp PCall KR (start_in K R1 q) (D.l_end l) /\ c_ph (D.l_end l) = PEnd (EAcc W pos out) /\ W = K ++ R1 ++ d /\ Forall ST.isb (R1 ++ d)).
  { induction 1 as [|ls P l1 C K R1 q d W pos out e y Ch IH E1 F St E2 E3 E4 E5 E6 E7]; [intros []|]. intros I. apply in_app_or in I as [I|[<-|[]]]; [exact (IH I)|]. exists K, R1, q, d, W, pos, out. do 4 (split; [assumption|]). rewrite E7 in Bg. apply Forall_app in Bg as (_ & Bg). rewrite app_assoc in Bg. apply Forall_app in Bg. apply Bg. }
  assert (H : exists K R1 q d W pos out, Q.Fresh q /\ CStar Q.conf_default V Call Disp PCall KR (start_in K R1 q) (D.l_end l) /\ c_ph (D.l_end l) = PEnd (EAcc W pos out) /\ W = K ++ R1 ++ d /\ Forall ST.isb (R1 ++ d)).
  { pose proof (nth_error_In _ _ El) as I. unfold CR.Line in L. destruct L as [_ _ _ E|x P _ _ C _ _|o P _ _ C _|o P _ _ _ C _|o ls0 l0 P _ _ _ _ E C N]; [rewrite E in I; destruct I|exact (In1 _ _ C I)..|]. rewrite E in I. apply in_app_or in I as [I|[<-|[]]]; [exact (In1 _ _ C I)|contradiction]. }
  destruct H as (K & R0 & q & d & W & pos & out & Fq & St & Ac & G & B0).
  destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t1 & St' & Rl). pose proof (srel_got _ _ _ Rl) as G1. rewrite Ac in G1. cbn [got] in G1. rewrite G in G1. apply app_inv_head in G1. pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr.
  assert (Hl : has_line (c_ph t1) = true) by (destruct (c_ph t1) as [| | | | | | |et]; cbn [prel] in Pr; try contradiction Pr; destruct et; try discriminate Pr; reflexivity).
  pose proof (run_has_line _ _ _ _ _ _ _ _ _ Fq St' Hl) as Fl. assert (B1 : Forall ST.isb (got (c_ph t1))) by (rewrite <- G1; exact B0). destruct (line_shown t1 Fl B1) as (lo1 & S1).
  exists t1. split; [exact Fl|]. split; [exact B1|]. rewrite <- (shown_one _ _ _ Ln (shown_same _ _ _ Fl B1 (sr_rq _ _ _ Rl) S1)). exact S1.
Qed.
End PX.
(** The text that the proxy wrote for a request begins with a line that the
    parser of the origin takes. *)
Theorem body_line cd hostv p : Contracts cd -> hostv <> [] -> Y.pbody_run cd (zs hostv) p -> Sent hostv p -> Forall ST.isb (D.s_got (X.p_n p)) -> forall n a q, nth_error (asked p) n = Some a -> MadeOf hostv p a q -> RefusedReads.Lined a q.
Proof.
  intros Ct Nh R Dm Bg n a q E Mq. pose proof (nth_error_In _ _ E) as Ia.
  unfold Sent in Dm. unfold asked in E, Dm, Ia. destruct (X.p_cs p) as [|u cs] eqn:Ec; [destruct n; discriminate E|]. assert (E0 : nth_error (X.p_cs p) 0 = Some u) by (rewrite Ec; reflexivity).
  destruct (Y.pbody_request _ _ _ _ _ _ _ R E0 E) as ((l & o & El & Eo & Ea & Tx) & _). destruct (Dm a l Ia El) as (Wh & Ind & Bc). pose proof Wh as (W & e & x & Ew). pose proof (text_obj _ _ _ _ Eo Ea Tx) as Tx'.
  destruct (Y.sent_content _ _ _ l (life_obj l) W e x R (nth_error_In _ _ El) eq_refl eq_refl Ew) as (_ & B2 & B3 & _).
  destruct (made_whole hostv (life_obj l) (X.a_text a) Nh Ind Tx' (up_bound _ _ _ _ _ Ct R El Wh Bc) ltac:(cbv zeta; rewrite B3, B2; reflexivity)) as (m & t & fs & lo & M1 & M2 & M3 & _ & Ok & Etx & _).
  destruct Mq as [(l1 & m1 & t1 & fs1 & lo1 & El1 & N1 & N2 & _ & _ & Eq) _]. rewrite El in El1. injection El1 as <-. cbn [life_obj D.o_c] in M1. rewrite <- (shown_one _ _ _ N1 M1), M2 in N2. apply ReqLineStep.zs_inj in N2. subst m1. cbv zeta in Eq.
  destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct (client_line V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm _ _ l lo (Y.pbody_client_run _ _ _ R) Bg El Wh M1) as (t0 & Fl & B0 & S0).
  assert (Em : req_method q = m) by (rewrite Eq; reflexivity). unfold RefusedReads.Lined. rewrite Em. cbv zeta in Etx. unfold qser_sp in Etx.
  destruct (made_line hostv t0 lo m t fs (flat_map ser_field_sp (made_fs hostv (of_len (X.up_len (life_obj l)) (zoct (X.body_octs (life_obj l)))) fs) ++ CRLF_b ++ zoct (X.body_octs (life_obj l))) Fl B0 S0 M2 M3 Ok) as (Lt & Ln).
  split; [exact Lt|]. exists t. eexists. split; [exact Etx|]. rewrite Etx. exact Ln.
Qed.

(** ** The answers of the origin *)
(** What the text of a response says of the length of its body. *)
Lemma text_length m0 r0 m r : O.resp_ok r0 -> O.resp_ok r -> O.resp_text m0 r0 = O.resp_text m r -> length (O.r_body r) = length (O.r_body r0).
Proof.
  intros O0 O1 E. pose proof (RH.head_read m0 r0 [] O0) as H0. pose proof (RH.head_read m r [] O1) as H1. rewrite E, H1 in H0. assert (Es : RH.seen r = RH.seen r0) by congruence. pose proof (f_equal X.uh_code Es) as Ec. pose proof (f_equal X.uh_fs Es) as Ef. cbn [RH.seen X.uh_code X.uh_fs] in Ec, Ef. clear H0 H1 Es. apply Nat2Z.inj in Ec.
  assert (Inj : forall a b, map RH.zfl a = map RH.zfl b -> a = b).
  { induction a as [|[x y] a IH]; intros [|[x' y'] b] Q; try discriminate Q; [reflexivity|]. cbn in Q. injection Q as Q1 Q2 Q3. apply RH.octz_inj in Q1, Q2. subst. f_equal. exact (IH _ Q3). }
  apply Inj in Ef. set (cl := fun f : field => bytes_eqb (lower (fst f)) s_content_length).
  assert (F : forall x, O.resp_ok x -> filter cl (O.resp_fields x) = O.len_field x).
  { intros x [_ _ _ P1 P2 P3]. assert (No : forall l, forallb O.other_field l = true -> filter cl l = []).
    { induction l as [|f l IH]; [reflexivity|]. cbn [forallb filter]. intros Q. apply andb_true_iff in Q as (Q1 & Q2). unfold O.other_field in Q1. rewrite !andb_true_iff, !negb_true_iff in Q1. destruct Q1 as (((_ & Q1) & _) & _). unfold cl at 1. rewrite Q1. exact (IH Q2). }
    unfold O.resp_fields. rewrite !filter_app, (No _ P1), (No _ P2). cbn [app filter]. cbn [app]. etransitivity; [exact (f_equal (app _) (No _ P3))|]. rewrite app_nil_r. unfold O.len_field. destruct (O.no_body _); reflexivity. }
  assert (Fl : O.len_field r = O.len_field r0) by (rewrite <- (F _ O1), <- (F _ O0), Ef; reflexivity). unfold O.len_field in Fl. rewrite Ec in Fl. destruct (O.no_body (O.r_code r0)) eqn:N.
  - rewrite (O.ro_some _ O0 N), (O.ro_some _ O1); [reflexivity|rewrite Ec; exact N].
  - injection Fl as Fl. rewrite <- (proj2 (dec_ok (length (O.r_body r)))), Fl. apply dec_ok.
Qed.
(** The length of each body that the origin gave can be held in an [off_t]. *)
Definition Counted (s : D.st) : Prop := forall e m r, In e (D.s_resp s) -> O.resp_ok r -> D.e_text e = O.resp_text m r -> (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z.
Lemma gave_counted hostv p s : (forall i e, nth_error (D.s_resp s) i = Some e -> Gave hostv p i e) -> Counted s.
Proof.
  intros G e m r I Ok Tx. apply In_nth_error in I as (i & Ei). destruct (G i e Ei) as (_ & _ & _ & a & q & r0 & _ & _ & O0 & Bd & T0). rewrite T0 in Tx. rewrite (text_length _ _ _ _ O0 Ok Tx). exact Bd.
Qed.
Lemma hint_no_response m r : O.resp_ok r -> O.resp_text m r <> D.s100.
Proof.
  intros Ok E. pose proof (RH.head_read m r [] Ok) as H. rewrite E in H. vm_compute in H. injection H as H _. pose proof (O.ro_code _ Ok). change (100%Z = Z.of_nat (O.r_code r)) in H. lia.
Qed.
(** Of the origin alone, with any other side and no contract: its rule bounds
    the response that it made ([NgxOrigin.counted]), and any other response
    with the same text is as long ([text_length]). *)
Theorem origin_counted cd s : O.origin_run cd s -> Counted s.
Proof.
  induction 1 as [|s s' _ IH [S|h b m r S Ok Tx _ Bd]]; [intros e m r []|destruct S; try exact IH|]; intros e m1 r1 I Ok1 T1.
  { cbn [D.s_resp] in I. apply in_app_or in I as [I|[<-|[]]]; [exact (IH e m1 r1 I Ok1 T1)|]. destruct (hint_no_response _ _ Ok1 (eq_sym T1)). }
  assert (In e (D.s_resp s) \/ D.e_text e = h ++ b) as [Old|New].
  { destruct S; cbn [D.s_resp] in *; apply in_app_or in I as [I|[<-|[]]]; auto. }
  - exact (IH e m1 r1 Old Ok1 T1).
  - rewrite New, Tx in T1. rewrite (text_length _ _ _ _ Ok Ok1 T1). exact Bd.
Qed.

(** ** The origin takes no body in chunks here *)
Definition PlainAt (s : D.st) : Prop := forall o at0, D.s_cur s = Some o -> D.o_hand o = true -> D.o_at o = Some at0 -> Q.rq_ch (c_rq at0) <> 1%Z.
Lemma plain_side cd s s' : D.side cd s s' -> PlainAt s -> PlainAt s'.
Proof.
  intros S IH o at0 E H A. destruct S; cbn [D.s_cur] in *; try discriminate E; try exact (IH _ _ E H A); try (injection E as <-); cbn [D.o_hand D.o_at] in *; try discriminate H; try exact (IH _ _ eq_refl H A); try exact (IH _ _ eq_refl eq_refl A).
  injection A as <-. intros Q. match goal with H : D.by_length _ |- _ => revert H; clear IH end. subst. cbn in Q |- *. unfold D.by_length, body_of. unfold s'. cbn [c_ph]. unfold body_of. rewrite Q. cbn. exact (fun X => X).
Qed.
Lemma plain_run cd s : O.origin_run cd s -> PlainAt s.
Proof.
  induction 1 as [|s s' _ IH [S|h b m r A _ _ _ _]]; [intros o at0 E; discriminate E|exact (plain_side _ _ _ S IH)|]. intros o at0 E H A0. destruct A. subst a. cbn [D.s_cur] in *. injection E as <-. exact (IH _ _ eq_refl eq_refl A0).
Qed.
Lemma closing_no_chunk cd s s' : NB.chunk cd s s' -> ~ NR.Closing s.
Proof. exact (Y.chunk_refusal cd s s'). Qed.
Lemma held_origin cd s : O.origin_run cd s -> XF.Held s.
Proof. induction 1 as [|s s' _ IH [S|h b m r A _ _ _ _]]; [intros o E; discriminate E|exact (XF.held_side _ _ _ S IH)|exact (XF.held_answer _ _ _ _ _ A IH)]. Qed.
Theorem sent_no_chunk cd hostv p s s' : Contracts cd -> Sends hostv p s -> O.origin_run cd s -> ~ NB.chunk cd s s'.
Proof.
  intros Ct [(qs & Fq) _ (z & Ew) _] R C. pose proof (texts_read _ _ _ Fq) as Os. pose proof (phases_origin _ _ R) as Ph. pose proof (plain_run _ _ R) as Pl.
  assert (Un : Forall Unchunked qs) by (clear - Fq; induction Fq as [|a q A qs M F IH]; constructor; [exact (made_plain _ _ _ _ M)|exact IH]).
  destruct C as [h i q lh tr lf sn rs mo kp bg at0 tb nx out g w t k ls E F r s0 s1 Hk Hc Hk0|s0 s1 sn rs mo kp bg at0 tb nx out g w t k ls E F d St Gt (c & Pc) _ _ _|c q lh tr hd lf sn rs mo kp bg at0 tb nx out g w t k ls E F h kb q1 sz _ _|c e z1 q lh tr sn rs mo kp bg at0 tb nx out g w t k ls E F _ _|s0 bg at0 tb nx g w t k ls E F x Hc _ _ _ _ _].
  - assert (lf = true) as -> by (destruct (held_origin _ _ R _ eq_refl) as (X & _); destruct lf; [reflexivity|]; exfalso; cbn in X; discriminate (X eq_refl)).
    destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (origin_plain on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z _ h i R Ew eq_refl eq_refl eq_refl Un Hc).
  - destruct (Ph _ eq_refl) as (X & _). cbn [D.o_c] in X. rewrite Pc in X. exact X.
  - destruct (Ph _ eq_refl) as (X & _). exact X.
  - destruct (Ph _ eq_refl) as (X & _). exact X.
  - exact (Pl _ _ eq_refl eq_refl eq_refl Hc).
Qed.

(** ** A refusal of the origin *)
Definition AllLined (hostv : bytes) (p : X.pst) : Prop := forall n a q, nth_error (asked p) n = Some a -> MadeOf hostv p a q -> RefusedReads.Lined a q.
Theorem refusal_sent cd2 hostv p s1 s2 : Contracts cd2 -> Sends hostv p s1 -> AllLined hostv p -> O.origin_run cd2 s1 -> Giving hostv p s1 -> NR.last cd2 s1 s2 ->
  exists e, D.s_resp s2 = D.s_resp s1 ++ [e] /\ Gave hostv p (length (D.s_resp s1)) e.
Proof.
  intros Ct2 Sn Ld R2 [_ Gn _] L. pose proof Sn as [(qs & Fq) _ (z & Ew) _]. pose proof (texts_read _ _ _ Fq) as Os.
  assert (Li : forall n u, nth_error (map X.a_text (asked p)) n = Some u -> exists a q, nth_error (asked p) n = Some a /\ X.a_text a = u /\ MadeOf hostv p a q /\ RefusedReads.Lined a q).
  { intros n u E. rewrite nth_error_map in E. destruct (nth_error (asked p) n) as [a|] eqn:Ea; [|discriminate E]. injection E as <-. destruct (sent_made _ _ _ _ _ Sn Ea) as (q & Mq). exists a, q. do 3 (split; [first [reflexivity|assumption]|]). exact (Ld _ _ _ Ea Mq). }
  destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct s1 as [cur nx out sh g w t k ls E F] eqn:Eo. inversion L; subst; cbn [D.s_resp] in *.
  - unfold D.now in Gn. cbn in Gn. eexists. split; [reflexivity|]. rewrite Gn. unfold Gave. cbn [D.e_no D.e_final D.e_upto D.e_text]. do 3 (split; [reflexivity|]).
    destruct (origin_refuses on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z _ _ _ _ _ R2 Ew eq_refl eq_refl ltac:(eassumption)) as (u & Eu & H). cbn [D.s_lives] in Eu.
    destruct (Li _ _ Eu) as (a & q & Ea & <- & Mq & Lm & t0 & r0 & Tx & Nl). destruct (H _ _ _ _ Lm Tx Nl) as (-> & -> & _).
    assert (Et : h ++ b = O.resp_text (req_method q) r) by (etransitivity; [eassumption|apply refusal_is]).
    exists a, q, r. do 3 (split; [assumption|]). split; [|exact Et]. match goal with C : O.counted r |- _ => exact C end.
  - exfalso. refine (origin_not_nine on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z _ _ R2 Ew eq_refl eq_refl ltac:(eassumption) _).
    intros u Eu. destruct (Li _ _ Eu) as (a & q & _ & <- & _ & _ & t0 & r0 & _ & Nl). eauto.
Qed.

(** ** The origin, step by step *)
Lemma last_broken cd s s' : NR.last cd s s' -> NE.Broken s'.
Proof.
  intros L. destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H H1 H2 H3 H4 H5 H6|s v kp bg at0 tb nx out g w t ls E F h b H]; eexists; (split; [reflexivity|]; split; [reflexivity|]); cbn [D.o_c]; [|exists (E09 v); split; [exact H|discriminate]].
  destruct (NR.refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & _ & e & Pe & O). exists e. split; [exact Pe|]. intros w0 p o ->. destruct O as [O|[O|(w1 & O)]]; discriminate O.
Qed.
Definition GivenTo (hostv : bytes) (p : X.pst) (s : D.st) : Prop := forall i e, nth_error (D.s_resp s) i = Some e -> Gave hostv p i e.
Theorem origin_next cd2 hostv p s s' : Contracts cd2 -> Expecting cd2 -> Sends hostv p s -> AllLined hostv p -> O.origin_run cd2 s -> Giving hostv p s -> NB.body_step cd2 s s' ->
  (O.origin_step cd2 s s' /\ Giving hostv p s') \/ (NR.last cd2 s s' /\ (NR.Closing s' /\ NE.Broken s') /\ GivenTo hostv p s').
Proof.
  intros Ct Ex Sn Ld R G S. pose proof (handed_sent _ _ _ _ Ct Sn R) as Hn. destruct S as [[S|L|a b C _ _ _ _ _] _|C].
  - left. split; [exact S|]. destruct S as [Sd|h b m r Sd Ok Tx (o & Eo & Me & _) Bd]; [exact (giving_side _ _ _ _ _ Ex Hn Sd G)|]. exact (giving_answer _ _ _ _ _ _ _ _ Hn Sd Ok Bd Tx (ex_intro _ o (conj Eo Me)) G).
  - right. split; [exact L|]. split; [exact (conj (NR.last_closing _ _ _ L) (last_broken _ _ _ L))|]. destruct (refusal_sent _ _ _ _ _ Ct Sn Ld R G L) as (e & Er & Ge). intros i x E. rewrite Er in E. destruct (nth_snoc _ _ _ _ E) as [E1|(-> & ->)]; [exact (gi_each _ _ _ G _ _ E1)|exact Ge].
  - destruct (NR.base_open cd2 _ (NR.origin_base cd2) s (proj2 (NR.base_origin _ _) R) C).
  - destruct (sent_no_chunk _ _ _ _ _ Ct Sn R C).
Qed.
Lemma closed_next cd2 s s' : NR.Closing s /\ NE.Broken s -> NB.body_step cd2 s s' -> (NR.Closing s' /\ NE.Broken s') /\ NR.Frame s s'.
Proof.
  intros (C & (o & Eo & Lo & Sh)) [S _|S]; [|destruct (closing_no_chunk _ _ _ S C)]. destruct (NR.closing_stays cd2 _ (NR.origin_base cd2) _ _ S C) as (C' & F). split; [|exact F]. split; [exact C'|].
  destruct (NR.fr_cur _ _ F _ Eo) as (o' & Eo' & Ec & _). destruct C' as (o1 & E1 & _ & L1 & _). exists o'. split; [exact Eo'|]. split; [congruence|rewrite Ec; exact Sh].
Qed.

(** ** The two roles *)
(** What a step of the proxy does to its connections to the origin, one of
    the older proxy does, or nothing. *)
Lemma body_shadow cd host p p' : Y.pbody cd host p p' -> (X.p_cs p' = X.p_cs p /\ X.p_tx p' = X.p_tx p) \/ exists p1, X.pstep cd host p p1 /\ X.p_cs p' = X.p_cs p1 /\ X.p_tx p' = X.p_tx p1.
Proof. exact (Y.conns_shadow cd host p p'). Qed.
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Definition BodyDomain (j : Jt) : Prop := Joined j /\ Sent hostv (jo_px j).
Local Abbreviation Dom := BodyDomain.
Lemma body_px j : Joined j -> Y.pbody_run cd1 (zs hostv) (jo_px j). Proof. intros J. exact (proj1 (body_roles _ _ _ _ _ j J)). Qed.
Lemma body_good j : Joined j -> W.Good (zs hostv) (jo_px j). Proof. intros J. exact (Y.pbody_good _ _ _ (body_px j J)). Qed.
Lemma step_body j j' : Step j j' -> (jo_px j' = jo_px j \/ Y.pbody cd1 (zs hostv) (jo_px j) (jo_px j')) /\ (jo_or j' = jo_or j \/ NB.body_step cd2 (jo_or j) (jo_or j')).
Proof. intros S. destruct S; cbn [jo_px jo_or]; auto. Qed.
Lemma sent_front p p' : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> More (asked p) (asked p') -> Sent hostv p' -> Sent hostv p.
Proof.
  intros L (y & E2) D1 a l I E. apply (D1 a l); [rewrite E2; apply in_or_app; auto|exact (more_nth _ _ _ _ L E)].
Qed.
Lemma body_resp cd s s' : NB.body_step cd s s' -> More (D.s_resp s) (D.s_resp s').
Proof.
  intros [[[S|h b m r S _ _ _]|L|a b _ _ _ _ _ ->] _|C].
  - destruct S; cbn [D.s_resp]; first [apply more_refl|apply more_app].
  - destruct S; cbn [D.s_resp]; first [apply more_refl|apply more_app].
  - destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & E & _). rewrite E. apply more_app.
  - apply more_refl.
  - destruct (NB.chunk_still _ _ _ C) as (_ & _ & E & _). rewrite E. apply more_refl.
Qed.
Theorem body_domain_front j j' : Joined j -> Step j j' -> Dom j' -> Dom j.
Proof.
  intros J S (_ & Sn). split; [exact J|]. destruct (step_body _ _ S) as (P & _).
  destruct P as [E|P]; [rewrite E in Sn; exact Sn|]. destruct (asked_body cd1 hostv _ _ P) as (M1 & M2). exact (sent_front _ _ M1 M2 Sn).
Qed.
Inductive body_later (j : Jt) : Jt -> Prop := BL0 : body_later j j | BLS j1 j2 : body_later j j1 -> Step j1 j2 -> body_later j j2.
Lemma body_later_run j j' : Joined j -> body_later j j' -> Joined j'.
Proof. intros J. induction 1 as [|j1 j2 _ IH S]; [exact J|exact (JoStep _ _ _ _ _ _ IH S)]. Qed.
Theorem body_domain_all j j' : Joined j -> body_later j j' -> Dom j' -> Dom j.
Proof. intros J L. induction L as [|j1 j2 L IH S]; [auto|]. intros Do. apply IH. exact (body_domain_front _ _ (body_later_run _ _ J L) S Do). Qed.
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Lemma body_lined j : Dom j -> AllLined hostv (jo_px j).
Proof.
  intros (J & Sn) n a q. apply (body_line _ _ _ Ct1 Nh (body_px j J) Sn). destruct (body_order _ _ _ _ _ j J) as (((z & E) & _) & _). pose proof (IVNgxTarget.isb_zs (jo_client j)) as Bc. change (Forall ST.isb (D.octz (jo_client j))) in Bc. rewrite E in Bc. apply Forall_app in Bc. apply Bc.
Qed.
Theorem body_sends j : Dom j -> Sends hostv (jo_px j) (jo_or j).
Proof.
  intros (J & Sn). pose proof (body_px j J) as R1. split; [exact (asked_made _ _ Ct1 Nh _ R1 Sn)|intros n a E; exact (proj1 (body_made _ _ _ Ct1 Nh R1 Sn n a E))|exact (body_got_front _ _ _ _ _ _ J)|].
  destruct (body_order _ _ _ _ _ j J) as (_ & _ & (y & Ey) & (z0 & Ez) & _). rewrite Ey, length_app. apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia.
Qed.
Lemma body_fed j : Joined j -> Fed (D.s_resp (jo_or j)) (jo_px j).
Proof.
  intros J. destruct (body_order _ _ _ _ _ j J) as (_ & C & _). pose proof (NB.body_text _ _ (proj2 (body_roles _ _ _ _ _ j J))) as T. unfold X.up_covers in C. unfold Fed. destruct (X.p_cs (jo_px j)) as [|u cs]; [exact Logic.I|].
  destruct C as ((z & Ez) & F). split; [|exact F]. rewrite T, RH.octz_app, Ez, <- app_assoc. eexists. reflexivity.
Qed.
(** The origin has read nothing that it refuses, and is one of
    [NgxOrigin.origin_run]; or it refused, and what it does then is in
    [NgxRefuse.Closing]. *)
Inductive Stand (p : X.pst) (s : D.st) : Prop :=
| StOpen : O.origin_run cd2 s -> Giving hostv p s -> Stand p s
| StShut : NR.Closing s /\ NE.Broken s -> GivenTo hostv p s -> Stand p s.
Lemma stand_given p s : Stand p s -> GivenTo hostv p s. Proof. intros [_ [G _ _]|_ G]; exact G. Qed.
Lemma stand_more p p' s : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> More (asked p) (asked p') -> Stand p s -> Stand p' s.
Proof. intros M1 M2 [R [G1 G2 G3]|C G]; [apply StOpen; [exact R|split; try assumption]|apply StShut; [exact C|]]; intros i e E; apply (gave_more _ _ _ _ _ M1 M2); auto. Qed.
Record PairInv (j : Jt) : Prop := mkPairInv {
  pi_stand : Stand (jo_px j) (jo_or j);
  pi_read : Reading (D.s_resp (jo_or j)) (jo_px j);
  pi_used : forall k u, nth_error (X.p_cs (jo_px j)) k = Some u -> Used u;
  pi_reader : Reader (jo_px j);
  pi_pass : AllPassed hostv (jo_px j) (D.s_resp (jo_or j)) }.
Theorem pair_inv j : Dom j -> PairInv j.
Proof.
  intros Do. pose proof Do as (J & _). revert Do. induction J as [p o Ip Io _|j j' J IH S].
  - cbn in Ip, Io. subst. intros _. split; cbn [jo_px jo_or].
    + apply StOpen; [constructor|]. split; [intros [|i] e E; discriminate E|reflexivity|intros o E; discriminate E].
    + exact Logic.I.
    + intros [|k] u E; discriminate E.
    + split; [intros [|k] u E; discriminate E|discriminate].
    + intros i k m [].
  - intros Do'. pose proof (body_domain_front _ _ J S Do') as Do. destruct (IH Do) as [St Rd Us [Bg Op] Ps]. clear IH. pose proof (body_sends _ Do) as Sn. pose proof (body_lined _ Do) as Ld. pose proof (body_good _ J) as Gd. pose proof (body_fed _ J) as Fd.
    destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; [split; auto; split; auto| |split; auto; split; auto|].
    + destruct (asked_body cd1 hostv _ _ H) as (M1 & M2). split; cbn [jo_px jo_or].
      * exact (stand_more _ _ _ M1 M2 St).
      * destruct (body_shadow _ _ _ _ H) as [(C & T)|(p1 & S & C & T)]; unfold Reading; rewrite C, T; [exact Rd|]. exact (reading_step cd1 hostv _ _ _ (W.go_inv _ _ Gd) S Fd (stand_given _ _ St) Rd).
      * destruct (body_shadow _ _ _ _ H) as [(C & T)|(p1 & S & C & T)]; rewrite C; [exact Us|exact (used_step _ _ _ _ S Us)].
      * destruct (body_shadow _ _ _ _ H) as [(C & T)|(p1 & S & C & T)]; split; rewrite ?C, ?T; [exact Bg|exact Op|exact (began_step _ _ _ _ S Bg)|exact (open_step _ _ _ _ S Op)].
      * exact (proj2 (pass_body cd1 hostv _ _ _ Gd H Fd (stand_given _ _ St) Rd Ps)).
    + pose proof (body_resp _ _ _ H) as (x & Ex1). split; cbn [jo_px jo_or]; [|rewrite Ex1; apply reading_more; exact Rd|exact Us|split; auto|].
      * destruct St as [R G|C G].
        -- destruct (origin_next _ _ _ _ _ Ct2 Ex Sn Ld R G H) as [(S & G')|(_ & C & G')]; [apply StOpen; [exact (O.ORS _ _ _ R S)|exact G']|exact (StShut _ _ C G')].
        -- destruct (closed_next _ _ _ C H) as (C' & F). apply StShut; [exact C'|]. unfold GivenTo. rewrite (NR.fr_resp _ _ F). exact G.
      * intros i k m I. destruct (Ps _ _ _ I) as (K & q & r0 & r' & P). split; [exact K|]. exists q, r0, r'. rewrite Ex1. exact (asked_more hostv _ _ _ _ _ _ _ _ P).
Qed.
Theorem body_linked j : Dom j -> Linked hostv (jo_px j) (jo_or j).
Proof.
  intros Do. pose proof Do as (J & _). destruct (pair_inv j Do) as [St Rd Us _ _]. pose proof (body_good _ J) as Gd. destruct (body_order _ _ _ _ _ j J) as (_ & C & _).
  split; [exact (stand_given _ _ St)|exact Rd|exact (body_fed _ J)|exact C|exact (NB.body_text _ _ (proj2 (body_roles _ _ _ _ _ j J)))|exact (W.go_inv _ _ Gd)|exact (W.go_runs _ _ Gd)|exact Us].
Qed.
(** DELTA-F30: so the lengths of the responses are no condition of the domain.
    [Sent] excludes [NgxRefuse.LNine], the answer to a request in the form of
    HTTP/0.9: its octets are any, and could be read as a longer response. *)
Theorem body_counted j : Joined j -> Sent hostv (jo_px j) -> Counted (jo_or j).
Proof. intros J Sn. exact (gave_counted _ _ _ (stand_given _ _ (pi_stand _ (pair_inv j (conj J Sn))))). Qed.
End PAIR.
