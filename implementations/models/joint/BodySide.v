(** * DELTA74, DELTA77: one nginx that reads requests, with chunks and refusals

    [goes] is a step of the origin or of the client side of the proxy, in the
    wider domain.  Of both alike:

    - [goes_onward]: what came, what was written and the requests only grow;
    - [ends_body], [goes_over]: a request that is over at its server stays over,
      and no request is counted behind one that has ended short;
    - [body_numbered], [numbered_fate]: the final responses are numbered; each
      request that was read whole is answered, being answered, or given up,
      and only one of these;
    - [px_refusing], [origin_refusing]: behind a refusal there is one more
      response than requests read whole, and the refused request was not read
      to its end;
    - [origin_never_nine]: the origin of the joint system never has a request
      in the form of HTTP/0.9, since the proxy writes a version.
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
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.


(** ** One step of a side that reads requests and gives answers *)
Inductive goes (cd : D.code) (n n' : D.st) : Prop :=
| VMove : XL.moves cd n n' -> goes cd n n'
| VLast : NR.last cd n n' -> goes cd n n'
| VDrain a b : NR.Closing n -> D.s_shut n = false -> n' = W.drained n a b -> goes cd n n'
| VNines : W.nines cd n n' -> goes cd n n'
| VPlain b u : W.answer9 b u n n' -> goes cd n n'
| VChunk : NB.chunk cd n n' -> goes cd n n'.
Lemma body_px_goes cd host p p' : Y.pbody cd host p p' -> X.p_n p' = X.p_n p \/ goes cd (X.p_n p) (X.p_n p').
Proof.
  intros [S _|n' C ->]; [|right; exact (VChunk _ _ _ C)].
  destruct S as [s s' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr S|n n' cs sr no x p k ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N (m & r & A & _)|n n' cs sr no x p k ca u N E (m & r & A & _)|n n' cs sr no x p N (m & r & A & _)]; cbn [X.p_n].
  - destruct (XL.pstep_moves _ _ _ _ S) as [E|M]; [auto|right; exact (VMove _ _ _ M)].
  - right. exact (VLast _ _ _ L).
  - right. exact (VDrain _ _ _ a b C Sh eq_refl).
  - right. exact (VNines _ _ _ S).
  - right. exact (VPlain _ _ _ _ _ A).
  - right. exact (VPlain _ _ _ _ _ A).
  - right. exact (VPlain _ _ _ _ _ A).
  - right. exact (VPlain _ _ _ _ _ A).
Qed.
Lemma body_or_goes cd s s' : NB.body_step cd s s' -> goes cd s s'.
Proof.
  intros [[[S|h b m r A _ _ _]|L|a b C Sh _ _ _ ->] _|C]; [exact (VMove _ _ _ (XL.MSide _ _ _ S))|exact (VMove _ _ _ (XL.MAnswer _ _ _ _ _ _ A))|exact (VLast _ _ _ L)| |exact (VChunk _ _ _ C)].
  apply (VDrain _ _ _ a b C Sh). unfold W.drained. reflexivity.
Qed.
Lemma goes_open cd n n' : goes cd n n' -> D.s_shut n = false.
Proof. intros [M|L|a b _ E _|S|b u A|C]; [exact (XL.shut_still _ _ _ M)|destruct L; reflexivity|exact E|destruct S; reflexivity|destruct A; reflexivity|exact (proj1 (NB.chunk_still _ _ _ C))]. Qed.
Lemma goes_onward cd n n' : goes cd n n' -> NgxFacts.Onward n n'.
Proof.
  intros [[S|h b u A|x u A]|L|a b _ _ ->|S|b u A|C].
  - exact (NgxFacts.side_onward _ _ _ S).
  - exact (NgxFacts.answer_onward _ _ _ _ _ A).
  - exact (XF.piece_onward _ _ _ _ A).
  - exact (NR.last_onward _ _ _ L).
  - split; [unfold NgxFacts.begun|..|apply NgxFacts.resp_more]; cbn; auto using more_refl, more_app.
  - destruct S. split; [unfold NgxFacts.begun|..|apply NgxFacts.resp_more]; cbn; auto using more_refl, more_app. rewrite app_nil_r, map_app. apply more_refl.
  - destruct A. subst a. split; [unfold NgxFacts.begun|..|apply NgxFacts.resp_more]; cbn; auto using more_refl, more_app.
  - exact (NB.chunk_onward _ _ _ C).
Qed.
(** Only what follows a piece of an open answer changes one that is there. *)
(** What a request came to at the origin is for ever, chunks or not. *)
Lemma chunk_over cd n n' : NB.chunk cd n n' -> ~ NE.Nine n /\ (NE.Over n -> NE.Over n' /\ ~ NE.Nine n' /\ D.s_lives n' = D.s_lives n).
Proof.
  assert (Sh : forall c q lh tr, ~ NE.ended_short (St (PChunk c) q lh tr)) by (intros c q lh tr (e & E & _); discriminate E).
  assert (In0 : forall s, NB.in_chunks s -> ~ NE.ended_short s) by (intros s (c & E) (e & E1 & _); congruence).
  assert (Wt : forall k h, D.k_ling (D.again k h) = D.k_ling k /\ D.k_gone (D.again k h) = D.k_gone k) by (intros k []; split; reflexivity).
  intros C. destruct C; (split; [intros (o & v & Eo & Lo & Po); cbn in Eo; injection Eo as <-; cbn in Lo, Po|intros [O|[O|(o & Eo & Lo & O)]]; cbn in *; try (injection Eo as <-; cbn in *)]); try discriminate; subst; try discriminate.
  - destruct O as [O|(e & O & _)]; discriminate O.
  - destruct H1 as (c1 & Ec). congruence.
  - destruct H4 as ((_ & A) & _). congruence.
  - destruct O as [O|O]; [destruct H4 as ((A & _) & _); congruence|destruct (In0 _ H1 O)].
  - split; [right; left; cbn; rewrite (proj1 (Wt _ _)); exact O|]. split; [intros (o & v & Eo & _ & Po); cbn in Eo; injection Eo as <-; discriminate Po|reflexivity].
  - destruct O as [O|O]; [|destruct (Sh _ _ _ _ O)]. split; [right; right; eexists; split; [reflexivity|]; split; [reflexivity|]; left; cbn; rewrite (proj2 (Wt _ _)); exact O|]. split; [intros (o & v & Eo & _ & Po); cbn in Eo; injection Eo as <-; discriminate Po|reflexivity].
  - destruct H0 as ((_ & A) & _). congruence.
  - destruct O as [O|O]; [destruct H0 as ((A & _) & _); congruence|destruct (Sh _ _ _ _ O)].
  - congruence.
Qed.
Theorem ends_body cd s s' i : NB.body_step cd s s' -> (NE.OriginRequestCompleted s i -> NE.OriginRequestCompleted s' i) /\ (NE.OriginRequestAbandoned s i -> NE.OriginRequestAbandoned s' i).
Proof.
  intros [S _|C].
  - assert (W : forall a b, O.origin_step cd a b -> D.side cd a b \/ exists h b0 u, D.answer h b0 u a b) by exact (NR.origin_base cd). split; intros E; [exact (NE.completed_stays _ _ W _ _ _ S E)|exact (NE.abandoned_stays _ _ W _ _ _ S E)].
  - destruct (chunk_over _ _ _ C) as (Nn & Ov). destruct (NB.chunk_still _ _ _ C) as (_ & _ & _ & _ & L & _). split.
    + intros [E|(_ & E)]; [left; rewrite L; exact E|destruct (Nn E)].
    + intros (N & O). destruct (Ov O) as (O' & N' & _). split; [|exact O']. unfold NE.OriginRequestCompleted in *. rewrite L. tauto.
Qed.
Lemma goes_answers cd n n' : goes cd n n' -> XL.moves cd n n' \/ More (D.s_resp n) (D.s_resp n').
Proof.
  intros [M|L|a b _ _ ->|S|b u A|C]; [auto|right..]; [|apply more_refl|destruct S; apply more_refl|destruct A; apply more_app|].
  - destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & E & _). rewrite E. apply more_app.
  - destruct (NB.chunk_still _ _ _ C) as (_ & _ & E & _). rewrite E. apply more_refl.
Qed.

(** ** Behind the last response *)
(** The request that a last response refused is not read any more, and never
    will be. *)
Record Refusing (n : D.st) : Prop := mkRefusing { rf_closing : NR.Closing n; rf_broken : NE.Broken n; rf_form : ~ NE.Nine n; rf_all : forall e, In e (XL.finals n) -> D.e_upto e = D.Whole }.
Lemma refusing_frame n n' : NR.Closing n' -> NR.Frame n n' -> Refusing n -> Refusing n'.
Proof.
  intros C F [_ (o & Eo & Lo & Sh) N9 Al]. destruct (NR.fr_cur _ _ F _ Eo) as (o' & Eo' & Ec & _). pose proof C as (o1 & E1 & _ & L1 & _). assert (o1 = o') as -> by congruence. split; [exact C|exists o'; rewrite Ec; auto| |unfold XL.finals; rewrite (NR.fr_resp _ _ F); exact Al].
  intros (o2 & v & E2 & _ & P). assert (o2 = o') as -> by congruence. apply N9. exists o, v. rewrite <- Ec. auto.
Qed.
Lemma last_refusing cd n n' : NR.last cd n n' -> XL.Turns n -> ~ NE.Nine n -> Refusing n'.
Proof.
  intros L T N. split; [exact (NR.last_closing _ _ _ L)|exact (last_broken _ _ _ L)| |].
  2:{ destruct (NR.last_at _ _ _ L) as (e0 & o & Eo & _ & _ & So & _ & _ & _ & Er & _ & _ & _ & Ue & _). intros e I. unfold XL.finals in I. rewrite Er, filter_app in I. apply in_app_or in I as [I|I].
      - destruct (XL.tu_fits _ T _ I) as [W|(o1 & E1 & S1 & _)]; [exact W|congruence].
      - apply filter_In in I as ([<-|[]] & _). exact Ue. } destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H _ _ _ _ _ _|s v kp bg at0 tb nx out g w t ls E F h b H].
  - intros (o & v & [= <-] & _ & P). cbn in P. destruct (NR.refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & _ & e & Q & W). rewrite P in Q. injection Q as <-. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
  - destruct N. eexists _, v. split; [reflexivity|]. split; [reflexivity|exact H].
Qed.
Lemma turns_open n : XL.Turns n -> ~ NR.Closing n.
Proof. intros T (o & E & Ho & _ & So & _). destruct (XL.tu_hand _ T o E) as (H & _). rewrite (H Ho) in So. discriminate So. Qed.
(** The responses are numbered, one for each request that was read whole, and
    one for the request that was refused. *)
Definition Numbered (n : D.st) : Prop := XL.Turns n \/ NR.Closing n /\ map D.e_no (XL.finals n) = seq 0 (S (length (D.s_lives n))).
Lemma numbered_frame n n' : NR.Closing n' -> NR.Frame n n' -> map D.e_no (XL.finals n) = seq 0 (S (length (D.s_lives n))) -> Numbered n'.
Proof. intros C F M. right. split; [exact C|]. unfold XL.finals in *. rewrite (NR.fr_resp _ _ F), (NR.fr_lives _ _ F). exact M. Qed.
(** Each request that was read whole is in one of three states, in all these
    executions too. *)
Theorem numbered_fate n i : Numbered n -> (NR.Closing n -> Refusing n) -> i < length (D.s_lives n) -> XL.one_of (XL.Completed n i) (XL.Active n i) (XL.Abandoned n i).
Proof.
  intros [T|(C & M)] Rf L; [exact (XL.client_conserved n i T L)|]. pose proof (rf_all _ (Rf C)) as Al. left. split; [|split].
  - assert (J : In i (map D.e_no (XL.finals n))) by (rewrite M; apply in_seq; lia). apply in_map_iff in J as (e & No & I). exists e. auto.
  - intros (_ & o & Eo & No & _). destruct C as (o1 & E1 & _ & L1 & _). unfold D.now in No. rewrite Eo in No. assert (o1 = o) as -> by congruence. rewrite L1 in No. lia.
  - intros [(e & I & _ & U)|(_ & o & Eo & No & _)]; [rewrite (Al _ I) in U; discriminate U|]. destruct C as (o1 & E1 & _ & L1 & _). unfold D.now in No. rewrite Eo in No. assert (o1 = o) as -> by congruence. rewrite L1 in No. lia.
Qed.
Theorem body_numbered cd s : NB.body_run cd s -> Numbered s.
Proof.
  induction 1 as [|s s' _ IH S]; [left; exact XL.turns0|]. destruct S as [S _|S].
  - destruct IH as [T|(C & M)]; [|destruct (NR.closing_stays cd _ (NR.origin_base cd) _ _ S C) as (C' & F); exact (numbered_frame _ _ C' F M)]. destruct S as [S|L|a b C _ _ _ _ _]; [| |destruct (turns_open _ T C)].
    + left. destruct (NR.origin_base cd _ _ S) as [Sd|(h & b & u & A)]; [exact (XL.turns_side _ _ _ Sd T)|exact (XL.turns_answer _ _ _ _ _ A T)].
    + right. split; [exact (NR.last_closing _ _ _ L)|]. destruct (W.last_fe _ _ _ L) as (x & Er & El & _). unfold XL.finals. rewrite Er, El, filter_app, map_app. cbn [filter D.e_final map D.e_no]. rewrite XL.seq_snoc. f_equal. pose proof (XL.tu_no _ T) as Q. unfold XL.finals in Q. rewrite Q. f_equal. destruct L; reflexivity.
  - left. destruct IH as [T|(C & _)]; [exact (Y.chunk_turns _ _ _ S T)|destruct (closing_no_chunk _ _ _ S C)].
Qed.
Lemma px_numbered cd host p : Y.pbody_run cd host p -> Numbered (X.p_n p).
Proof. intros R. destruct (W.go_turns _ _ (Y.pbody_good _ _ _ R)) as [T|(C & _ & M)]; [left; exact T|right; auto]. Qed.
Theorem px_refusing cd host p : Y.pbody_run cd host p -> NR.Closing (X.p_n p) -> Refusing (X.p_n p).
Proof.
  induction 1 as [|p p' R IH S]; [intros (o & E & _); discriminate E|]. intros C'. destruct (W.go_turns _ _ (Y.pbody_good _ _ _ R)) as [T|Rf].
  - destruct S as [S _|n' S ->]; [|cbn [X.p_n] in C'; destruct (turns_open _ (Y.chunk_turns _ _ _ S T) C')]. destruct (W.headless_shadow _ _ _ _ S) as [S0|[(n & n' & cs & sr & L & N & -> & ->)|[(n & cs & sr & a & b & C & _ & -> & ->)|[(n & n' & cs & sr & N & -> & ->)|(p1 & S1 & _ & Al & _)]]]].
    + exfalso. destruct (XL.pstep_moves _ _ _ _ S0) as [E|M]; [rewrite E in C'; exact (turns_open _ T C')|exact (turns_open _ (XL.turns_moves _ _ _ M T) C')].
    + exact (last_refusing _ _ _ L T N).
    + destruct (turns_open _ T C).
    + exfalso. destruct (W.nines_facts _ _ _ N) as (o & o' & l & _ & E & _ & _ & _ & _ & _ & _ & _ & _ & Ho & _). destruct C' as (o1 & E1 & H1 & _). cbn [X.p_n] in E1. congruence.
    + exfalso. assert (T1 : XL.Turns (X.p_n p1)) by (destruct (XL.pstep_moves _ _ _ _ S1) as [->|M]; [exact T|exact (XL.turns_moves _ _ _ M T)]). exact (turns_open _ (W.alike_turns _ _ Al T1) C').
  - pose proof (IH (proj1 Rf)) as I. destruct S as [S _|n' S _]; [|destruct (closing_no_chunk _ _ _ S (proj1 Rf))]. destruct (W.refusal_stays _ _ _ _ S Rf) as (_ & _ & F & _). exact (refusing_frame _ _ C' F I).
Qed.
(** What is over stays over, and no request is counted after that. *)
Lemma goes_over cd n n' : goes cd n n' -> NE.Over n -> ~ NE.Nine n -> NE.Over n' /\ ~ NE.Nine n' /\ D.s_lives n' = D.s_lives n.
Proof.
  assert (Bs : forall a b, O.origin_step cd a b -> D.side cd a b \/ exists h b0 u, D.answer h b0 u a b) by exact (NR.origin_base cd).
  assert (Wd : NR.wide cd (O.origin_step cd) n n' -> NE.Over n -> ~ NE.Nine n -> NE.Over n' /\ ~ NE.Nine n' /\ D.s_lives n' = D.s_lives n).
  { intros W O N. destruct (NE.over_stays _ _ Bs _ _ W O) as (O' & L). split; [exact O'|]. split; [|exact L]. rewrite <- (NE.nine_wide _ _ Bs _ _ W O). exact N. }
  intros [M|L|a b C Sh ->|S|b u A|C] O N.
  - destruct M as [S|h b u A|x u A].
    + destruct (NE.over_side _ _ _ S O) as (O' & L). split; [exact O'|]. split; [|exact L]. rewrite <- (NE.nine_side _ _ _ S O). exact N.
    + destruct (NE.over_answer _ _ _ _ _ A O) as (O' & L). split; [exact O'|]. split; [|exact L]. destruct A. subst a. intros (o & v & [= <-] & Lo & P). apply N. eexists _, v. split; [reflexivity|auto].
    + destruct A. split; [|split; [|reflexivity]].
      * unfold NE.Over in *. cbn in *. destruct O as [O|[O|(o & [= <-] & O)]]; auto. right. right. eexists. split; [reflexivity|exact O].
      * intros (o & v & [= <-] & Lo & P). apply N. eexists _, v. split; [reflexivity|auto].
  - exact (Wd (NR.WLast _ _ _ _ L) O N).
  - split; [|split; [exact N|reflexivity]]. unfold NE.Over in *. cbn. destruct O as [O|O]; [congruence|right; exact O].
  - destruct N. destruct S as [s v kp bg at0 tb nx out g w t ls E F P]. eexists _, v. split; [reflexivity|auto].
  - destruct A. subst a. split; [|split; [|reflexivity]].
    + unfold NE.Over in *. cbn in *. destruct O as [O|[O|(o & [= <-] & O)]]; auto. right. right. eexists. split; [reflexivity|exact O].
    + intros (o & v & [= <-] & Lo & P). apply N. eexists _, v. split; [reflexivity|auto].
  - destruct (chunk_over _ _ _ C) as (_ & H). exact (H O).
Qed.
Lemma refusing_quits n : Refusing n -> NE.OriginRequestAbandoned n (length (D.s_lives n)) /\ exists o, D.s_cur n = Some o /\ D.o_left o = true.
Proof.
  intros [_ (o & Eo & Lo & Sh) N _]. split; [|eauto]. split; [intros [L|(_ & L)]; [lia|exact (N L)]|]. right. right. exists o. auto.
Qed.
(** The proxy writes a version in each request line, so the origin never has a
    request in the form of HTTP/0.9. *)
Lemma open_not_nine cd2 hostv p s : Contracts cd2 -> Sends hostv p s -> AllLined hostv p -> O.origin_run cd2 s -> ~ NE.Nine s.
Proof.
  intros Ct2 Sn Ld R2 (o & v & Eo & Lo & E9). pose proof Sn as [(qs & Fq) _ _ (z & Ew) _]. pose proof (texts_read _ _ _ Fq) as Os. pose proof (sn_short _ _ _ Sn) as Sh.
  destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. refine (origin_not_nine on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os Sh _ z _ _ R2 Ew Eo Lo E9 _).
  intros u Eu. rewrite nth_error_map in Eu. destruct (nth_error (asked p) _) as [a|] eqn:Ea; [|discriminate Eu]. injection Eu as <-. destruct (sent_made _ _ _ _ _ Sn Ea) as (q & Mq). destruct (Ld _ _ _ Ea Mq) as (_ & t0 & r0 & _ & Nl). eauto.
Qed.
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Theorem origin_refusing j : Dom j -> NR.Closing (jo_or j) -> Refusing (jo_or j).
Proof.
  intros Do. pose proof (proj1 Do) as J. revert Do. induction J as [p o Ip Io Co|j j' J IH St]; intros Do' C'; [cbn in Io; subst o; destruct C' as (x & E & _); discriminate E|].
  pose proof (body_domain_front _ _ _ _ _ j j' J St Do') as Do. specialize (IH Do). destruct (step_body _ _ _ _ _ _ St) as (_ & [Q|S]); [rewrite Q in *; exact (IH C')|].
  destruct (pi_stand _ _ _ _ (pair_inv _ _ _ _ _ Ct1 Ct2 Nh Ex j Do)) as [R _|Cb _].
  - destruct S as [[S|L|a b C _ _ _ _ _] _|S]; [| |destruct (NR.base_open cd2 _ (NR.origin_base cd2) _ (proj2 (NR.base_origin _ _) R) C)|destruct (sent_no_chunk _ _ _ _ _ Ct2 (body_sends _ _ _ _ _ Nh j Do) R S)].
    + destruct (NR.base_open cd2 _ (NR.origin_base cd2) _ (proj2 (NR.base_origin _ _) (O.ORS _ _ _ R S)) C').
    + destruct (body_numbered _ _ (proj2 (body_roles _ _ _ _ _ j (proj1 Do)))) as [T|(C & _)]; [|destruct (NR.base_open cd2 _ (NR.origin_base cd2) _ (proj2 (NR.base_origin _ _) R) C)]. exact (last_refusing _ _ _ L T (open_not_nine _ _ _ _ Ct2 (body_sends _ _ _ _ _ Nh j Do) (body_lined _ _ _ _ _ Ct1 Nh j Do) R)).
  - destruct (closed_next _ _ _ Cb S) as (_ & F). exact (refusing_frame _ _ C' F (IH (proj1 Cb))).
Qed.
Theorem origin_never_nine j : Dom j -> ~ NE.Nine (jo_or j).
Proof.
  intros Do. destruct (pi_stand _ _ _ _ (pair_inv _ _ _ _ _ Ct1 Ct2 Nh Ex j Do)) as [R _|(C & _) _]; [exact (open_not_nine _ _ _ _ Ct2 (body_sends _ _ _ _ _ Nh j Do) (body_lined _ _ _ _ _ Ct1 Nh j Do) R)|exact (rf_form _ (origin_refusing j Do C))].
Qed.
End PAIR.
