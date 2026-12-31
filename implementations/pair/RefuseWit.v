(** * IV1379, IV1380 (file RefuseWit): both kinds of refusal, in executions of
      SD 2.1

    The histories are those of [WideFrontWit] and [RefusedFrontWit].

    - [widen_hist]: a proxy that refuses nothing is one that may refuse, so a
      history of [RefusedFront] is one of [WideWhole];
    - [proxy_refuses] (IV1379): the proxy refuses the request of the client.
      The log of the client's connection has the refusal; the client uses
      each octet of the page for its request 0; each is on record as made
      from no upstream octet;
    - [origin_refuses] (IV1380): the origin refuses the request of the proxy,
      with a part of it unread.  The log of the upstream connection has the
      refusal; the client uses each octet of the page for its request 0, and
      each source that is on record was made by the origin for the request that
      the proxy sent for that same one.  The first octet has such a source
      ([first_sourced]).
    All premises of [RefuseNgx.both_link] hold of both.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink RefuseNgx.
From FvHttp Require TRCommon TRUnits TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRHop TRDesync QARead QABound HFXInst HFXOctets.
From IVPair Require RefusedFrontWit WideFrontWit WholeWit RefusedWit PartWhole PairInst PairCover PartNgx ClientTold WholeConn ClientTexts.
From DMNgxProxy Require NgxProxyWide.
From IVDelta Require Import DeltaSerial.
Module X := DMNgxProxy.NgxProxy.
Module XO := DMNgxProxy.NgxProxyOctets.
From DMNgxProxy Require NgxProxyVersions.
From DMJoint Require PairRun RefusedRun RefusedLong.
From IVLife Require SentText.
From FvHttp Require NgxPassed NgxReq.
Module V := FvHttp.TRPart1.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).



Module WF := WideFrontWit.
Module RR := DMJoint.RefusedRun.
Module RF := RefusedFrontWit.
(** ** A proxy that refuses nothing is one of these *)
Section WIDEN.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Ps := (nginx_steps cd1 hostv).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Definition widen_j (j : joint (proxy_by Ps) (origin_by Os)) : joint (proxy_by Ws) (origin_by Os) := @Joint (proxy_by Ws) (origin_by Os) (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Definition widen (w : seen Ps Os) : seen Ws Os := mkSeen (f_t w) (f_k w) (widen_j (f_j w)).
Lemma widen_step w w' : X.prun cd1 (zs hostv) (jo_px (f_j w)) -> front_step c Ps Os w w' -> front_step c Ws Os (widen w) (widen w').
Proof.
  intros R [e k' K B Fn|j' S]; [exact (FClient c Ws Os (widen w) e K B Fn)|]. destruct w as [t k j]. cbn [f_j f_t f_k] in *. unfold widen at 2. cbn [f_t f_k f_j].
  apply (FServer c Ws Os (mkSeen t k (widen_j j))). cbn [f_j]. destruct S as [b p r o x N|b p r o p' S1 S2 S3|b p r o x S1|b p r o o' S1 S2]; cbn [jo_px] in *.
  - destruct N.
  - refine (JoProxy (proxy_by Ws) (origin_by Os) Nobody b p r o p' _ S2 S3). refine (W.WBase _ _ _ _ S1 _). intros (x & v & Ex1 & Ha & P). destruct (W.run_versioned _ _ _ R _ v Ex1 Ha P).
  - exact (JoNet (proxy_by Ws) (origin_by Os) Nobody b p r o x S1).
  - exact (JoOrigin (proxy_by Ws) (origin_by Os) Nobody b p r o o' S1 S2).
Qed.
Theorem widen_hist h M : front_hist c Ps Os h M -> (forall k, k <= M -> X.prun cd1 (zs hostv) (jo_px (f_j (h k)))) -> front_hist c Ws Os (fun k => widen (h k)) M.
Proof.
  intros [(I1 & I2 & (p & o & Ip & Io & Cv & E)) S] R. split; [|intros k K; exact (widen_step _ _ (R k ltac:(lia)) (S k K))].
  split; [exact I1|]. split; [exact I2|]. exists p, o. split; [exact Ip|]. split; [exact Io|]. split; [exact Cv|]. cbn [f_j widen]. rewrite E. reflexivity.
Qed.
End WIDEN.

(** The first octet of the first response, when that was made from a response
    of the origin, has a source on record. *)
Section FIRST.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ps := (nginx_steps cd1 hostv).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Variables (h0 : nat -> seen Ps Os) (M : nat).
Hypotheses (H0 : front_hist c Ps Os h0 M) (D0 : FDom cd1 cd2 hostv (h0 M)).
Local Abbreviation h := (fun k => widen cd1 cd2 hostv (h0 k)).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation px k := (jo_px (f_j (h0 k))).
Lemma first_sourced m x : In (0, Some (0, m)) (X.p_src (px M)) -> nth_error (D.s_resp (X.p_n (px M))) 0 = Some x -> D.e_final x = true ->
  exists l q, taken_b cd1 cd2 hostv h M 0 = Some l /\ In (0, (tt, q)) l.
Proof.
  intros So Ex0 Fx. pose proof (fun k K => rd_px _ _ _ _ _ _ (fdom_all c cd1 cd2 hostv h0 M H0 D0 k K)) as Pr. pose proof (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) as L.
  assert (Pt : forall k e, k <= M -> nth_error (D.s_resp (X.p_n (px k))) 0 = Some e -> exists a z g, Both_all c cd1 cd2 hostv h M k (Put to_client 0 a z g (D.e_final e))).
  { intros k e K E. do 3 eexists. apply (lift_f c cd1 cd2 hostv h M H). split; [exact K|]. assert (GG : resp_at (X.p_n (px k)) 0 = Some (upto (D.s_resp (X.p_n (px k))) 0, upto (D.s_resp (X.p_n (px k))) 1, grade_of (D.e_upto e), D.e_final e)) by (unfold resp_at; rewrite E; reflexivity). exact GG. }
  assert (Some_0 : forall k, k <= M -> (0 < len (texts (D.s_resp (X.p_n (px k)))) <-> exists e, nth_error (D.s_resp (X.p_n (px k))) 0 = Some e)).
  { intros k K. assert (Fu : Forall (fun e => D.e_text e <> []) (D.s_resp (X.p_n (px k)))) by exact (PairInst.full_proxy _ _ _ (Pr k K)). unfold texts. destruct (D.s_resp (X.p_n (px k))) as [|e l]; [cbn; split; [lia|intros (e & Q); discriminate Q]|]. pose proof (Forall_inv Fu) as Ne. cbn beta in Ne. split; [intros _; exists e; reflexivity|]. intros _. cbn [map concat]. rewrite length_app. destruct (D.e_text e); [congruence|cbn; lia]. }
  unfold taken_b. destruct (PartWhole.first_at (made_b cd1 cd2 hostv h 0) (S M)) as [k|] eqn:E.
  2:{ exfalso. pose proof (proj1 (PartWhole.first_none _ _) E M (le_n _)) as N. unfold made_b in N. apply Nat.ltb_ge in N. pose proof (proj2 (Some_0 M (le_n M)) (ex_intro _ x Ex0)) as N'. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ N' N)). }
  apply PartWhole.first_some in E as (K & Y & Nf). unfold made_b in Y. apply Nat.ltb_lt in Y. apply (Some_0 k ltac:(lia)) in Y as (e & Ee).
  destruct k as [|k]; [exfalso; destruct (hi_start _ _ _ _ H0) as (_ & _ & (p & o & Ip & _ & _ & Ej)); rewrite Ej in Ee; cbn in Ip; subst p; discriminate Ee|].
  assert (E0 : nth_error (D.s_resp (X.p_n (px k))) 0 = None).
  { destruct (nth_error (D.s_resp (X.p_n (px k))) 0) as [e0|] eqn:E0; [exfalso|reflexivity]. pose proof (Nf k (le_n _)) as N. unfold made_b in N. apply Nat.ltb_ge in N. pose proof (proj2 (Some_0 k ltac:(lia)) (ex_intro _ e0 E0)) as N'. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ N' N)). }
  assert (Fe : D.e_final e = true). { destruct (Pt (S k) e ltac:(lia) Ee) as (a & z & g & P). destruct (Pt _ _ (le_n M) Ex0) as (a' & z' & g' & P'). rewrite <- Fx. exact (proj2 (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ P P')). }
  pose proof (front_joint c Ps Os h0 M H0) as J. pose proof (hi_step _ _ _ _ J k ltac:(lia)) as St.
  assert (Sp : X.pstep cd1 (zs hostv) (px k) (px (S k))) by (destruct St; cbn [jo_px] in *; try congruence; assumption).
  pose proof (XL.so_all _ _ _ (proj1 (XL.px_src _ _ _ (Pr (S k) ltac:(lia)))) 0 e (conj Ee Fe)) as I1. apply in_map_iff in I1 as ((i2 & y) & Q & I1). cbn in Q. subst i2.
  assert (Lst : forall f, Lasting f = true -> rsays cd1 cd2 hostv (f_j (h0 (S k))) f -> rsays cd1 cd2 hostv (f_j (h0 M)) f) by (intros f Lf R; exact (r_along cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun i => f_j (h0 i)) M J D0 f (S k) M Lf ltac:(lia) (le_n M) R)).
  assert (y = Some (0, m)) as ->.
  { assert (Nd : NoDup (map fst (X.p_src (px M)))) by exact (XL.so_nd _ _ _ (proj1 (XL.px_src _ _ _ (Pr M (le_n M))))). assert (I2 : In (0, y) (X.p_src (px M))) by (destruct y as [(u' & m')|]; [exact (Lst (Source 0 u' m') eq_refl I1)|exact (Lst (SelfMade 0) eq_refl I1)]).
    clear - Nd I2 So. induction (X.p_src (px M)) as [|w l IH]; [destruct So|]. cbn in Nd. apply NoDup_cons_iff in Nd as (N1 & N2). destruct So as [->|So], I2 as [E|I2]; [congruence|exfalso; apply N1; exact (in_map fst _ _ I2)|subst w; exfalso; apply N1; exact (in_map fst _ _ So)|exact (IH So N2 I2)]. }
  destruct (head_taken _ _ _ _ _ _ _ _ (Pr k ltac:(lia)) Sp E0 Ee I1) as (q & Iq). exists (drawn (px k) (px (S k))), q. split; [reflexivity|exact Iq].
Qed.
End FIRST.
(** With one request and one response there is nothing to keep open for. *)
Lemma one_keeps px q w n (e : D.out_ev) : n <= 1 -> Keeps_part px [(q, w)] n [e].
Proof.
  intros L. split.
  - intros j q0 u N Lj. cbn in Lj. lia.
  - intros j q0 u N Lj. lia.
  - intros e1 e2 q0 u [<-|[]] [<-|[]] _ Lt. lia.
Qed.
Lemma no_keeps px n E : Keeps_part px [] n E.
Proof. split; intros; match goal with H : nth_error [] ?j = Some _ |- _ => destruct j; discriminate H | H : nth_error [] _ = Some _ |- _ => idtac end. Qed.

Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Ex := RefusedWit.cdw_expecting.
Local Abbreviation Nh := RefusedWit.host_there.
Section WIT.
Variables (ro : rrole) (lv : level) (cc cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Local Abbreviation cw := (WholeWit.cw ro lv).
Local Abbreviation Ws := (wide_steps cdw hostb).
Local Abbreviation Os := (refusing_steps cdw).
Local Abbreviation rule := (rule_b cdw hostb).

(** What is read of a refused request is on no execution; that it is refused
    is: event [XsTake] with [Refused], after which the server reads no more. *)
Definition Refuses (qu : list (request * bytes)) (t : list V.tev) : Prop := exists st m C, V.pconn t = pre_events qu 0 ++ XsTake 0 (Refused st m) 0 0 Halted true :: C /\ Forall (fun e => calm e = true) C.
Lemma refuses_log rcc rsc F u qu t : (exists q w, nth_error qu 0 = Some (q, w) /\ Refused_as rcc rsc F u qu 0 0 q w t) -> Refuses qu t.
Proof. intros (q & w & _ & [(st & C & E & Cm) _]). exists st, (req_method q), C. auto. Qed.

(** *** The proxy refuses *)
(** IV1379 *)
Theorem proxy_refuses : exists h M qd, front_hist cw Ws Os h M /\ BDom cdw cdw hostb (h M) /\ Kept_b cdw cdw hostb h M cc cu sc su qd [] /\
  refused_b cdw cdw hostb h M Down = true /\ refused_b cdw cdw hostb h M (Up 0) = false /\
  D.s_resp (X.p_n (jo_px (WidePassed.hj cdw cdw hostb h M))) = [D.OutEv 0 true WF.ptext D.Whole] /\ (forall p, p < len WF.ptext -> Used_c (Both_all cw cdw cdw hostb h M) Down tt p 0) /\
  let EA := V.engine_part (rule_b cdw cdw hostb h M Down sc) cc sc in let EB := V.engine_part (rule_b cdw cdw hostb h M (Up 0) su) cu su in exists t : list (TRLink.jev EA EB),
    TRLink.JRun EA EB t /\ TRLink.On_record EA EB t /\ ~ TRLink.Link_desync EA EB t /\ Refuses qd (TRLink.dn EA EB t) /\
    forall p, p < len WF.ptext -> V.Ptakes (TRLink.dn EA EB t) p 0 /\ TRLink.Rec_of EA EB t tt p (Some []).
Proof.
  destruct (WF.page_history ro lv) as (h & M & H & E). set (qd := [(WF.rqc, WF.cbytes)]). exists h, M, qd. split; [exact H|].
  assert (Do : BDom cdw cdw hostb (h M)) by (rewrite E; split; constructor). split; [exact Do|].
  assert (R1 : refused_b cdw cdw hostb h M Down = true) by (unfold refused_b; cbn [RefuseTurn.srv]; unfold WidePassed.hj; rewrite E; vm_compute; reflexivity).
  assert (R2 : refused_b cdw cdw hostb h M (Up 0) = false) by (unfold refused_b; cbn [RefuseTurn.srv]; unfold WidePassed.hj; rewrite E; reflexivity).
  assert (Ad : asked_by cdw cdw hostb h M Down qd) by (cbn [asked_by]; rewrite E; reflexivity). assert (Au : asked_by cdw cdw hostb h M (Up 0) []) by (cbn [asked_by]; unfold WidePassed.hj; rewrite E; split; [constructor|intros [|j] q w N; discriminate N]).
  assert (Ed : D.s_resp (RefuseTurn.srv cdw cdw hostb h M Down) = [D.OutEv 0 true WF.ptext D.Whole]) by (cbn [RefuseTurn.srv]; unfold WidePassed.hj; rewrite E; reflexivity).
  assert (Ke : Kept_b cdw cdw hostb h M cc cu sc su qd []).
  { split; [exact Pc|exact Pu|split; [exact Ad|exact Au]|]. split; [|apply no_keeps]. rewrite Ed. apply one_keeps. exact (engaged_most cw cdw cdw hostb Ct Ct Nh Ex h M H Do Down qd (or_introl eq_refl) Ad). }
  split; [exact Ke|]. split; [exact R1|]. split; [exact R2|]. split; [exact Ed|].
  assert (Us : forall p, p < len WF.ptext -> Used_c (Both_all cw cdw cdw hostb h M) Down tt p 0).
  { intros p Lp. exists M, 0, 0, (len WF.ptext), Complete, true. split; [|split; [lia|]]; left; (split; [apply le_n|right; rewrite E]); [left; split; [reflexivity|exists 0; reflexivity]|left; exists 0, (len WF.ptext), true; reflexivity]. }
  split; [exact Us|]. intros EA EB.
  destruct (both_link cw cdw cdw hostb Ct Ct Nh Ex h M H Do cc cu sc su qd [] Ke) as (t & Rn & Or & Nd & _ & S1 & _ & _ & Rc & _ & Sr). exists t. split; [exact Rn|]. split; [exact Or|]. split; [exact Nd|]. pose proof S1 as S0. unfold Shown_b in S1. rewrite R1 in S1.
  assert (Z : taken_n (RefuseTurn.srv cdw cdw hostb h M Down) = 0) by (cbn [RefuseTurn.srv]; unfold WidePassed.hj; rewrite E; reflexivity). rewrite Z in S1. split; [exact (refuses_log _ _ _ _ _ _ S1)|].
  intros p Lp. pose proof (Us p Lp) as U.
  split; [exact (proj2 (shown_used _ _ _ _ _ _ _ _ _ _ _ _ _ S0) U)|]. destruct (Sr p 0 U) as (l & Rl & _ & Hl).
  assert (l = []) as ->. { destruct l as [|(u & y & q) l]; [reflexivity|exfalso]. destruct (Hl u y q (or_introl eq_refl)) as (_ & q' & j & _ & _ & _ & Sb). unfold sent_b, WidePassed.hj in Sb. rewrite E in Sb. discriminate Sb. }
  exact Rl.
Qed.

(** *** The origin refuses *)
(** What the proxy wrote is a request of the strict grammar. *)
Definition up_fs : list field := [(RF.nhost, RF.vhost); ([x78], repeat x76 DMJoint.RefusedLong.fill)].
Lemma up_is : DMJoint.RefusedLong.up = qser_sp hex DMNgxProxy.NgxProxyVersions.get [x2f] up_fs QLen []. Proof. vm_compute. reflexivity. Qed.
Lemma up_writes a ca : IVLife.SentText.Text DMJoint.RefusedLong.up a ca -> exists cl, ReqOctets strict DMJoint.RefusedLong.up a cl.
Proof.
  intros U. pose proof (proj2 (RR.sent_ok _ (RR.long_ok DMJoint.RefusedLong.fill))) as P. change (FvHttp.NgxPassed.Passable DMNgxProxy.NgxProxyVersions.get [x2f] up_fs) in P.
  assert (S : forall y, DMJoint.RefusedLong.up ++ y = FvHttp.NgxPassed.sent_line DMNgxProxy.NgxProxyVersions.get [x2f] (flat_map ser_field_sp up_fs ++ CRLF_b ++ [] ++ y)) by (intros y; rewrite up_is; apply FvHttp.NgxPassed.sent_split).
  assert (F : forallb field_ok up_fs = true) by (unfold up_fs; cbn [forallb]; rewrite (RF.fill_ok DMJoint.RefusedLong.fill); vm_compute; reflexivity).
  assert (Tp : map FvHttp.NgxReq.tp up_fs = up_fs).
  { clear - F. induction up_fs as [|[n v] l IH]; [reflexivity|]. cbn [forallb map] in *. apply andb_true_iff in F as (F & G). rewrite (IH G). unfold field_ok in F. cbn [fst snd] in F. rewrite !andb_true_iff in F. destruct F as (_ & F). apply bytes_eqb_eq in F. unfold FvHttp.NgxReq.tp. cbn [fst snd]. rewrite F. reflexivity. }
  eapply writes_one; [exact U| | |].
  - rewrite <- (app_nil_r DMJoint.RefusedLong.up), S. exact (FvHttp.NgxPassed.line_text _ _ up_fs _ P).
  - exact (FvHttp.NgxPassed.headers_text up_fs [] (FvHttp.NgxPassed.pa_fields _ _ _ P)).
  - rewrite Tp. split; [rewrite up_is; discriminate|]. intros y. rewrite up_is. apply (qser_sp_roundtrip hex _ _ up_fs QLen []); [apply hex_hx_ok| |].
    + unfold qser_ok. rewrite F. vm_compute. reflexivity.
    + split; vm_compute; reflexivity.
Qed.
(** IV1380 *)
Theorem origin_refuses : exists h M qd qu, front_hist cw Ws Os h M /\ BDom cdw cdw hostb (h M) /\ Kept_b cdw cdw hostb h M cc cu sc su qd qu /\
  refused_b cdw cdw hostb h M Down = false /\ refused_b cdw cdw hostb h M (Up 0) = true /\ Both_all cw cdw cdw hostb h M M (Source 0 0 0) /\
  D.s_resp (X.p_n (jo_px (WidePassed.hj cdw cdw hostb h M))) = [D.OutEv 0 true RR.ptext D.Whole] /\ (forall p, p < len RR.ptext -> Used_c (Both_all cw cdw cdw hostb h M) Down tt p 0) /\
  let EA := V.engine_part (rule_b cdw cdw hostb h M Down sc) cc sc in let EB := V.engine_part (rule_b cdw cdw hostb h M (Up 0) su) cu su in exists t : list (TRLink.jev EA EB),
    TRLink.JRun EA EB t /\ TRLink.On_record EA EB t /\ ~ TRLink.Link_desync EA EB t /\ Refuses qu (TRLink.ups EA EB 0 t) /\
    (forall p, p < len RR.ptext -> V.Ptakes (TRLink.dn EA EB t) p 0 /\ exists l, TRLink.Rec_of EA EB t tt p (Some l) /\ forall u y q, In (u, (y, q)) l -> u = 0 /\ exists q' j,
      TRRelay.s_for (TRLink.g_side EB (TRLink.ups EA EB 0 t)) y q q' /\ TRRelay.s_deeds (TRLink.g_side EB (TRLink.ups EA EB 0 t)) (TRDesync.Asked q' j) /\ TRLink.Sent_as EA EB t 0 j (Some (TROrigin.ClientRequest 0))) /\
    exists l q, TRLink.Rec_of EA EB t tt 0 (Some l) /\ In (0, (tt, q)) l.
Proof.
  destruct (RF.page_history ro lv) as (h0 & M & H0 & D0 & Et & Ek & RM). pose proof (fun k K => rd_px _ _ _ _ _ _ (fdom_all cw cdw cdw hostb h0 M H0 D0 k K)) as Pr.
  pose proof (widen_hist cw cdw cdw hostb h0 M H0 Pr) as H. set (h := fun k => widen cdw cdw hostb (h0 k)) in *. destruct RM as [(_ & _ & Lv & Sh) (P1 & _ & ob & Eo & Ho) (u & U1 & U2 & _ & at0 & U3 & U4) (E1 & E2 & E3)].
  change (D.s_lives (jo_or (f_j (h0 M))) = []) in Lv. change (D.s_resp (jo_or (f_j (h0 M))) = [D.OutEv 0 true RR.epage D.Whole]) in P1. change (D.s_cur (jo_or (f_j (h0 M))) = Some ob) in Eo. change (X.p_cs (jo_px (f_j (h0 M))) = [u]) in U1. change (D.s_resp (X.p_n (jo_px (f_j (h0 M)))) = [D.OutEv 0 true RR.ptext D.Whole]) in E1. change (X.p_src (jo_px (f_j (h0 M))) = [(0, Some (0, 0))]) in E3.
  assert (Do : BDom cdw cdw hostb (h M)) by (constructor; exact (rd_reach _ _ _ _ _ _ D0)).
  assert (R2 : refused_b cdw cdw hostb h M (Up 0) = true).
  { unfold refused_b. change (RefuseTurn.srv cdw cdw hostb h M (Up 0)) with (jo_or (f_j (h0 M))). rewrite P1. unfold taken_n, in_hand. rewrite Lv, Eo, Ho. reflexivity. }
  assert (R1 : refused_b cdw cdw hostb h M Down = false).
  { unfold refused_b. change (RefuseTurn.srv cdw cdw hostb h M Down) with (X.p_n (jo_px (f_j (h0 M)))). pose proof (hu_for _ (held_proxy _ _ _ (Pr M (le_n M)))) as Fo. assert (Q : 0 < taken_n (X.p_n (jo_px (f_j (h0 M))))) by (apply (Fo (D.OutEv 0 true RR.ptext D.Whole)); change (In (D.OutEv 0 true RR.ptext D.Whole) (D.s_resp (X.p_n (jo_px (f_j (h0 M)))))); rewrite E1; left; reflexivity). rewrite E1. cbn [existsb]. rewrite orb_false_r. apply Nat.eqb_neq. cbn [D.e_no]. change (0 <> taken_n (X.p_n (jo_px (f_j (h0 M))))). lia. }
  set (qd := [(RF.rqc, RF.cbytes)]). assert (Ad : asked_by cdw cdw hostb h M Down qd) by (cbn [asked_by h widen f_t]; rewrite Et; reflexivity).
  destruct (asked_all cdw hostb Ct Nh _ (Pr M (le_n M)) (rd_reach _ _ _ _ _ _ D0)) as (qs & Q). assert (As : asked (jo_px (f_j (h0 M))) = [at0]) by (unfold asked; rewrite U1; exact U3).
  assert (Xq : exists q, MadeOf hostb (jo_px (f_j (h0 M))) at0 q) by (match type of Q with Forall2 _ ?X _ => change X with (asked (jo_px (f_j (h0 M)))) in Q end; rewrite As in Q; inversion Q as [|? q ? ? Mq _]; subst; eauto). destruct Xq as (qq & Mq). set (qu := [(qq, X.a_text at0)]).
  assert (Au : asked_by cdw cdw hostb h M (Up 0) qu) by (cbn [asked_by]; change (jo_px (WidePassed.hj cdw cdw hostb h M)) with (jo_px (f_j (h0 M))); split; [rewrite As; constructor; [split; [reflexivity|exact Mq]|constructor]|]; intros [|[|j]] q w N; cbn in N; try discriminate N; injection N as <- <-; destruct (mo_text _ _ _ _ Mq) as (cl & U); rewrite U4 in U |- *; exact (up_writes _ _ U)).
  assert (Ke : Kept_b cdw cdw hostb h M cc cu sc su qd qu).
  { split; [exact Pc|exact Pu|split; [exact Ad|exact Au]|]. split.
    - change (D.s_resp (RefuseTurn.srv cdw cdw hostb h M Down)) with (D.s_resp (X.p_n (jo_px (f_j (h0 M))))). rewrite E1. apply one_keeps. exact (engaged_most cw cdw cdw hostb Ct Ct Nh Ex h M H Do Down qd (or_introl eq_refl) Ad).
    - change (D.s_resp (RefuseTurn.srv cdw cdw hostb h M (Up 0))) with (D.s_resp (jo_or (f_j (h0 M)))). rewrite P1. apply one_keeps. exact (engaged_most cw cdw cdw hostb Ct Ct Nh Ex h M H Do (Up 0) qu (or_intror eq_refl) Au). }
  exists h, M, qd, qu. split; [exact H|]. split; [exact Do|]. split; [exact Ke|]. split; [exact R1|]. split; [exact R2|]. split.
  { apply (lift_f cw cdw cdw hostb h M H). split; [apply le_n|]. change (In (0, Some (0, 0)) (X.p_src (jo_px (f_j (h0 M))))). rewrite E3. left. reflexivity. }
  split; [exact E1|]. assert (Us : forall p, p < len RR.ptext -> Used_c (Both_all cw cdw cdw hostb h M) Down tt p 0).
  { intros p Lp. exists M, 0, 0, (len RR.ptext), Complete, true. split; [|split; [lia|]]; left; (split; [apply le_n|right; cbn [h widen f_t f_k]; rewrite Et, Ek]); [left; split; [reflexivity|exists 0; reflexivity]|left; exists 0, (len RR.ptext), true; reflexivity]. }
  split; [exact Us|].
  intros EA EB. destruct (both_link cw cdw cdw hostb Ct Ct Nh Ex h M H Do cc cu sc su qd qu Ke) as (t & Rn & Or & Nd & _ & S1 & S2 & _ & Rc & Sn & Sr). exists t. split; [exact Rn|]. split; [exact Or|]. split; [exact Nd|]. unfold Shown_b in S2. rewrite R2 in S2.
  assert (Z : taken_n (RefuseTurn.srv cdw cdw hostb h M (Up 0)) = 0) by (change (taken_n (jo_or (f_j (h0 M))) = 0); unfold taken_n, in_hand; rewrite Lv, Eo, Ho; reflexivity). rewrite Z in S2. split; [exact (refuses_log _ _ _ _ _ _ S2)|]. split.
  2:{ destruct (first_sourced cw cdw cdw hostb Ct Ct Nh Ex h0 M H0 D0 H Do 0 (D.OutEv 0 true RR.ptext D.Whole)) as (l & q & El & I); [rewrite E3; left; reflexivity|rewrite E1; reflexivity|reflexivity|].
    exists l, q. split; [|exact I]. assert (Lt : 0 < len RR.ptext) by (vm_compute; lia). destruct (Sr 0 0) as (l' & Rl & El' & _); [|assert (Some l' = Some l) as [= ->] by exact (eq_trans (eq_sym El') El); exact Rl].
    exists M, 0, 0, (len RR.ptext), Complete, true. split; [|split; [vm_compute; lia|]]; left; (split; [apply le_n|right; cbn [h widen f_t f_k]; rewrite Et, Ek]); [left; split; [reflexivity|exists 0; reflexivity]|left; exists 0, (len RR.ptext), true; reflexivity]. }
  intros p Lp. pose proof (Us p Lp) as U.
  pose proof (proj2 (shown_used _ _ _ _ _ _ _ _ _ _ _ _ _ S1) U) as Tk. split; [exact Tk|].
  destruct (Sr p 0 U) as (l & Rl & _ & Hl). exists l. split; [exact Rl|]. intros u0 y q I. destruct (Hl _ _ _ I) as (-> & q' & j & X1 & X2 & X3 & _). split; [reflexivity|]. exists q', j. auto.
Qed.
End WIT.
