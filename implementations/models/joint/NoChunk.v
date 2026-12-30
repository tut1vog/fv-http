(** * DELTA72: where no field says so, no body comes in chunks

    A role holds a request as chunked only if the grammar, too, reads the
    field Transfer-Encoding in it:

    - [chunked_line]: if the headers that nginx stored set [chunked], and the
      octets are a request of the strict grammar, the request has that field;
    - [whole_line]: the same of a request that was read whole;
    - [origin_plain]: so an origin that reads a stream of requests without the
      field never has one with a body in chunks at its handler;
    - [made_plain]: what the proxy writes is such a request.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxHeaders NgxReqLine NgxReq NgxFull.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked SpecHeader SpecHeaderCaller SpecLineCaller SpecPrhCall SpecPrhHeader.
From FvNgxBridge Require ReqLineStep BridgeReqLine BridgeHeaders BridgeConn ImplDecide CallerHeader CallerCompose CallerHandoff IVNgxHand IVNgxState.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint.
From IVLife Require Import NgxPlace.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxOrigin.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree RefusedReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module BHd := FvNgxBridge.BridgeHeaders.
Module CHd := FvNgxBridge.CallerHeader.
Module CHo := FvNgxBridge.CallerHandoff.
Module HA := FvNgxBridge.IVNgxHand.
Local Abbreviation zs := ReqLineStep.zs.

Lemma heading_headers V Call Disp c k ver h kh m q ls z : Heading V Call Disp c k ver h q ls -> head_call h = HD.OHDone kh m ->
  let s1 := skipn (Z.to_nat (k + CL.c_d c)) (HSC.h_w h ++ z) in exists r, BHd.hcaller (S (S (length s1))) s1 0 = BHd.HCDone ls r.
Proof.
  intros Hg Dn s1. destruct Hg as [L _ _ St -> _ _]. destruct (loop_stream c k ver h L St) as (S1 & Eb & D & D1 & _ & (m1 & Em) & _). destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & _ & _ & K0).
  assert (Dn' : HD.parse false false (HSC.hbuf (from (CL.c_d c) h)) (HSC.h_pos (from (CL.c_d c) h)) (HSC.h_m (from (CL.c_d c) h)) = HD.OHDone kh m) by (rewrite Eb; exact Dn).
  pose proof (CHd.header_caller k (CL.cbuf c) _ kh m K0 S1 Dn' z) as Hc. cbn [from HSC.h_w HSC.h_fs HSC.h_n] in Hc.
  assert (Es : s1 = skipn (Z.to_nat k) (skipn (Z.to_nat (CL.c_d c)) (HSC.h_w h) ++ z)).
  { unfold s1. rewrite <- skipn_app_z by lia. rewrite skipn_plus by lia. do 2 f_equal. lia. }
  rewrite <- (CHo.hcaller_skipn _ k _ k ltac:(lia)), Z.sub_diag, <- Es in Hc. eexists. exact (CallerCompose.hcaller_fuel s1 _ 0 _ _ (Z.le_refl 0) Hc (S (S (length s1))) ltac:(lia)).
Qed.

(** The lines that the loop stored are the fields that the grammar reads in
    the same octets. *)
Lemma heading_reads V Call Disp c k ver h kh m q ls z x a y b : Heading V Call Disp c k ver h q ls -> head_call h = HD.OHDone kh m -> zs x = HSC.h_w h ++ z -> Req strict x a y b ->
  exists fs, ls = map HA.zline fs /\ map NgxReq.tp fs = NgxHeaders.nview (req_fields a) /\ Forall (fun p => ~ In x00 (snd p)) fs.
Proof.
  intros Hg Dn Ex Rq. destruct (heading_headers _ _ _ _ _ _ _ _ _ _ _ z Hg Dn) as (r & Hc). cbv zeta in Hc. rewrite <- Ex in Hc.
  pose proof Hg as [L Hv _ St _ _ _]. destruct (loop_stream c k ver h L St) as (_ & _ & D & _ & _ & (m1 & Em) & _).
  destruct (line_continuity c k ver (m1 ++ z) L) as (Rc & Vr & Ps & _ & _ & _ & K0). rewrite app_assoc, <- Em, <- Ex in Rc, Vr, Ps.
  pose proof (BridgeReqLine.reqline_bridge x) as B. cbv zeta in B. destruct (NgxReqLine.ngx_reqline x) as [[[m0 t0] [maj mi]] x1| |] eqn:Erl.
  2:{ change NginxFV.SpecRequestLine.parse with RL.parse in B. rewrite Rc in B. destruct B as [B|[B|[B|B]]]; discriminate B. }
  2:{ change NginxFV.SpecRequestLine.parse with RL.parse in B. rewrite Rc in B. discriminate B. }
  destruct B as (_ & P1 & V1 & _). change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
  rewrite Ps in P1. injection P1 as P1. rewrite (Z.add_comm k), P1, Nat2Z.id in Hc.
  destruct (ImplDecide.rl_done_shape _ _ _ _ _ _ Erl) as ((p & Ep) & _). rewrite (ImplDecide.skipn_zs_suffix _ _ _ Ep) in Hc. replace (length (zs x1)) with (length x1) in Hc by (unfold ReqLineStep.zs; rewrite length_map; reflexivity). rewrite BHd.headers_bridge in Hc.
  destruct (NgxHeaders.ngx_headers x1) as [fs x2| |] eqn:Eh; try discriminate Hc. cbn [BHd.lift] in Hc. injection Hc as Hl _.
  exists fs. split; [symmetry; exact Hl|]. apply NgxReqLine.ngx_reqline_refines in Erl. inversion Rq as [x0 mq tq maj1 minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (NgxFull.ngx_rl_agree_ver strict _ _ _ _ _ _ _ _ _ _ Erl Hhead) as (_ & _ & _ & _ & HF).
  split; [exact (proj2 (NgxHeaders.nginx_fields_agree strict _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl HF Eh))|exact (BridgeConn.ngx_headers_nonul _ _ _ Eh)].
Qed.
Lemma heading_fields_buf V Call Disp c k ver h q ls : Heading V Call Disp c k ver h q ls -> RL.r_rc (RL.parse (CL.c_w c) 0 RL.fresh) = RL.NGX_OK /\ exists m1, HSC.h_w h = CL.c_w c ++ m1.
Proof.
  intros [L _ _ St _ _ _]. destruct (loop_stream c k ver h L St) as (_ & _ & _ & _ & _ & Em & _). destruct (line_continuity c k ver [] L) as (Rc & _). rewrite app_nil_r in Rc. auto.
Qed.
Section ONE.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
(** A body has chunked coding only if a line says so. *)
Theorem chunked_line h kh q ls z x a y b : Headed Q.conf_default V Call Disp PCall h kh q ls -> Q.rq_ch q = 1 -> zs x = HSC.h_w h ++ z -> Req strict x a y b -> exists v, field_values s_transfer_encoding (req_fields a) = [v].
Proof.
  intros (c & k & ver & m & q3 & o & Hg & Dn & Pr & Rt) Ch Ex Rq. destruct (heading_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Dn Ex Rq) as (fs & Hl & Hv & Nn).
  destruct (heading_fields on V Call Disp (cs_hand _ _ _ _ _ _ _ CS) c k ver h q3 ls [] Hg) as (_ & _ & _ & Lf & _ & C0 & _).
  destruct Pr as (rx & Rx & _ & Pc & ->). apply (cs_prh _ _ _ _ _ _ _ CS) in Pc. rewrite (rec_det _ _ Rx) in Pc. subst o. destruct (rec_accepts _ _ _ Rt) as (_ & _ & _ & A & _).
  change (P.out_chunked (P.spec_process_request_header (rec_of q3 (P.in_vs_ok rx) (P.in_allow_connect rx))) = 1) in Ch.
  destruct (Q.first (Q.rq_hin q3) "transfer_encoding"%string) as [v|] eqn:Ev; [|rewrite C0, Ch in A; discriminate A].
  pose proof (hg_lines _ _ _ _ _ _ _ _ _ Hg) as Ls. rewrite Hl in Ls. pose proof (HA.hand_contract on Call Disp (cs_hand _ _ _ _ _ _ _ CS) fs (Some (HA.nix_of (Q.rq_hin q3))) (ex_intro _ _ (conj Ls eq_refl))) as T.
  unfold ImplDecide.t_handle in T. rewrite (BridgeConn.c_handle_all_eq fs Nn) in T. rewrite NgxReq.s_te_eq, (NgxReq.fv_agree NgxReq.s_te _ fs eq_refl Hv).
  destruct (NgxReq.handle_all_val0 NgxReq.s_te fs _ (or_intror eq_refl) (eq_sym T)) as [(N & _)|(u & _ & ->)]; [|eexists; reflexivity].
  exfalso. unfold Q.first in Ev. change (HA.first_val (Q.rq_hin q3) "transfer_encoding"%string = None) in N. unfold HA.first_val in N. destruct (hd_error (S.slots (Q.rq_hin q3) "transfer_encoding"%string)); discriminate.
Qed.

(** What is said of a request that was read whole: how its body was framed
    came from its header section, which is in front of the octets read. *)
Definition Framing_line (s : cst) : Prop := match c_ph s with PEnd (EAcc W _ _) => Q.rq_ch (c_rq s) = 1 -> exists h kh q1, Headed Q.conf_default V Call Disp PCall h kh q1 (c_ls s) /\ Q.rq_ch q1 = 1 /\ exists w, W = HSC.h_w h ++ w | _ => True end.
Lemma kstar_text c c' : BSC.KStar c c' -> exists w, BSC.k_w c' = BSC.k_w c ++ w.
Proof.
  induction 1 as [c|c c1 c2 S _ (w & IH)]; [exists []; rewrite app_nil_r; reflexivity|]. rewrite IH. destruct S; cbn [BSC.k_w]; try (exists w; reflexivity). rewrite <- app_assoc. eauto.
Qed.
Lemma framing_star s s' : CStar Q.conf_default V Call Disp PCall KR s s' -> IVNgxCallerRun.At Q.conf_default V Call Disp PCall KR s -> Framing_line s -> Framing_line s'.
Proof.
  induction 1 as [s|s s1 s2 S _ IH]; intros I F; [exact F|]. apply (IH (at_step _ _ _ _ _ _ _ _ I S)). clear IH. destruct S; try exact Logic.I.
  - unfold body_of. destruct (Q.rq_ch q =? 1)%Z eqn:C; [exact Logic.I|]. destruct (Q.rq_cl q <? 0)%Z; [|exact Logic.I]. unfold Framing_line. cbn [c_ph c_rq with_keep Q.rq_ch]. intros X. rewrite X in C. discriminate C.
  - unfold Framing_line, IVNgxCallerRun.At in *. cbn [c_ph c_rq] in *. destruct I as (h & kh & _ & N & _). intros X. contradiction.
  - unfold Framing_line, IVNgxCallerRun.At in *. cbn [c_ph c_rq c_ls] in *. destruct I as (h & kh & (q4 & r & Hd & _ & ->) & Ch & St & _). intros _. exists h, kh, q4. split; [exact Hd|]. split; [exact Ch|]. exact (kstar_text _ _ St).
Qed.
Theorem whole_line K R q s W pos out d y x a c : Q.Fresh q -> CStar Q.conf_default V Call Disp PCall KR (start_in K R q) s -> c_ph s = PEnd (EAcc W pos out) -> W = K ++ d -> d ++ y = zs x -> forall b, Req strict x a b c -> Q.rq_ch (c_rq s) = 1 -> exists v, field_values s_transfer_encoding (req_fields a) = [v].
Proof.
  intros F St E EW Ed b Rq Ch. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F St) as (t & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. destruct (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & _ & Qc & _). rewrite E in Pr.
  pose proof (framing_star _ _ St' (at_start _ _ _ _ _ _ R q F) Logic.I) as Fr. unfold Framing_line in Fr. destruct (c_ph t) as [| | | | | | |et]; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E1 _ _.
  rewrite E1 in EW. apply app_inv_head in EW. subst W'. destruct Fr as (h & kh & q1 & Hd & C1 & w & Ew); [congruence|]. rewrite Ew, <- app_assoc in Ed.
  exact (chunked_line _ _ _ _ _ _ _ _ _ Hd C1 (eq_sym Ed) Rq).
Qed.
End ONE.

(** ** A stream of requests without the field *)
Definition Unchunked (a : request) : Prop := field_values s_transfer_encoding (req_fields a) = [].
Lemma headed_buf V Call Disp PCall h kh q ls : Headed Q.conf_default V Call Disp PCall h kh q ls -> HSC.h_w h <> [].
Proof.
  intros (c & k & ver & m & q3 & o & Hg & _) E. destruct (heading_fields_buf _ _ _ _ _ _ _ _ _ Hg) as (Rc & m1 & Em). rewrite Em in E. apply app_eq_nil in E as (E & _). rewrite E in Rc. vm_compute in Rc. discriminate Rc.
Qed.
Section OR.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Theorem origin_plain s z o h i : O.origin_run (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> enc (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_left o = true -> c_ph (D.o_c o) = PClose h i ->
  Forall Unchunked qs -> Q.rq_ch (c_rq (D.o_c o)) <> 1.
Proof.
  intros R Ew Eo Lo Ph Un Ch. destruct (origin_open on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os s z o R Ew Eo Lo) as (K & R0 & q & t & Fq & Er & St & Rl).
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ph in Pr. pose proof (at_star _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I. destruct (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & _ & Qc & _).
  destruct t as [p q1 ls tr]. cbn [c_ph c_rq] in *. destruct p as [| | | |h1 k1| | |]; try contradiction Pr. unfold IVNgxCallerRun.At in I. cbn [c_ph c_rq c_ls c_tr got] in I, Er. destruct I as (Hd & _). rewrite Ch in Qc.
  destruct (nth_error os (length (D.s_lives s))) as [u|] eqn:Eu.
  - destruct (os_at os qs Os _ u Eu) as (a & c & Ea & U). rewrite (from_cons os _ u Eu) in Er. destruct (chunked_line on V Call Disp PCall KR CS _ _ _ _ _ _ _ _ _ Hd Qc Er (proj2 U _)) as (v & Fv).
    rewrite Forall_forall in Un. specialize (Un a (nth_error_In _ _ Ea)). unfold Unchunked in Un. congruence.
  - apply nth_error_None in Eu. rewrite skipn_all2 in Er by exact Eu. symmetry in Er. apply app_eq_nil in Er as (Er & _). exact (headed_buf _ _ _ _ _ _ _ _ Hd Er).
Qed.
End OR.
Lemma made_plain hostv p a q : MadeOf hostv p a q -> Unchunked q.
Proof.
  intros [(l & m & t & fs & lo & _ & _ & _ & _ & _ & Eq) _]. cbv zeta in Eq. subst q. unfold Unchunked. cbn [made req_fields]. unfold made_fs, field_values. assert (E : forall fs, filter (fun f : field => bytes_eqb (lower (fst f)) s_transfer_encoding) (drop_names ngx_req_hidden fs) = []).
  { clear. induction fs as [|f fs IH]; [reflexivity|]. unfold drop_names in *. cbn [filter]. destruct (negb _) eqn:N; [|exact IH]. cbn [filter]. destruct (bytes_eqb (lower (fst f)) s_transfer_encoding) eqn:F; [|exact IH]. apply bytes_eqb_eq in F. rewrite F in N. vm_compute in N. discriminate N. }
  destruct (of_len _ _); cbn [app filter]; rewrite E; reflexivity.
Qed.
