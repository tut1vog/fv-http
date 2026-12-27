(** * IV591, IV599: what remains of the server interface

    [HapRespSrc.Served] and [HapRespObs.sr_after] say four things of the
    server at once.  Here each is traced to where it comes from (IV591):

    - the texts are for the first requests, one each, in order ([sd_one]):
      proved, from the control model ([NgxRespGen.gen_order], [gen_source]);
    - each is one final response for the forwarded method ([ar_text]):
      proved, from the text model ([NgxRespText.ngx_reads]) and from what
      nginx holds of the request ([NgxReads.holds_values]).  That the method
      HAProxy remembers is the one for which nginx made the response is
      [log_method]; it is not assumed;
    - no more answers than accepted requests ([sr_after]): proved
      ([NgxRespGen.gen_bound]);
    - what has arrived begins what the server wrote ([ar_in]): split.  That
      the octets taken by the kernel begin the texts is proved
      ([gen_octets]); that HAProxy received a beginning of them is TCP, and
      stays a premise, [Wire] (IV-O403).

    [made n] is the server's record: each text with the number of the
    request that its object holds, found by looking the object up, not by
    counting texts.  [answers_of ds] is which text a handler may make: any
    [nresp_ok] response, in the form of nginx's header filter, for the
    method of the request that nginx itself holds under this number.  It
    names no request of the client, no stream, and no reading by HAProxy.

    - [served_made] (IV599): so [Served] holds;
    - [sees_ngx]: and all of [SeesResp], from [SeesNgx], which only says
      which records the observation shows;
    - [history_ngx], [wf4_ngx], [cons4_ngx]: IV-X-C1's results without
      [Served] and without [sr_after];
    - [relayed_made] (IV596, IV622): the response written for request [j],
      if relayed, is HAProxy's reading of the text that nginx made while it
      held request [m], and [m] was attached for [j].

    Premises that remain: that the two control models are those of the
    programs (IV-O401), the handler's contract (IV-O400), the domain
    (IV-O402), and the wire (IV-O403).  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser SpRun HSExec.
From FvHttp Require Import RHccI RHop2.
From FvHttp Require RHop3 RHop4.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import NgxRespGen NgxRespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Each text with the number of the request of its object. *)
Definition made (n : nst) : list (nat * bytes) := map (fun x => (pos_of (fst x) (n_own n), snd x)) (n_gen n).
(** The texts a handler may make for request [i], by what nginx holds. *)
Definition answers_of (ds : list request) (i : nat) (u : bytes) : Prop := exists d r, nth_error ds i = Some d /\ nresp_ok r /\ u = ngx_text (req_method d) r.
(** IV-O403: HAProxy has received a beginning of what nginx's kernel took. *)
Definition Wire (n : nst) (y : yst) : Prop := exists z, n_wire n = y_in y ++ z.

Lemma made_texts n : map snd (made n) = map snd (n_gen n).
Proof. unfold made. rewrite map_map. reflexivity. Qed.
Lemma made_numbers greq T n : nrun ngx greq T n -> map fst (made n) = seq 0 (length (made n)).
Proof.
  intros R. pose proof (proj1 (gen_order _ _ _ R)) as O. pose proof (oj_once _ _ (objs _ _ _ _ R)) as N. unfold made. rewrite length_map, map_map. cbn [fst]. apply nth_error_ext. intros i. rewrite nth_error_map, nth_seq.
  destruct (nth_error (n_gen n) i) as [(sid, t)|] eqn:E; cbn [option_map fst].
  - assert (L : i < length (n_gen n)) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L. destruct (gen_source _ _ _ _ _ _ R E) as (Eo & _). rewrite (pos_of_at _ N _ _ Eo). reflexivity.
  - apply nth_error_None in E. destruct (Nat.ltb_spec i (length (n_gen n))); [lia|reflexivity].
Qed.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
Local Abbreviation log := (HapBack.b_log (x_back (t_mid K t))).

(** The method HAProxy remembers for message [i] is the one nginx holds. *)
Theorem log_method ds i d x : NgxReads.Holds K t ds -> nth_error ds i = Some d -> nth_error log i = Some x -> meth_of (snd x) = req_method d /\ bytes_eqb (req_method d) s_CONNECT = false.
Proof.
  intros Hd Ed Ex. destruct (holds_values K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd i d Ed) as (n & x' & q & a & En & Co & _).
  destruct En as [Ex' _ _ _ So]. rewrite Ex in Ex'. injection Ex' as <-. pose proof (HapFwdC.source_corr K Kok Kq C OK QOK HR cap Hcap _ _ _ So) as Fc. destruct So as [_ Nc (z & r & rest & len & _ & _ & HD & Ea)].
  destruct (HapOutput.d_message _ _ HD) as (_ & _ & _ & Bl). split.
  - unfold meth_of. rewrite Bl, (NgxHF.co_method _ _ Co), Ea. reflexivity.
  - rewrite (NgxHF.co_method _ _ Co), (HapForward.fc_method _ _ Fc). destruct (bytes_eqb (req_method q) s_CONNECT) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. destruct (Nc E).
Qed.

Variables (y : yst) (n : nst) (ds : list request).
Hypotheses (Ry : yrun code K (t_front K t) y) (Ey : y_x y = t_mid K t).
Hypotheses (Hd : NgxReads.Holds K t ds) (Rn : nrun ngx (length ds) (answers_of ds) n) (Wi : Wire n y).

(** *** IV599 *)
Theorem served_made : Served y (made n).
Proof.
  split; [exact (made_numbers _ _ _ Rn)|]. rewrite made_texts. split.
  - destruct Wi as (z & Ew). rewrite (gen_octets _ _ _ Rn), Ew, <- app_assoc. eauto.
  - intros k u x Eu Ex. rewrite Ey in Ex. rewrite nth_error_map in Eu. destruct (nth_error (n_gen n) k) as [(sid, u')|] eqn:E; [|discriminate Eu]. injection Eu as ->.
    destruct (gen_source _ _ _ _ _ _ Rn E) as (_ & _ & _ & _ & d & r & Ed & Ok & ->). destruct (log_method ds k d x Hd Ed Ex) as (-> & Nc). exists (value_of (req_method d) r). exact (ngx_reads true _ r [] Ok Nc).
Qed.
Theorem made_bound : length (made n) <= length ds.
Proof. unfold made. rewrite length_map. pose proof (gen_bound _ _ _ Rn). lia. Qed.

(** The response written for request [j] and what nginx made. *)
Theorem relayed_made j m : Relayed y j m -> WrittenFor y j j /\ In ((0, j), m) (fwds 0 (y_x y)) /\
  exists xw sid d r, nth_error (y_wr y) j = Some xw /\ wr_from xw = Some (m, value_of (req_method d) r) /\
    nth_error (n_gen n) m = Some (sid, ngx_text (req_method d) r) /\ nth_error (n_acc n) m = Some sid /\ nth_error ds m = Some d /\ nresp_ok r.
Proof.
  intros Rl. destruct (relay_source code K _ eq_refl y _ j m eq_refl Ry served_made Rl) as (W & F & xw & r0 & u & p & Ew & Ef & Eg & Ep & Rd). split; [exact W|]. split; [exact F|].
  unfold made in Eg. rewrite nth_error_map in Eg. destruct (nth_error (n_gen n) m) as [(sid, u')|] eqn:E; [|discriminate Eg]. injection Eg as _ ->. destruct (gen_source _ _ _ _ _ _ Rn E) as (_ & Ea & _ & _ & d & r & Ed & Ok & ->).
  rewrite Ey in Ep. destruct (log_method ds m d p Hd Ed Ep) as (Em & Nc). rewrite Em in Rd. destruct (reads1_same _ _ _ _ _ _ _ _ _ Rd (ngx_reads true _ r [] Ok Nc) eq_refl) as (_ & _ & ->).
  exists xw, sid, d, r. auto 7.
Qed.

(** ** IV-X-C1's results without the interface *)
Variables (j : nat) (vs : list request) (o : @iobs request) (e2 : @hop2 request) (c : nat).
Hypotheses (Se : Sees K qs us t j vs ds o e2) (L2 : 2 <= j) (Lj : j <= length log).
(** Which records the observation shows; nothing about how they agree. *)
Record SeesNgx : Prop := mkSeesNgx {
  sn_wrote : ig o = cl_ig y;
  sn_took : ic o = cl_ic c y;
  sn_made : ig (up e2) = up_ig (made n);
  sn_read : ic (up e2) = up_ic y;
  sn_relay : fr e2 = rel y }.
Hypothesis Sn : SeesNgx.
Theorem sees_ngx : SeesResp y (made n) o e2 c.
Proof.
  destruct Sn. split; try assumption. rewrite (se_took _ _ _ _ _ _ _ _ _ Se), (ngx_ir_len K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd). pose proof made_bound as L. destruct Hd as (Ld & _). rewrite (proj1 (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H)) in Ld. cbn in Ld. lia.
Qed.
Theorem history_ngx : HCC2 Held NgxHF.Corresponds HapForward.FwdCorr e2 <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits (firstn j (up_w K (t_front K t) (t_mid K t))) 2 (ip (up e2)).
Proof. exact (history K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y (made n) Ry Ey served_made j vs ds o e2 c Se L2 Lj sees_ngx). Qed.
Theorem wf4_ngx : R4.WF4 (hop4_of y o e2).
Proof. exact (wf4 K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y (made n) Ry Ey served_made j vs ds o e2 c Se L2 Lj sees_ngx). Qed.
Theorem cons4_ngx : R4.Cons4 Held NgxHF.Corresponds HapForward.FwdCorr (hop4_of y o e2) <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits (firstn j (up_w K (t_front K t) (t_mid K t))) 2 (ip (up e2)).
Proof. exact (cons4 K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y (made n) Ry Ey served_made j vs ds o e2 c Se L2 Lj sees_ngx). Qed.
End Hops.
