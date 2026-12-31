(** * DELTA105 to DELTA107: every request that nginx takes can be passed on

    The theorems on the pair ask of each request that is sent on that it is in
    [ReqMade.InDomain].  Before, that was a condition on the client: a strict
    sender could have written what is passed on (DELTA-O14).  Here it is
    found of nginx itself, whatever octets the client sent:

    - [run_passed] (DELTA105): in each execution of nginx, each request that it
      took, with a version or without one, has a method of its letters and not CONNECT, a target that
      goes on as "/" and octets that are neither SP nor controls, and fields
      of [NgxPassed.Passed_field];
    - [sent_iff] (DELTA106): so for the proxy with any client, [Sent] says only
      that the content of a body in chunks can be counted in an [off_t]
      ([ChunkSized], DELTA-O41);
    - [wide_domain] (DELTA107): and [BodyDomain] is: a state of the joint
      system, with this.

    What is left to ask is of the configuration: that the Host that the proxy
    writes can stand in a field line ([ReqMade.HostOk]).  Of the client nothing
    is asked.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Pair NgxPassed.
From FvHttp Require NgxReq.
From NginxFV Require SpecRequestInit SpecBodyEnd SpecTarget.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide ImplTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxPlace.
From IVLife Require WireLen NineLife.
From DMJoint Require ChunkReads.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree LineRead RefusedReads ChunkPass BodyPair.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Module SI := NginxFV.SpecRequestInit.
Module SE := NginxFV.SpecBodyEnd.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.

Section RUN.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
(** One request, on octets. *)
Theorem read_passed hostv K R q s W pos out d : HostOk hostv -> Q.Fresh q -> CStar Q.conf_default V Call Disp PCall KR (start_in K R q) s -> c_ph s = PEnd (EAcc W pos out) -> W = K ++ R ++ d -> Forall ST.isb (R ++ d) -> InDomain hostv s.
Proof.
  intros Ho Fq St Ac G B0. destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as G1. rewrite Ac in G1. cbn [got] in G1. rewrite G in G1. apply app_inv_head in G1.
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  assert (Hl : has_line (c_ph t) = true) by (rewrite Et; reflexivity). pose proof (run_has_line _ _ _ _ _ _ _ _ _ Fq St' Hl) as Fl. assert (B1 : Forall ST.isb (got (c_ph t))) by (rewrite Et, <- G1; exact B0).
  cbn [got] in G1. subst W'. set (x := ImplDecide.bs (R ++ d)). assert (Ex : R ++ d = zs x) by (symmetry; apply IVNgxTarget.zs_bs; exact B0).
  assert (Bz : Forall ST.isb (zs x)) by (rewrite <- Ex; exact B0).
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (zs x) t) by (exists R, q; split; [exact Fq|]; split; [exact St'|]; exists []; rewrite Et, app_nil_r; cbn [got]; symmetry; exact Ex).
  destruct (caller_refines Q.conf_default V Call Disp PCall ST.TargetP KR _ t Rn ltac:(unfold Done; rewrite Et; exact Logic.I) Bz (cs_target _ _ _ _ _ _ _ CS)) as (r & Wr & A).
  { intros H. exists (ST.target_history (zs x)). exact (ST.target_total _ Bz H). }
  unfold Agrees in A. rewrite Et in A. destruct A as (l & Sl & ->).
  destruct (WireLen.model_any on Q.any_srv V Call Disp PCall ST.TargetP KR CS x _ _ _ Wr) as (m & t0 & v & fs & b & y & c & N & E1 & _ & _ & E4 & _).
  cbn [ob_line ob_fields] in E1, E4. destruct (ImplTarget.ngx_req_method _ _ _ _ _ _ _ _ _ N) as (_ & Nc).
  destruct (line_shown_passed t l m Fl B1 Sl E1 Nc) as (M1 & M2 & u & U1 & U2).
  exists m, (x2f :: u), fs. split; [exists l; split; [exact (shown_same _ _ _ Fl B1 (sr_rq _ _ _ Rl) Sl)|split; [exact E1|exact U1]]|].
  split; [rewrite <- (sr_ls _ _ _ Rl); exact E4|]. split; [exact Ho|]. split; [split; assumption|exact Nc|exists u; auto|exact (accept_passed _ _ _ _ _ _ _ _ _ N)].
Qed.
(** One without a version. *)
Theorem nine_passed hostv K R q s v d : HostOk hostv -> Q.Fresh q -> CStar Q.conf_default V Call Disp PCall KR (start_in K R q) s -> c_ph s = PEnd (E09 v) -> v = K ++ R ++ d -> Forall ST.isb (R ++ d) -> InDomain hostv s.
Proof.
  intros Ho Fq St Ev G B0. destruct (NineLife.nine_life V Call Disp PCall KR K R q s v Fq St Ev) as (t & w & St' & Rl & Vw & Et & [(c & k & ver & L & El & Ep & Ew & Vb) _ _ Nl]). rewrite Vw in G. apply app_inv_head in G.
  assert (Hl : has_line (c_ph t) = true) by (rewrite Et; reflexivity). pose proof (run_has_line _ _ _ _ _ _ _ _ _ Fq St' Hl) as Fl. assert (B1 : Forall ST.isb (got (c_ph t))) by (rewrite Et; cbn [got]; rewrite G; exact B0).
  destruct (line_shown t Fl B1) as (l & Sl). assert (Bb : Forall ST.isb (CL.cbuf c)) by (apply isb_skipn; rewrite <- Ew, G; exact B0).
  pose proof (nine_method t l c k ver L El Ep Vb Bb Sl) as E1. destruct (line_shown_passed t l _ Fl B1 Sl E1 eq_refl) as (M1 & M2 & u & U1 & U2).
  exists NL.get_bytes, (x2f :: u), []. split; [exists l; split; [exact (shown_same _ _ _ Fl B1 (sr_rq _ _ _ Rl) Sl)|split; [exact E1|exact U1]]|].
  split; [rewrite <- (sr_ls _ _ _ Rl); exact Nl|]. split; [exact Ho|]. split; [split; assumption|reflexivity|exists u; auto|constructor].
Qed.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Theorem passed_run hostv s l : HostOk hostv -> NB.client_run (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> Forall ST.isb (D.s_got s) -> In l (D.s_lives s) -> InDomain hostv (D.l_end l).
Proof.
  intros Ho R Bg I. destruct (CR.life_headless V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm s l R I) as [(W & p & x & Ew)|(_ & P & _ & _ & (v & Ev) & (K & R0 & q & d & Fq & St & Gt & ET))].
  - destruct (CR.life_star V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm s l R I ltac:(do 3 eexists; exact Ew)) as (K & R0 & q & d & W1 & pos & out & Fq & St & Ac & G & a & z & ET).
    refine (read_passed hostv K R0 q _ W1 pos out d Ho Fq St Ac G _). rewrite ET in Bg. apply Forall_app in Bg as (_ & Bg). apply Forall_app in Bg. apply Bg.
  - rewrite Ev in Gt. refine (nine_passed hostv K R0 q _ v d Ho Fq St Ev Gt _). rewrite ET in Bg. apply Forall_app in Bg as (_ & Bg). exact Bg.
Qed.
End RUN.
(** DELTA105 *)
Theorem run_passed cd hostv s l : Contracts cd -> HostOk hostv -> NB.client_run cd s -> Forall ST.isb (D.s_got s) -> In l (D.s_lives s) -> InDomain hostv (D.l_end l).
Proof.
  intros Ct. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (passed_run on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm hostv s l).
Qed.

(** ** What is left of the domain *)
(** Of each request that was sent on: the content of a body in chunks can be
    counted. *)
Definition ChunkSized (p : X.pst) : Prop := forall a l, In a (asked p) -> nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l ->
  X.body_chunked (life_obj l) = true -> (Z.of_nat (length (X.body_octs (life_obj l))) < 2 ^ 63)%Z.
(** DELTA106 *)
Theorem sent_iff cd hostv host p : Contracts cd -> HostOk hostv -> Y.pbody_run cd host p -> Forall ST.isb (D.s_got (X.p_n p)) -> (Sent hostv p <-> ChunkSized p).
Proof.
  intros Ct Ho R Bg. split; intros H a l Ia El; [exact (proj2 (H a l Ia El))|]. split; [|exact (H a l Ia El)].
  exact (run_passed cd hostv _ l Ct Ho (Y.pbody_client_run _ _ _ R) Bg (nth_error_In _ _ El)).
Qed.
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ho : HostOk hostv).
Lemma client_octets j : Joined j -> Forall ST.isb (D.s_got (X.p_n (jo_px j))).
Proof.
  intros J. destruct (body_order _ _ _ _ _ j J) as (((z & E) & _) & _). pose proof (IVNgxTarget.isb_zs (jo_client j)) as Bc. change (Forall ST.isb (D.octz (jo_client j))) in Bc. rewrite E in Bc. apply Forall_app in Bc. apply Bc.
Qed.
(** DELTA107 *)
Theorem wide_domain j : BodyDomain cd1 cd2 hostv Cl B j <-> Joined j /\ ChunkSized (jo_px j).
Proof.
  split; intros (J & H); (split; [exact J|]); pose proof (sent_iff cd1 hostv (zs hostv) (jo_px j) Ct1 Ho (proj1 (body_roles _ _ _ _ _ j J)) (client_octets j J)) as Q; apply Q; exact H.
Qed.
End PAIR.
