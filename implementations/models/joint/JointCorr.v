(** * DELTA09: the composition of IV, and the independent models put together

    IV's composition is [HccEarly.egrun]: a client, HAProxy, the network
    between, and nginx, as one state made for this pair.  Here it is set
    beside [Compose.jo_run] over the two independent roles.  [JR] is the
    map of the states: [HapCorr.HR] for HAProxy, [NgxCorr.NR] for nginx, and
    the same octets with the client and on the network.

    - [iv_there]: each execution of IV is one of the composition, or IV's nginx
      gave a response with a length that no nginx can say ([NgxCorr.Long]).
      Nothing else that IV allowed was lost when the roles were taken out;
    - [iv_back]: each execution of the composition in which the origin gives
      IV's responses only ([iv_origin]) is one of IV;
    - [same_view]: what goes over each of the four directions is equal in
      related states, and so are the messages that each program saw;
    - [iv_hap]: IV begins with all that the client has sent in HAProxy's
      first read; the role may begin with a front part of it;
    - [more_responses]: the origin has responses that IV does not have.
    So what the independent composition adds is what an origin may do that
    IV's HAProxy would not pass on field by field, or could not count.  The
    conditions of IV that name both programs, that is, who reads what the
    other wrote, are conditions of [jo_step] and not of a role.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser RSer.
From NginxFV Require SpecBodyEnd SpecRequestInit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From HapFV Require HapOct HapInc HapDemuxSem.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMHaproxy Require HapProxy.
From IVLife Require HapMany HapInterim HapFeed HapFeedSrc.
From IVLife Require Import NgxJoint NgxInterim NgxFate HccFeed HccEarly.
From DMJoint Require HapCorr NgxCorr.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module HC := DMJoint.HapCorr.
Module NC := DMJoint.NgxCorr.
Module MH := DMHaproxy.HapProxy.
Module MN := DMNginx.NgxOrigin.
Module SI := NginxFV.SpecRequestInit.
Module SE := NginxFV.SpecBodyEnd.

Section CORR.
Variables (K : Type) (Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Definition cd : DMNginx.NgxSide.code := NC.cd Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects.
Definition hap : proxy := MH.haproxy K (HapDemuxSem.quiet_stages K Kq C) kf cap.
(** All that the client has sent is in the first read. *)
Definition iv_hap : proxy := Proxy (MH.st K) (fun s => s = MH.start K (HapDemuxSem.quiet_stages K Kq C) B) (px_step hap) (px_down hap) (px_up hap).
Definition iv_origin : origin := Origin DMNginx.NgxSide.st (fun s => s = DMNginx.NgxSide.s0) (NC.iv_step Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects) DMNginx.NgxSide.down_port.
Local Abbreviation Egrun := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Record JR (e : est K) (c : bytes) (h : MH.st K) (r : bytes) (n : DMNginx.NgxSide.st) : Prop := mkJR {
  jr_client : c = h_c K e; jr_net : r = h_r K e; jr_hap : HC.HR K B (h_s K e) (h_l K e) h; jr_ngx : NC.NR (h_n K e) n }.

Lemma xrun_of e : Egrun e -> Xrun (h_n K e).
Proof. induction 1 as [|e e' _ IH S]; [constructor|]. destruct S; cbn [h_n] in *; try exact IH. eapply XRS; [exact IH|assumption]. Qed.
Lemma cover_of x n r : NC.NR x n -> ((exists z, ReqLineStep.zs r = j_got (x_j x) ++ z) /\ (read_to x <= Z.of_nat (length r))%Z) <-> DMNginx.NgxSide.covers_down n r.
Proof. intros R. unfold DMNginx.NgxSide.covers_down. rewrite (NC.cover_same _ _ R), (NC.nr_got _ _ R). reflexivity. Qed.

Theorem iv_there_iv e : Egrun e -> exists c h r n, jo_run iv_hap iv_origin Cl B (@Joint iv_hap iv_origin c h r n) /\ JR e c h r n.
Proof.
  intros R. induction R as [|e e' R IH S].
  - exists B, (MH.start K (HapDemuxSem.quiet_stages K Kq C) B), [], DMNginx.NgxSide.s0. split.
    + apply JoInit; [reflexivity|reflexivity|apply starts_refl].
    + split; [reflexivity|reflexivity|apply HC.hr0|apply NC.nr0].
  - destruct IH as (c & h & r & n & J & [-> -> Hh Hn]). destruct S as [c s l r n0 x H|c s l r n0 s' l' H H1 H2|c s l r n0 x H|c s l r n0 n' H H1 H2]; cbn [h_c h_r h_s h_l h_n] in *.
    + do 4 eexists. split; [eapply JoStep; [exact J|apply JoClient]|split; cbn; auto; reflexivity]. cbn. unfold MH.h_out. rewrite (HC.pr_out _ _ _ _ (HC.hr_p _ _ _ _ _ Hh)). exact H.
    + destruct (HC.hap_there _ _ _ _ _ _ _ _ _ _ H Hh) as (h' & Hm & Hh'). do 4 eexists. split; [eapply JoStep; [exact J|apply JoProxy; [exact Hm|..]]|split; cbn; auto].
      * cbn. rewrite (HC.hr_had _ _ _ _ _ Hh'). exact H1.
      * cbn. rewrite (HC.pr_in _ _ _ _ (HC.hr_p _ _ _ _ _ Hh')), (NC.nr_wire _ _ Hn). exact H2.
    + do 4 eexists. split; [eapply JoStep; [exact J|apply JoNet]|split; cbn; auto; reflexivity]. cbn. unfold MH.h_sent. rewrite (HC.pr_back _ _ _ _ (HC.hr_p _ _ _ _ _ Hh)). exact H.
    + destruct (NC.ngx_there _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (fields _ _ _ _ _ _ _ _ _ _ _ _ (xrun_of _ R))) H Hn) as (n1 & [->|Hs] & Hn').
      * do 4 eexists. split; [exact J|split; cbn; auto].
      * do 4 eexists. split; [eapply JoStep; [exact J|apply JoOrigin; [exact Hs|]]|split; cbn; auto]. apply (cover_of _ _ _ Hn'). auto.
Qed.
(** IV in the composition of the two independent roles. *)
Theorem iv_there e : Egrun e -> exists c h r n, JR e c h r n /\ (jo_run hap (MN.nginx_origin cd) Cl B (@Joint hap (MN.nginx_origin cd) c h r n) \/ NC.Long n).
Proof.
  intros R. destruct (iv_there_iv e R) as (c & h & r & n & J & H). exists c, h, r, n. split; [exact H|]. clear R H.
  enough (G : forall j : joint iv_hap iv_origin, jo_run iv_hap iv_origin Cl B j -> jo_run hap (MN.nginx_origin cd) Cl B (@Joint hap (MN.nginx_origin cd) (jo_client j) (jo_px j) (jo_net j) (jo_or j)) \/ NC.Long (jo_or j)) by exact (G _ J).
  clear. induction 1 as [p o Ip Io Co|j j' _ IH S]; [left; apply JoInit; [cbn in Ip |- *; subst p; exists B; reflexivity|exact Io|exact Co]|].
  destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; destruct IH as [IH|IH].
  2,4,6: right; exact IH.
  - left. eapply JoStep; [exact IH|]. apply JoClient. exact H.
  - left. eapply JoStep; [exact IH|]. apply JoProxy; assumption.
  - left. eapply JoStep; [exact IH|]. apply JoNet. exact H.
  - destruct (NC.iv_is_origin _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [O|L]; [left; eapply JoStep; [exact IH|]; apply JoOrigin; [exact O|exact H1]|right; exact L].
  - right. exact (NC.long_on _ _ _ _ _ _ _ _ _ _ _ _ _ H IH).
Qed.
(** The composition, with IV's responses and IV's first read, in IV. *)
Theorem iv_back j : jo_run iv_hap iv_origin Cl B j -> exists e, Egrun e /\ JR e (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Proof.
  induction 1 as [p o Ip Io Co|j j' _ (e & R & J) S].
  - cbn in Ip, Io. subst. eexists. split; [apply EG0|]. split; [reflexivity|reflexivity|apply HC.hr0|apply NC.nr0].
  - destruct e as [c0 s l r0 x]. destruct J as [E1 E2 Hh Hn]. pose proof (xrun_of _ R) as X. destruct S as [c p r o x0 H|c p r o p' H H1 H2|c p r o x0 H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or h_c h_s h_l h_r h_n] in *; subst c0 r0.
    + eexists. split; [eapply EGS; [exact R|apply EClient]|split; cbn; auto; reflexivity]. cbn in H. unfold MH.h_out in H. rewrite (HC.pr_out _ _ _ _ (HC.hr_p _ _ _ _ _ Hh)) in H. exact H.
    + destruct (HC.hap_back _ _ _ _ _ _ _ _ _ H Hh) as (s' & l' & Hs & Hh'). eexists. split; [eapply EGS; [exact R|apply EHap; [exact Hs|..]]|split; cbn; auto].
      * cbn in H1. rewrite (HC.hr_had _ _ _ _ _ Hh') in H1. exact H1.
      * cbn in H2. rewrite (HC.pr_in _ _ _ _ (HC.hr_p _ _ _ _ _ Hh')), (NC.nr_wire _ _ Hn) in H2. exact H2.
    + eexists. split; [eapply EGS; [exact R|apply ENet]|split; cbn; auto; reflexivity]. cbn in H. unfold MH.h_sent in H. rewrite (HC.pr_back _ _ _ _ (HC.hr_p _ _ _ _ _ Hh)) in H. exact H.
    + destruct (NC.ngx_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (fields _ _ _ _ _ _ _ _ _ _ _ _ X)) H Hn) as (x' & Xs & Hn'). apply (cover_of _ _ _ Hn') in H1 as (H1 & H2).
      eexists. split; [eapply EGS; [exact R|apply ENgx; [exact Xs|exact H1|exact H2]]|split; cbn; auto].
Qed.
(** What related states show on the four directions, and of the messages. *)
Theorem same_view e c h r n : JR e c h r n ->
  c = h_c K e /\ MH.h_out K h = out_of K (h_s K e) /\ MH.h_sent K h = sent_of K (h_s K e) /\ r = h_r K e /\ DMNginx.NgxSide.s_wire n = i_wire (x_i (h_n K e)) /\
  MH.g_rd (MH.h_log h) = map HC.mrd (HapInterim.l_R (h_l K e)) /\ MH.g_wr (MH.h_log h) = map HC.mwr (HapInterim.l_W (h_l K e)) /\
  DMNginx.NgxSide.s_resp n = map NC.me (x_e (h_n K e)) /\ DMNginx.NgxSide.s_lives n = map NC.ml (j_lives (x_j (h_n K e))) /\ DMNginx.NgxSide.s_octs n = map NC.mf (x_f (h_n K e)).
Proof.
  intros [E1 E2 Hh Hn]. pose proof (HC.hr_p _ _ _ _ _ Hh) as Hp. unfold MH.h_out, MH.h_sent. rewrite (HC.pr_out _ _ _ _ Hp), (HC.pr_back _ _ _ _ Hp).
  repeat split; auto; [apply (NC.nr_wire _ _ Hn)|apply (HC.hr_rd _ _ _ _ _ Hh)|apply (HC.hr_wr _ _ _ _ _ Hh)|apply (NC.nr_resp _ _ Hn)|apply (NC.nr_lives _ _ Hn)|apply (NC.nr_octs _ _ Hn)].
Qed.
End CORR.

(** The origin has responses that IV's nginx does not have: here one with a
    field name with an underscore, which HAProxy drops, and one with
    "Upgrade", which it reads as its own. *)
Definition with_field (n : bytes) : MN.resp := MN.Resp 200 [x4f; x4b] [(n, [x61])] [] true [] [x68; x69].
Theorem more_responses : forall n, n = [x61; x5f; x62] \/ n = [x55; x70; x67; x72; x61; x64; x65] -> MN.resp_ok (with_field n) /\ ~ NC.Plain (with_field n).
Proof. intros n [-> | ->]; (split; [split; try reflexivity; [cbn; lia|discriminate]|intros (_ & P & _); vm_compute in P; discriminate P]). Qed.
