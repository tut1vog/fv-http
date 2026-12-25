(** * The request direction in one statement (IV487)

    [HapToNgx], [HapToNgxHF], [HapKeep] and [HapToNgxRules] each give their
    result with requests and a run of their own ("there are ...").
    [request_direction] says that they are about the same two requests and
    the same run: content, boundaries, origins, HF's run of the second hop,
    persistence of the first request, the hop's safety, and the forwarding
    rules.  Nothing is added to what those files prove, and no premise.

    [safe_not_forwarding] puts two known facts about one run side by side:
    the second hop is safe, and neither request that it takes has HF's rules
    for forwarding.  So safety does not give the whole of [FwdReq]; of each
    single rule nothing is said (IV493).

    The first hop's own run of HF, which needs evidence about the modes of
    the client connection, stays in [HapToNgxHF.both_hops_run].  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSRel HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFContext HFPersist HFSeq HFServerConn HFClientConn HFConn HSJoint.
From HapFV Require HapInc.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require HapForward HapBackConn HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx HapToNgxHF HapToNgxRules.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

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

(** [m1], [m2]: the numbers on the client connection; [q1], [q2]: the
    client's requests; [a1], [a2]: what nginx accepts; [k], [h]: HF's client
    and server of the second hop. *)
Record Direction (c : ccfg) (d : scfg) (m1 m2 : nat) (q1 q2 a1 a2 : request) (k : cconn) (h : sconn) : Prop := mkDirection {
  di_pair : exists x1 x2 later, Pair K Kq C cap qs t m1 m2 q1 q2 a1 a2 x1 x2 later;
  di_order : m1 < m2;
  di_from1 : Traced K qs t 0 m1;
  di_from2 : Traced K qs t 1 m2;
  di_run : JRun c d jfresh (k, h);
  di_out : c_out k = HB.b_sent (HO.x_back (t_mid K t));
  di_took : s_log h = [Took a1; Took a2];
  di_persists : ReqPersists false a1;
  di_safe : ~ ChainSmuggling (conn_obs k h) 0;
  di_sent1 : SentIn K t q1 a1;
  di_sent2 : SentIn K t q2 a2 }.

Theorem request_direction c d : c_persist c = true -> k_proxy d = false -> exists m1 m2 q1 q2 a1 a2 k h, Direction c d m1 m2 q1 q2 a1 a2 k h.
Proof.
  intros Cp Px. destruct (second_hop_run K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H c d Cp Px) as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & k & j & h & [P Eo _ L _ J _ _ Sf _]).
  destruct (traced_pair K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H _ _ _ _ _ _ _ _ _ P) as (T1 & T2).
  pose proof (first_persists K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H _ _ _ _ _ _ _ _ _ P) as Pe.
  pose proof (proj1 (origin_order K Kq C kf cap IR BR V Call Disp PCall KR qs us B t H 0 1 m1 m2 Nat.lt_0_1 T1 T2)) as O.
  assert (G : forall x q a, HapBackConn.Source K Kq C cap x q a -> In x (HB.b_log (HO.x_back (t_mid K t))) -> SentIn K t q a).
  { intros [p h0] q a S0 I. destruct (HapOptions.source_sent K Kok Kq C cap OK QOK HR Hcap _ _ _ S0) as (c0 & HD & Se). exists p, c0, h0. auto. }
  pose proof P as [(l & El) _ _ _ S1 S2 _ _ _ _ _ _].
  exists m1, m2, q1, q2, a1, a2, k, h. split; try assumption; [exists x1, x2, later; exact P|apply (G x1)|apply (G x2)]; try assumption; rewrite El; cbn; auto.
Qed.
End Hops.

(** ** Safe, and not all of the forwarding rules (IV493)

    The run of [HapToNgxWit.post_then_get]. *)
From FvHttp Require Import HFProxy.
From IVHF Require HapHFConn HapHFWitness NgxHFWitness.
From IVLife Require HapServerWit HapToNgxWit HapRules HapRulesWit.
Theorem safe_not_forwarding c d : c_persist c = true -> k_proxy d = false -> exists k h a1 a2,
  JRun c d jfresh (k, h) /\ s_log h = [Took a1; Took a2] /\ ~ ChainSmuggling (conn_obs k h) 0 /\
  forall lv, ~ FwdReq lv HapRulesWit.px0 HapHFWitness.q_post a1 /\ ~ FwdReq lv HapRulesWit.px0 HapHFWitness.q_get a2.
Proof.
  intros Cp Px. destruct HapToNgxWit.post_then_get as (B & t & W & _).
  destruct (request_direction unit _ _ HapHFConn.CF HapServerWit.kf 1024 HapHFConn.cf_ok HapHFConn.cf_quiet HapServerWit.cf_init HapHFConn.cf_reads ltac:(lia) _ _ _ _ _ _ _ _ (fun i X => X)
    (fun x X => proj1 (HapToNgxWit.NW.o_ok x X)) (fun x X => proj2 (HapToNgxWit.NW.o_ok x X)) NgxHFWitness.calls _ _ _ _ W c d Cp Px)
    as (m1 & m2 & q1 & q2 & a1 & a2 & k & h & [(x1 & x2 & later & P) O _ _ J _ L _ Sf S1 S2]).
  destruct P as [_ _ E1 E2 _ _ _ _ _ _ _ _].
  assert (M : m1 = 0 /\ m2 = 1) by (assert (m2 < 2) by (apply (proj1 (nth_error_Some [HapHFWitness.q_post; HapHFWitness.q_get] m2)); congruence); lia). destruct M as (-> & ->).
  cbn in E1, E2. injection E1 as <-. injection E2 as <-. exists k, h, a1, a2. do 3 (split; [assumption|]). intros lv.
  destruct S1 as (p1 & c1 & h1 & _ & _ & S1), S2 as (p2 & c2 & h2 & _ & _ & S2).
  split; [apply (HapRules.never_forwarded _ _ _ _ _ S1)|apply (HapRules.never_forwarded _ _ _ _ _ S2)]; vm_compute; reflexivity.
Qed.
