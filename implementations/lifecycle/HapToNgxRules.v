(** * The forwarding rules on the two hops (IV481)

    [HapToNgxHF.Follows12] relates the [i]-th request that the server of
    the second hop took to the one of the first hop from which it comes.
    [hop_sent]: the pair is one of [HapOptions.Sent], so every theorem of
    [HapRules] speaks of it.  [hop_rules]: what this gives without any
    condition, and that Via is missing.

    The safety of the two hops ([HapToNgxHF.both_hops_run]) asks for none of
    the conditions in [HapRules], and its statement does not speak of them.
    That each single rule is independent of safety is not proved.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFContext HFPersist HFSeq HFServerConn HFClientConn HFConn HFProxy.
From HapFV Require HapInc.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require HapForward HapBackConn HapOptions HapRules.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo HapToNgx HapToNgxHF.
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

Definition SentIn (q a : request) : Prop := exists p c h, HapHtx.D c = HapHtx.DFwd h /\ In (p, h) (HB.b_log (HO.x_back (t_mid K t))) /\ HapOptions.Sent p c q a.

(** The two requests that the server of the second hop takes, and the
    requests of the client connection, with the numbers [m1] and [m2], from
    which they come. *)
Theorem hop_sent c d : c_persist c = true -> k_proxy d = false -> exists m1 m2 q1 q2 a1 a2 k h,
  JRun c d jfresh (k, h) /\ c_out k = HB.b_sent (HO.x_back (t_mid K t)) /\ s_log h = [Took a1; Took a2] /\ m1 < m2 /\
  nth_error qs m1 = Some q1 /\ nth_error qs m2 = Some q2 /\ Traced K qs t 0 m1 /\ Traced K qs t 1 m2 /\ SentIn q1 a1 /\ SentIn q2 a2.
Proof.
  intros Cp Px. destruct (second_hop_run K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H c d Cp Px) as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & k & j & h & [P Eo _ L _ J _ _ _ _]).
  destruct (traced_pair K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H _ _ _ _ _ _ _ _ _ P) as (T1 & T2).
  pose proof (proj1 (origin_order K Kq C kf cap IR BR V Call Disp PCall KR qs us B t H 0 1 m1 m2 Nat.lt_0_1 T1 T2)) as O.
  destruct P as [(l & El) _ E1 E2 S1 S2 _ _ _ _ _ _].
  assert (G : forall x q a, HapBackConn.Source K Kq C cap x q a -> In x (HB.b_log (HO.x_back (t_mid K t))) -> SentIn q a).
  { intros [p h0] q a S0 I. destruct (HapOptions.source_sent K Kok Kq C cap OK QOK HR Hcap _ _ _ S0) as (c0 & HD & Se). exists p, c0, h0. auto. }
  exists m1, m2, q1, q2, a1, a2, k, h. do 8 (split; [assumption|]). split; [apply (G x1)|apply (G x2)]; try assumption; rewrite El; cbn; auto.
Qed.

(** What holds of each of them for every configuration [px], and what does
    not. *)
Theorem hop_rules q a px : SentIn q a ->
  (te_plain (req_fields q) = true /\ next_scheme px (req_target q) = true /\ req_method a = req_method q /\ req_target a = next_target px q /\ req_version a = (1, 1) /\
   field_values s_host (req_fields a) = field_values s_host (req_fields q) /\ field_values s_authorization (req_fields a) = field_values s_authorization (req_fields q) /\
   req_body a = req_body q /\ req_trailers a = [] /\
   (field_values s_content_length (req_fields a) = [] \/ field_values s_content_length (req_fields a) = [H1Ser.dec (length (req_body a))])) /\
  (seen_by px (req_fields q) = false -> forall lv, ~ FwdReq lv px q a) /\
  (HapRules.Simple q px -> forall lv, FwdReq lv px q (HapRules.with_via px a)).
Proof.
  intros (p & c & h & _ & _ & S0). destruct (HapRules.rules_kept p c q a px S0) as (R1 & R2 & R3 & R4 & R5 & _ & R7 & R8 & R9 & R10 & _).
  split; [repeat (split; [assumption|]); exact (proj2 (HapRules.rule_length p c q a S0))|]. split; [intros N lv; exact (HapRules.never_forwarded p c q a px S0 lv N)|].
  intros Si lv. exact (HapRules.only_via p c q a px S0 lv Si).
Qed.
End Hops.

(** ** A run (IV483)

    The POST and the GET of [HapToNgxWit.post_then_get]: nginx's two
    requests do not have [FwdReq]; the records with a member of Via added
    have it.  The run [k], [h] is the one that carries [a1] and [a2]; there is
    no run here that sends or reads [with_via]. *)
From IVHF Require HapHFConn HapHFWitness NgxHFWitness.
From IVLife Require HapServerWit HapSafeWit HapToNgxWit HapRulesWit.
Theorem hops_with_via c d lv : c_persist c = true -> k_proxy d = false -> exists k h a1 a2,
  JRun c d jfresh (k, h) /\ s_log h = [Took a1; Took a2] /\
  FwdReq lv HapRulesWit.px0 HapHFWitness.q_post (HapRules.with_via HapRulesWit.px0 a1) /\ FwdReq lv HapRulesWit.px0 HapHFWitness.q_get (HapRules.with_via HapRulesWit.px0 a2) /\
  ~ FwdReq lv HapRulesWit.px0 HapHFWitness.q_post a1 /\ ~ FwdReq lv HapRulesWit.px0 HapHFWitness.q_get a2.
Proof.
  intros Cp Px. destruct HapToNgxWit.post_then_get as (B & t & W & _).
  destruct (hop_sent unit _ _ HapHFConn.CF HapServerWit.kf 1024 HapHFConn.cf_ok HapHFConn.cf_quiet HapServerWit.cf_init HapHFConn.cf_reads ltac:(lia) _ _ _ _ _ _ _ _ (fun i X => X)
    (fun x X => proj1 (HapToNgxWit.NW.o_ok x X)) (fun x X => proj2 (HapToNgxWit.NW.o_ok x X)) NgxHFWitness.calls _ _ _ _ W c d Cp Px)
    as (m1 & m2 & q1 & q2 & a1 & a2 & k & h & J & _ & L & O & E1 & E2 & _ & _ & S1 & S2).
  assert (M : m1 = 0 /\ m2 = 1) by (assert (m2 < 2) by (apply (proj1 (nth_error_Some [HapHFWitness.q_post; HapHFWitness.q_get] m2)); congruence); lia). destruct M as (-> & ->).
  cbn in E1, E2. injection E1 as <-. injection E2 as <-. exists k, h, a1, a2. split; [exact J|]. split; [exact L|].
  destruct (hop_rules _ _ _ _ HapRulesWit.px0 S1) as (_ & N1 & V1). destruct (hop_rules _ _ _ _ HapRulesWit.px0 S2) as (_ & N2 & V2).
  split; [exact (V1 HapRulesWit.post_simple lv)|]. split; [exact (V2 HapRulesWit.get_simple lv)|]. split; [apply N1|apply N2]; vm_compute; reflexivity.
Qed.
