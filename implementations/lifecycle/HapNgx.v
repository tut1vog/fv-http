(** * IV390 to IV394: what HAProxy writes, as nginx's input

    HAProxy has read two client requests [q1], [q2], decided to hand them on
    ([HapHtx.D]) and [HapEmit.W] gives the octets [o1], [o2] for them.
    nginx reads [o1 ++ o2 ++ ...], these octets as they are: nothing is
    brought into another form, and they are not [ser] of any request
    ([HapOutput.w_not_ser]).

    [hap_ngx_two]: for every execution of nginx's caller that accepts two
    requests from them,
    - the first ends behind [o1], the second behind [o2], and what the
      first leaves is what the second begins with ([NgxTwoHS.TextJoined]);
    - nginx holds the requests [a1], [a2] that the strict grammar reads from
      [o1], [o2] ([NgxHF.Corresponds]), and these correspond to [q1], [q2]
      ([HapForward.FwdCorr]), the first to the first;
    - the hop with the writers [o1], [o2] is not smuggling.

    That the octets on the server connection are [o1 ++ o2 ++ ...] is a
    premise: it is what the model of the back connection has to give (R).
    The two requests may come from two client connections, and the
    configuration may differ ([p1], [p2]).  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec HSRel HSKeep HSObs HFOctets.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From HapFV Require HapObs HapInc HapFinal.
From FvHapBridge Require HeadSpec HapHtx HapEmit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF HapHF.
From IVLife Require HapForward.
From IVLife Require Import NgxLife LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS NgxTwoSafe.
Import ListNotations.
Local Open Scope list_scope.
Module HF := HapForward.

Section Hap.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.

(** One request through HAProxy: read whole, handed on, and [o] written for
    it; [a] is what the strict grammar reads from [o]. *)
Record Through (p : HapEmit.phi) (q : request) (o : bytes) (a : request) : Prop := mkThrough {
  th_ok : H1Ser.ser_ok q = true;
  th_method : req_method q <> HeadSpec.m_connect;
  th_run : exists y r rest len h, HapHF.Completes K Kq C cap (H1Ser.ser q ++ y) r rest /\ HF.FlagsOf q (HapFinal.r_flags r) /\
    HapHtx.D (HF.rec_from r len) = HapHtx.DFwd h /\ HapEmit.W p h = Some o /\ a = HapOutput.fwd_request p (HF.rec_from r len) }.

Theorem through_octets p q o a : Through p q o a -> ReqOctets strict o a (negb (persistent 1 (req_fields a))) /\ H1Ser.ser_ok a = true /\ HF.FwdCorr q a.
Proof.
  intros [Ok Nc (y & r & rest & len & h & A & F & HD & HW & ->)]. destruct (HF.forward_octets K Kok Kq C cap OK QOK HR Hcap p q y r rest len h Ok Nc A F HD) as (o' & HW' & U & Oa & Co).
  rewrite HW in HW'. injection HW' as <-. auto.
Qed.

(** [o] is not what [ser] writes for any request: the theorems for [ser q]
    do not reach it. *)
Theorem through_not_ser p q o a : Through p q o a -> forall q', H1Ser.ser_ok q' = true -> H1Ser.ser q' <> o.
Proof.
  intros [Ok Nc (y & r & rest & len & h & A & F & HD & HW & _)]. destruct (HF.forward K Kok Kq C cap OK QOK HR Hcap p q y r rest len h Ok Nc A F HD) as (_ & _ & o' & HW' & _ & _ & N).
  rewrite HW in HW'. injection HW' as <-. exact N.
Qed.

Section Ngx.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IRm : forall i, IR i -> i = SI.new_request.
  Variable BR : SE.kept -> Prop.
  Hypothesis BRm : forall x, BR x -> SE.kept_ok x.
  Hypothesis BRi : forall x, BR x -> SE.kept_in x.
  Variable on : S.guard -> bool.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.

  Theorem hap_ngx_two p1 p2 q1 q2 o1 o2 a1 a2 later e x : Through p1 q1 o1 a1 -> Through p2 q2 o2 a2 -> NgxHF.Short (xs (o1 :: o2 :: later)) ->
    TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (o1 :: o2 :: later))) e -> TwoRepr IR BR x e -> Continuous e ->
    TextJoined false o1 o2 a1 a2 later e /\ HF.FwdCorr q1 a1 /\ HF.FwdCorr q2 a2 /\ forall us, ~ ChainSmuggling (ngx_obs (o1 :: o2 :: us) e) 0.
  Proof.
    intros T1 T2 Sh T R G. destruct (through_octets _ _ _ _ T1) as (U1 & _ & C1). destruct (through_octets _ _ _ _ T2) as (U2 & _ & C2).
    split; [exact (ngx_two_texts_continuous IR IRm BR BRm BRi _ _ _ _ _ _ CS false o1 o2 a1 a2 _ _ later U1 U2 Sh e x T R G)|]. split; [exact C1|]. split; [exact C2|].
    intros us. exact (text_safe_direct IR IRm BR BRm BRi _ _ _ _ _ _ CS o1 o2 a1 a2 _ _ later U1 U2 Sh e x T R G us).
  Qed.
End Ngx.
End Hap.
