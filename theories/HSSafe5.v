(** * HS476–HS477: the domain of HS490 is not empty

    [HSSafe4.run_normal_safe] says that HCC v1 judges every normal
    connection of HF safe.  This file shows that there are such
    connections, on the two concrete runs of [HFMultiEx]'s client and
    origin that HS464 already used: the single exchange
    ([HSProjEx.one_done_k] / [HSProjEx.one_done_s], one GET answered by a
    200 with a content length, read and filed by the client) and the
    pipelined run ([HFMultiEx.two_k] / [HFMultiEx.two_s], two GETs sent
    back to back, both answered, both read).

    Every conjunct of [HSSafe4.Normal] is checked on the concrete states,
    none is assumed: the framing judgement of each response is computed,
    the client's archive is compared with what the server wrote, and the
    target identity and value normality of the request are computed from
    the request itself.  The witness binds the whole observation to the
    run, as F211 asks: the writer's views are the client's own requests,
    the reader's views are the server's own reads, [ip] is [None], [ic] is
    the client's own record events, and the writer's instances at each
    request are exactly those records.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint SORead SOResp
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSFixed HSHccFix HSProjReq HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Lemma map_snd_withspans f i l : map snd (withspans f i l) = l.
Proof.
  revert i. induction l as [|q t IH]; intros i; cbn [withspans map snd];
    [reflexivity|rewrite IH; reflexivity].
Qed.

(** The two facts that the candidate's request views need, computed from
    the one request these runs use. *)
Lemma gq_qn : QN gq.
Proof. split; [constructor; [vm_compute; reflexivity|constructor]|constructor]. Qed.

Lemma gq_target : TargetDet cxh gq.
Proof. vm_compute. reflexivity. Qed.

Lemma ok3_bnd : bnd_of (req_method gq) ok3_r <> None.
Proof. vm_compute. discriminate. Qed.

(** ** The single exchange *)
Theorem one_normal : exists l, STRun cl2 origin2 l (one_done_k, one_done_s) /\
  JRun cl2 origin2 jfresh (one_done_k, one_done_s) /\ Normal cxh l one_done_k one_done_s 0.
Proof.
  destruct one_done as (Sy & F & Ow).
  destruct (steady_strun cl2 origin2 (one_done_k, one_done_s) Sy) as (l & T).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Rk : reads one_done_k) by (left; reflexivity).
  assert (Hk : HeadKnown one_done_k one_done_s).
  { intros [|i] a m q N Fa; cbv [one_done_s s_log] in N; cbn [nth_error] in N;
      [injection N as <-; discriminate Fa|destruct i; cbn [nth_error] in N; discriminate N]. }
  assert (Np : NoPartial one_done_s) by (intros q E; discriminate E).
  assert (Ld : 0 < s_done one_done_s) by (cbv [one_done_s s_done]; lia).
  assert (Lo : 0 < c_owner one_done_k) by (rewrite Ow; lia).
  destruct (resp_group_span cl2 origin2 one_done_k one_done_s 0 Sy F Rk Lo Ld) as (a & b & S0 & _).
  exists l. split; [exact T|]. split; [exact R|].
  split; [exact Hk|]. split; [exact F|]. split; [exact Rk|]. split; [exact Np|].
  split; [exists a, b; exact S0|].
  split; [cbv [one_done_s s_done]; reflexivity|].
  split; [rewrite Ow; reflexivity|].
  split.
  { intros j sp I0.
    assert (Ij : In j (map fst (ic_ev l))) by exact (in_map fst _ (j, sp) I0).
    rewrite (ic_ev_labels cl2 origin2 l one_done_k one_done_s T) in Ij.
    cbv [one_done_k c_got] in Ij. cbn [map fst] in Ij.
    destruct Ij as [<-|[]]. lia. }
  split.
  { unfold ir_of. rewrite map_snd_withspans.
    cbv [one_done_s s_log took_prefix]. cbn [map].
    intros q [<-|[]]. split; [exact gq_qn|exact gq_target]. }
  split.
  { unfold iw_of. rewrite map_snd_withspans.
    cbv [one_done_k c_sent]. intros q [<-|[]]. split; [exact gq_qn|exact gq_target]. }
  split.
  { intros [|i] q ws r Li Nq Nws Ir; [|lia].
    cbv [one_done_k c_sent] in Nq. cbn [nth_error] in Nq. injection Nq as <-.
    cbv [one_done_s s_said] in Nws. cbn [nth_error] in Nws. injection Nws as <-.
    destruct Ir as [<-|[]]. exact ok3_bnd. }
  { intros [|i] ws Li Nws; [|lia].
    cbv [one_done_s s_said] in Nws. cbn [nth_error] in Nws. injection Nws as <-.
    cbv [one_done_k c_got got_of]. cbn [filter map fst snd Nat.eqb].
    constructor; [reflexivity|constructor]. }
Qed.

(** HCC v1's verdict on that run: safe, with the whole observation bound
    to the run's own events. *)
Theorem one_safe_v1 g rend : exists l o wv rv,
  STRun cl2 origin2 l (one_done_k, one_done_s) /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of one_done_k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of one_done_k one_done_s) /\
  RHccI.ip o = None /\ RHccI.ic o = ic_ev l /\
  (forall i, RHccI.inst_at (RHccI.ig o) i = RHccI.recs_at (ic_ev l) i) /\
  HCCv1.Safe (one o [] rend [] wv rv).
Proof.
  destruct one_normal as (l & T & R & Nm).
  destruct (run_normal_safe cxh g cl2 origin2 l one_done_k one_done_s 0 rend T R Nm)
    as (o & wv & rv & E1 & E2 & E3 & E4 & E5 & Sf).
  exists l, o, wv, rv.
  split; [exact T|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  split; [exact E4|]. split; [exact E5|exact Sf].
Qed.

(** ** The pipelined run *)
Theorem two_normal : exists l, STRun cl2 origin2 l (two_k, two_s) /\
  JRun cl2 origin2 jfresh (two_k, two_s) /\ Normal cxh l two_k two_s 1.
Proof.
  destruct two_done as (Sy & F & Ow).
  destruct (steady_strun cl2 origin2 (two_k, two_s) Sy) as (l & T).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Ld : 1 < s_done two_s) by (cbv [two_s s_done]; lia).
  assert (Lo : 1 < c_owner two_k) by (rewrite Ow; lia).
  destruct (resp_group_span cl2 origin2 two_k two_s 1 Sy F two_reads Lo Ld) as (a & b & S0 & _).
  exists l. split; [exact T|]. split; [exact R|].
  split; [exact two_headknown|]. split; [exact F|]. split; [exact two_reads|].
  split; [exact two_nopartial|].
  split; [exists a, b; exact S0|].
  split; [cbv [two_s s_done]; reflexivity|].
  split; [rewrite Ow; reflexivity|].
  split.
  { intros j sp I0.
    assert (Ij : In j (map fst (ic_ev l))) by exact (in_map fst _ (j, sp) I0).
    rewrite (ic_ev_labels cl2 origin2 l two_k two_s T) in Ij.
    cbv [two_k c_got] in Ij. cbn [map fst] in Ij.
    destruct Ij as [<-|[<-|[]]]; lia. }
  split.
  { unfold ir_of. rewrite map_snd_withspans.
    cbv [two_s s_log took_prefix]. cbn [map].
    intros q [<-|[<-|[]]]; split; solve [exact gq_qn|exact gq_target]. }
  split.
  { unfold iw_of. rewrite map_snd_withspans.
    cbv [two_k c_sent]. intros q [<-|[<-|[]]]; split; solve [exact gq_qn|exact gq_target]. }
  split.
  { intros [|[|i]] q ws r Li Nq Nws Ir; [| |lia];
      (cbv [two_k c_sent] in Nq; cbn [nth_error] in Nq; injection Nq as <-;
       cbv [two_s s_said] in Nws; cbn [nth_error] in Nws; injection Nws as <-;
       destruct Ir as [<-|[]]; exact ok3_bnd). }
  { intros [|[|i]] ws Li Nws; [| |lia];
      (cbv [two_s s_said] in Nws; cbn [nth_error] in Nws; injection Nws as <-;
       cbv [two_k c_got got_of]; cbn [filter map fst snd Nat.eqb];
       constructor; [reflexivity|constructor]). }
Qed.

Theorem two_safe_v1 g rend : exists l o wv rv,
  STRun cl2 origin2 l (two_k, two_s) /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of two_k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of two_k two_s) /\
  RHccI.ip o = None /\ RHccI.ic o = ic_ev l /\
  (forall i, RHccI.inst_at (RHccI.ig o) i = RHccI.recs_at (ic_ev l) i) /\
  HCCv1.Safe (one o [] rend [] wv rv).
Proof.
  destruct two_normal as (l & T & R & Nm).
  destruct (run_normal_safe cxh g cl2 origin2 l two_k two_s 1 rend T R Nm)
    as (o & wv & rv & E1 & E2 & E3 & E4 & E5 & Sf).
  exists l, o, wv, rv.
  split; [exact T|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  split; [exact E4|]. split; [exact E5|exact Sf].
Qed.
