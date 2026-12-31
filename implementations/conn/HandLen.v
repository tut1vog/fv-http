(** * DELTA-IV (B3): the length of the body that a handler of nginx has

    [BodyCount.hand_klog] and [RespAgree.origin_hand] say that a handler of
    the origin has the request that the proxy wrote, also while the body is
    still on its way.  Here is, for the same request, how long its body is:
    as long as the count in the request object ([hand_len]).  So where the
    head ends for the origin can be compared with where it ends for the
    proxy ([NgxHeads]).

    The proof is that of [hand_klog], with [body_source] at its end.  No
    axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMJoint Require RoleRun RespHead ChunkPass.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead.
From IVLife Require BodyCount.
From IVLife Require Import SentText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enc := ReqLineStep.zs.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Definition count (s : cst) : nat := Z.to_nat (Z.max 0 (Q.rq_cl (c_rq s))).
(** What an accepted request holds as its body is as long as its count. *)
Lemma accepted_count K R0 q s W pos out : Q.Fresh q -> Star (start_in K R0 q) s -> c_ph s = PEnd (EAcc W pos out) -> Q.rq_ch (c_rq s) <> 1%Z -> length out = count s.
Proof.
  intros Fq St Ac Ch. destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t1 & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & C1 & C2 & _). rewrite Ac in Pr.
  destruct (c_ph t1) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E1 E2 E3.
  destruct (body_source Q.conf_default V Call Disp PCall KR W' t1 _ _ _ ltac:(exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists []; rewrite Et, app_nil_r; reflexivity) Et) as (p0 & P0 & P1 & _ & B).
  rewrite C1, C2 in B. unfold bdec_of in B. apply Z.eqb_neq in Ch. rewrite Ch in B. unfold count. destruct (Q.rq_cl (c_rq s) <? 0)%Z eqn:N0; [apply Z.ltb_lt in N0|apply Z.ltb_ge in N0]; destruct B as (B & P2).
  - subst. replace (Z.max 0 (Q.rq_cl (c_rq s))) with 0%Z by lia. reflexivity.
  - assert (Lo : length out' = Z.to_nat (Q.rq_cl (c_rq s))) by (rewrite B; unfold PL.seg, PL.blen in *; rewrite length_firstn, length_skipn; lia). rewrite Z.max_r by lia. congruence.
Qed.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, Text o a c) os qs.
Lemma hand_len i E z0 o : klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects i E -> enc (concat os) = j_got (i_j i) ++ z0 -> BodyCount.Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> Q.rq_ch (c_rq (o_req o)) <> 1%Z ->
  exists a, nth_error qs (length (j_lives (i_j i))) = Some a /\ length (req_body a) = count (o_req o).
Proof.
  intros R Ew Go Eo Lo Ho Ch. set (n := length (j_lives (i_j i))) in *.
  assert (Ln : n < length os).
  { destruct (ngx_ip (i_j i)) as [sp|] eqn:Ip; [|destruct (BodyCount.begun_read on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i E z0 o R Ew Go Eo Lo Ho Ip)].
    exact (proj1 (BodyCount.reading_in on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i E z0 sp R Ew Go Ip)). }
  destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & Ea & U).
  destruct (BodyCount.at_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i E z0 o R Ew Eo Lo Go) as (K & R0 & q & d & t & a0 & Eb & Fq & G & Er & _). fold n in Er. rewrite (from_cons os n u Eu) in Er. destruct (Go o Eo Lo) as (Sn & Ct).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv. pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. rewrite Eb in St.
  assert (Et : K ++ enc (u ++ concat (skipn (S n) os)) = got (c_ph (o_req o)) ++ z0) by (rewrite Er, G, <- !app_assoc; reflexivity).
  pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & (_ & Ib) & _). unfold scan in Sn. exists a. split; [exact Ea|].
  assert (Fin : forall s2 W pos out rest z, Star (start_in K R0 q) s2 -> c_ph s2 = PEnd (EAcc W pos out) -> c_rq s2 = c_rq (o_req o) -> K ++ enc (u ++ rest) = got (c_ph s2) ++ z -> length (req_body a) = count (o_req o)).
  { intros s2 W pos out rest z Sr Es Eq Ew2. destruct (BodyCount.accepted_len on V Call Disp PCall KR CS K R0 q s2 u a c rest z U Fq Sr ltac:(do 3 eexists; exact Es) Ew2) as (d1 & H & Co).
    rewrite <- (NgxHF.co_body _ _ Co), (ChunkPass.held_out _ _ H _ _ _ Es). unfold D.zoct. rewrite length_map. rewrite (accepted_count K R0 q s2 W pos out Fq Sr Es ltac:(rewrite Eq; exact Ch)). unfold count. now rewrite Eq. }
  destruct (o_req o) as [ph rq lh tr]. cbn [c_ph c_rq c_ls] in *. destruct ph as [| | | | |c0| |e]; try contradiction.
  - destruct Li as (Li & R1). cbn [got] in Et. set (m := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z0))).
    destruct (body_out V Call Disp PCall KR c0 rq lh tr (z0 ++ enc (repeat x00 m)) Li R1) as (o1 & Sx).
    { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    eapply (Fin _ _ _ _ (concat (skipn (S n) os) ++ repeat x00 m) [] (cstar_trans _ _ _ _ _ _ _ _ _ St Sx) eq_refl eq_refl).
    cbn [c_ph got]. rewrite app_nil_r, (app_assoc _ z0), <- Et. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
  - destruct e as [| | | | | | |W pos out|]; try congruence. exact (Fin _ _ _ _ _ z0 St eq_refl eq_refl Et).
Qed.
End OF.
