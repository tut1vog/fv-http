(** * DELTA35: where the origin decides that a request will end

    [ReqAgree] says where a request ends that the origin has read whole.  The
    origin knows the end earlier: when the head is read and a handler has the
    request, it holds how many octets of the body are to come
    ([NgxSide.to_come]).  Here this is compared with the message.

    - [hand_end]: while the body is arriving, the octets taken and those still
      expected are together the length of the message, whatever has arrived;
    - [decided_end]: in the joint executions, the end that the origin holds is
      the end of the proxy's request of that number.
    So from the moment of the handler on the decision does not change, and it
    is the place where the reading will be complete.  No axiom. *)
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
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section HALF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Lemma klog_end i E z0 o u : klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects i E -> enc (concat os) = j_got (i_j i) ++ z0 -> BodyCount.Fit os (i_j i) -> BodyCount.Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true ->
  nth_error os (length (j_lives (i_j i))) = Some u -> (Z.of_nat (NgxPartial.taken o) + D.to_come (o_req o))%Z = Z.of_nat (length u).
Proof.
  intros R Ew Ft Go Eo Lo Ho. set (n := length (j_lives (i_j i))) in *. intros Eu.
  destruct (os_at os qs Os n u Eu) as (a & c & Ea & U). pose proof (proj2 Ft o Eo Lo) as Su. fold n in Su. rewrite (from_cons os n u Eu) in Su.
  destruct (BodyCount.at_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i E z0 o R Ew Ft Eo Lo Go) as (K & R0 & q & d & t & a0 & Eb & Fq & G & Er & _ & Rl0 & Ea0 & Tk & _). fold n in Er. rewrite (from_cons os n u Eu) in Er. destruct (Go o Eo Lo) as (Sn & Ct).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv. pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as Sr. rewrite Eb in Sr.
  assert (Et : K ++ enc (u ++ concat (skipn (S n) os)) = got (c_ph (o_req o)) ++ z0) by (rewrite Er, G, <- !app_assoc; reflexivity).
  pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & (_ & Ib) & _). pose proof (srel_scan _ _ _ Rl0) as Sc0. rewrite Ea0 in Sc0. cbn [option_map] in Sc0.
  (* a run that ends accepted behind [pos] shows the length of the message *)
  assert (Fin : forall W pos out rq lh tr y z, Star (start_in K R0 q) (St (PEnd (EAcc W pos out)) rq lh tr) -> Q.rq_ch rq <> 1%Z \/ NgxHF.Short (u ++ y) -> K ++ enc (u ++ y) = W ++ z -> pos = (PL.blen K + Z.of_nat (length u))%Z).
  { intros W pos out rq lh tr y z Sx Sy Ey. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq Sx) as (t1 & St1 & Rl). pose proof (srel_got _ _ _ Rl) as Gt. cbn [c_ph got] in Gt. rewrite Gt, <- app_assoc in Ey. apply app_inv_head in Ey.
    assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (u ++ y)) t1) by (exists R0, q; split; [exact Fq|]; split; [exact St1|]; exists z; exact Ey).
    pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (srel_scan _ _ _ Rl) as Sc. unfold scan in Sc at 1. cbn [c_ph] in Pr, Sc. destruct (c_ph t1) as [| | | | | | |et] eqn:E1; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
    unfold scan in Sc. rewrite E1 in Sc. cbn [option_map] in Sc. injection Sc as Sc. assert (Lu : Z.of_nat (length u) = pos'); [|lia]. destruct Sy as [Sy|Sy]; [|exact (proj1 (whole_in on V Call Disp PCall KR CS u a c _ t1 W' pos' out' U Sy Rn E1))].
    refine (proj1 (BodyCount.whole_len on V Call Disp PCall KR CS u a c _ t1 W' pos' out' U _ Rn E1)). destruct (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & _ & Qc & _). rewrite Qc. exact Sy. }
  pose proof (BodyCount.begun_read on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i E z0 o R Ew Ft Go Eo Lo Ho) as Bg. unfold ngx_ip in Bg. rewrite Eo, Lo in Bg.
  assert (A0 : (0 < a0)%Z) by (rewrite Tk in Bg; destruct (Nat.eqb_spec (Z.to_nat a0) 0); [destruct (Bg eq_refl)|lia]). clear Bg.
  rewrite Tk, Z2Nat.id by lia. clear Tk. unfold scan in Sc0, Sn. destruct (o_req o) as [ph rq lh tr]. cbn [c_ph c_rq c_ls] in *. unfold D.to_come. cbn [c_ph]. destruct ph as [| | | | |c0| |e]; try contradiction.
  - destruct Li as (Li & R1). cbn [got] in Et. set (m := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z0))).
    assert (Lz : (PL.blen (BSC.l_w c0 ++ z0) = PL.blen K + Z.of_nat (length (u ++ concat (skipn (S n) os))))%Z) by (rewrite <- Et, blen_app; unfold PL.blen at 2, ReqLineStep.zs; rewrite length_map; reflexivity).
    destruct (body_out V Call Disp PCall KR c0 rq lh tr (z0 ++ enc (repeat x00 m)) Li R1) as (o1 & Sx).
    { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    pose proof (Fin _ _ _ _ _ _ (concat (skipn (S n) os) ++ repeat x00 m) [] (cstar_trans _ _ _ _ _ _ _ _ _ Sr Sx) (or_introl (BodyCount.at_len V Call Disp PCall KR K R0 q _ Fq Sr))) as X.
    injection Sc0 as Sc0. rewrite app_nil_r in X. assert (Y : K ++ enc (u ++ concat (skipn (S n) os) ++ repeat x00 m) = BSC.l_w c0 ++ z0 ++ enc (repeat x00 m)); [|specialize (X Y); lia].
    rewrite (app_assoc _ z0), <- Et. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
  - destruct e as [| | | | | | |W pos out|]; try congruence. pose proof (Fin _ _ _ _ _ _ (concat (skipn (S n) os)) z0 Sr (Su ltac:(do 3 eexists; reflexivity)) Et) as X. injection Sc0 as Sc0. lia.
Qed.
Theorem hand_end s z o u : O.origin_run (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> enc (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true ->
  nth_error os (length (D.s_lives s)) = Some u -> (Z.of_nat (taken o) + D.to_come (D.o_c o))%Z = Z.of_nat (length u).
Proof.
  intros R Ew Eo Lo Ho Eu. destruct (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fit_of os s x t N A (fitting_origin os _ _ R)) as Fx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. unfold x_j in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 _ _.
  assert (Ll : length (D.s_lives s) = length (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). pose proof Cu as Cu0. rewrite E0 in Cu. destruct Cu as (o' & Eo' & B1 & B2 & B3 & B4 & _). rewrite <- Gt in Gx.
  assert (Go : BodyCount.Goes (i_j i')).
  { intros o1 X1 _. rewrite Eo' in X1. injection X1 as <-. rewrite B1, Q1. pose proof (handed_length _ _ R o Eo Ho) as By. unfold D.by_length in By. unfold scan.
    destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I]. }
  pose proof (klog_end i' E' z o' u L Gx (BodyCount.fit_same os _ _ Ls Cu0 Fx) Go Eo' ltac:(congruence) ltac:(congruence) ltac:(rewrite Ls, <- Ll; exact Eu)) as Y. unfold NgxPartial.taken in Y. rewrite B4, B1, Q1, Q6 in Y. exact Y.
Qed.
End HALF.

(** In one state. *)
Theorem sent_end hostv cd2 p s o b e : Contracts cd2 -> Sends hostv p s -> O.origin_run cd2 s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s = Some (b, e) ->
  exists a, nth_error (asked p) (length (D.s_lives s)) = Some a /\ b = X.a_beg a /\ (0 <= D.to_come (D.o_c o))%Z /\ (Z.of_nat e + D.to_come (D.o_c o))%Z = Z.of_nat (X.a_beg a + length (X.a_text a)).
Proof.
  intros Ct2 Sn R2 Eo Lo Ho Hf. destruct (sent_handed _ _ _ _ _ Ct2 Sn R2 Eo Lo Ho) as (a & q & b0 & e0 & Ea & _ & Hf0 & I). rewrite Hf in Hf0. injection Hf0 as <- <-. destruct I as [Ib Ip _ _].
  destruct Sn as [(qs & Fq) _ (z & Ew) _]. pose proof (texts_read _ _ _ Fq) as Os.
  assert (Eu : nth_error (map X.a_text (asked p)) (length (D.s_lives s)) = Some (X.a_text a)) by (rewrite nth_error_map, Ea; reflexivity).
  assert (Y : (Z.of_nat (taken o) + D.to_come (D.o_c o))%Z = Z.of_nat (length (X.a_text a))).
  { destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (hand_end on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z o _ R2 Ew Eo Lo Ho Eu). }
  exists a. split; [exact Ea|]. split; [exact Ib|]. unfold half in Hf. rewrite Eo, Lo in Hf. destruct (taken o =? 0); [discriminate Hf|]. injection Hf as Hb He. lia.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
(** A handler of the origin has the request, of which the octets from [b] to
    [e] were taken: it holds that the message ends where it ends. *)
Theorem decided_end j o b e : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (jo_or j) = Some (b, e) ->
  exists a, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ b = X.a_beg a /\ (0 <= D.to_come (D.o_c o))%Z /\ (Z.of_nat e + D.to_come (D.o_c o))%Z = Z.of_nat (X.a_beg a + length (X.a_text a)).
Proof. intros (J & Rc). pose proof (sized_joined _ _ _ _ _ _ J) as Jj. exact (sent_end _ _ _ _ _ _ _ Ct2 (sends_of _ _ _ _ _ Ct1 Nh _ Jj Rc) (proj2 (roles_run _ _ _ _ _ _ Jj))). Qed.
End PAIR.

