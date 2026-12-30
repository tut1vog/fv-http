(** * IV1212, IV1213, IV1244 (file FrontReads): what nginx reads of whole requests,
      whoever wrote them

    [NgxReadsAs] and [PartRead] say this of the origin, whose run is one of
    [NgxOrigin].  The same reader is in the proxy.  Here it is said of any
    state that reads as the model of the IV line does ([PairPlace.Seen]), and
    so of both.

    [os] are whole texts of the requests [qs], one behind the other, and the
    server has received a front part of them:

    - [span_in] (IV1212): the octets that it took for its request [i] are in
      the text of number [i] and begin where that begins; if it read the
      request to its end, they are all of it;
    - [life_has], [hand_has] (IV1213): the fields that it holds are those of
      the request [i] ([NgxHF.Corresponds]), also while the body arrives; so
      the method that it answers by is the one of that request.

    No premise is on the reader: not that it agrees with anybody, nor that it
    does not refuse, and there is no bound on the count of a body
    ([BodyCount]).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans NgxOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree PartRead PairFacts.
From IVPair Require BodyCount.
From IVPair Require Import PairPlace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation got := IVNgxCaller.got.
Module NE := DMNginx.NgxEnds.
Module D := DMNginx.NgxSide.

(** A request that was handed over is read by its length, and no body is
    read as chunked. *)
Definition Phases (s : D.st) : Prop := forall o, D.s_cur s = Some o -> (match c_ph (D.o_c o) with PChunk _ => False | PLen _ => D.o_hand o = true | _ => True end) /\ (D.o_hand o = true -> D.by_length (D.o_c o)).
Lemma phases_side cd s s' : D.side cd s s' -> Phases s -> Phases s'.
Proof.
  intros S IH o1 E1. destruct S; cbn [D.s_cur] in *; try discriminate E1; try (injection E1 as <-); cbn [D.o_c D.o_hand] in *; try exact (IH _ eq_refl); try exact (IH _ E1).
  - destruct (NE.starts_line _ _ _ _ H) as (c & ->). split; [exact Logic.I|discriminate].
  - specialize (IH _ eq_refl). cbn [D.o_c D.o_hand] in IH. split; [|discriminate]. destruct IH as (IH & _). destruct H; cbn [c_ph] in *; try exact Logic.I; try contradiction; try discriminate IH. exfalso. exact (H0 _ _ eq_refl).
  - split; [|intros _; assumption]. unfold D.by_length in *. match goal with |- match c_ph ?x with _ => _ end => destruct (c_ph x) end; try contradiction; auto.
  - split; [|intros _; assumption]. unfold D.by_length in *. match goal with |- match c_ph ?x with _ => _ end => destruct (c_ph x) end; try contradiction; auto.
Qed.
Lemma phases_moves cd s s' : XL.moves cd s s' -> Phases s -> Phases s'.
Proof.
  intros [S|h b u A|x u A] IH; [exact (phases_side _ _ _ S IH)|destruct A|destruct A]; intros o1 E1; cbn [D.s_cur] in E1; injection E1 as <-; exact (IH _ eq_refl).
Qed.
Lemma phases_proxy cd host p : NgxProxy.prun cd host p -> Phases (NgxProxy.p_n p).
Proof. induction 1 as [|p p' _ IH S]; [intros o E; discriminate E|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (phases_moves _ _ _ M IH)]. Qed.
(** Nothing is refused, and nothing is read as chunked. *)
Definition Reads_len (s : D.st) : Prop := forall o, D.s_cur s = Some o -> D.o_left o = true -> scan (D.o_c o) <> None /\ match c_ph (D.o_c o) with PChunk _ => False | _ => True end.
Lemma reads_len s : Phases s -> ~ NE.Broken s -> Reads_len s.
Proof.
  intros Ph N o E L. destruct (Ph _ E) as (P1 & _). unfold scan.
  destruct (c_ph (D.o_c o)) as [| | | | |c0|c0|e] eqn:P; try contradiction; try (split; [discriminate|exact Logic.I]).
  destruct e; try (split; [discriminate|exact Logic.I]); exfalso; apply N; exists o; do 2 (split; [assumption|]); eexists; (split; [exact P|discriminate]).
Qed.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Seen := (Seen V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation cdx := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Variables (s : D.st) (z : list Z).
Hypotheses (Sn : Seen s) (Ew : enc (concat os) = D.s_got s ++ z).

Theorem seen_place n l : nth_error (D.s_lives s) n = Some l -> n < len os /\ (first_of cdx l, end_of cdx l) = place os n /\ snd (place os n) <= len (D.s_got s).
Proof.
  intros El. destruct (whole_at V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf s n l Sn El) as (_ & _ & K & r & q & Eb & _). destruct Sn as (x & t & X & N & A). destruct (live_of _ _ _ _ _ N A El) as (l0 & El0 & ->).
  pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as Fr.
  split; [|split].
  - pose proof (lives_few on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z Fr Gx) as L. assert (n < len (j_lives (i_j (x_i x)))) by (apply nth_error_Some; unfold x_j in El0; congruence). lia.
  - rewrite <- (life_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z Fr Gx n l0 El0).
    unfold first_of, end_of, HccEarlyRun.life_at, NgxFacts.shift, NgxOctets.base. cbn [ml D.l_beg D.l_tb D.l_end ocd D.cd_mem] in *. rewrite Eb. cbn [start_in c_ph got CL.c_w scan NgxFacts.starts_at CL.c_d CL.c_pos].
    change (NgxCorr.D.cd_mem cdx) with K0. unfold D.stands, stands. f_equal; f_equal; lia.
  - rewrite <- (al_got _ _ A), (nr_got _ _ N). exact (life_got on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z Fr Gx n l0 El0).
Qed.
Theorem life_has n l : nth_error (D.s_lives s) n = Some l -> exists a d, nth_error qs n = Some a /\ Held (D.l_end l) d /\ NgxHF.Corresponds a d.
Proof.
  intros El. destruct (seen_place n l El) as (Ln & _). rewrite (Forall2_length Os) in Ln. destruct (nth_some qs n Ln) as (a & Ea). destruct Sn as (x & t & X & N & A). destruct (live_of _ _ _ _ _ N A El) as (l0 & El0 & ->).
  destruct (life_holds on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) (got_of os s z Ew x t N A) n l0 a El0 Ea) as (d & H & Co). exists a, d. auto.
Qed.
Theorem seen_half b e : Reads_len s -> half s = Some (b, e) -> let n := len (D.s_lives s) in n < len os /\ b = fst (place os n) /\ b < e /\ e <= snd (place os n) /\ e <= len (D.s_got s).
Proof.
  intros Go Es. destruct Sn as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N) in C1. unfold x_j in C1. assert (Lg : j_got (i_j (x_i x)) = D.s_got s) by (rewrite <- (al_got _ _ A), (nr_got _ _ N); reflexivity).
  assert (Ll : len (D.s_lives s) = len (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
  assert (Q : NgxPartial.ngx_ip (i_j (x_i x)) = half s /\ BodyCount.Goes (i_j (x_i x))).
  { unfold NgxPartial.ngx_ip, BodyCount.Goes, half, Reads_len, NgxPartial.taken, NgxPartial.given, taken in *. rewrite Lg. destruct (j_cur (i_j (x_i x))) as [o0|], (D.s_cur s) as [o|]; try discriminate C1; [|split; [reflexivity|discriminate]].
    cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8. rewrite Q1, Q3, Q6. split; [reflexivity|]. intros o1 [= <-]. rewrite Q1, Q3. exact (Go o eq_refl). }
  destruct Q as (Q & Gi). rewrite <- Q in Es. rewrite Ll, <- Lg. exact (BodyCount.ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z (b, e) El Gx Gi Es).
Qed.
Theorem hand_all o : Phases s -> D.s_cur s = Some o -> D.o_hand o = true ->
  exists a s2 d, nth_error qs (D.now s) = Some a /\ Held s2 d /\ NgxHF.Corresponds a d /\ c_rq s2 = c_rq (D.o_c o) /\ c_ls s2 = c_ls (D.o_c o).
Proof.
  intros Ph Eo Ho. pose proof Sn as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. unfold x_j in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 _ _ _.
  assert (Ll : len (D.s_lives s) = len (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
  unfold D.now. rewrite Eo. destruct (D.o_left o) eqn:Lo.
  - destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). rewrite E0 in Cu. destruct Cu as (o' & Eo' & B1 & B2 & B3 & _).
    rewrite <- Gt in Gx. destruct (BodyCount.hand_klog on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i' E' z o' L Gx) as (a & s2 & d & Ea & H & Co & G1 & G2); [|exact Eo'|congruence|congruence|].
    + intros o1 X1 _. rewrite Eo' in X1. injection X1 as <-. rewrite B1, Q1. pose proof (proj2 (Ph _ Eo) Ho) as By. unfold D.by_length in By. unfold scan.
      destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I].
    + exists a, s2, d. rewrite Ll, <- Ls. split; [exact Ea|]. split; [exact H|]. split; [exact Co|]. rewrite G1, G2, B1, Q1. auto.
  - destruct (elog_done Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ _ El E0 ltac:(congruence)) as (_ & ls & l & E1 & E2). rewrite Ll, E1, length_app, Nat.add_comm. cbn [length Nat.add pred].
    assert (Fw : len ls < len qs). { pose proof (lives_few on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z El Gx) as Fw. rewrite E1, length_app, (Forall2_length Os) in Fw. cbn [length] in Fw. lia. }
    destruct (nth_some qs (len ls) Fw) as (a & Ea). destruct (life_holds on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh _ _ z El Gx (len ls) l a) as (d & H & Co); [rewrite E1, nth_error_app2, Nat.sub_diag by lia; reflexivity|exact Ea|].
    exists a, (D.o_c o), d. rewrite E2, Q1 in H. auto.
Qed.
Corollary hand_has o : Phases s -> D.s_cur s = Some o -> D.o_hand o = true ->
  exists a s2 d, nth_error qs (D.now s) = Some a /\ Held s2 d /\ NgxHF.Corresponds a d /\ c_rq s2 = c_rq (D.o_c o).
Proof. intros Ph Eo Ho. destruct (hand_all o Ph Eo Ho) as (a & s2 & d & Ea & H & Co & Q & _). eauto 7. Qed.
End OF.

(** ** Of an origin (IV1244)

    [NgxReadsAs.origin_hand] with no bound on the count.  Nothing here uses
    it: the origin of DELTA has the bound in its own steps
    ([RespAgree.sized_step]).  It says that this bound is not needed to know
    which request the origin has. *)
Lemma phases_origin cd s : NgxOrigin.origin_run cd s -> Phases s.
Proof.
  induction 1 as [|s s' _ IH S]; [intros o E; discriminate E|]. destruct S as [S|h b m r A _ _ _]; [exact (phases_side _ _ _ S IH)|]. destruct A; intros o1 E1; cbn [D.s_cur] in E1; injection E1 as <-; exact (IH _ eq_refl).
Qed.
Theorem origin_hand_len cd s os qs z o : Contracts cd -> NgxOrigin.origin_run cd s -> Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs -> NgxHF.Short (concat os) -> enc (concat os) = D.s_got s ++ z ->
  D.s_cur s = Some o -> D.o_hand o = true -> exists a s2 d, nth_error qs (D.now s) = Some a /\ Held s2 d /\ NgxHF.Corresponds a d /\ c_rq s2 = c_rq (D.o_c o) /\ c_ls s2 = c_ls (D.o_c o).
Proof.
  intros [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf] R Os Sh Ew Eo Ho.
  exact (hand_all on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh s z (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) Ew o (phases_origin _ _ R) Eo Ho).
Qed.

(** ** Of the proxy *)
Section PROXY.
Variables (cd : D.code) (host : list Z) (p : NgxProxy.pst) (os : list bytes) (qs : list request) (z : list Z).
Hypotheses (Ct : Contracts cd) (R : NgxProxy.prun cd host p) (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Hypotheses (Ew : D.octz (concat os) = D.s_got (NgxProxy.p_n p) ++ z).
Local Abbreviation n := (NgxProxy.p_n p).
Lemma place_ends i u : nth_error os i = Some u -> place os i = (len (concat (firstn i os)), len (concat (firstn i os)) + len u).
Proof. intros E. unfold place. rewrite !xlen_concat, (NgxFacts.firstn_snoc _ _ _ E), concat_app, length_app. cbn. rewrite app_nil_r. reflexivity. Qed.
(** IV1212 *)
Theorem span_in i a e g fin : req_at cd n i = Some (a, e, g, fin) -> exists u, nth_error os i = Some u /\ a = len (concat (firstn i os)) /\ a < e /\ e <= a + len u /\ e <= len (D.s_got n) /\ fin = true /\ (g = Complete -> e = a + len u).
Proof.
  intros G. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (Sn : Seen V Call Disp PCall KR IR BR CR K0 Expects n) by exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)).
  unfold req_at in G. destruct (nth_error (D.s_lives n) i) as [l|] eqn:El.
  - rewrite (life_here V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ _ Sn El) in G. injection G as <- <- <- <-. destruct (seen_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh n z Sn Ew i l El) as (Ln & Pl & Lg). destruct (whole_at V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf n i l Sn El) as (_ & Lt & _).
    destruct (nth_some os i Ln) as (u & Eu). rewrite (place_ends i u Eu) in *. cbn [snd] in Lg. injection Pl as P1 P2. exists u. rewrite P1, P2 in *. repeat split; auto; lia.
  - destruct (Nat.eqb_spec i (len (D.s_lives n))) as [->|]; [|discriminate G]. destruct (half n) as [(b, e0)|] eqn:Hf; [|discriminate G]. injection G as <- <- <- <-.
    destruct (seen_half on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh n z Sn Ew b e0 (reads_len _ (phases_proxy _ _ _ R) (half_on _ _ _ Hf)) Hf) as (Ln & -> & Lt & Le & Lg).
    destruct (nth_some os _ Ln) as (u & Eu). rewrite (place_ends _ u Eu) in *. cbn [fst snd] in *. exists u. repeat split; auto. discriminate.
Qed.
(** IV1213 *)
Theorem life_method i l m : nth_error (D.s_lives n) i = Some l -> D.Meth (D.l_end l) m -> exists q, nth_error qs i = Some q /\ m = req_method q.
Proof.
  intros El Me. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (Sn : Seen V Call Disp PCall KR IR BR CR K0 Expects n) by exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)).
  destruct (life_has on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh n z Sn Ew i l El) as (q & d & Eq & H & Co). exists q. split; [exact Eq|]. rewrite <- (NgxHF.co_method _ _ Co). exact (NgxPlace.meth_one _ _ _ Me (NgxEarly.held_meth _ _ H)).
Qed.
(** A request that a handler has is one of the texts, and its method is held. *)
Lemma hand_any o : D.s_cur n = Some o -> D.o_hand o = true -> exists q, nth_error qs (D.now n) = Some q /\ D.Meth (D.o_c o) (req_method q).
Proof.
  intros Eo Ho. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (Sn : Seen V Call Disp PCall KR IR BR CR K0 Expects n) by exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)).
  destruct (hand_has on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh n z Sn Ew o (phases_proxy _ _ _ R) Eo Ho) as (q & s2 & d & Eq & H & Co & Rq). exists q. split; [exact Eq|]. rewrite <- (NgxHF.co_method _ _ Co).
  destruct (NgxEarly.held_meth _ _ H) as (l & Ln & Em). exists l. rewrite <- Rq. split; assumption.
Qed.
Theorem hand_method o m : D.s_cur n = Some o -> D.o_hand o = true -> D.Meth (D.o_c o) m -> exists q, nth_error qs (D.now n) = Some q /\ m = req_method q.
Proof.
  intros Eo Ho Me. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (Sn : Seen V Call Disp PCall KR IR BR CR K0 Expects n) by exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)).
  destruct (hand_has on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh n z Sn Ew o (phases_proxy _ _ _ R) Eo Ho) as (q & s2 & d & Eq & H & Co & Rq). exists q. split; [exact Eq|]. rewrite <- (NgxHF.co_method _ _ Co).
  apply (NgxPlace.meth_one s2); [|exact (NgxEarly.held_meth _ _ H)]. destruct Me as (l & Ln & Em). exists l. rewrite Rq. split; assumption.
Qed.
End PROXY.
