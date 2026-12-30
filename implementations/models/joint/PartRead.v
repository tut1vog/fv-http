(** * DELTA27: what was read of a message that is not at its end

    [ReqAgree] and [RespAgree] speak of messages that the reader found whole.
    Here is the one that it is still reading, on the connection between the
    proxy and the origin, in both directions.

    - [part_response]: the proxy waits for the head of the response of number
      [n], or is in its body.  Then it stands in the octets of response [n] of
      the origin, which it began at the first one; the octets that it used are
      a front part of that response; and by its own count what is missing is
      what is missing;
    - [part_request]: the origin is reading its request of number [n].  Then
      this is request [n] of the proxy, begun at its first octet, and no octet
      behind it was taken;
    - [part_handed]: the same when a handler has the request already, without
      a condition on the state.

    [Goes_on] is a condition of [part_request]: the origin did not refuse the
    request, and does not read it as chunked.  [PartAll] says when
    it fails, and what holds then.  No axiom. *)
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
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** The proxy, in a response *)
Lemma tx_of p k : X.tx_on (X.p_tx p) = Some k -> exists x, X.p_tx p = Some x /\ X.tx_on (Some x) = Some k.
Proof. destruct (X.p_tx p) as [x|]; [eauto|discriminate]. Qed.
(** A response begins where the proxy had been; and a body that is being read
    has something to come. *)
Definition Began (u : X.uconn) : Prop := forall i r, nth_error (X.u_rd u) i = Some r -> X.r_beg r <= X.u_used u.
Lemma began_fin l e k : (forall i r, nth_error l i = Some r -> X.r_beg r <= k) -> forall i r, nth_error (X.fin_at l e) i = Some r -> X.r_beg r <= k.
Proof.
  intros H i r. destruct (XF.last_split l) as [->|(a & x & ->)]; [destruct i; discriminate|]. rewrite XF.fin_snoc. destruct (Nat.lt_ge_cases i (length a)) as [La|La].
  - rewrite nth_error_app1 by exact La. intros I. apply (H i). rewrite nth_error_app1 by exact La. exact I.
  - rewrite nth_error_app2 by exact La. destruct (i - length a) as [|n]; [|destruct n; discriminate]. intros [= <-]. cbn [X.r_beg]. apply (H (length a) x). rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Lemma began_snoc l x k k' : (forall i r, nth_error l i = Some r -> X.r_beg r <= k) -> k <= k' -> X.r_beg x <= k' -> forall i r, nth_error (l ++ [x]) i = Some r -> X.r_beg r <= k'.
Proof.
  intros H L Hx i r. destruct (Nat.lt_ge_cases i (length l)) as [La|La]; [rewrite nth_error_app1 by exact La; intros I; specialize (H i r I); lia|].
  rewrite nth_error_app2 by exact La. destruct (i - length l) as [|n]; [|destruct n; discriminate]. intros [= <-]. exact Hx.
Qed.
Lemma began_step cd host p p' : X.pstep cd host p p' -> (forall k u, nth_error (X.p_cs p) k = Some u -> Began u) -> forall k u, nth_error (X.p_cs p') k = Some u -> Began u.
Proof.
  intros S IH.
  assert (St : forall cs k u u', (forall k u, nth_error cs k = Some u -> Began u) -> nth_error cs k = Some u -> (Began u -> Began u') -> forall j v, nth_error (X.setn k u' cs) j = Some v -> Began v).
  { intros cs k u u' A E H j v F. destruct (XF.setn_find _ _ _ _ _ _ E F) as [(_ & ->)|(_ & G)]; [exact (H (A _ _ E))|exact (A _ _ G)]. }
  destruct S; cbn [X.p_cs] in *; try exact IH; try (eapply St; [exact IH|eassumption|]; intros U0; try exact U0).
  - intros k u E. destruct (Nat.lt_ge_cases k (length cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (IH _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (k - length cs) as [|n0]; [|destruct n0; discriminate E]. injection E as <-. intros [|i] r Q; discriminate Q.
  - unfold Began. cbn [X.reads X.u_rd X.u_used]. apply (began_snoc _ _ (X.u_used u)); [exact U0|lia|cbn; lia].
  - unfold Began. cbn [X.reads X.u_rd X.u_used]. apply (began_snoc _ _ (X.u_used u)); [exact U0|lia|cbn; lia].
  - unfold Began. cbn [X.reads X.u_rd X.u_used]. assert (U1 : forall i r, nth_error (X.u_rd u) i = Some r -> X.r_beg r <= X.u_used u + m) by (intros i r I; specialize (U0 i r I); lia). destruct (X.over f'); [apply began_fin|]; exact U1.
  - unfold Began. cbn [X.closed X.reads X.u_rd X.u_used]. rewrite Nat.add_0_r. apply began_fin. exact U0.
  - unfold Began. cbn [X.emptied X.reads X.u_rd X.u_used]. intros i r I. specialize (U0 i r I). lia.
Qed.
Lemma began_used cd host p : X.prun cd host p -> forall k u, nth_error (X.p_cs p) k = Some u -> Began u.
Proof. induction 1 as [|p p' _ IH S]; [intros [|k] u E; discriminate E|exact (began_step _ _ _ _ S IH)]. Qed.
Lemma open_step cd host p p' : X.pstep cd host p p' -> (forall x k f c cl, X.p_tx p = Some x -> X.t_ph x = X.TBody k f c cl -> X.over f = false) -> forall x k f c cl, X.p_tx p' = Some x -> X.t_ph x = X.TBody k f c cl -> X.over f = false.
Proof.
  intros S IH. intros x0 k0 f0 c0 cl0 E P. destruct S; cbn [X.p_tx] in *; try discriminate E; try (injection E as <-; cbn [X.t_ph] in P; try discriminate P; try exact (IH _ _ _ _ _ eq_refl P)); try exact (IH _ _ _ _ _ E P).
  - clearbody f. destruct (X.over f) eqn:O; [discriminate P|]. injection P as <- <- <- <-. exact O.
  - destruct (X.over f') eqn:O; [discriminate P|]. injection P as <- <- <- <-. exact O.
Qed.
Lemma body_open cd host p : X.prun cd host p -> forall x k f c cl, X.p_tx p = Some x -> X.t_ph x = X.TBody k f c cl -> X.over f = false.
Proof. induction 1 as [|p p' _ IH S]; [discriminate|exact (open_step _ _ _ _ S IH)]. Qed.
(** What the proxy knows of a response that it is in. *)
Record Reader (p : X.pst) : Prop := mkReader {
  rr_began : forall k u, nth_error (X.p_cs p) k = Some u -> Began u;
  rr_open : forall x k f c cl, X.p_tx p = Some x -> X.t_ph x = X.TBody k f c cl -> X.over f = false }.
Lemma cr_on_of p u x f c cl : XL.Runs p -> nth_error (X.p_cs p) 0 = Some u -> X.p_tx p = Some x -> X.t_ph x = X.TBody 0 f c cl -> exists l r, X.u_rd u = l ++ [r] /\ X.r_end r = None.
Proof.
  intros R E Et Ph. destruct (XL.cr_on _ _ _ (R _ _ E) _ Et) as (O1 & _); [rewrite Et; cbn; rewrite Ph; reflexivity|]. unfold XL.On in O1. rewrite Ph in O1. destruct O1 as (_ & _ & l & r & Q & _ & En & _). eauto.
Qed.
(** Octets [a] to [b] of the connection, if they lie in event [i]. *)
Lemma octets_in E i e a : nth_error E i = Some e -> upto E i <= a -> a <= upto E (S i) -> firstn (a - upto E i) (skipn (upto E i) (octz (texts E))) = firstn (a - upto E i) (octz (D.e_text e)).
Proof.
  intros Ee La Lb. rewrite (upto_next _ _ _ Ee) in Lb. rewrite (texts_at _ _ _ Ee), !RH.octz_app. assert (Lp : length (octz (texts (firstn i E))) = upto E i) by apply RH.octz_len. rewrite <- Lp. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
  rewrite firstn_app, (RH.octz_len (D.e_text e)). replace (a - length (octz (texts (firstn i E))) - length (D.e_text e)) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

(** ** The origin, in a request *)
(** The octets that the origin took for the request at hand, as places on the
    connection.  [None]: none was taken yet, or the request was read whole. *)
Definition taken (o : D.obj) : nat := match scan (D.o_beg o), scan (D.o_c o) with Some a0, Some a1 => Z.to_nat (a1 - a0) | _, _ => 0 end.
Definition half (s : D.st) : option (nat * nat) := match D.s_cur s with
  | Some o => if D.o_left o then if taken o =? 0 then None else
      let b := length (D.s_got s) - (length (got (c_ph (D.o_c o))) - match scan (D.o_beg o) with Some a0 => Z.to_nat a0 | None => 0 end) in Some (b, b + taken o) else None
  | None => None end.
Definition Goes_on (s : D.st) : Prop := forall o, D.s_cur s = Some o -> D.o_left o = true -> scan (D.o_c o) <> None /\ match c_ph (D.o_c o) with PChunk _ => False | _ => True end.
(** So it is unless the origin refused the request ([NgxEnds.Broken]). *)
Lemma goes_of s : Phases s -> ~ DMNginx.NgxEnds.Broken s -> Goes_on s.
Proof.
  intros Ph N o E L. destruct (Ph _ E) as (P1 & _). unfold scan.
  destruct (c_ph (D.o_c o)) as [| | | | |c0|c0|e] eqn:P; try contradiction; try (split; [discriminate|exact Logic.I]).
  destruct e; try (split; [discriminate|exact Logic.I]); exfalso; apply N; exists o; do 2 (split; [assumption|]); eexists; (split; [exact P|discriminate]).
Qed.
Section HALF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Theorem half_place s z : O.origin_run (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> enc (concat os) = D.s_got s ++ z -> Goes_on s ->
  (forall sp, half s = Some sp -> let n := length (D.s_lives s) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (D.s_got s)) /\
  (forall o, D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s <> None).
Proof.
  intros R Ew Go. destruct (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fit_of os s x t N A (fitting_origin os _ _ R)) as Fx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N) in C1. unfold x_j in C1. assert (Lg : j_got (i_j (x_i x)) = D.s_got s) by (rewrite <- (al_got _ _ A), (nr_got _ _ N); reflexivity).
  assert (Ll : length (D.s_lives s) = length (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
  assert (Q : NgxPartial.ngx_ip (i_j (x_i x)) = half s /\ BodyCount.Goes (i_j (x_i x))).
  { unfold NgxPartial.ngx_ip, BodyCount.Goes, half, Goes_on, NgxPartial.taken, NgxPartial.given, taken in *. rewrite Lg. destruct (j_cur (i_j (x_i x))) as [o0|], (D.s_cur s) as [o|]; try discriminate C1; [|split; [reflexivity|discriminate]].
    cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8. rewrite Q1, Q3, Q6. split; [reflexivity|]. intros o1 [= <-]. rewrite Q1, Q3. exact (Go o eq_refl). }
  destruct Q as (Q & Gi). split.
  - intros sp Es. rewrite <- Q in Es. rewrite Ll, <- Lg. exact (BodyCount.ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ _ z sp El Gx Fx Gi Es).
  - intros o Eo Lo Ho. rewrite <- Q. rewrite Eo in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8.
    destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). destruct (BodyCount.ip_same _ _ Gt Cu) as (Ip & Gj). pose proof Cu as Cu0. rewrite E0 in Cu. destruct Cu as (o' & Eo' & _ & A2 & A3 & _). rewrite <- Ip. rewrite <- Gt in Gx.
    exact (BodyCount.begun_read on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i' E' z o' L Gx (BodyCount.fit_same os _ _ Ls Cu0 Fx) (Gj Gi) Eo' ltac:(congruence) ltac:(congruence)).
Qed.
End HALF.

(** ** In one state *)
Section LINK.
Variable hostv : bytes.
(** Response [n] of the origin has been read from its first octet up to place
    [X.u_used u], and [X.u_used u] is not behind its end. *)
Record InResponse (u : X.uconn) (s : D.st) (n : nat) (e : D.out_ev) : Prop := mkInResponse {
  ir_event : nth_error (D.s_resp s) n = Some e;
  ir_place : upto (D.s_resp s) n <= X.u_used u /\ X.u_used u <= upto (D.s_resp s) (S n);
  ir_octets : let k := X.u_used u - upto (D.s_resp s) n in firstn k (skipn (upto (D.s_resp s) n) (X.u_got u)) = firstn k (octz (D.e_text e)) }.
Theorem linked_part p s u cs x : Linked hostv p s -> Reader p -> X.p_cs p = u :: cs -> X.p_tx p = Some x ->
  let n := length (X.u_rd u) in let E := D.s_resp s in match X.t_ph x with
  | X.THead 0 _ => length (X.u_att u) = S n /\ X.u_used u = upto E n /\ forall e, nth_error E n = Some e -> InResponse u s n e /\ exists y, octz (texts (skipn n E)) = X.there u ++ y
  | X.TBody 0 f _ _ => exists m r e k, n = S m /\ length (X.u_att u) = S m /\ nth_error (X.u_rd u) m = Some r /\ X.r_for r = m /\ X.r_beg r = upto E m /\ X.r_end r = None /\
      InResponse u s m e /\ Gave hostv p m e /\ f = X.FLen k /\ (0 < k)%Z /\ (Z.of_nat (X.u_used u) + k = Z.of_nat (upto E (S m)))%Z
  | _ => True end.
Proof.
  intros Lk Rr Ec Et n E. pose proof (linked_stages _ _ _ _ _ Lk Ec) as (T1 & T2 & T3 & T4). fold E in T3, T4. destruct Lk as [G Rd _ _ _ _ Ru _]. fold E in G, Rd.
  assert (E0 : nth_error (X.p_cs p) 0 = Some u) by (rewrite Ec; reflexivity). unfold Reading in Rd. rewrite Ec, Et in Rd. destruct Rd as [A P U]. unfold Place in P.
  assert (In1 : forall m e, nth_error E m = Some e -> upto E m <= X.u_used u -> X.u_used u <= upto E (S m) -> InResponse u s m e).
  { intros m e Ee L1 L2. split; [exact Ee|split; assumption|]. fold E. cbv zeta. rewrite <- (octets_in E m e _ Ee L1 L2). rewrite T4, skipn_app, firstn_app, length_skipn. replace (X.u_used u - upto E m - (length (X.u_got u) - upto E m)) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. }
  destruct (X.t_ph x) as [|k0 ca|k0 f c cl|k0 cl] eqn:Ph; try exact Logic.I; destruct k0 as [|k0]; try exact Logic.I; unfold X.tx_on in P; rewrite Ph in P.
  - destruct P as (P1 & P2). split; [exact P1|]. split; [exact P2|]. intros e Ee. split.
    + apply In1; [exact Ee|fold n in P2; lia|rewrite (upto_next _ _ _ Ee); fold n in P2; lia].
    + exists (skipn (length (X.u_got u)) (octz (texts E))). unfold X.there. fold n in P2. assert (Lp : length (octz (texts (firstn n E))) = X.u_used u) by (rewrite P2; apply RH.octz_len).
      assert (Q : skipn (X.u_used u) (octz (texts E)) = octz (texts (skipn n E))) by (rewrite <- (firstn_skipn n E) at 1; rewrite NgxFacts.texts_app, RH.octz_app, <- Lp, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
      rewrite <- Q. rewrite T4 at 1. rewrite skipn_app. replace (X.u_used u - length (X.u_got u)) with 0 by lia. reflexivity.
  - destruct P as (P1 & k & -> & K0 & P2). pose proof (rr_open _ Rr _ _ _ _ _ Et Ph) as Ov. cbn in Ov. apply Z.leb_gt in Ov.
    destruct (cr_on_of _ _ _ _ _ _ Ru E0 Et Ph) as (l & r & Q & En). fold n in P1, P2. assert (Qn : n = S (length l)) by (unfold n; rewrite Q, length_app; cbn; lia).
    assert (Er : nth_error (X.u_rd u) (length l) = Some r) by (rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct (A _ _ Er) as (B1 & B2 & _ & B4 & _). destruct (nth_error E (length l)) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
    exists (length l), r, e, k. rewrite <- Qn. split; [reflexivity|]. split; [exact P1|]. split; [exact Er|]. split; [exact B4|]. split; [exact B2|]. split; [exact En|]. split; [|split; [exact (G _ _ Ee)|split; [reflexivity|split; [lia|exact P2]]]].
    apply In1; [exact Ee|rewrite <- B2; exact (rr_began _ Rr _ _ E0 _ _ Er)|rewrite <- Qn; lia].
Qed.
(** Request [n] of the proxy, of which the origin took the octets from [b] to
    [e]. *)
Record InRequest (p : X.pst) (s : D.st) (a : X.att) (b e : nat) : Prop := mkInRequest {
  iq_begin : b = X.a_beg a; iq_place : b < e /\ e <= X.a_beg a + length (X.a_text a);
  iq_there : e <= length (D.s_got s) /\ length (D.s_got s) <= length (X.up_gives p);
  iq_octets : firstn (e - b) (skipn b (D.s_got s)) = firstn (e - b) (octz (X.a_text a)) }.
Theorem sent_part cd2 p s : Contracts cd2 -> Sends hostv p s -> O.origin_run cd2 s -> Goes_on s ->
  (forall b e, half s = Some (b, e) -> exists a q, nth_error (asked p) (length (D.s_lives s)) = Some a /\ MadeOf hostv p a q /\ InRequest p s a b e) /\
  (forall o, D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s <> None).
Proof.
  intros Ct2 Sn R2 Go. pose proof Sn as [(qs & Fq) Bgs (z & Ew) Lw]. pose proof (texts_read _ _ _ Fq) as Os.
  set (os := map X.a_text (asked p)) in *.
  assert (H : (forall sp, half s = Some sp -> let n := length (D.s_lives s) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (D.s_got s)) /\ (forall o, D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s <> None)).
  { destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (half_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z R2 Ew Go). }
  destruct H as (H & H2). split; [|exact H2]. intros b e Es. destruct (H _ Es) as (L & Pb & Lt & Pe & Lg). cbn [fst snd] in *. set (n := length (D.s_lives s)) in *.
  assert (Lo : length os = length (asked p)) by apply length_map. destruct (nth_error (asked p) n) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia]. destruct (sent_made _ _ _ _ _ Sn Ea) as (q & Mq). pose proof (Bgs _ _ Ea) as Bg. fold os in Bg. exists a, q. split; [reflexivity|]. split; [exact Mq|].
  assert (Eo : nth_error os n = Some (X.a_text a)) by (unfold os; rewrite nth_error_map, Ea; reflexivity).
  assert (En : snd (place os n) = X.a_beg a + length (X.a_text a)) by (rewrite Bg; unfold place; cbn [fst snd]; rewrite !xlen_concat, (NgxFacts.firstn_snoc _ _ _ Eo), concat_app, length_app; cbn; rewrite app_nil_r; reflexivity).
  split; [congruence|split; [exact Lt|lia]|split; [exact Lg|exact Lw]|].
  assert (Lb : b = length (enc (concat (firstn n os)))) by (rewrite Pb; unfold place; cbn [fst]; rewrite xlen_concat; unfold ReqLineStep.zs; rewrite length_map; reflexivity).
  assert (Sp : enc (concat os) = enc (concat (firstn n os)) ++ enc (X.a_text a) ++ enc (concat (skipn (S n) os))).
  { rewrite <- (firstn_skipn n os) at 1. rewrite concat_app. unfold ReqLineStep.zs. rewrite map_app. f_equal. rewrite <- map_app. f_equal. exact (from_cons os n _ Eo). }
  assert (Q : firstn (e - b) (skipn b (D.s_got s)) = firstn (e - b) (skipn b (D.s_got s ++ z))) by (rewrite skipn_app, firstn_app, length_skipn; replace (e - b - (length (D.s_got s) - b)) with 0 by lia; rewrite firstn_O, app_nil_r; reflexivity).
  rewrite Q, <- Ew, Sp. rewrite Lb at 2. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite firstn_app. replace (e - b - length (enc (X.a_text a))) with 0 by (unfold ReqLineStep.zs; rewrite length_map; lia). rewrite firstn_O, app_nil_r. reflexivity.
Qed.
Lemma handed_on cd2 s : O.origin_run cd2 s -> (forall o, D.s_cur s = Some o -> D.o_hand o = true) -> Goes_on s.
Proof.
  intros R H o Eo Lo. pose proof (handed_length _ _ R o Eo (H _ Eo)) as By. unfold D.by_length in By. unfold scan.
  destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I].
Qed.
(** A handler has the request, and its body is still arriving. *)
Theorem sent_handed cd2 p s o : Contracts cd2 -> Sends hostv p s -> O.origin_run cd2 s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true ->
  exists a q b e, nth_error (asked p) (length (D.s_lives s)) = Some a /\ MadeOf hostv p a q /\ half s = Some (b, e) /\ InRequest p s a b e.
Proof.
  intros Ct2 Sn R2 Eo Lo Ho.
  destruct (sent_part _ _ _ Ct2 Sn R2 (handed_on _ _ R2 (fun o1 E1 => eq_trans (f_equal D.o_hand (f_equal (fun x => match x with Some y => y | None => o1 end) (eq_trans (eq_sym E1) Eo))) Ho))) as (P & N). specialize (N o Eo Lo Ho).
  destruct (half s) as [(b, e)|]; [|congruence]. destruct (P b e eq_refl) as (a & q & Ea & Mq & I). exists a, q, b, e. auto.
Qed.
End LINK.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (X.nginx_proxy cd1 (zs hostv)) (O.nginx_origin cd2) Cl B).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).

Theorem part_response j u cs x : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.p_tx (jo_px j) = Some x ->
  let n := length (X.u_rd u) in let E := D.s_resp (jo_or j) in match X.t_ph x with
  | X.THead 0 _ => length (X.u_att u) = S n /\ X.u_used u = upto E n /\ forall e, nth_error E n = Some e -> InResponse u (jo_or j) n e /\ exists y, octz (texts (skipn n E)) = X.there u ++ y
  | X.TBody 0 f _ _ => exists m r e k, n = S m /\ length (X.u_att u) = S m /\ nth_error (X.u_rd u) m = Some r /\ X.r_for r = m /\ X.r_beg r = upto E m /\ X.r_end r = None /\
      InResponse u (jo_or j) m e /\ Gave hostv (jo_px j) m e /\ f = X.FLen k /\ (0 < k)%Z /\ (Z.of_nat (X.u_used u) + k = Z.of_nat (upto E (S m)))%Z
  | _ => True end.
Proof.
  intros Do. refine (linked_part _ _ _ _ _ _ (link _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) _). pose proof (px_of _ _ _ _ _ _ (proj1 Do)) as R1. split; [exact (began_used _ _ _ R1)|exact (body_open _ _ _ R1)].
Qed.
Theorem part_request j : Joined j -> Reach hostv (jo_px j) -> Goes_on (jo_or j) ->
  (forall b e, half (jo_or j) = Some (b, e) -> exists a q, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ MadeOf hostv (jo_px j) a q /\ InRequest (jo_px j) (jo_or j) a b e) /\
  (forall o, D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (jo_or j) <> None).
Proof. intros J Rc. exact (sent_part _ _ _ _ Ct2 (sends_of _ _ _ _ _ Ct1 Nh j J Rc) (proj2 (roles_run _ _ _ _ _ _ J))). Qed.
(** A handler has the request, and its body is still arriving. *)
Theorem part_handed j o : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true ->
  exists a q b e, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ MadeOf hostv (jo_px j) a q /\ half (jo_or j) = Some (b, e) /\ InRequest (jo_px j) (jo_or j) a b e.
Proof. intros (J & Rc). pose proof (sized_joined _ _ _ _ _ _ J) as Jj. exact (sent_handed _ _ _ _ _ Ct2 (sends_of _ _ _ _ _ Ct1 Nh _ Jj Rc) (proj2 (roles_run _ _ _ _ _ _ Jj))). Qed.
End PAIR.
