(** * FS83 and FS87 (file FactNgx): nginx in front of nginx, at any moment,
      against any execution of HF with the same octets

    The common domain (FS83).  On one side: every history of the client and
    the two programs of nginx ([ClientRun.whist]) whose last state is in
    [Domain_w], cut at any moment [M]; the connection is that of the client
    ([Down]) or that between the two ([Up 0]).  On the other: every execution
    of HTTP/1.1 of HF with the standard rule ([TRMade1.RRun]), in which the
    server gives no response to a request that it has not begun
    ([ServerIdled]) and gives no content to a HEAD ([H1]).  They are about the
    same connection if the octets are the same ([On_line]).  Nothing has to
    be over: a response may be written in part, or given up, and the client
    may wait.

    - [ngx_seen] (FS84 to FS86): then the facts are the same;
    - [ngx_states] (FS87): and so are the three states of SD 2.2;
    - [ngx_safe]: on this domain it is [Safe], on both sides, and so no
      execution of HF with these octets is anything else;
    - [ngx_there]: there is such an execution, if the texts keep the
      connection where it was used again ([PartText.Keeps_part]);
    - [ngx_case]: and a history for it, in which the client has the second
      response without its last octets.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRLinks TRNumber QAKeep QABound TRRelay.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead TRBook TRHop TRMade1 HSDInterp HSDH1 FSEnd FSCand FSCandState.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide PledgeSame OneConn OverConn OverText WholeConn OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld PartNgx.
From IVPair Require PairInst PartWhole WholeWit OverWit PartWit.
From DMJoint Require PairRun PairTwo.
From IVWhole Require Import FactRead FactSame FactConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module D := DMNginx.NgxSide.

(** ** What [PartRun] makes is such an execution *)
Lemma prefix_takes (t1 t2 : list xev) x : In x (takes t1) -> In x (takes (t1 ++ t2)).
Proof. unfold takes. rewrite flat_map_app. intros I. apply in_or_app. now left. Qed.
Lemma takes_all tk : forall i a x, In x (takes (take_all i a tk)) -> exists q, tk_entry x = Took q.
Proof. induction tk as [|[q u] tk IH]; intros i a x I; [destruct I|]. destruct I as [<-|I]; [now exists q|exact (IH _ _ _ I)]. Qed.
Lemma asks_none ql : forall i a, takes (ask_all i a ql) = [].
Proof. induction ql as [|[q u] ql IH]; intros i a; [reflexivity|]. exact (IH _ _). Qed.
Lemma calm_none e2 : Forall (fun e => calm e = true) e2 -> takes e2 = [].
Proof. induction 1 as [|e t C _ IH]; [reflexivity|]. unfold takes in *. cbn. rewrite IH. destruct e; try reflexivity; discriminate C. Qed.
Lemma all_took cc sc ql n ll v m sh e1 e2 b : XRun cc sc (e1 ++ e2) b -> Told_part ql n ll v m sh e1 e2 -> ServerIdled (e1 ++ e2).
Proof.
  intros X T k e N (j & gs & w & m0 & _ & L). set (t := e1 ++ e2) in *. rewrite <- (firstn_skipn k t) in X. destruct (xrun_split _ _ _ _ _ X) as (b0 & X0 & _).
  destruct (QAKeep.takes_num _ _ _ _ _ (proj2 (QARead.run_std _ _ _ _) X0)) as (Lg & _). rewrite <- (xrun_state _ _ _ _ X0), <- Lg, nth_error_map in L. destruct (nth_error (takes (firstn k t)) j) as [x|] eqn:Nx; [|discriminate L]. injection L as L.
  assert (I : In x (takes t)) by (rewrite <- (firstn_skipn k t); apply prefix_takes; exact (nth_error_In _ _ Nx)). destruct (tp_form _ _ _ _ _ _ _ _ T) as (E1 & Cm & _). unfold t, takes in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I].
  - rewrite E1 in I. unfold half_events in I. change (In x (takes (ask_all 0 0 ql ++ XsArrive (qtext ql) :: take_all 0 0 (firstn n ql)))) in I. unfold takes in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [fold (takes (ask_all 0 0 ql)) in I; rewrite asks_none in I; destruct I|]. cbn in I. destruct (takes_all _ _ _ _ I) as (q & Q). congruence.
  - fold (takes e2) in I. rewrite (calm_none _ Cm) in I. destruct I.
Qed.
Lemma said_group ql : forall ll v i l q, Said_ok ql ll v -> nth_error ll i = Some l -> nth_error ql i = Some q -> exists k, Group (req_method q) l k.
Proof.
  induction ql as [|q0 ql IH]; intros [|l0 ll] v i l q Ok N Q; try (destruct i; discriminate); try (destruct Ok; fail). destruct Ok as (k & G & Ok). destruct i as [|i]; [injection N as <-; injection Q as <-; eauto|]. destruct ll as [|l' ll]; [destruct i; discriminate N|]. exact (IH _ _ _ _ _ (proj2 (proj2 Ok)) N Q).
Qed.
Lemma qins_asked ql : forall i a, map qi_req (qins i a ql) = map (@fst request bytes) ql.
Proof. induction ql as [|[q u] ql IH]; intros i a; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma all_h1 cc sc ql n ll v m sh e1 e2 b : XRun cc sc (e1 ++ e2) b -> Said_ok (map (@fst request bytes) ql) ll v -> Told_part ql n ll v m sh e1 e2 -> H1 (e1 ++ e2).
Proof.
  intros X Ok T. assert (Gr : forall g q, In g (gens (e1 ++ e2)) -> nth_error (c_sent (fst (replay (e1 ++ e2)))) (ri_group g) = Some q -> req_method q = s_HEAD -> exists k, RspOctets rstrict s_HEAD (ri_text g) (ri_rsp g) k).
  { intros g q I N Hd. rewrite <- (xrun_state _ _ _ _ X), <- (proj1 (QAKeep.begun_num _ _ _ _ _ (proj2 (QARead.run_std _ _ _ _) X))), (tp_begun _ _ _ _ _ _ _ _ T), qins_asked in N.
    rewrite <- gives_gens, (tp_gives _ _ _ _ _ _ _ _ T), map_map in I. cbn in I. rewrite map_id in I. destruct (gins_in _ _ _ _ I) as (l & _ & Nl & J). rewrite Nat.sub_0_r in Nl. destruct (said_group _ _ _ _ _ _ Ok Nl N) as (k & G). rewrite Hd in G. exact (group_framed _ _ _ _ G J). }
  split; intros g q I N Hd; destruct (Gr _ _ I N Hd) as (k & U); [exact (head_octets_empty _ _ _ _ U)|exact (head_octets_wire _ _ _ _ U)].
Qed.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation srv u := (srv cd1 cd2 hostv h M u).
Variable u : conn.
Hypothesis Nu : Near u.
Variable qu : list (request * bytes).
Hypothesis As : asked_on cd1 cd2 hostv u (h M) qu.

(** The client of the connection has read [m] messages to their end. *)
Definition Read_whole (m : nat) : Prop := forall i, i < m <-> exists k a z f, G k (Got (Line u ToClient) i a z Complete f).
Record On_line (m : nat) (t : list rev1) (b : cconn * sconn) : Prop := mkOnLine {
  ol_sent : c_out (fst b) ++ c_left (fst b) = qtext qu;
  ol_wire : outs HFXOctets.ToClient (TRMade1.conn t) = D.s_wire (srv u);
  ol_read : kpos (fst b) = upto (D.s_resp (srv u)) m;
  ol_shut : In XsShut (TRMade1.conn t) <-> D.s_shut (srv u) = true }.

Lemma wire_first : D.s_wire (srv u) = firstn (len (D.s_wire (srv u))) (NgxFacts.texts (gave_on cd1 cd2 hostv u (h M))).
Proof.
  destruct (PairInst.dom_runs cd1 cd2 hostv Free [] (w_j (h M)) Do) as (R1 & R2).
  destruct Nu as [-> | ->]; cbn [PartNgx.srv gave_on]; [rewrite (DMNgxProxy.NgxProxyFacts.px_text _ _ _ R1)|rewrite (NgxOrigin.origin_text _ _ R2)]; now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
Qed.
Lemma now_u : forall k f, G k f -> (exists q, f = Written (Line u ToClient) q) \/ f = Shuts (Line u ToClient) -> G M f.
Proof.
  intros k f Q [(q & ->)| ->]; (split; [apply le_n|left]); [apply (wrote_now c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do)|apply (shut_now c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do)]; eauto.
Qed.
Lemma so_whole m : Read_whole m -> exists pa, Seen_so G u M qu (gave_on cd1 cd2 hostv u (h M)) (taken_n (srv u)) (len (D.s_wire (srv u))) m (D.s_shut (srv u)) pa.
Proof.
  intros Rw. destruct (near_so c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u qu Nu As) as (m0 & pa & So). exists pa. replace m with m0; [exact So|].
  assert (Iff : forall i, i < m0 <-> i < m).
  { intros i. rewrite (Rw i). split; [intros Li; exact (so_reads _ _ _ _ _ _ _ _ _ _ So _ Li)|]. intros (k & a & z & f & Q). exact (so_read _ _ _ _ _ _ _ _ _ _ So _ _ _ _ _ Q). }
  destruct (Nat.lt_trichotomy m0 m) as [Q|[Q|Q]]; [apply Iff in Q; lia|exact Q|apply Iff in Q; lia].
Qed.

Local Abbreviation Li := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Fi := (srv_firm c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u Nu).
Section RUN.
Variables (cc : ccfg) (sc : scfg) (m : nat) (t : list rev1) (b : cconn * sconn).
Local Abbreviation std := (QARead.std sc).
Hypotheses (Rw : Read_whole m) (R : RRun std cc sc t b) (Si : ServerIdled (TRMade1.conn t)) (Hh : H1 (TRMade1.conn t)) (Ol : On_line m t b) (Ot : Own_tags t) (Pl : Plain t).
Lemma ol_same : Same_line qu (gave_on cd1 cd2 hostv u (h M)) (len (D.s_wire (srv u))) m (D.s_shut (srv u)) t b.
Proof. destruct Ol as [A B C E]. split; [exact A|rewrite <- wire_first; exact B| |exact E]. rewrite C. destruct Nu as [-> | ->]; reflexivity. Qed.
(** FS84 to FS86 *)
Theorem ngx_seen : Seen22 std cc sc G u t /\ Read_fair G u t.
Proof.
  destruct (so_whole m Rw) as (pa & So). pose proof now_u as Nw. split; [eapply conn_seen|eapply conn_fair]; try exact Li; try exact Fi; try exact So; try exact ol_same; eassumption.
Qed.
(** FS87 *)
Theorem ngx_states : (A_viol G u <-> Viol std cc sc t) /\ (A_pending G u <-> Pending std cc sc t) /\ (A_safe G u <-> Safe std cc sc t).
Proof. destruct ngx_seen as (Q & Fr). exact (states_same _ _ _ _ _ _ (QABound.solid_std sc) b R Q Fr). Qed.
(** On this domain the account is safe at every moment: what the reader has
    to its end the server has given to its end ([li_got]).  So HF has it safe. *)
Theorem ngx_account : A_safe G u.
Proof.
  split; [exact (conn_right G u Li Fi)|]. intros (k & i & a & z & f & Gt & Lz & _ & _ & N & _). apply N. destruct (li_got G Li _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z0 & g0 & P & _ & _ & E0)]; [discriminate X0|]. destruct (E0 eq_refl) as (-> & <-). eauto.
Qed.
Theorem ngx_safe : Safe std cc sc t /\ ~ Viol std cc sc t /\ ~ Pending std cc sc t.
Proof. destruct ngx_states as (V & P & S). split; [apply S; exact ngx_account|]. rewrite <- V, <- P. destruct ngx_account as (A & B). split; [exact A|intros (_ & O); exact (B O)]. Qed.
End RUN.

(** FS83: there is one *)
Theorem ngx_there cc sc : c_persist cc = true -> k_persist sc = true -> k_lv sc = Must -> Keeps_part (k_proxy sc) qu (taken_n (srv u)) (gave_on cd1 cd2 hostv u (h M)) ->
  exists m t b, Read_whole m /\ RRun (QARead.std sc) cc sc t b /\ ServerIdled (TRMade1.conn t) /\ H1 (TRMade1.conn t) /\ On_line m t b /\ Own_tags t /\ Plain t.
Proof.
  intros Pc Pd Lv Ke. destruct (near_so c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u qu Nu As) as (m & pa & So). pose proof Li as L. pose proof Fi as Fm.
  destruct (texts_wire _ _ _ _ _ _ _ _ _ _ _ L Ke So) as (ll & v & Tw & P & Lw & At & Mo & _). destruct (part_spoken cc sc qu _ ll v m (D.s_shut (srv u)) Pc Pd Lv P) as (t1 & t2 & b & R & Sh & _ & Kp). destruct Sh as [T _ Md _ Us].
  exists m, (t1 ++ t2), b. assert (Ec : TRMade1.conn (t1 ++ t2) = TRMade1.conn t1 ++ TRMade1.conn t2) by apply TRMade1.conn_app.
  pose proof (proj1 (QARead.run_std cc sc _ _) (rrun_x _ _ _ _ _ R)) as X. rewrite Ec in X.
  split; [intros i; split; [intros Q; exact (so_reads _ _ _ _ _ _ _ _ _ _ So _ Q)|intros (k & a & z & f & Q); exact (so_read _ _ _ _ _ _ _ _ _ _ So _ _ _ _ _ Q)]|]. split; [exact R|]. rewrite Ec.
  split; [exact (all_took _ _ _ _ _ _ _ _ _ _ _ X T)|]. split; [exact (all_h1 _ _ _ _ _ _ _ _ _ _ _ X (proj2 (pt_said _ _ _ _ _ _ P)) T)|].
  assert (Ou : outs HFXOctets.ToClient (TRMade1.conn t1 ++ TRMade1.conn t2) = D.s_wire (srv u)) by (rewrite (tp_outs _ _ _ _ _ _ _ _ T), Tw, <- wire_first; reflexivity).
  assert (Wr : wrote_ (TRMade1.conn (t1 ++ t2)) = len (text_ ll v)) by (rewrite Ec; unfold wrote_; now rewrite (tp_outs _ _ _ _ _ _ _ _ T)).
  split; [|split].
  - split; rewrite ?Ec.
    + pose proof (mades_tile HFXOctets.ToServer _ _ _ _ X) as (_ & Tq). change (c_out (fst b) ++ c_left (fst b)) with (s_side HFXOctets.ToServer b ++ to_go HFXOctets.ToServer b). rewrite (outs_state HFXOctets.ToServer _ _ _ _ X), <- Tq.
      assert (Em : forall e, mades HFXOctets.ToServer e = map IReq (begun e)) by (intros e; unfold mades, begun; induction e as [|x e IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app).
      rewrite Em, (tp_begun _ _ _ _ _ _ _ _ T). clear. unfold HFXOctets.texts, qtext. rewrite map_map. f_equal. generalize 0 at 1 as i. generalize 0 as a. induction qu as [|[q w] l IH]; intros a i; [reflexivity|]. cbn. f_equal. apply IH.
    + exact Ou.
    + assert (Fa : read_far ll m = upto (gave_on cd1 cd2 hostv u (h M)) m) by (eapply far_is; eassumption). rewrite Kp, Fa. destruct Nu as [-> | ->]; reflexivity.
    + exact (tp_shut _ _ _ _ _ _ _ _ T).
  - split.
    + intros p k g O I Rg. rewrite Ec in I. rewrite <- gives_gens, (tp_gives _ _ _ _ _ _ _ _ T), map_map in I. cbn in I. rewrite map_id in I. assert (Lp : p < len (text_ ll v)) by (rewrite <- Wr, <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in O; congruence).
      destruct (proj2 (Md p (ri_group g)) (conj Lp (at_lab ll 0 0 g p I Rg))) as (k' & O' & Rt). unfold Octet in O, O'. rewrite O in O'. injection O' as <-. exact Rt.
    + intros p j. rewrite (Us p j). unfold Filed_as. rewrite Ec, (tp_files _ _ _ _ _ _ _ _ T). unfold src_. split.
      * intros (Lp & N). destruct (first_at ll 0 0 m p ltac:(unfold read_far in Lp; lia)) as (g & I & Rg). pose proof (at_lab ll 0 0 g p (proj1 (first_in _ _ _ _ _ I)) Rg) as N'. rewrite N in N'. injection N' as ->. exists (ri_at g), (stop g), (fin_of g), false. split; [exact (in_map filed _ _ I)|exact Rg].
      * intros (a & z & f & s & I & Rg). apply in_map_iff in I as (g & E0 & I). unfold filed in E0. injection E0 as <- <- <- _ _. destruct (first_in _ _ _ _ _ I) as (I0 & _ & Le). split; [unfold read_far; lia|exact (at_lab ll 0 0 g p I0 Rg)].
  - rewrite <- Ec in *. split; rewrite Ec.
    + split; intros x I; [rewrite (tp_gives _ _ _ _ _ _ _ _ T) in I|rewrite (tp_files _ _ _ _ _ _ _ _ T) in I]; apply in_map_iff in I as (g & <- & _); reflexivity.
    + intros g I _. rewrite <- gives_gens, (tp_gives _ _ _ _ _ _ _ _ T), map_map in I. cbn in I. rewrite map_id in I. exact (said_framed qu ll v (proj2 (pt_said _ _ _ _ _ _ P)) _ _ _ I).
Qed.
End HISTORY.
End WHOLE.

(** ** A history of the domain that is not over *)
Theorem ngx_case (ro : rrole) (lv : level) cc sc : c_persist cc = true -> k_persist sc = true -> k_lv sc = Must ->
  let c := WholeWit.cw ro lv in let cd1 := PairTwo.cdp in let cd2 := PairTwo.cdr in let hostv := PairRun.hostb in
  exists h M m t b, whist c cd1 cd2 hostv h M /\ Domain_w cd1 cd2 hostv (h M) /\
    (* the client has read a part of its second response, and not to its end *)
    (exists a z, a < z /\ Upto_w c cd1 cd2 hostv h M M (Got (Line Down ToClient) 1 a z SoFar true) /\ forall k i z' f, ~ Upto_w c cd1 cd2 hostv h M k (Got (Line Down ToClient) i a z' Complete f)) /\
    let qu := map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M))) in
    Read_whole c cd1 cd2 hostv h M Down m /\ RRun (QARead.std sc) cc sc t b /\ ServerIdled (TRMade1.conn t) /\ H1 (TRMade1.conn t) /\ On_line cd1 cd2 hostv h M Down qu m t b /\ Own_tags t /\ Plain t /\
    Seen22 (QARead.std sc) cc sc (Upto_w c cd1 cd2 hostv h M) Down t /\ Safe (QARead.std sc) cc sc t.
Proof.
  intros Pc Pd Lv c cd1 cd2 hostv. destruct (PartWit.two_part ro lv) as (h & M & H & Do & Et & Ek & Bo). exists h, M.
  destruct (PartWit.part_kept ro lv h M H Do Et Bo cc cc sc sc (conj Pc (conj Pd Lv)) (conj Pc (conj Pd Lv))) as (qu' & Ke). pose proof (PartWhole.ke_down _ _ _ _ _ _ _ _ _ _ Ke) as Kd.
  destruct (ngx_there c cd1 cd2 hostv PairTwo.cdp_contracts PairTwo.cdr_contracts OverWit.host_there PairTwo.cdr_expecting h M H Do Down (or_introl eq_refl) _ eq_refl cc sc Pc Pd Lv Kd) as (m & t & b & Rw & R & Si & Hh & Ol & Ot & Pl).
  exists m, t, b. split; [exact H|]. split; [exact Do|]. destruct (PartWit.has_part ro lv h M Et Ek) as (Hp & _). split.
  - exists PairTwo.n1, (PairTwo.n1 + 64). split; [lia|]. split; [exact Hp|]. exact (PartWit.none_whole ro lv h M H Do Et Ek).
  - split; [exact Rw|]. split; [exact R|]. split; [exact Si|]. split; [exact Hh|]. split; [exact Ol|]. split; [exact Ot|]. split; [exact Pl|]. split.
    + eapply ngx_seen; try eassumption; try reflexivity; first [exact PairTwo.cdp_contracts|exact PairTwo.cdr_contracts|exact OverWit.host_there|exact PairTwo.cdr_expecting|now left].
    + eapply ngx_safe; try eassumption; try reflexivity; first [exact PairTwo.cdp_contracts|exact PairTwo.cdr_contracts|exact OverWit.host_there|exact PairTwo.cdr_expecting|now left].
Qed.
