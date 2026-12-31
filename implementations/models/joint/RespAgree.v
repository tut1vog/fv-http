(** * DELTA17 to DELTA19: both nginx take the responses on the connection alike

    The same joint executions as in [ReqAgree], looked at in the other
    direction.

    - The writer (DELTA17), from the origin's own run and its requests:
      response [n] is the final one for its request [n], and its text is
      [resp_text] of a response for the method of that request ([Gave]);
    - the reader (DELTA18), from the proxy's own run: where it began to read
      a response, for which of its requests, and where it was at the end
      ([RdOk], [Place]);
    - [response_agree] (DELTA19): in every such execution, response [n] that
      the proxy read is response [n] that the origin gave: it begins at the
      same octet, is for the same request, and ends at the same octet if the
      proxy found it whole.  Then the origin has written all of it;
    - [response_head]: the head that the proxy finds is the head of that
      response.

    That the origin gives one final response for each request and in order,
    that no 100 comes, that the proxy finds the end where the text ends:
    these are proved.  What is assumed, besides the conditions of [ReqAgree]:
    - [Expecting]: a contract of the origin's code: it thinks of a 100 only
      if it holds a line "Expect".
    Of the numbers nothing is asked: that the length of a body can be held in
    an [off_t] is a rule of the origin ([NgxOrigin.counted], DELTA-O13-D), and
    where the body that the origin waits for ends is proved
    ([BodyCount.length_ends], DELTA-O13).
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint.
From IVLife Require NgxPlace NgxEarly.
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RH := DMJoint.RespHead.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** The bound and the contract *)
(** The bound on the length of a response is one of the origin itself
    ([NgxOrigin.counted], DELTA-O13-D).  These are two names for it. *)
Abbreviation sized_step := O.origin_step.
Abbreviation sized_origin := O.nginx_origin.
Definition n_expect : bytes := [x65; x78; x70; x65; x63; x74].
Definition Expecting (cd : D.code) : Prop := forall c, D.cd_expect cd c -> exists f, In f (c_ls c) /\ lower (ImplDecide.bs (fst f)) = n_expect.

(** ** Places of the responses *)
Definition upto (E : list D.out_ev) (i : nat) : nat := length (texts (firstn i E)).
Lemma upto_more E x i : i <= length E -> upto (E ++ x) i = upto E i.
Proof. intros L. unfold upto. rewrite firstn_app. replace (i - length E) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. Qed.
Lemma upto_next E i e : nth_error E i = Some e -> upto E (S i) = upto E i + length (D.e_text e).
Proof. intros H. unfold upto. rewrite (NgxFacts.firstn_snoc _ _ _ H), NgxFacts.texts_app, length_app. unfold NgxFacts.texts at 2. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma texts_at E i e : nth_error E i = Some e -> texts E = texts (firstn i E) ++ D.e_text e ++ texts (skipn (S i) E).
Proof.
  intros H. rewrite <- (firstn_skipn i E) at 1. rewrite NgxFacts.texts_app. f_equal. assert (Q : skipn i E = e :: skipn (S i) E).
  { clear - H. revert E H. induction i as [|i IH]; intros [|x E] H; try discriminate H; cbn in *; [congruence|exact (IH E H)]. }
  rewrite Q. unfold NgxFacts.texts. reflexivity.
Qed.

(** ** The writer *)
(** Response [i] of the origin, for request [i] of the proxy. *)
Definition Gave (hostv : bytes) (p : X.pst) (i : nat) (e : D.out_ev) : Prop :=
  D.e_no e = i /\ D.e_final e = true /\ D.e_upto e = D.Whole /\ exists a q r, nth_error (asked p) i = Some a /\ MadeOf hostv p a q /\ O.resp_ok r /\ (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z /\ D.e_text e = O.resp_text (req_method q) r.
Record Giving (hostv : bytes) (p : X.pst) (s : D.st) : Prop := mkGiving {
  gi_each : forall i e, nth_error (D.s_resp s) i = Some e -> Gave hostv p i e;
  gi_num : length (D.s_resp s) = match D.s_cur s with Some o => if D.o_sent o then S (D.now s) else D.now s | None => length (D.s_lives s) end;
  gi_held : XF.Held s }.
Lemma made_more hostv p p' a q : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> MadeOf hostv p a q -> MadeOf hostv p' a q.
Proof. intros M [(l & m & t & fs & lo & El & R) T]. split; [|exact T]. exists l, m, t, fs, lo. split; [exact (more_nth _ _ _ _ M El)|exact R]. Qed.
Lemma gave_more hostv p p' i e : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> More (asked p) (asked p') -> Gave hostv p i e -> Gave hostv p' i e.
Proof. intros M A (E1 & E2 & E3 & a & q & r & Ea & Mq & R). do 3 (split; [assumption|]). exists a, q, r. split; [exact (more_nth _ _ _ _ A Ea)|]. split; [exact (made_more _ _ _ _ _ M Mq)|exact R]. Qed.
Lemma asked_step cd host p p' : X.pstep cd host p p' -> More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) /\ More (asked p) (asked p').
Proof.
  intros S. destruct (XF.pstep_onward _ _ _ _ S) as (O1 & C & _). split; [exact (NgxFacts.on_lives _ _ O1)|]. unfold asked. destruct (X.p_cs p) as [|u cs] eqn:E; [eexists; reflexivity|].
  destruct (C 0 u) as (u' & E' & On); [first [reflexivity|exact (f_equal (fun l => nth_error l 0) E)]|]. destruct (X.p_cs p') as [|v cs']; [discriminate E'|]. injection E' as ->. exact (XF.uo_att _ _ On).
Qed.
Lemma reach_less hostv p p' : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> Reach hostv p' -> Reach hostv p.
Proof. intros (x & E1) D1. unfold Reach in *. rewrite E1 in D1. exact (proj1 (proj1 (Forall_app _ _ _) D1)). Qed.
(** The request that a handler of the origin has is the proxy's: no Expect. *)
Lemma no_expect hostv p a q d s f : MadeOf hostv p a q -> Held s d -> NgxHF.Corresponds q d -> In f (c_ls s) -> lower (ImplDecide.bs (fst f)) <> n_expect.
Proof.
  intros [(l & m & t & fs & lo & _ & _ & _ & _ & _ & Eq) _] (w & r & o & z & Ag & Ed) Co I Ef. cbv zeta in Eq. unfold Agrees in Ag. destruct (c_ph s) as [| | | | | | |[]]; try discriminate Ag; try contradiction; [destruct Ag as (? & _ & Ag); discriminate Ag|]. destruct Ag as (lo1 & _ & Er). injection Er as Er _ _.
  pose proof (NgxHF.co_fields _ _ Co) as F. rewrite Ed in F. unfold NgxHF.ngx_reads, NgxHF.ows_free, NgxHF.ngx_request in F. cbn [req_fields] in F. rewrite Er in F. cbn [ob_fields] in F.
  assert (J : In (NgxHF.trimmed (ImplDecide.bpair f)) (NgxHF.kept (req_fields q))) by (rewrite <- F; apply in_map, in_map, I). apply filter_In in J as (J & _). rewrite Eq in J. cbn [made req_fields] in J. apply in_map_iff in J as (f0 & J0 & J). apply (f_equal (fun x => lower (fst x))) in J0. cbn [NgxReq.tp NgxHF.trimmed ImplDecide.bpair fst] in J0. rewrite Ef in J0. unfold made_fs in J. destruct J as [J|J].
  - rewrite <- J in J0. discriminate J0.
  - apply in_app_or in J as [J|J].
    + destruct (of_len _ _); [|destruct J]. destruct J as [J|[]]. rewrite <- J in J0. discriminate J0.
    + apply filter_In in J as (_ & J). rewrite J0 in J. discriminate J.
Qed.

(** ** The reader *)
(** The record [r] of the proxy for the [i]th response that it read. *)
Definition RdOk (E : list D.out_ev) (i : nat) (r : X.rd) : Prop := i < length E /\ X.r_beg r = upto E i /\ X.r_fin r = true /\ X.r_for r = i /\ forall e, X.r_end r = Some e -> e = upto E (S i).
(** Where it is on the connection, by the phase of its transaction. *)
Definition Place (E : list D.out_ev) (u : X.uconn) (t : option X.tx) : Prop :=
  let n := length (X.u_rd u) in
  match X.tx_on t, t with
  | Some 0, Some x => match X.t_ph x with
      | X.THead _ _ => length (X.u_att u) = S n /\ X.u_used u = upto E n
      | X.TBody _ f _ _ => length (X.u_att u) = n /\ exists k, f = X.FLen k /\ (0 <= k)%Z /\ (Z.of_nat (X.u_used u) + k = Z.of_nat (upto E n))%Z
      | X.TDone _ _ => length (X.u_att u) = n /\ X.u_used u = upto E n
      | X.TWait => True end
  | _, _ => X.u_open u = true -> length (X.u_att u) = n /\ X.u_used u = upto E n end.
Record Reads (E : list D.out_ev) (u : X.uconn) (t : option X.tx) : Prop := mkReads {
  re_rds : forall i r, nth_error (X.u_rd u) i = Some r -> RdOk E i r; re_place : Place E u t; re_used : X.u_used u <= length (X.u_got u) }.
Definition Reading (E : list D.out_ev) (p : X.pst) : Prop := match X.p_cs p with [] => True | u :: _ => Reads E u (X.p_tx p) end.
Definition Fed (E : list D.out_ev) (p : X.pst) : Prop := match X.p_cs p with [] => True | u :: cs => (exists z, octz (texts E) = X.u_got u ++ z) /\ Forall (fun v => X.u_got v = []) cs end.
Lemma rds_few E l : (forall i r, nth_error l i = Some r -> RdOk E i r) -> length l <= length E.
Proof. intros H. destruct (Nat.le_gt_cases (length l) 0) as [|L]; [lia|]. destruct (nth_error l (pred (length l))) as [r|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (H _ _ Q) as (L1 & _). lia. Qed.
Lemma reading_more E x p : Reading E p -> Reading (E ++ x) p.
Proof.
  unfold Reading. destruct (X.p_cs p) as [|u cs]; [auto|]. intros [A P U]. pose proof (rds_few _ _ A) as L. split; [| |exact U].
  - intros i r Q. destruct (A i r Q) as (B1 & B2 & B3 & B4 & B5). split; [rewrite length_app; lia|]. rewrite !upto_more by lia. auto 6.
  - unfold Place in *. rewrite upto_more by exact L. exact P.
Qed.
Lemma there_nil u : X.u_got u = [] -> X.there u = [].
Proof. intros E. unfold X.there. rewrite E. apply skipn_nil. Qed.
Lemma head_nil : X.read_head [] = None. Proof. reflexivity. Qed.
(** The octets that the proxy has not used begin with the next response. *)
Lemma next_head E u z h n : octz (texts E) = X.u_got u ++ z -> X.u_used u <= length (X.u_got u) -> X.u_used u = upto E n -> X.read_head (X.there u) = Some h ->
  (forall i e, nth_error E i = Some e -> exists m r, O.resp_ok r /\ D.e_text e = O.resp_text m r) -> exists e, nth_error E n = Some e /\ forall m r, O.resp_ok r -> D.e_text e = O.resp_text m r -> h = RH.seen r.
Proof.
  intros Ez U Us H Al. destruct (nth_error E n) as [e|] eqn:En.
  - exists e. split; [reflexivity|]. intros m r Ok Tx. destruct (RH.head_more _ z _ H) as (H1 & _). assert (Q : X.there u ++ z = octz (D.e_text e) ++ octz (texts (skipn (S n) E))).
    { unfold X.there. replace (skipn (X.u_used u) (X.u_got u) ++ z) with (skipn (X.u_used u) (X.u_got u ++ z)) by (rewrite skipn_app; replace (X.u_used u - length (X.u_got u)) with 0 by lia; reflexivity).
      rewrite <- Ez, (texts_at _ _ _ En), (RH.octz_app (texts (firstn n E))). rewrite Us. unfold upto. rewrite <- (RH.octz_len (texts (firstn n E))), skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. apply RH.octz_app. }
    rewrite Q, Tx, (RH.head_read _ _ _ Ok) in H1. congruence.
  - exfalso. apply nth_error_None in En. unfold upto in Us. rewrite firstn_all2 in Us by exact En. apply (f_equal (@length Z)) in Ez. rewrite RH.octz_len, length_app in Ez. unfold X.there in H. rewrite skipn_all2 in H by lia. discriminate H.
Qed.
Lemma place_off E u t : X.tx_on t <> Some 0 -> Place E u t <-> (X.u_open u = true -> length (X.u_att u) = length (X.u_rd u) /\ X.u_used u = upto E (length (X.u_rd u))).
Proof. intros N. unfold Place. destruct (X.tx_on t) as [[|k]|]; [contradiction N; reflexivity|reflexivity|reflexivity]. Qed.
Definition Idle (E : list D.out_ev) (u : X.uconn) : Prop := X.u_open u = true -> length (X.u_att u) = length (X.u_rd u) /\ X.u_used u = upto E (length (X.u_rd u)).
Lemma place_was E u t : X.tx_on t <> Some 0 -> Place E u t -> Idle E u. Proof. intros N. exact (proj1 (place_off E u t N)). Qed.
Lemma place_idle E u t : X.tx_on t <> Some 0 -> Idle E u -> Place E u t. Proof. intros N. exact (proj2 (place_off E u t N)). Qed.
Lemma tx_none t : X.tx_on t = None -> forall k, X.tx_on t <> Some k. Proof. congruence. Qed.
(** A connection that is only closed, or gets octets. *)
Lemma reads_shut E u t t' : Reads E u t -> X.tx_on t' <> Some 0 -> Reads E (X.closed u) t'.
Proof. intros [A _ U] N. split; [exact A| |exact U]. apply (place_off _ _ _ N). discriminate. Qed.
Lemma reads_off E u t t' : Reads E u t -> X.tx_on t <> Some 0 -> X.tx_on t' <> Some 0 -> Reads E u t'.
Proof. intros [A P U] N N'. split; [exact A| |exact U]. apply (place_off _ _ _ N'). exact (proj1 (place_off _ _ _ N) P). Qed.
Lemma set_head (k : nat) (v u : X.uconn) cs : X.setn k v (u :: cs) = match k with 0 => v :: cs | S j => u :: X.setn j v cs end. Proof. destruct k; reflexivity. Qed.
Lemma ended_more E l r e : (forall i x, nth_error (l ++ [r]) i = Some x -> RdOk E i x) -> e = upto E (S (length l)) -> forall i x, nth_error (X.fin_at (l ++ [r]) e) i = Some x -> RdOk E i x.
Proof.
  intros H Q i x. rewrite XF.fin_snoc. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
  - rewrite nth_error_app1 by exact L. intros I. apply H. rewrite nth_error_app1 by exact L. exact I.
  - rewrite nth_error_app2 by exact L. destruct (i - length l) as [|n] eqn:Di; [|destruct n; discriminate]. intros [= <-]. assert (i = length l) as -> by lia. destruct (H (length l) r) as (B1 & B2 & B3 & B4 & B5); [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|].
    unfold RdOk. cbn [X.r_beg X.r_fin X.r_for X.r_end]. do 4 (split; [assumption|]). intros e0. destruct (X.r_end r) as [b|] eqn:Er; intros [= <-]; [exact (B5 _ eq_refl)|exact Q].
Qed.
Lemma fin_len l e : length (X.fin_at l e) = length l.
Proof. destruct (XF.last_split l) as [->|(a & x & ->)]; [reflexivity|]. rewrite XF.fin_snoc, !length_app. reflexivity. Qed.

(** Of a response that the proxy found whole, all octets were used. *)
Definition Used (u : X.uconn) : Prop := forall i r e, nth_error (X.u_rd u) i = Some r -> X.r_end r = Some e -> e <= X.u_used u.
Lemma used_fin l e k : (forall i r b, nth_error l i = Some r -> X.r_end r = Some b -> b <= k) -> e <= k -> forall i r b, nth_error (X.fin_at l e) i = Some r -> X.r_end r = Some b -> b <= k.
Proof.
  intros H L i r b. destruct (XF.last_split l) as [->|(a & x & ->)]; [destruct i; discriminate|]. rewrite XF.fin_snoc. destruct (Nat.lt_ge_cases i (length a)) as [La|La].
  - rewrite nth_error_app1 by exact La. intros I. apply (H i). rewrite nth_error_app1 by exact La. exact I.
  - rewrite nth_error_app2 by exact La. destruct (i - length a) as [|n]; [|destruct n; discriminate]. intros [= <-]. cbn [X.r_end]. destruct (X.r_end x) as [b0|] eqn:Q; intros [= <-]; [|exact L]. apply (H (length a) x); [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact Q].
Qed.
Lemma used_snoc l x k k' : (forall i r b, nth_error l i = Some r -> X.r_end r = Some b -> b <= k) -> k <= k' -> (forall b, X.r_end x = Some b -> b <= k') -> forall i r b, nth_error (l ++ [x]) i = Some r -> X.r_end r = Some b -> b <= k'.
Proof.
  intros H L Hx i r b. destruct (Nat.lt_ge_cases i (length l)) as [La|La]; [rewrite nth_error_app1 by exact La; intros I Q; specialize (H i r b I Q); lia|].
  rewrite nth_error_app2 by exact La. destruct (i - length l) as [|n]; [|destruct n; discriminate]. intros [= <-]. apply Hx.
Qed.
Lemma used_step cd host p p' : X.pstep cd host p p' -> (forall k u, nth_error (X.p_cs p) k = Some u -> Used u) -> forall k u, nth_error (X.p_cs p') k = Some u -> Used u.
Proof.
  intros S IH.
  assert (St : forall cs k u u', (forall k u, nth_error cs k = Some u -> Used u) -> nth_error cs k = Some u -> (Used u -> Used u') -> forall j v, nth_error (X.setn k u' cs) j = Some v -> Used v).
  { intros cs k u u' A E H j v F. destruct (XF.setn_find _ _ _ _ _ _ E F) as [(_ & ->)|(_ & G)]; [exact (H (A _ _ E))|exact (A _ _ G)]. }
  destruct S; cbn [X.p_cs] in *; try exact IH; try (eapply St; [exact IH|eassumption|]; intros U0; try exact U0).
  - intros k u E. destruct (Nat.lt_ge_cases k (length cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (IH _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (k - length cs) as [|n0]; [|destruct n0; discriminate E]. injection E as <-. intros [|i] r e Q; discriminate Q.
  - unfold Used. cbn [X.reads X.u_rd X.u_used]. apply (used_snoc _ _ (X.u_used u)); [exact U0|lia|]. cbn [X.r_end]. intros b [= <-]. lia.
  - unfold Used. cbn [X.reads X.u_rd X.u_used]. apply (used_snoc _ _ (X.u_used u)); [exact U0|lia|]. cbn [X.r_end]. destruct (X.over f); [|discriminate]. intros b Q. assert (b = X.u_used u + X.uh_len h) as -> by congruence. lia.
  - unfold Used. cbn [X.reads X.u_rd X.u_used]. assert (U1 : forall i r b, nth_error (X.u_rd u) i = Some r -> X.r_end r = Some b -> b <= X.u_used u + m) by (intros i r b I Q; specialize (U0 i r b I Q); lia). destruct (X.over f'); [apply used_fin; [exact U1|lia]|exact U1].
  - unfold Used. cbn [X.closed X.reads X.u_rd X.u_used]. rewrite Nat.add_0_r. apply used_fin; [exact U0|lia].
  - unfold Used. cbn [X.emptied X.reads X.u_rd X.u_used]. intros i r b I Q. specialize (U0 i r b I Q). lia.
Qed.
Lemma ended_used cd host p : X.prun cd host p -> forall k u, nth_error (X.p_cs p) k = Some u -> Used u.
Proof. induction 1 as [|p p' _ IH S]; [intros [|k] u E; discriminate E|exact (used_step _ _ _ _ S IH)]. Qed.

Section READER.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
(** What the reader needs of the state, and of what is given to it: of whose
    request a response is, only for the one that is to be read now.  So this
    can be said where requests of others are on the connection too. *)
Record Ready (E : list D.out_ev) (p : X.pst) : Prop := mkReady {
  rn_held : XF.Held (X.p_n p);
  rn_last : forall u cs x ca, X.p_cs p = u :: cs -> X.p_tx p = Some x -> X.t_ph x = X.THead 0 ca -> XF.Awaits (X.p_n p) (X.t_no x) /\ exists l a, X.u_att u = l ++ [a] /\ X.a_no a = X.t_no x;
  rn_fits : forall i e, nth_error E i = Some e -> exists m r, O.resp_ok r /\ D.e_text e = O.resp_text m r;
  rn_few : X.p_cs p <> [] -> length E <= length (asked p);
  rn_gave : forall u cs x ca e, X.p_cs p = u :: cs -> X.p_tx p = Some x -> X.t_ph x = X.THead 0 ca -> nth_error E (length (X.u_rd u)) = Some e -> Gave hostv p (length (X.u_rd u)) e }.
Lemma ready_of E p : XF.Inv host p -> (forall i e, nth_error E i = Some e -> Gave hostv p i e) -> Ready E p.
Proof.
  intros Iv G. split.
  - exact (XF.iv_held _ _ Iv).
  - intros u cs x ca Ec Et Ph. destruct (XF.iv_conn _ _ Iv 0 u) as ((l & a & k & (S1 & _) & B & _) & _); [rewrite Ec; reflexivity|]. rewrite Et in B. destruct (B _ eq_refl) as (_ & N & _); [unfold X.tx_on; rewrite Ph; reflexivity|]. split; [|eauto].
    destruct (XF.iv_tx _ _ Iv _ Et) as (_ & _ & _ & W). rewrite Ph in W. exact W.
  - intros i e Q. destruct (G i e Q) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx). eauto.
  - intros _. destruct (Nat.le_gt_cases (length E) (length (asked p))) as [L|L]; [exact L|]. destruct (nth_error E (length (asked p))) as [e|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (G _ _ Q) as (_ & _ & _ & a & _ & _ & Ea & _). apply (f_equal (fun x => x <> None)) in Ea. assert (length (asked p) < length (asked p)); [|lia]. apply nth_error_Some. rewrite Ea. discriminate.
  - intros u cs x ca e _ _ _. apply G.
Qed.
Lemma reading_ready E p p' : Ready E p -> X.pstep cd host p p' -> Fed E p -> Reading E p -> Reading E p'.
Proof.
  intros [Hl La Al Fw G] S F P.
  unfold Reading, Fed in *. destruct S; cbn [X.p_cs X.p_tx X.p_n] in *; try exact P.
  - (* PStart *) destruct cs as [|v cs]; [exact Logic.I|]. eapply reads_off; [exact P|discriminate|discriminate].
  - (* PConnect *) destruct cs as [|v cs]; cbn [app length].
    + split; [intros [|i] r Q; discriminate Q| |cbn; lia]. unfold Place. cbn. auto.
    + eapply reads_off; [exact P|discriminate|discriminate].
  - (* PReuse *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [|eapply reads_off; [exact P|discriminate|discriminate]]. injection H as <-. destruct P as [A P U]. split; [exact A| |exact U].
    apply place_was in P; [|discriminate]. destruct (P H0) as (P1 & P2). unfold Place. cbn [X.tx_on X.t_ph X.asks X.u_att X.u_rd X.u_used]. rewrite length_app, Nat.add_comm. cbn [length Nat.add]. auto.
  - (* PWrite *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k].
    + injection H0 as <-. destruct P as [A P U]. split; [exact A| |exact U]. unfold Place in *. cbn [X.tx_on X.t_ph X.u_att X.u_rd X.u_used X.u_open] in *. destruct ph; try discriminate H; injection H as ->; exact P.
    + destruct P as [A P U]. split; [exact A| |exact U]. assert (N : X.tx_on (Some (X.Tx no x p ph)) <> Some 0) by congruence. apply (place_was _ _ _ N) in P. apply place_idle; [|exact P]. cbn in N |- *. exact N.
  - (* PRecv *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [|exact P]. injection H0 as <-. destruct P as [A P U]. split; [exact A| |cbn [X.u_used X.u_got]; rewrite length_app; lia].
    unfold Place in *. cbn [X.u_att X.u_rd X.u_used X.u_open] in *. destruct t as [x|]; [|discriminate H]. rewrite H in *. exact P.
  - (* PHint *) exfalso. destruct cs as [|v cs]; [destruct k; discriminate|]. destruct F as ((z & F) & Fo). destruct k as [|k].
    + injection H as <-. destruct P as [A P U]. unfold Place in P. cbn [X.tx_on X.t_ph] in P. destruct P as (_ & P2). destruct (next_head _ _ _ _ _ F U P2 H0 Al) as (e & Ee & Hh). destruct (Al _ _ Ee) as (m & r & Ok & Tx). rewrite (Hh _ _ Ok Tx) in H1. cbn in H1. pose proof (O.ro_code _ Ok). lia.
    + rewrite Forall_forall in Fo. pose proof (Fo _ (nth_error_In cs k H)) as Z0. rewrite (there_nil _ Z0) in H0. discriminate H0.
  - (* PHead *) destruct cs as [|v cs]; [destruct k; discriminate|]. destruct F as ((z & F) & Fo). rewrite set_head. destruct k as [|k].
    2:{ exfalso. rewrite Forall_forall in Fo. pose proof (Fo _ (nth_error_In cs k H)) as Z0. rewrite (there_nil _ Z0) in H0. discriminate H0. }
    injection H as <-. destruct P as [A P U]. unfold Place in P. cbn [X.tx_on X.t_ph] in P. destruct P as (P1 & P2). destruct (next_head _ _ _ _ _ F U P2 H0 Al) as (e & Ee & Hh). destruct (G _ _ _ _ _ eq_refl eq_refl eq_refl Ee) as (_ & _ & _ & a & q & r & Ea & Mq & Ok & Bd & Tx). pose proof (Hh _ _ Ok Tx) as Eh. clear Hh. subst h.
    (* the method is that of the request to which this response belongs *)
    assert (Em : m = req_method q).
    { destruct (La _ _ _ _ eq_refl eq_refl eq_refl) as (Aw & l1 & a1 & S1 & N1). cbn [X.t_no] in N1. unfold asked in Ea. cbn [X.p_cs] in Ea. rewrite S1 in Ea, P1. rewrite length_app, Nat.add_comm in P1. cbn [length Nat.add] in P1. injection P1 as P1.
      rewrite nth_error_app2 in Ea by lia. replace (length (X.u_rd v) - length l1) with 0 in Ea by lia. injection Ea as <-. destruct Aw as (o1 & Eo1 & Lf & _ & Ho & Nw). cbn [X.p_n X.t_no] in *. rewrite Eo1 in H4. injection H4 as <-.
      destruct (Hl _ Eo1) as (_ & X1). destruct (X1 Ho Lf) as (l2 & lv & Es & Ec & _). cbn [X.p_n] in Es. unfold D.now in Nw. rewrite Eo1, Lf, Es, length_app, Nat.add_comm in Nw. cbn [length Nat.add pred] in Nw.
      destruct Mq as [(l' & m' & t & fs & lo & El & Ln & Lm & _ & _ & Eq) _]. cbn [X.p_n] in El. rewrite N1, <- Nw, Es, nth_error_app2, Nat.sub_diag in El by lia. injection El as <-. destruct H5 as (lo' & Ln' & ->). rewrite Ec in Ln. rewrite (shown_one _ _ _ Ln Ln'), Lm, zoct_zs. cbv zeta in Eq. rewrite Eq. reflexivity. }
    subst m. assert (Fr : f = X.FLen (RH.zlen (O.resp_body (req_method q) r))) by exact (RH.frame_len _ _ _ Ok Bd H3). clearbody f. subst f.
    pose proof (proj2 (RH.head_more _ [] _ H0)) as Lh. unfold X.there in Lh. rewrite length_skipn in Lh. change (X.uh_len (RH.seen r)) with (length (RH.resp_head r)) in *. pose proof (upto_next _ _ _ Ee) as Up. rewrite Tx, RH.resp_split, length_app in Up. pose proof (proj1 (nth_error_Some E (length (X.u_rd v))) ltac:(congruence)) as Le.
    set (hl := length (RH.resp_head r)) in *. clearbody hl. unfold X.over in *. unfold RH.zlen in *. split; cbn [X.reads X.u_rd X.u_used X.u_got].
    + intros i r0 I. destruct (Nat.lt_ge_cases i (length (X.u_rd v))) as [L|L]; [rewrite nth_error_app1 in I by exact L; exact (A _ _ I)|]. rewrite nth_error_app2 in I by exact L. destruct (i - length (X.u_rd v)) as [|n1] eqn:Di; [|destruct n1; discriminate I]. injection I as <-.
      assert (i = length (X.u_rd v)) as -> by lia. unfold RdOk. cbn [X.r_beg X.r_fin X.r_for X.r_end]. split; [exact Le|]. split; [exact P2|]. split; [reflexivity|]. split; [rewrite P1; reflexivity|]. intros e0. destruct (Z.leb_spec (Z.of_nat (length (O.resp_body (req_method q) r))) 0); [|discriminate]. intros [= <-]. lia.
    + unfold Place. cbn [X.reads X.u_att X.u_rd X.u_used]. rewrite length_app, (Nat.add_comm (length (X.u_rd v))). cbn [length Nat.add]. destruct (Z.leb_spec (Z.of_nat (length (O.resp_body (req_method q) r))) 0); cbn [X.tx_on X.t_ph]; (split; [exact P1|]); [lia|]. eexists. split; [reflexivity|]. lia.
    + lia.
  - (* PData *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k].
    2:{ eapply reads_off; [exact P|discriminate|]. destruct (X.over f'); discriminate. }
    injection H as <-. destruct P as [A P U]. unfold Place in P. cbn [X.tx_on X.t_ph] in P. destruct P as (P1 & n0 & -> & P0 & P2). inversion H0 as [n1 x0 y0 Nx Lx Q1 Q2 Q3 Q4 Q5| | | |]; subst. apply (f_equal (@length Z)) in Q2. unfold X.there in Q2. rewrite length_app, length_skipn in Q2.
    unfold X.over in *. set (o := (n0 - Z.of_nat (length x0) <=? 0)%Z) in *. assert (Eo : o = true -> X.u_used v + length x0 = upto E (length (X.u_rd v))) by (unfold o; intros Q; apply Z.leb_le in Q; lia).
    assert (Ln : length (if o then X.fin_at (X.u_rd v) (X.u_used v + length x0) else X.u_rd v) = length (X.u_rd v)) by (destruct o; [apply fin_len|reflexivity]). split; cbn [X.reads X.u_rd X.u_used X.u_got].
    + destruct o; [|exact A]. destruct (XF.last_split (X.u_rd v)) as [Q|(l1 & r1 & Q)]; rewrite Q in *; [intros [|i] r I; discriminate I|]. apply ended_more; [exact A|]. rewrite Eo by reflexivity. rewrite length_app, Nat.add_comm. reflexivity.
    + unfold Place. cbn [X.reads X.u_att X.u_rd X.u_used]. rewrite Ln. destruct o; cbn [X.tx_on X.t_ph]; (split; [exact P1|]); [exact (Eo eq_refl)|]. eexists. split; [reflexivity|]. lia.
    + lia.
  - (* PEof *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [|eapply reads_off; [exact P|discriminate|discriminate]].
    destruct P as [_ P _]. unfold Place in P. cbn [X.tx_on X.t_ph] in P. destruct P as (_ & n0 & Q & _). discriminate Q.
  - (* PCut *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [injection H as <-; eapply reads_shut; [exact P|discriminate]|eapply reads_off; [exact P|discriminate|discriminate]].
  - (* PKeep *) destruct cs as [|v cs]; [exact Logic.I|]. destruct k as [|k]; [|eapply reads_off; [exact P|discriminate|discriminate]]. destruct P as [A P U]. split; [exact A| |exact U]. apply place_idle; [discriminate|]. intros _. exact P.
  - (* PLeave: all that the origin gave was read, so nothing is dropped *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [|eapply reads_off; [exact P|discriminate|discriminate]]. injection H as <-.
    destruct P as [A P U]. unfold Place in P. cbn [X.tx_on X.t_ph] in P. destruct P as (P1 & P2). destruct F as ((z & F) & _). assert (Le : length E <= length (X.u_rd v)) by (specialize (Fw ltac:(discriminate)); unfold asked in Fw; cbn [X.p_cs] in Fw; lia).
    assert (Nt : X.there v = []). { unfold X.there. apply skipn_all2. rewrite P2. unfold upto. rewrite firstn_all2 by exact Le. apply (f_equal (@length Z)) in F. rewrite RH.octz_len, length_app in F. lia. }
    unfold X.emptied. rewrite Nt. cbn [length]. split; cbn [X.reads X.u_rd X.u_used X.u_got]; [exact A| |lia]. apply place_idle; [discriminate|]. intros _. cbn [X.reads X.u_att X.u_rd X.u_used]. rewrite Nat.add_0_r. auto.
  - (* PClose *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [injection H as <-; eapply reads_shut; [exact P|discriminate]|eapply reads_off; [exact P|discriminate|discriminate]].
  - (* PIdle *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [injection H0 as <-; eapply reads_shut; [exact P|exact H]|exact P].
  - (* PRetry *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [injection H as <-; eapply reads_shut; [exact P|discriminate]|eapply reads_off; [exact P|discriminate|discriminate]].
  - (* PFail *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [injection H as <-; eapply reads_shut; [exact P|discriminate]|eapply reads_off; [exact P|discriminate|discriminate]].
  - (* PNone *) destruct cs as [|v cs]; [exact Logic.I|]. eapply reads_off; [exact P|discriminate|discriminate].
  - (* PAbort *) destruct cs as [|v cs]; [exact Logic.I|]. destruct P as [A P U]. split; [exact A| |exact U]. apply place_idle; [discriminate|]. intros Op. destruct (X.tx_on (Some t)) as [[|k]|] eqn:T.
    + destruct (H0 0 eq_refl) as (w & [= <-] & W). congruence.
    + unfold Place in P. rewrite T in P. exact (P Op).
    + unfold Place in P. rewrite T in P. exact (P Op).
  - (* PDrop *) destruct cs as [|v cs]; [destruct k; discriminate|]. rewrite set_head. destruct k as [|k]; [|exact P]. injection H1 as <-. destruct P as [A P U]. split; [exact A| |exact U]. unfold Place in *. rewrite H0 in *. exact P.
Qed.
Lemma reading_step E p p' : XF.Inv host p -> X.pstep cd host p p' -> Fed E p -> (forall i e, nth_error E i = Some e -> Gave hostv p i e) -> Reading E p -> Reading E p'.
Proof. intros Iv S F G. exact (reading_ready E p p' (ready_of E p Iv G) S F). Qed.
End READER.

(** ** The writer, step by step *)
(** What the origin's handler has, in terms of the proxy's requests. *)
Definition Handed (hostv : bytes) (p : X.pst) (s : D.st) : Prop := forall o, D.s_cur s = Some o -> D.o_hand o = true ->
  exists a q s2 d, nth_error (asked p) (D.now s) = Some a /\ MadeOf hostv p a q /\ Held s2 d /\ NgxHF.Corresponds q d /\ c_rq s2 = c_rq (D.o_c o) /\ c_ls s2 = c_ls (D.o_c o).
Lemma meth_same s s2 d q m : c_rq s2 = c_rq s -> Held s2 d -> NgxHF.Corresponds q d -> D.Meth s m -> m = req_method q.
Proof.
  intros E H Co M. rewrite <- (NgxHF.co_method _ _ Co). apply (NgxPlace.meth_one s2); [|exact (NgxEarly.held_meth _ _ H)]. destruct M as (l & Ln & Em). exists l. rewrite E. split; assumption.
Qed.
Lemma giving_side cd hostv p s s' : Expecting cd -> Handed hostv p s -> D.side cd s s' -> Giving hostv p s -> Giving hostv p s'.
Proof.
  intros Ex Hn Sd [G1 G2 G3].
  assert (H3 : XF.Held s') by exact (XF.held_side _ _ _ Sd G3). assert (Nk : forall o, D.s_cur s = Some o -> D.o_hand o = true -> ~ D.cd_expect cd (D.o_c o)).
    { intros o Eo Ho X. destruct (Hn o Eo Ho) as (a & q & s2 & d & _ & Mq & Hd & Co & _ & Ls). destruct (Ex _ X) as (f & I & Ef). rewrite <- Ls in I. exact (no_expect _ _ _ _ _ _ f Mq Hd Co I Ef). }
    assert (N : D.s_resp s' = D.s_resp s /\ length (D.s_resp s) = match D.s_cur s' with Some o => if D.o_sent o then S (D.now s') else D.now s' | None => length (D.s_lives s') end).
    { clear Hn G1 H3. destruct Sd; unfold D.now in *; cbn [D.s_resp D.s_cur D.s_lives D.o_sent D.o_left] in *; try (split; [reflexivity|exact G2]).
      - exfalso. exact (Nk _ eq_refl ltac:(assumption) ltac:(assumption)).
      - split; [reflexivity|]. rewrite length_app, Nat.add_comm. cbn [length Nat.add pred]. exact G2.
      - split; [reflexivity|]. destruct (G3 _ eq_refl) as (_ & X). destruct (X eq_refl eq_refl) as (l0 & l & El & _). cbn [D.s_lives] in El. rewrite El, length_app, Nat.add_comm in *. cbn [length Nat.add pred] in *. exact G2.
      - split; [reflexivity|]. destruct (G3 _ eq_refl) as (_ & X). destruct (X eq_refl eq_refl) as (l0 & l & El & _). cbn [D.s_lives] in El. rewrite El, length_app, Nat.add_comm in *. cbn [length Nat.add pred] in *. exact G2. }
    destruct N as (N1 & N2). split; [rewrite N1; exact G1|rewrite N1; exact N2|exact H3].
Qed.
Lemma giving_answer hostv p s s' h b m r : Handed hostv p s -> D.answer h b false s s' -> O.resp_ok r -> (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z -> h ++ b = O.resp_text m r ->
  O.holds s (fun o => D.Meth (D.o_c o) m) -> Giving hostv p s -> Giving hostv p s'.
Proof.
  intros Hn Sd Ok Bd Tx (o & Eo & Me) [G1 G2 G3].
  assert (H3 : XF.Held s') by exact (XF.held_answer _ _ _ _ _ Sd G3). assert (Ho : D.o_hand o = true) by (destruct Sd; cbn in Eo; injection Eo as <-; reflexivity).
    destruct (Hn o Eo Ho) as (a & q & s2 & d & Ea & Mq & Hd & Co & Rq & _). pose proof (meth_same _ _ _ _ _ Rq Hd Co Me) as Em. subst m. clear Hn.
    destruct Sd as [s1 lf kp bg at0 tb nx out g w t k ls E F Nh1 a0]. subst a0. unfold D.now in *. cbn [D.s_resp D.s_cur D.s_lives D.o_sent D.o_left] in *. split; cbn [D.s_resp D.s_cur D.s_lives D.o_sent D.o_left D.now].
    + intros i e Ei. destruct (Nat.lt_ge_cases i (length E)) as [L|L]; [rewrite nth_error_app1 in Ei by exact L; exact (G1 _ _ Ei)|]. rewrite nth_error_app2 in Ei by exact L. destruct (i - length E) as [|n] eqn:Di; [|destruct n; discriminate Ei]. injection Ei as <-.
      assert (i = length E) as -> by lia. unfold Gave. cbn [D.e_no D.e_final D.e_upto D.e_text]. split; [symmetry; exact G2|]. do 2 (split; [reflexivity|]). exists a, q, r. rewrite G2. auto.
    + rewrite length_app, Nat.add_comm. cbn [length Nat.add]. unfold D.now. cbn [D.s_cur D.s_lives D.o_left]. f_equal. exact G2.
    + exact H3.
Qed.

(** ** The requests, state by state *)
(** What the proxy asked is requests that its writer made, one behind the
    other, and what the origin has got is a front part of what was written. *)
Record Sends (hostv : bytes) (p : X.pst) (s : D.st) : Prop := mkSends {
  sn_made : exists qs, Forall2 (MadeOf hostv p) (asked p) qs;
  sn_begin : forall n a, nth_error (asked p) n = Some a -> X.a_beg a = fst (place (map X.a_text (asked p)) n);
  sn_got : exists z, enc (concat (map X.a_text (asked p))) = D.s_got s ++ z;
  sn_gives : length (D.s_got s) <= length (X.up_gives p) }.
Lemma sent_made hostv p s n a : Sends hostv p s -> nth_error (asked p) n = Some a -> exists q, MadeOf hostv p a q.
Proof. intros [(qs & F) _ _ _] E. revert n E. induction F as [|b q A qs M F IH]; intros [|n] E; try discriminate E; cbn in E; [injection E as <-; eauto|exact (IH n E)]. Qed.
Lemma handed_sent cd hostv p s : Contracts cd -> Sends hostv p s -> O.origin_run cd s -> Handed hostv p s.
Proof.
  intros Ct2 [(qs & Fq) _ (z & Ew) _] R2 o Eo Ho. pose proof (texts_read _ _ _ Fq) as Os.
  assert (H : exists q s2 d, nth_error qs (D.now s) = Some q /\ Held s2 d /\ NgxHF.Corresponds q d /\ c_rq s2 = c_rq (D.o_c o) /\ c_ls s2 = c_ls (D.o_c o)).
  { destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (origin_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z o R2 Ew Eo Ho). }
  destruct H as (q & s2 & d & Eq & H). assert (Ha : exists a, nth_error (asked p) (D.now s) = Some a /\ MadeOf hostv p a q).
  { clear - Fq Eq. revert Eq. generalize (D.now s). induction Fq as [|b r A qs M F IH]; intros [|n] Eq; try discriminate Eq; cbn in *; [injection Eq as <-; eauto|exact (IH n Eq)]. }
  destruct Ha as (a & Ea & Ma). exists a, q, s2, d. auto.
Qed.

(** ** The two states together *)
(** What the proxy has read as responses on the connection. *)
Definition answered (p : X.pst) : list X.rd := match X.p_cs p with [] => [] | u :: _ => X.u_rd u end.
Record SameResponse (hostv : bytes) (p : X.pst) (s : D.st) (n : nat) (r : X.rd) (e : D.out_ev) : Prop := mkSameRs {
  ss_begin : X.r_beg r = upto (D.s_resp s) n;
  ss_for : X.r_for r = n /\ D.e_no e = n;
  ss_final : X.r_fin r = true /\ D.e_final e = true;
  ss_end : forall b, X.r_end r = Some b -> b = upto (D.s_resp s) (S n) /\ b <= length (D.s_wire s);
  ss_gave : Gave hostv p n e }.
(** All that is said below of responses follows from this, state by state. *)
Record Linked (hostv : bytes) (p : X.pst) (s : D.st) : Prop := mkLinked {
  lk_gave : forall i e, nth_error (D.s_resp s) i = Some e -> Gave hostv p i e;
  lk_read : Reading (D.s_resp s) p;
  lk_fed : Fed (D.s_resp s) p;
  lk_up : X.up_covers p (D.s_wire s);
  lk_text : texts (D.s_resp s) = D.s_wire s ++ NgxFacts.waits s;
  lk_inv : XF.Inv (zs hostv) p;
  lk_runs : DMNgxProxy.NgxProxyLife.Runs p;
  lk_used : forall k u, nth_error (X.p_cs p) k = Some u -> Used u }.
Theorem linked_response hostv p s : Linked hostv p s -> length (answered p) <= length (D.s_resp s) /\
  forall n r, nth_error (answered p) n = Some r -> exists e, nth_error (D.s_resp s) n = Some e /\ SameResponse hostv p s n r e.
Proof.
  intros [G Rd _ C _ _ _ Us].
  unfold answered, Reading, X.up_covers in *. destruct (X.p_cs p) as [|u cs] eqn:Ec; [split; [cbn; lia|intros [|n] r Q; discriminate Q]|]. destruct Rd as [A _ U]. split; [exact (rds_few _ _ A)|]. intros n r Q. destruct (A n r Q) as (B1 & B2 & B3 & B4 & B5).
  destruct (nth_error (D.s_resp s) n) as [e|] eqn:En; [|apply nth_error_None in En; lia]. exists e. split; [reflexivity|]. pose proof (G n e En) as Gv. pose proof Gv as (E1 & E2 & _). split; auto. intros b Eb. split; [exact (B5 _ Eb)|].
  pose proof (Us 0 u eq_refl n r b Q Eb) as L. destruct C as ((z & Ez) & _). apply (f_equal (@length Z)) in Ez. rewrite RH.octz_len, length_app in Ez. lia.
Qed.
Theorem linked_head hostv p s u cs no x pp ca h : Linked hostv p s -> X.p_cs p = u :: cs -> X.p_tx p = Some (X.Tx no x pp (X.THead 0 ca)) -> X.read_head (X.there u) = Some h ->
  exists e a q r, nth_error (D.s_resp s) (length (X.u_rd u)) = Some e /\ nth_error (X.u_att u) (length (X.u_rd u)) = Some a /\ MadeOf hostv p a q /\ O.resp_ok r /\ D.e_text e = O.resp_text (req_method q) r /\ h = RH.seen r.
Proof.
  intros [G Rd Fd _ _ _ _ _] Ec Et Hh. unfold Reading, Fed in *. rewrite Ec in Fd. rewrite Ec in Rd. rewrite Et in Rd. destruct Rd as [_ (_ & P2) U]. cbn in P2. destruct Fd as ((z & Ez) & _).
  destruct (next_head _ u z h _ Ez U P2 Hh) as (e & Ee & Hs).
  { intros i e E. destruct (G i e E) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx). exists (req_method q), r. auto. }
  destruct (G _ _ Ee) as (_ & _ & _ & a & q & r & Ea & Mq & Ok & _ & Tx). exists e, a, q, r. split; [exact Ee|]. split; [unfold asked in Ea; rewrite Ec in Ea; exact Ea|]. split; [exact Mq|]. split; [exact Ok|]. split; [exact Tx|exact (Hs _ _ Ok Tx)].
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (X.nginx_proxy cd1 (zs hostv)) (O.nginx_origin cd2) Cl B).
Local Abbreviation Sized := (jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Local Abbreviation same := (fun j : joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) => @Joint (X.nginx_proxy cd1 (zs hostv)) (O.nginx_origin cd2) (jo_client j) (jo_px j) (jo_net j) (jo_or j)).
Lemma sized_joined j : Sized j -> Joined (same j).
Proof. destruct j as [c p r o]. intros J; exact J. Qed.
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).

(** What the origin's handler has, in terms of the proxy's requests. *)
Lemma sends_of j : Joined j -> Reach hostv (jo_px j) -> Sends hostv (jo_px j) (jo_or j).
Proof.
  intros J Rc. destruct (roles_run _ _ _ _ _ _ J) as (R1 & _). destruct (RR.nginx_nginx _ _ _ _ _ _ J) as (_ & _ & (y & Ey) & (z0 & Ez) & _).
  split; [exact (asked_all _ _ Ct1 Nh _ R1 Rc)|intros n a E; exact (proj2 (proxy_made _ _ _ Ct1 Nh R1 Rc n a E))|exact (origin_got_front _ _ _ _ _ _ J)|].
  rewrite Ey, length_app. apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia.
Qed.
Lemma handed_request j o : Joined j -> Reach hostv (jo_px j) -> D.s_cur (jo_or j) = Some o -> D.o_hand o = true ->
  exists a q s2 d, nth_error (asked (jo_px j)) (D.now (jo_or j)) = Some a /\ MadeOf hostv (jo_px j) a q /\ Held s2 d /\ NgxHF.Corresponds q d /\ c_rq s2 = c_rq (D.o_c o) /\ c_ls s2 = c_ls (D.o_c o).
Proof. intros J Rc. exact (handed_sent _ _ _ _ Ct2 (sends_of j J Rc) (proj2 (roles_run _ _ _ _ _ _ J)) o). Qed.
Lemma giving_origin j s' : Joined j -> Reach hostv (jo_px j) -> sized_step cd2 (jo_or j) s' -> Giving hostv (jo_px j) (jo_or j) -> Giving hostv (jo_px j) s'.
Proof.
  intros J Rc S G. pose proof (fun o => handed_request j o J Rc) as Hn. destruct S as [Sd|h b m r Sd Ok Tx (o & Eo & Me & _) Bd]; [exact (giving_side _ _ _ _ _ Ex Hn Sd G)|].
  refine (giving_answer _ _ _ _ _ _ _ _ Hn Sd Ok Bd Tx _ G). exists o. auto.
Qed.

(** ** Both together *)
Lemma resp_grows s s' : sized_step cd2 s s' -> More (D.s_resp s) (D.s_resp s').
Proof. intros [Sd|h b m r Sd _ _ _ _]; destruct Sd; cbn [D.s_resp]; first [apply more_refl|apply more_app]. Qed.
Lemma fed j : Joined j -> Fed (D.s_resp (jo_or j)) (jo_px j).
Proof.
  intros J. destruct (RR.nginx_nginx _ _ _ _ _ _ J) as (_ & C & _). destruct (roles_run _ _ _ _ _ _ J) as (_ & R2). pose proof (O.origin_text _ _ R2) as T. unfold X.up_covers in C. unfold Fed. destruct (X.p_cs (jo_px j)) as [|u cs]; [exact Logic.I|].
  destruct C as ((z & Ez) & F). split; [|exact F]. rewrite T, RH.octz_app, Ez, <- app_assoc. eexists. reflexivity.
Qed.
Theorem both_inv j : Sized j -> Reach hostv (jo_px j) -> Giving hostv (jo_px j) (jo_or j) /\ Reading (D.s_resp (jo_or j)) (jo_px j).
Proof.
  induction 1 as [p o Ip Io _|j j' J IH S].
  - cbn in Ip, Io. subst. cbn [jo_px jo_or]. intros _. split; [split; [intros [|i] e Q; discriminate Q|reflexivity|intros o Q; discriminate Q]|exact Logic.I].
  - pose proof (sized_joined _ J) as Jj. destruct (roles_run _ _ _ _ _ _ Jj) as (R1 & _). pose proof (fed _ Jj) as Fd. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; try exact IH; intros Rc.
    + destruct (asked_step _ _ _ _ H) as (M1 & M2). destruct (IH (reach_less _ _ _ M1 Rc)) as ([G1 G2 G3] & Rd). split; [split; try assumption; intros i e Q; exact (gave_more _ _ _ _ _ M1 M2 (G1 i e Q))|].
      exact (reading_step cd1 hostv _ _ _ (XF.px_inv _ _ _ R1) H Fd G1 Rd).
    + destruct (IH Rc) as (G & Rd). split; [exact (giving_origin _ _ Jj Rc H G)|]. destruct (resp_grows _ _ H) as (x & ->). apply reading_more. exact Rd.
Qed.
Theorem linked_of j : Sized j -> Reach hostv (jo_px j) -> Linked hostv (jo_px j) (jo_or j).
Proof.
  intros J Rc. destruct (both_inv j J Rc) as ([G _ _] & Rd). pose proof (sized_joined _ J) as Jj. destruct (roles_run _ _ _ _ _ _ Jj) as (R1 & R2). cbn [jo_px jo_or] in R1, R2. destruct (RR.nginx_nginx _ _ _ _ _ _ Jj) as (_ & C & _).
  split; [exact G|exact Rd|exact (fed _ Jj)|exact C|exact (O.origin_text _ _ R2)|exact (XF.px_inv _ _ _ R1)|exact (DMNgxProxy.NgxProxyLife.px_runs _ _ _ R1)|exact (ended_used _ _ _ R1)].
Qed.
Theorem response_agree j : Sized j -> Reach hostv (jo_px j) ->
  length (answered (jo_px j)) <= length (D.s_resp (jo_or j)) /\
  forall n r, nth_error (answered (jo_px j)) n = Some r -> exists e, nth_error (D.s_resp (jo_or j)) n = Some e /\ SameResponse hostv (jo_px j) (jo_or j) n r e.
Proof. intros J Rc. exact (linked_response _ _ _ (linked_of j J Rc)). Qed.
(** When the proxy, waiting for a response, finds a head in its buffer, this
    is the head of the origin's response of the number that it waits for:
    code, length and fields are as the origin gave them. *)
Theorem response_head j u cs no x p ca h : Sized j -> Reach hostv (jo_px j) -> X.p_cs (jo_px j) = u :: cs -> X.p_tx (jo_px j) = Some (X.Tx no x p (X.THead 0 ca)) -> X.read_head (X.there u) = Some h ->
  exists e a q r, nth_error (D.s_resp (jo_or j)) (length (X.u_rd u)) = Some e /\ nth_error (X.u_att u) (length (X.u_rd u)) = Some a /\ MadeOf hostv (jo_px j) a q /\ O.resp_ok r /\ D.e_text e = O.resp_text (req_method q) r /\ h = RH.seen r.
Proof. intros J Rc. exact (linked_head _ _ _ _ _ _ _ _ _ _ (linked_of j J Rc)). Qed.
(** The same in facts: what the proxy says of a response that it found whole,
    the origin says of its own response of that number. *)
Theorem response_facts j : Sized j -> Reach hostv (jo_px j) -> forall n b, XF.px_says (D.cd_mem cd1) (jo_px j) (DMCommon.Facts.Ends (XF.us 0 n) b) ->
  let P := XF.px_says (D.cd_mem cd1) (jo_px j) in let R := NgxFacts.ngx_says (D.cd_mem cd2) (jo_or j) in
  R (DMCommon.Facts.Ends (NgxFacts.rs n) b) /\ R (Passed Down Outof b) /\ (exists a, P (DMCommon.Facts.Begins (XF.us 0 n) a) /\ R (DMCommon.Facts.Begins (NgxFacts.rs n) a)) /\
  (P (Answers (XF.us 0 n) (XF.uq 0 n)) /\ R (Answers (NgxFacts.rs n) (NgxFacts.rq n))) /\ (P (IsKind (XF.us 0 n) Final) /\ R (IsKind (NgxFacts.rs n) Final)).
Proof.
  intros J Rc n b H. destruct (response_agree j J Rc) as (_ & Ag). cbv zeta. inversion H as [f X|f X| |]; subst; [inversion X|]. inversion X as [| | | | |k0 u m0 r e0 E0 Q Er| | | | |]; subst. unfold answered in Ag. destruct (X.p_cs (jo_px j)) as [|u0 cs] eqn:Ec; [discriminate E0|]. cbn in E0. injection E0 as ->.
  destruct (Ag n r Q) as (e & Ee & [S1 (S2 & S3) (S4 & S5) S6 (_ & _ & Wh & _)]). destruct (S6 _ Er) as (-> & Lw). assert (E1 : nth_error (X.p_cs (jo_px j)) 0 = Some u) by (rewrite Ec; reflexivity).
  split; [exact (NgxFacts.SayRespEnd _ _ _ _ Ee Wh)|]. split; [exact (NgxFacts.SayWrote _ _ _ Lw)|]. split; [exists (upto (D.s_resp (jo_or j)) n); split; [rewrite <- S1; exact (XF.PxUp _ _ _ (XF.UsBegins _ _ _ _ _ E1 Q))|exact (NgxFacts.SayResp _ _ _ _ Ee)]|].
  split; (split; [apply XF.PxUp|]).
  - rewrite <- S2 at 2. exact (XF.UsFor _ _ _ _ _ E1 Q).
  - rewrite <- S3 at 2. exact (NgxFacts.SayAnswers _ _ _ _ Ee).
  - pose proof (XF.UsKind _ _ _ _ _ E1 Q) as K. rewrite S4 in K. exact K.
  - pose proof (NgxFacts.SayKind (D.cd_mem cd2) _ _ _ Ee) as K. rewrite S5 in K. exact K.
Qed.
End PAIR.
