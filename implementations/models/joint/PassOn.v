(** * DELTA28: what the proxy gives its client is the origin's response to it

    The executions of [RespAgree], looked at from the proxy's client side.

    The proxy records for each final response to its client what it was made
    of ([NgxProxy.p_src]): a response of the origin, or nothing (an error page
    of its own).  Here is what that record is worth:

    - [passed_on]: a response of the first kind is on the origin's connection
      the response of number [m]; the origin gave it for its request [m]; this
      is request [m] of the proxy, made of the client's request of number
      [n]; and [n] is the request that the client is answered.  The text that
      the client is given has the code, the reason and the body of the
      origin's response ([Relays]), and is all of it exactly if the proxy read
      the origin's response to its end; if not, a front part;
    - [passed_same]: this response is fixed when its head is given.  What
      comes later only adds to the text;
    - [passed_apart]: two requests of the client are never answered from one
      response of the origin;
    - [own_made]: a response of the second kind is whole, has a code of 400 or
      more and no response of the origin as its source.

    None of this is a condition: it follows from the two runs.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets Response RSer.
From FvNgxBridge Require ReqLineStep BridgeProxyRequest.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** The head that is written *)
(** [r'] is [r] with other fields: those of [r] that are not hidden, and those
    that nginx writes itself. *)
Record Relays (r r' : O.resp) : Prop := mkRelays {
  rl_code : O.r_code r' = O.r_code r; rl_why : O.r_why r' = O.r_why r; rl_body : O.r_body r' = O.r_body r; rl_ok : O.resp_ok r';
  rl_fields : Forall (X.relayed (X.uh_fs (RH.seen r))) (O.r_pre r' ++ O.r_mid r' ++ O.r_post r') }.
Definition down_of (r : O.resp) (pre mid post : list field) (keep : bool) : O.resp := O.Resp (O.r_code r) (O.r_why r) pre mid keep post (O.r_body r).
Lemma relays_text r r' m : Relays r r' -> O.resp_body m r' = O.resp_body m r. Proof. intros [C _ E _ _]. unfold O.resp_body. rewrite C, E. reflexivity. Qed.
Lemma not_bytes a b : a <> b -> negb (bytes_eqb a b) = true.
Proof. intros N. apply negb_true_iff. destruct (bytes_eqb a b) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]. Qed.
Lemma relayed_other r f : O.resp_ok r -> X.relayed (X.uh_fs (RH.seen r)) f -> O.other_field f = true.
Proof.
  intros Ok H. unfold O.other_field. rewrite !andb_true_iff. destruct H as [(u & I & -> & N)|(I & F)].
  - cbn [RH.seen X.uh_fs] in I. apply in_map_iff in I as (g & <- & I). pose proof (RH.fields_good _ Ok) as G. rewrite Forall_forall in G. specialize (G _ I). cbn [RH.zfl fst snd] in *. rewrite !RH.zoct_octz in *. destruct g as [a b]. cbn [fst snd] in *.
    split; [split; [split; [exact G|]|]|]; apply not_bytes; intros E; apply N; rewrite E; cbn; auto 8.
  - split; [split; [split; [exact F|]|]|]; apply not_bytes; intros E; rewrite E in I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I.
Qed.
Lemma down_relays r pre mid post keep : O.resp_ok r -> Forall (X.relayed (X.uh_fs (RH.seen r))) (pre ++ mid ++ post) -> Relays r (down_of r pre mid post keep).
Proof.
  intros Ok F. assert (A : forall g, In g (pre ++ mid ++ post) -> O.other_field g = true) by (rewrite Forall_forall in F; intros g I; exact (relayed_other _ _ Ok (F g I))).
  split; try reflexivity; [|exact F]. destruct Ok as [O1 O2 O3 _ _ _]. split; try assumption; cbn [down_of O.r_pre O.r_mid O.r_post]; apply forallb_forall; intros g I; apply A; rewrite !in_app_iff; auto.
Qed.
(** The length, if the response of the origin has one; for a 204 or a 304 the
    proxy writes none either. *)
Definition relayed_len (r : O.resp) : list field := match RH.said r with Some n => [(O.n_length, D.zoct (X.PR.dec n))] | None => [] end.
Lemma down_code_of hd r ver c : X.down_code hd (X.uh_code (RH.seen r)) ver (X.Deci (RH.said r) false c) = (X.Plain, relayed_len r, false).
Proof.
  assert (E : X.bare hd (X.uh_code (RH.seen r)) = hd || O.no_body (O.r_code r)) by (unfold X.bare; cbn [RH.seen X.uh_code]; rewrite <- orb_assoc, RH.bare_is; reflexivity).
  unfold X.down_code, relayed_len. rewrite E. cbn [X.de_len]. unfold RH.said. destruct (O.no_body (O.r_code r)); [rewrite orb_true_r|]; reflexivity.
Qed.
Lemma down_text r pre mid post keep : (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z ->
  X.down_head (RH.seen r) pre (relayed_len r) mid post keep = RH.resp_head (down_of r pre mid post keep).
Proof.
  intros B. assert (E : relayed_len r = O.len_field r). { unfold relayed_len, RH.said, O.len_field. destruct (O.no_body (O.r_code r)); [reflexivity|]. rewrite BridgeProxyRequest.dec_corr by (assert (2 ^ 63 < 10 ^ 64)%Z by (vm_compute; reflexivity); lia). rewrite zoct_zs. reflexivity. }
  rewrite E. unfold X.down_head, RH.resp_head, head_text, down_of, O.resp_fields, O.len_field. cbn [RH.seen X.uh_line O.r_code O.r_why O.r_pre O.r_mid O.r_keep O.r_post O.r_body].
  rewrite RH.zoct_octz. repeat (cbn [app]; rewrite <- ?app_assoc). reflexivity.
Qed.

Lemma head_given h u n n' : D.answer h [] u n n' -> exists x, D.s_resp n' = D.s_resp n ++ [D.OutEv (D.now n) true x (if u then D.Open else D.Whole)] /\ x = h.
Proof. intros S. destruct S. subst a. eexists. split; [reflexivity|apply app_nil_r]. Qed.

(** ** The transaction that gives a body *)
Lemma flowing cd host p k x u f c cl : X.prun cd host p -> X.p_tx p = Some x -> X.t_ph x = X.TBody k f c cl -> nth_error (X.p_cs p) k = Some u ->
  exists i e l r, X.u_rd u = l ++ [r] /\ In (i, Some (k, length l)) (X.p_src p) /\ XL.FE (X.p_n p) i e /\ D.e_upto e = D.Open.
Proof.
  intros R Et Ph E. destruct (proj2 (XL.px_src _ _ _ R) _ _ _ _ _ Et Ph) as (i & m & e & r & I & F & U & ((w & G1 & G2) & G3) & N). rewrite E in G1. injection G1 as <-.
  destruct (XL.cr_on _ _ _ (XL.px_runs _ _ _ R _ _ E) _ Et) as (On1 & _); [rewrite Et; cbn; rewrite Ph; reflexivity|]. unfold XL.On in On1. rewrite Ph in On1. destruct On1 as (_ & _ & l & r0 & Q & El & _ & _).
  exists i, e, l, r0. split; [exact Q|]. split; [|auto]. replace (length l) with m; [exact I|]. rewrite Q in G2. destruct (Nat.lt_trichotomy m (length l)) as [L|[L|L]]; [|exact L|]; exfalso.
  - rewrite nth_error_app1 in G2 by exact L. exact (El _ (nth_error_In _ _ G2) N).
  - assert (H : m < length (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia.
Qed.

Section PASS.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
(** [t] octets of the body were given; the proxy stands behind them. *)
Definition Stands (p : X.pst) (E : list D.out_ev) (m : nat) (q : request) (r : O.resp) (t : nat) : Prop := forall u cs x f c cl, X.p_cs p = u :: cs -> X.p_tx p = Some x -> X.t_ph x = X.TBody 0 f c cl -> S m = length (X.u_rd u) ->
  c = X.Plain /\ X.u_used u = upto E m + length (RH.resp_head r) + t /\ f = X.FLen (Z.of_nat (length (O.resp_body (req_method q) r)) - Z.of_nat t).
Record PassAs (p : X.pst) (E : list D.out_ev) (i m : nat) (q : request) (r r' : O.resp) (e : D.out_ev) (t : nat) : Prop := mkPassAs {
  pa_event : XL.FE (X.p_n p) i e;
  pa_given : exists g, nth_error E m = Some g /\ D.e_text g = O.resp_text (req_method q) r;
  pa_request : exists a, nth_error (asked p) m = Some a /\ MadeOf hostv p a q;
  pa_ok : O.resp_ok r /\ (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z;
  pa_relays : Relays r r';
  pa_text : D.e_text e = RH.resp_head r' ++ firstn t (O.resp_body (req_method q) r);
  pa_part : t <= length (O.resp_body (req_method q) r) /\ (D.e_upto e = D.Whole -> t = length (O.resp_body (req_method q) r));
  pa_stands : Stands p E m q r t }.
Definition Passed (p : X.pst) (E : list D.out_ev) (i m : nat) (q : request) (r r' : O.resp) : Prop := exists e t, PassAs p E i m q r r' e t.
Definition AllPassed (p : X.pst) (E : list D.out_ev) : Prop := forall i k m, In (i, Some (k, m)) (X.p_src p) -> k = 0 /\ exists q r r', Passed p E i m q r r'.

Lemma pass_same p p' E i m q r r' : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> More (asked p) (asked p') -> (forall e, XL.FE (X.p_n p) i e -> XL.FE (X.p_n p') i e) ->
  (forall t, Stands p E m q r t -> Stands p' E m q r t) -> Passed p E i m q r r' -> Passed p' E i m q r r'.
Proof.
  intros M1 M2 F S (e & t & [A1 A2 (a & A3 & A4) A5 A6 A7 A8 A9]). exists e, t. split; auto. exists a. split; [exact (more_nth _ _ _ _ M2 A3)|exact (made_more _ _ _ _ _ M1 A4)].
Qed.
Lemma stands_keep p p' E m q r : (forall u' cs' x' f c cl, X.p_cs p' = u' :: cs' -> X.p_tx p' = Some x' -> X.t_ph x' = X.TBody 0 f c cl -> exists u cs x, X.p_cs p = u :: cs /\ X.p_tx p = Some x /\ X.t_ph x = X.TBody 0 f c cl /\ X.u_used u = X.u_used u' /\ length (X.u_rd u) = length (X.u_rd u')) ->
  forall t, Stands p E m q r t -> Stands p' E m q r t.
Proof. intros H t S u' cs' x' f c cl E1 E2 E3 L. destruct (H _ _ _ _ _ _ E1 E2 E3) as (u & cs & x & F1 & F2 & F3 & F4 & F5). rewrite <- F4. apply (S u cs x f c cl); auto. congruence. Qed.
Lemma asked_more E x p i m q r r' : Passed p E i m q r r' -> Passed p (E ++ x) i m q r r'.
Proof.
  intros (e & t & [A1 (g & A2 & A2') A3 A5 A6 A7 A8 A9]). exists e, t. split; auto; [exists g; split; [exact (more_nth _ _ _ _ (more_app _ _) A2)|exact A2']|].
  intros u cs y f c cl E1 E2 E3 L. assert (m < length E) by (apply nth_error_Some; congruence). rewrite upto_more by lia. exact (A9 u cs y f c cl E1 E2 E3 L).
Qed.

(** The head that the proxy finds, and the method for which it reads. *)
Lemma head_is E p k v x ca h d o m : X.prun cd host p -> Fed E p -> (forall i e, nth_error E i = Some e -> Gave hostv p i e) -> Reading E p -> nth_error (X.p_cs p) k = Some v -> X.p_tx p = Some x -> X.t_ph x = X.THead k ca -> X.read_head (X.there v) = Some h -> X.decide_head h = Some d ->
  D.s_cur (X.p_n p) = Some o -> D.Meth (D.o_c o) m -> k = 0 /\ exists cs g a q r, X.p_cs p = v :: cs /\ nth_error E (length (X.u_rd v)) = Some g /\ nth_error (asked p) (length (X.u_rd v)) = Some a /\ MadeOf hostv p a q /\ O.resp_ok r /\ (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z /\
    D.e_text g = O.resp_text (req_method q) r /\ h = RH.seen r /\ m = req_method q /\ X.u_used v = upto E (length (X.u_rd v)).
Proof.
  intros R F G P H Et Ph H0 H3 H4 H5. pose proof (XF.px_inv _ _ _ R) as Iv. assert (Al : forall i e, nth_error E i = Some e -> exists m r, O.resp_ok r /\ D.e_text e = O.resp_text m r) by (intros i e Q; destruct (G i e Q) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx); eauto).
  unfold Fed, Reading in *. destruct (X.p_cs p) as [|v0 cs] eqn:Ec; [destruct k; discriminate H|]. destruct F as ((z & F) & Fo). destruct k as [|k].
  2:{ exfalso. rewrite Forall_forall in Fo. pose proof (Fo _ (nth_error_In cs k H)) as Z0. rewrite (there_nil _ Z0) in H0. discriminate H0. }
  split; [reflexivity|]. injection H as ->. destruct P as [A P U]. unfold Place in P. rewrite Et in P. unfold X.tx_on in P. rewrite Ph in P. destruct P as (P1 & P2). destruct (next_head _ _ _ _ _ F U P2 H0 Al) as (e & Ee & Hh). destruct (G _ _ Ee) as (_ & _ & _ & a & q & r & Ea & Mq & Ok & Bd & Tx). pose proof (Hh _ _ Ok Tx) as Eh.
  exists cs, e, a, q, r. split; [reflexivity|]. do 7 (split; [assumption|]). split; [|exact P2].
  destruct (XF.iv_conn _ _ Iv 0 v) as ((l1 & a1 & k1 & (S1 & _) & B1 & _) & _); [rewrite Ec; reflexivity|]. rewrite Et in B1. destruct (B1 _ eq_refl) as (_ & N1 & _); [unfold X.tx_on; rewrite Ph; reflexivity|]. unfold asked in Ea. rewrite Ec, S1 in Ea. rewrite S1, length_app, Nat.add_comm in P1. cbn [length Nat.add] in P1. injection P1 as P1.
  rewrite nth_error_app2 in Ea by lia. replace (length (X.u_rd v) - length l1) with 0 in Ea by lia. injection Ea as <-. destruct (XF.iv_tx _ _ Iv _ Et) as (_ & _ & _ & W). rewrite Ph in W. destruct W as (o1 & Eo1 & Lf & _ & Ho & Nw). rewrite Eo1 in H4. injection H4 as <-.
  destruct (XF.iv_held _ _ Iv _ Eo1) as (_ & X1). destruct (X1 Ho Lf) as (l2 & lv & Es & Ec1 & _). unfold D.now in Nw. rewrite Eo1, Lf, Es, length_app, Nat.add_comm in Nw. cbn [length Nat.add pred] in Nw.
  destruct Mq as [(l' & m' & t & fs & lo & El & Ln & Lm & _ & _ & Eq) _]. rewrite N1, <- Nw, Es, nth_error_app2, Nat.sub_diag in El by lia. injection El as <-. destruct H5 as (lo' & Ln' & ->). rewrite Ec1 in Ln. rewrite (shown_one _ _ _ Ln Ln'), Lm, zoct_zs. cbv zeta in Eq. rewrite Eq. reflexivity.
Qed.
(** The next octets of a body. *)
Lemma body_next E v z g r mt x0 y0 t : octz (texts E) = X.u_got v ++ z -> forall m, nth_error E m = Some g -> D.e_text g = O.resp_text mt r -> X.u_used v = upto E m + length (RH.resp_head r) + t -> X.there v = x0 ++ y0 -> t + length x0 <= length (O.resp_body mt r) ->
  firstn t (O.resp_body mt r) ++ D.zoct x0 = firstn (t + length x0) (O.resp_body mt r).
Proof.
  intros Ez m Eg Tx U Th L. destruct (Nat.eq_dec (length x0) 0) as [Z0|Z0]; [destruct x0; [|discriminate Z0]; cbn [D.zoct map length]; rewrite Nat.add_0_r, app_nil_r; reflexivity|].
  assert (Lu : X.u_used v <= length (X.u_got v)) by (destruct (Nat.le_gt_cases (X.u_used v) (length (X.u_got v))) as [Q|Q]; [exact Q|]; unfold X.there in Th; rewrite skipn_all2 in Th by lia; destruct x0; [contradiction Z0; reflexivity|discriminate Th]).
  set (b := O.resp_body mt r) in *. assert (Q : skipn (X.u_used v) (octz (texts E)) = skipn t (octz b) ++ octz (texts (skipn (S m) E))).
  { rewrite (texts_at _ _ _ Eg), Tx, RH.resp_split. fold b. rewrite !RH.octz_app. rewrite U. rewrite <- app_assoc. rewrite app_assoc. rewrite skipn_app. rewrite skipn_all2 by (rewrite length_app, !RH.octz_len; unfold upto; lia). cbn [app].
    replace (upto E m + length (RH.resp_head r) + t - length (octz (texts (firstn m E)) ++ octz (RH.resp_head r))) with t by (rewrite length_app, !RH.octz_len; unfold upto; lia).
    rewrite skipn_app, RH.octz_len. replace (t - length b) with 0 by lia. reflexivity. }
  rewrite Ez, skipn_app in Q. replace (X.u_used v - length (X.u_got v)) with 0 in Q by lia. fold (X.there v) in Q. rewrite Th in Q. cbn [skipn] in Q. rewrite <- app_assoc in Q. apply (f_equal (firstn (length x0))) in Q.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Q. rewrite firstn_app, length_skipn, RH.octz_len in Q. replace (length x0 - (length b - t)) with 0 in Q by lia. rewrite firstn_O, app_nil_r in Q.
  assert (Q2 : D.zoct x0 = firstn (length x0) (skipn t b)) by (rewrite Q at 1; unfold octz; rewrite skipn_map, firstn_map; apply RH.zoct_octz). rewrite Q2. pose proof (firstn_skipn t (firstn (t + length x0) b)) as W. rewrite firstn_firstn, Nat.min_l, skipn_firstn_comm in W by lia. replace (t + length x0 - t) with (length x0) in W by lia. exact W.
Qed.

Local Ltac same_by M1 M2 := match goal with |- Passed ?a _ _ _ _ _ _ -> Passed ?b _ _ _ _ _ _ => refine (pass_same a b _ _ _ _ _ _ M1 M2 _ _) end.
Lemma pass_step E p p' : X.prun cd host p -> X.pstep cd host p p' -> Fed E p -> (forall i e, nth_error E i = Some e -> Gave hostv p i e) -> Reading E p -> AllPassed p E ->
  (forall i k m q r r', In (i, Some (k, m)) (X.p_src p) -> Passed p E i m q r r' -> Passed p' E i m q r r') /\ AllPassed p' E.
Proof.
  intros R S F G P Al. destruct (asked_step _ _ _ _ S) as (M1 & M2). pose proof (proj1 (XL.px_src _ _ _ R)) as Sr. pose proof (XL.px_turns _ _ _ R) as T.
  assert (Ask : forall m a q, nth_error (asked p) m = Some a -> MadeOf hostv p a q -> exists a, nth_error (asked p') m = Some a /\ MadeOf hostv p' a q) by (intros m a q Q1 Q2; exists a; split; [exact (more_nth _ _ _ _ M2 Q1)|exact (made_more _ _ _ _ _ M1 Q2)]).
  assert (Two : forall (new : list (nat * option (nat * nat))), X.p_src p' = X.p_src p ++ new -> (forall i k m q r r', In (i, Some (k, m)) (X.p_src p) -> Passed p E i m q r r' -> Passed p' E i m q r r') ->
     (forall i k m, In (i, Some (k, m)) new -> k = 0 /\ exists q r r', Passed p' E i m q r r') -> (forall i k m q r r', In (i, Some (k, m)) (X.p_src p) -> Passed p E i m q r r' -> Passed p' E i m q r r') /\ AllPassed p' E).
  { intros new Q H1 H2. split; [exact H1|]. intros i k m I. rewrite Q in I. apply in_app_or in I as [I|I]; [|exact (H2 _ _ _ I)]. destruct (Al _ _ _ I) as (K & q & r & r' & Pq). split; [exact K|]. exists q, r, r'. exact (H1 _ _ _ _ _ _ I Pq). }
  assert (Still : X.p_src p' = X.p_src p -> (forall i e, XL.FE (X.p_n p) i e -> XL.FE (X.p_n p') i e) -> (forall u' cs' x' f c cl, X.p_cs p' = u' :: cs' -> X.p_tx p' = Some x' -> X.t_ph x' = X.TBody 0 f c cl -> exists u cs x, X.p_cs p = u :: cs /\ X.p_tx p = Some x /\ X.t_ph x = X.TBody 0 f c cl /\ X.u_used u = X.u_used u' /\ length (X.u_rd u) = length (X.u_rd u')) ->
     (forall i k m q r r', In (i, Some (k, m)) (X.p_src p) -> Passed p E i m q r r' -> Passed p' E i m q r r') /\ AllPassed p' E).
  { intros Q Fe K. apply (Two []); [rewrite app_nil_r; exact Q| |intros i k m []]. intros i k m q r r' _. exact (pass_same _ _ _ _ _ _ _ _ M1 M2 (Fe i) (stands_keep _ _ _ _ _ _ K)). }
  assert (Own : X.own (X.p_n p) (X.p_n p') -> X.p_src p' = X.p_src p ++ [(length (D.s_resp (X.p_n p)), None)] -> X.p_tx p' = None -> (forall i k m q r r', In (i, Some (k, m)) (X.p_src p) -> Passed p E i m q r r' -> Passed p' E i m q r r') /\ AllPassed p' E).
  { intros O Q Tn. destruct (XL.own_at _ _ O) as (y & Er). apply (Two _ Q); [|intros i k m [[=]|[]]]. intros i k m q r r' _. refine (pass_same _ _ _ _ _ _ _ _ M1 M2 _ (stands_keep _ _ _ _ _ _ _)); [intros e X1; apply (XL.fe_app _ _ _ Er); left; exact X1|]. intros u' cs' x' f c cl _ E2. congruence. }
  destruct S; cbn [X.p_n X.p_cs X.p_tx X.p_src] in *.
  - apply Still; [reflexivity|intros i e; apply (XL.side_fe _ _ _ H)|eauto 10].
  - exact (Own H eq_refl eq_refl).
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl _ [= <-] E3. discriminate E3.
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl _ [= <-] E3. discriminate E3.
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl _ [= <-] E3. discriminate E3.
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl E1 [= <-] E3. destruct cs as [|v cs]; [destruct k; discriminate H0|]. rewrite set_head in E1. cbn in E3. destruct k as [|k]; injection E1 as <- <-; [injection H0 as ->|]; do 3 eexists; repeat split; cbn; eauto.
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl E1 E2 E3. destruct cs as [|v cs]; [destruct k; discriminate H0|]. rewrite set_head in E1. destruct k as [|k]; injection E1 as <- <-; [injection H0 as ->|]; do 3 eexists; repeat split; cbn; eauto.
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl _ [= <-] E3. discriminate E3.
  - (* PHead *) destruct (head_is E _ k u _ ca h d o m R F G P H eq_refl eq_refl H0 H3 H4 H5) as (-> & cs0 & g & a & q & r & Ec & Eg & Ea & Mq & Ok & Bd & Tx & -> & -> & Us). cbn [X.p_cs] in Ec. subst cs. clear H.
    assert (Fr : f = X.FLen (RH.zlen (O.resp_body (req_method q) r))) by exact (RH.frame_len _ _ _ Ok Bd H3). clearbody f. subst f. destruct (RH.head_len r Ok Bd) as (c1 & Hd). rewrite Hd in H3. injection H3 as <-. rewrite down_code_of in H7. injection H7 as <- <- <-.
    rewrite (down_text _ _ _ _ _ Bd) in H10. destruct (head_given _ _ _ _ H10) as (y & Er & Ty). subst y.
    pose proof (XL.fe_app _ _ _ Er) as Fe. eapply Two; [reflexivity| |].
    + intros i k m q0 r0 r' I. same_by M1 M2; [intros e X1; apply Fe; left; exact X1|]. intros t St u' cs' x' f0 c0 cl0 E1 _ _ L. exfalso. cbn [X.p_cs] in E1. rewrite set_head in E1. injection E1 as <- <-. cbn [X.reads X.u_rd] in L. rewrite length_app in L. cbn in L.
      destruct (XL.so_of _ _ _ Sr _ _ _ I) as (_ & x1 & _ & ((w & W1 & W2) & _) & _). destruct k as [|k]; [injection W1 as <-; assert (m < length (X.u_rd u)) by (apply nth_error_Some; congruence); lia|].
      destruct (Al _ _ _ I) as (K & _). discriminate K.
    + intros i k m [[= <- <- <-]|[]]. split; [reflexivity|]. exists q, r, (down_of r pre mid post (D.o_keep o)). eexists. exists 0. set (b := O.resp_body (req_method q) r) in *. unfold X.over in *. split.
      * apply Fe. right. split; [reflexivity|]. split; reflexivity.
      * eauto.
      * exact (Ask _ _ _ Ea Mq).
      * auto.
      * exact (down_relays _ _ _ _ _ Ok H9).
      * cbn [D.e_text]. rewrite app_nil_r. reflexivity.
      * fold b. split; [lia|]. cbn [D.e_upto]. unfold RH.zlen. destruct (Z.leb_spec (Z.of_nat (length b)) 0); [intros _; lia|discriminate].
      * intros u' cs' x' f0 c0 cl0 E1 [= <-] E3 L. cbn [X.p_cs] in E1. rewrite set_head in E1. injection E1 as <- <-. cbn [X.t_ph] in E3. destruct (_ <=? 0)%Z; [discriminate E3|]. injection E3 as <- <- <-. split; [reflexivity|]. split; [|f_equal; unfold RH.zlen; fold b; lia].
        rewrite Nat.add_0_r. exact (f_equal (fun a => a + length (RH.resp_head r)) Us).
  - (* PData *) destruct (flowing _ _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *. destruct (Al _ _ _ I0) as (-> & q & r & r' & Pq). destruct cs as [|v cs]; [discriminate H|]. injection H as ->.
    assert (Bs : forall q r r', Passed (X.P n (u :: cs) (Some (X.Tx no x p (X.TBody 0 f c cl))) sr) E i0 (length l) q r r' -> exists t x0 y0, c = X.Plain /\ f = X.FLen (Z.of_nat (length (O.resp_body (req_method q) r)) - Z.of_nat t) /\ X.there u = x0 ++ y0 /\ x0 <> [] /\ m = length x0 /\ y = D.zoct x0 /\ t + length x0 <= length (O.resp_body (req_method q) r) /\
        f' = X.FLen (Z.of_nat (length (O.resp_body (req_method q) r)) - Z.of_nat (t + length x0)) /\ PassAs (X.P n (u :: cs) (Some (X.Tx no x p (X.TBody 0 f c cl))) sr) E i0 (length l) q r r' e0 t).
    { clear q r r' Pq. intros q r r' (e & t & Pa). pose proof (pa_event _ _ _ _ _ _ _ _ _ Pa) as Fe1. assert (e = e0) as -> by (destruct Fe0, Fe1; cbn [X.p_n] in *; congruence). destruct (pa_stands _ _ _ _ _ _ _ _ _ Pa u cs _ f c cl eq_refl eq_refl eq_refl) as (Pc & _ & Pf); [rewrite Ql, length_app; cbn; lia|].
      pose proof (pa_part _ _ _ _ _ _ _ _ _ Pa) as (Lt & _). subst f c. inversion H0 as [n1 x0 y0 Nx Lx Q1 Q2 Q3 Q4 Q5| | | |]; subst. exists t, x0, y0. split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. split; [exact Nx|]. do 2 (split; [reflexivity|]). split; [lia|]. split; [f_equal; lia|exact Pa]. }
    assert (Pc : exists u1, X.piece y u1 n n' /\ u1 = if X.over f' then D.Whole else D.Open).
    { destruct (Bs _ _ _ Pq) as (t & x0 & y0 & -> & _ & _ & Nx & _ & -> & _). cbn [X.dress X.closing] in H1. cbn zeta in H1. destruct (X.over f'); rewrite app_nil_r in H1; [eauto|]. destruct H1 as [(Z0 & _)|(_ & Pc)]; [|eauto]. destruct x0; [congruence|discriminate Z0]. }
    destruct Pc as (u1 & Pc & Eu1). destruct (XL.piece_fe _ _ _ _ _ _ Pc T Fe0 U0) as (e1 & V1 & _ & V3 & V4). apply (Two []); [rewrite app_nil_r; reflexivity| |intros i k m0 []].
    intros i k m0 q0 r0 r0' I Pq0. destruct (Nat.eq_dec i i0) as [->|Ni].
    + assert (Em : m0 = length l) by (pose proof (XL.fst_unique _ _ _ _ (XL.so_nd _ _ _ Sr) I I0) as Q; congruence). subst m0. destruct (Bs _ _ _ Pq0) as (t & x0 & y0 & -> & -> & Th & Nx & -> & -> & Lt & -> & [B1 (g & B2 & B2') (a & B3 & B3') B5 B6 B7 B8 B9]). exists e1, (t + length x0).
      destruct (B9 u cs _ _ _ _ eq_refl eq_refl eq_refl) as (_ & Us & _); [rewrite Ql, length_app; cbn; lia|]. destruct F as ((z & Ez) & _). split.
      * apply V4. right. auto.
      * eauto.
      * exact (Ask _ _ _ B3 B3').
      * exact B5.
      * exact B6.
      * rewrite V3, B7, <- app_assoc. f_equal. exact (body_next E u z g r0 _ x0 y0 t Ez _ B2 B2' Us Th Lt).
      * split; [exact Lt|]. rewrite V1, Eu1. unfold X.over. destruct (Z.leb_spec (Z.of_nat (length (O.resp_body (req_method q0) r0)) - Z.of_nat (t + length x0)) 0); [intros _; lia|discriminate].
      * intros u' cs' x' f0 c0 cl0 E1 [= <-] E3 L. rewrite set_head in E1. injection E1 as <- <-. cbn [X.t_ph] in E3. cbn [X.t_ph X.over] in E3; match type of E3 with context [Z.leb ?z0 ?z1] => destruct (Z.leb z0 z1) end; [discriminate E3|]. injection E3 as <- <- <-. split; [reflexivity|]. split; [|reflexivity]. cbn [X.reads X.u_used]. rewrite Us. lia.
    + revert Pq0. same_by M1 M2; [intros e X1; apply V4; left; auto|]. intros t St u' cs' x' f0 c0 cl0 E1 _ _ L. exfalso. cbn [X.p_cs] in E1. rewrite set_head in E1. injection E1 as <- <-. cbn [X.reads X.u_rd] in L.
      assert (Ll : length (if X.over f' then X.fin_at (X.u_rd u) (X.u_used u + m) else X.u_rd u) = S (length l)) by (destruct (X.over f'); [rewrite fin_len|]; rewrite Ql, length_app; cbn; lia). rewrite Ll in L. injection L as ->. destruct (Al _ _ _ I) as (-> & _). apply Ni. exact (XL.so_one _ _ _ Sr _ _ _ I I0).
  - (* PEof *) exfalso. destruct (flowing _ _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & _ & _). cbn [X.p_src] in I0. destruct (Al _ _ _ I0) as (-> & q & r & r' & e & t & Pa). destruct cs as [|v cs]; [discriminate H|]. injection H as ->.
    destruct (pa_stands _ _ _ _ _ _ _ _ _ Pa u cs _ _ _ _ eq_refl eq_refl eq_refl) as (_ & _ & Pf); [rewrite Ql, length_app; cbn; lia|discriminate Pf].
  - (* PCut *) destruct (flowing _ _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *. destruct (XL.piece_fe _ _ _ _ _ _ H0 T Fe0 U0) as (e1 & V1 & _ & V3 & V4). apply (Two []); [rewrite app_nil_r; reflexivity| |intros i k0 m0 []].
    intros i k0 m0 q0 r0 r0' I (e & t & [B1 B2 (a & B3 & B3') B5 B6 B7 B8 B9]). cbn [X.p_n] in *. destruct (Nat.eq_dec i i0) as [->|Ni].
    + assert (e = e0) as -> by (destruct Fe0, B1; congruence). exists e1, t. split; auto; [apply V4; right; auto|exact (Ask _ _ _ B3 B3')|rewrite V3, app_nil_r; exact B7|split; [exact (proj1 B8)|rewrite V1; discriminate]|]. intros u' cs' x' f0 c0 cl0 _ E2. discriminate E2.
    + exists e, t. split; auto; [apply V4; left; auto|exact (Ask _ _ _ B3 B3')|]. intros u' cs' x' f0 c0 cl0 _ E2. discriminate E2.
  - apply Still; [reflexivity|auto|discriminate].
  - apply Still; [reflexivity|auto|discriminate].
  - apply Still; [reflexivity|auto|discriminate].
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl E1 E2 E3. destruct cs as [|v cs]; [destruct k; discriminate H0|]. rewrite set_head in E1. destruct k as [|k]; injection E1 as <- <-; [injection H0 as ->|]; do 3 eexists; repeat split; cbn; eauto.
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl _ [= <-] E3. discriminate E3.
  - exact (Own H0 eq_refl eq_refl).
  - exact (Own H eq_refl eq_refl).
  - apply Still; [reflexivity|auto|discriminate].
  - apply Still; [reflexivity|auto|]. intros u' cs' x' f c cl E1 E2 E3. destruct cs as [|v cs]; [destruct k; discriminate H1|]. rewrite set_head in E1. destruct k as [|k]; injection E1 as <- <-; [injection H1 as ->|]; do 3 eexists; repeat split; cbn; eauto.
Unshelve. all: congruence.
Qed.
End PASS.

(** ** The errors that the proxy makes itself *)
Theorem own_made cd host p i : X.prun cd host p -> In (i, None) (X.p_src p) -> exists e m r, nth_error (D.s_resp (X.p_n p)) i = Some e /\ D.e_final e = true /\ D.e_upto e = D.Whole /\
  D.e_text e = O.resp_text m r /\ O.resp_ok r /\ 400 <= O.r_code r /\ forall k m0, ~ In (i, Some (k, m0)) (X.p_src p).
Proof.
  intros R I. enough (H : exists e m r, XL.FE (X.p_n p) i e /\ D.e_upto e = D.Whole /\ D.e_text e = O.resp_text m r /\ O.resp_ok r /\ 400 <= O.r_code r).
  { destruct H as (e & m & r & (E & F) & W & Tx & Ok & C). exists e, m, r. do 6 (split; [assumption|]). intros k m0 I'. pose proof (XL.fst_unique _ _ _ _ (XL.so_nd _ _ _ (proj1 (XL.px_src _ _ _ R))) I I') as Q. discriminate Q. }
  revert i I. induction R as [|p p' R IH S]; [intros i []|]. intros i I.
  assert (Old : In (i, None) (X.p_src p) -> exists e m r, XL.FE (X.p_n p') i e /\ D.e_upto e = D.Whole /\ D.e_text e = O.resp_text m r /\ O.resp_ok r /\ 400 <= O.r_code r).
  { intros I0. destruct (IH _ I0) as (e & m & r & (E & F) & W & H). destruct (XF.pstep_onward _ _ _ _ S) as (O1 & _). destruct (NgxFacts.on_resp _ _ O1 _ _ E) as (_ & e' & E' & _ & _ & Q). rewrite (Q W) in E'. exists e, m, r. split; [split; assumption|auto]. }
  assert (New : X.own (X.p_n p) (X.p_n p') -> exists e m r, XL.FE (X.p_n p') (length (D.s_resp (X.p_n p))) e /\ D.e_upto e = D.Whole /\ D.e_text e = O.resp_text m r /\ O.resp_ok r /\ 400 <= O.r_code r).
  { intros (h & b & m & r & A & Ok & C & Tx & _). destruct (XL.answer_at _ _ _ _ _ A) as (y & Er). exists (D.OutEv (D.now (X.p_n p)) true (h ++ b) D.Whole), m, r. split; [|split; [reflexivity|split; [exact Tx|auto]]].
    destruct A. subst a. split; [|reflexivity]. cbn [D.s_resp]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct S; cbn [X.p_n X.p_src] in *; try exact (Old I); apply in_app_or in I as [I|[Q|[]]]; try exact (Old I); try discriminate Q; injection Q as <-; apply New; assumption.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Sized := (jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Pass := (fun j : Jt => Passed hostv (jo_px j) (D.s_resp (jo_or j))).

Lemma pass_joint (j j' : Jt) : Dom j -> Step j j' -> AllPassed hostv (jo_px j) (D.s_resp (jo_or j)) ->
  (forall i k m q r r', In (i, Some (k, m)) (X.p_src (jo_px j)) -> Pass j i m q r r' -> Pass j' i m q r r') /\ AllPassed hostv (jo_px j') (D.s_resp (jo_or j')).
Proof.
  intros (J & Rc) S Al. pose proof (sized_joined _ _ _ _ _ _ J) as Jj. pose proof (fed _ _ _ _ _ _ Jj) as Fd. pose proof (px_of _ _ _ _ _ _ J) as R1. destruct (both_inv _ _ _ _ _ Ct1 Ct2 Nh Ex j J Rc) as ([G _ _ _] & Rd). cbn [jo_px jo_or] in Fd.
  destruct S as [c p r o x H|c p r o p' H _ _|c p r o x H|c p r o o' H _]; cbn [jo_px jo_or] in *; try (split; [auto|exact Al]).
  - exact (pass_step cd1 hostv _ _ _ R1 H Fd G Rd Al).
  - destruct (resp_grows _ _ _ H) as (x & ->). split; [intros i k m q r0 r' _; apply asked_more|]. intros i k m I. destruct (Al _ _ _ I) as (K & q & r0 & r' & P). split; [exact K|]. exists q, r0, r'. apply asked_more. exact P.
Qed.
Theorem all_passed j : Dom j -> AllPassed hostv (jo_px j) (D.s_resp (jo_or j)).
Proof.
  intros (J & Rc). revert Rc. induction J as [p o Ip Io _|j j' J IH S]; [cbn in Ip; subst; intros _ i k m []|]. intros Rc. pose proof (domain_front _ _ _ _ _ _ _ J S (conj (JoStep _ _ _ _ _ _ J S) Rc)) as Do. exact (proj2 (pass_joint _ _ Do S (IH (proj2 Do)))).
Qed.

(** From the client's request to the client's response, each link of the
    chain with the state that it is read from.
    [l]: the client's request, as the proxy read it; [a], [q]: what the proxy
    asked the origin; [g], [r]: what the origin gave; [x]: the proxy's record of
    reading it; [e], [r']: what the client is given. *)
Record Chain (j : Jt) (i m : nat) (l : D.life) (a : X.att) (q : request) (g : D.out_ev) (r : O.resp) (x : X.rd) (e : D.out_ev) (r' : O.resp) : Prop := mkChain {
  ch_given : nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e /\ D.e_final e = true;
  ch_client : nth_error (D.s_lives (X.p_n (jo_px j))) (D.e_no e) = Some l;
  ch_asked : nth_error (asked (jo_px j)) m = Some a /\ X.a_no a = D.e_no e /\ MadeOf hostv (jo_px j) a q;
  ch_origin : forall l', nth_error (D.s_lives (jo_or j)) m = Some l' -> SameRequest cd2 hostv (jo_px j) m l' a;
  ch_gave : nth_error (D.s_resp (jo_or j)) m = Some g /\ D.e_no g = m /\ O.resp_ok r /\ D.e_text g = O.resp_text (req_method q) r;
  ch_read : nth_error (answered (jo_px j)) m = Some x /\ X.r_for x = m /\ X.r_beg x = upto (D.s_resp (jo_or j)) m /\ (forall b, X.r_end x = Some b -> b = upto (D.s_resp (jo_or j)) (S m));
  ch_relays : Relays r r' /\ Pass j i m q r r';
  ch_text : (exists y, O.resp_text (req_method q) r' = D.e_text e ++ y) /\ starts (RH.resp_head r') (D.e_text e);
  ch_whole : (D.e_upto e = D.Whole <-> X.r_end x <> None) /\ (D.e_upto e = D.Whole -> D.e_text e = O.resp_text (req_method q) r') }.
Theorem passed_on j i k m : Dom j -> In (i, Some (k, m)) (X.p_src (jo_px j)) -> k = 0 /\ exists l a q g r x e r', Chain j i m l a q g r x e r'.
Proof.
  intros Do I. destruct (all_passed j Do _ _ _ I) as (-> & q & r & r' & e & t & Pa). split; [reflexivity|]. pose proof Pa as [(A1 & Fi) (g & A2 & A2') (a & A3 & A3') (A5 & _) A6 A7 (A8 & A8') _].
  destruct Do as (J & Rc). pose proof (px_of _ _ _ _ _ _ J) as R1. destruct (response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex j J Rc) as (_ & Ag). destruct (XF.iv_src _ _ (XF.px_inv _ _ _ R1) _ _ _ I) as (e1 & u & x & a1 & E1 & E2 & E3 & E4 & E5). assert (e1 = e) as -> by congruence.
  assert (Ex1 : nth_error (answered (jo_px j)) m = Some x) by (unfold answered; destruct (X.p_cs (jo_px j)); [discriminate E2|]; injection E2 as ->; exact E3). destruct (Ag _ _ Ex1) as (g1 & Eg & [S1 (S2 & S3) _ S6 _]). assert (g1 = g) as -> by congruence.
  assert (a1 = a) as -> by (unfold asked in A3; destruct (X.p_cs (jo_px j)); [discriminate E2|]; injection E2 as ->; congruence). destruct (XL.source_whole _ _ _ _ _ _ R1 I) as (e2 & u2 & x2 & W1 & _ & W2 & W3 & _ & W4). assert (e2 = e) as -> by congruence. assert (x2 = x) as -> by congruence.
  pose proof A3' as [(l & _ & _ & _ & _ & El & _) _]. rewrite E5 in El. pose proof (relays_text _ _ (req_method q) A6) as Bd. exists l, a, q, g, r, x, e, r'. split.
  - auto.
  - exact El.
  - auto.
  - intros l' El'. destruct (request_agree _ _ _ _ _ Ct1 Ct2 Nh _ (sized_joined _ _ _ _ _ _ J) Rc) as (_ & Rq). destruct (Rq _ _ El') as (a' & Ea' & Sm). cbn [jo_px] in *. replace a with a' by congruence. exact Sm.
  - auto.
  - split; [exact Ex1|]. split; [exact S2|]. split; [exact S1|]. intros b Eb. exact (proj1 (S6 _ Eb)).
  - split; [exact A6|]. exists e, t. exact Pa.
  - split; [|exists (firstn t (O.resp_body (req_method q) r)); exact A7]. exists (skipn t (O.resp_body (req_method q) r)). rewrite RH.resp_split, Bd, A7, <- app_assoc, firstn_skipn. reflexivity.
  - split; [tauto|]. intros W. rewrite A7, (A8' W), firstn_all, RH.resp_split, Bd. reflexivity.
Qed.
(** Once the head is given, it stays the same response; for ever, because one
    step is all steps. *)
Theorem passed_same j j' i k m q r r' : Dom j -> Step j j' -> In (i, Some (k, m)) (X.p_src (jo_px j)) -> Pass j i m q r r' -> In (i, Some (k, m)) (X.p_src (jo_px j')) /\ Pass j' i m q r r'.
Proof.
  intros Do S I P. split; [|exact (proj1 (pass_joint _ _ Do S (all_passed _ Do)) _ _ _ _ _ _ I P)]. destruct (step_px _ _ _ _ _ _ S) as [E|H]; [rewrite E; exact I|]. destruct (XF.pstep_onward _ _ _ _ H) as (_ & _ & M). exact (more_in _ _ _ M I).
Qed.
(** One response of the origin goes to one request of the client, and one
    request of the client has its response from one of the origin. *)
Theorem passed_apart j i i' m m' e e' : Dom j -> In (i, Some (0, m)) (X.p_src (jo_px j)) -> In (i', Some (0, m')) (X.p_src (jo_px j)) -> nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e -> nth_error (D.s_resp (X.p_n (jo_px j))) i' = Some e' ->
  (m = m' <-> D.e_no e = D.e_no e') /\ (m = m' <-> i = i').
Proof.
  intros (J & _) I I' E E'. pose proof (px_of _ _ _ _ _ _ J) as R1. pose proof (proj1 (XL.px_src _ _ _ R1)) as Sr. destruct (XL.so_of _ _ _ Sr _ _ _ I) as (e1 & _ & (F1 & F2) & _). destruct (XL.so_of _ _ _ Sr _ _ _ I') as (e2 & _ & (F1' & F2') & _).
  assert (Q : i = i' <-> m = m').
  { split; [intros <-; pose proof (XL.fst_unique _ _ _ _ (XL.so_nd _ _ _ Sr) I I') as Z; congruence|intros <-; exact (XL.so_one _ _ _ Sr _ _ _ I I')]. }
  split; [|tauto]. rewrite <- Q. split; [intros <-; congruence|]. intros N. apply (XL.place_unique (X.p_n (jo_px j)) _ _ e e' (XL.px_turns _ _ _ R1)); [split; congruence|split; congruence|exact N].
Qed.
End PAIR.
