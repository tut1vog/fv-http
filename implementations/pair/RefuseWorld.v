(** * DELTA-D1-A (file RefuseWorld): many clients, one nginx with its pool, and
      origins, where the proxy and the origins refuse requests

    [PoolWorld] with refusals on both sides.  The clients and the lines are as
    they are there.  The proxy does the steps of [NgxProxyWide.pwide] on its
    pool ([PoolRefuse]); each origin those of [NgxRefuse.wide]: an error page
    that it makes for a request that it refuses, as the last response of that
    connection, and what is dropped behind it.

    - [phist_r]: the executions, moment by moment; [phist_wide] (D1-09): each
      one of [PoolWorld] is one of these, with the same states;
    - [step_kinds] (D1-01): a step that is not one of [PoolWorld] is one of
      five: the proxy refuses, drops, answers without a head or hands over a
      request without a version; an origin refuses; an origin drops;
    - [basic_wide]: each program does a run of its own, and on each line what
      is got is a front part of what was written;
    - [px_refusal] (D1-02) and [or_refusal] (D1-03): a refusal by the one and
      by the other, in the joint state;
    - [or_refusal_of] (D1-04): which request of which client the origin has
      refused;
    - [made_by] (D1-06): who made a final answer, as the steps have it: the
      proxy, or a response read from a connection; it is never open
      ([made_known]) and the two exclude each other ([made_one]);
    - [front], [fact_stays] (D1-07): the facts at a moment are read from the
      state of that moment; what comes after does not take one back.

    Nothing here says that a response goes to the right client: it is not
    asked and no execution is left out for it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree.
From DMJoint Require Refused RefusedReads.
From IVPair Require Import ClientRun PoolView PoolPick PoolSides PoolLoans PoolMade PoolWorld PoolLinked PoolRefuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Module D := DMNginx.NgxSide.
Module O := DMNginx.NgxOrigin.
Module X := DMNgxProxy.NgxProxy.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Module NE := DMNginx.NgxEnds.
Module RJ := DMJoint.Refused.
Module NR := DMNginx.NgxRefuse.
Module NF := DMNginx.NgxFacts.
Module PW := DMNgxProxy.NgxProxyWide.

(** ** The last request on each connection, in the executions of [PoolView] *)
(** [Lies]: the requests on [c] lie one behind the other, and the last is the
    one that is written now.  One step keeps it, whatever steps were before,
    if no two clients have one connection ([Single]). *)
Definition Lies (s : mst) (c : nat) : Prop := exists t, Held_by s c t /\ forall u, nth_error (m_cs s) c = Some u -> Shape t u.
Lemma lies_start c : Lies m0 c.
Proof. exists None. split; [right; split; [intros k; discriminate|reflexivity]|intros u E; destruct c; discriminate E]. Qed.
Lemma lies_step cd host s c k p' : Single s -> X.pstep cd (zs host) (as_one s k) p' -> Alone s k p' -> Lies s c -> Lies (after s k p') c.
Proof.
  intros R S Al (t & Hb & Hc).
  destruct (held_next_by _ _ _ _ _ R Al Hb) as (H1 & H2). destruct (has_or cd host _ _ _ c S) as [Ha|(N & N')].
  - exists (only c (X.p_tx p')). split; [exact (H1 Ha)|]. cbn [after m_cs]. intros u' Eu'.
    assert (On : X.tx_on (q_tx (m_cl s k)) = Some c \/ X.tx_on (q_tx (m_cl s k)) = None) by (destruct Ha as [O|(O & _)]; auto).
    assert (Bf : forall u, nth_error (m_cs s) c = Some u -> Shape (moved 0 (q_tx (m_cl s k))) u).
    { intros u Eu. pose proof (Hc _ Eu) as Q. destruct On as [O|O]; [now rewrite <- (held_one_by _ _ _ _ R Hb O)|]. refine (shape_tx _ _ _ Q _ _); [|rewrite (moved_off _ O); discriminate].
      destruct Ha as [O2|(_ & O2)]; [congruence|]. rewrite (held_free_by _ _ _ _ _ Al Hb O O2). discriminate. }
    assert (Q1 : Shape (moved 0 (X.p_tx p')) u').
    { destruct (pick_step cd (zs host) c (as_one s k) p' S Ha) as [Q|Q].
      - assert (Q1 := f_equal X.p_cs Q). assert (Q2 := f_equal X.p_tx Q). cbn [pick X.p_cs X.p_tx as_one] in Q1, Q2. rewrite (con_there _ _ _ Eu') in Q1. unfold con_at in Q1. destruct (nth_error (m_cs s) c) as [u|] eqn:Eu; [|discriminate Q1]. injection Q1 as ->. rewrite Q2. exact (Bf _ eq_refl).
      - refine (shape_next cd (zs host) _ _ u' Q _ (con_there _ _ _ Eu')). cbn [pick as_one X.p_cs X.p_tx]. unfold con_at. destruct (nth_error (m_cs s) c) as [u|] eqn:Eu; [right|left; reflexivity]. exists u. split; [reflexivity|exact (Bf _ eq_refl)]. }
    destruct (on_dec c (X.p_tx p')) as [O|O]; [rewrite (only_on _ _ O); exact Q1|]. rewrite (only_off _ _ O). apply (shape_tx _ _ _ Q1); [|discriminate].
    destruct Ha as [O1|(_ & O1)]; [|contradiction]. destruct (on_keeps _ _ _ _ _ S O1) as [O2|O2]; [contradiction|]. rewrite (moved_off _ O2). discriminate.
  - destruct (H2 N N') as (Hb' & Or). exists t. split; [exact Hb'|]. intros u' Eu'. cbn [after m_cs] in Eu'. destruct (pick_other _ _ c _ _ S N N' _ Eu') as [Q|(v & Q & ->)]; cbn [as_one X.p_cs] in Q; [exact (Hc _ Q)|].
    destruct Or as [->|Or]; [|rewrite Eu', Q in Or; assert (Cv : X.closed v = v) by congruence; rewrite Cv; exact (Hc _ Q)]. destruct (Hc _ Q) as (A1 & A2). split; [|exact A2].
    destruct A1 as (l & a & q & X1 & _). exists l, a, q. split; [exact X1|]. split; discriminate.
Qed.
Theorem shape_all cd host s c : mrun cd (zs host) s -> Lies s c.
Proof. induction 1 as [|s k p' R IH S Al]; [apply lies_start|exact (lies_step _ _ _ _ _ _ (run_single _ _ _ R) S Al IH)]. Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation Owide := (NR.wide cd2 (sized_step cd2)).
Local Abbreviation pstep_w := (PoolWorld.pstep_w cc cd1 cd2 hostv).
Local Abbreviation phist_w := (PoolWorld.phist_w cc cd1 cd2 hostv).
Inductive pstep_r (w : world) : world -> Prop :=
| RwClient k e : let k' := kapply e (w_cl w k) in Kstep (cc k) e (w_cl w k) -> HFConn.Begins (c_all k') (D.s_wire (side w k)) ->
    HFConn.FinFrom (c_end (w_cl w k)) (c_end k') (D.s_shut (side w k) = true) (c_all k') (D.s_wire (side w k)) ->
    pstep_r w (World (put k (w_ev w k ++ [e]) (w_ev w)) (put k k' (w_cl w)) (w_px w) (w_or w))
| RwPool k p' : PW.pwide cd1 (zs hostv) (as_one (w_px w) k) p' -> Alone (w_px w) k p' -> D.covers_down (X.p_n p') (c_out (w_cl w k)) ->
    (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z) -> pstep_r w (World (w_ev w) (w_cl w) (after (w_px w) k p') (w_or w))
| RwOrigin c u o' : con w c = Some u -> Owide (w_or w c) o' -> (exists r, starts r (X.u_wire u) /\ D.covers_down o' r) -> pstep_r w (World (w_ev w) (w_cl w) (w_px w) (put c o' (w_or w))).
Definition phist_r : (nat -> world) -> nat -> Prop := Hist.Hist pstart_w pstep_r.

(** ** The executions without refusals (D1-09) *)
Lemma step_r w w' : mrun cd1 (zs hostv) (w_px w) -> pstep_w w w' -> pstep_r w w'.
Proof.
  intros R [k e k' K B F|k p' S Al Cv Cu|c u o' E S Cv].
  - exact (RwClient w k e K B F).
  - exact (RwPool w k p' (step_wide _ _ _ _ _ R S) Al Cv Cu).
  - exact (RwOrigin w c u o' E (NR.WBase _ _ _ _ S) Cv).
Qed.
Theorem phist_wide h M : phist_w h M -> phist_r h M.
Proof.
  intros H. split; [exact (Hist.hi_start _ _ _ _ H)|]. intros n L. apply step_r; [|exact (Hist.hi_step _ _ _ _ H n L)]. exact (ba_px _ _ _ _ (basic_all _ _ _ _ _ _ _ H (Nat.lt_le_incl _ _ L))).
Qed.
(** What a step is that [PoolWorld] does not have. *)
Inductive New_step (w w' : world) : Prop :=
| NewRefuse k : Refuses cd1 (w_px w) k (w_px w') -> w_or w' = w_or w -> New_step w w'
| NewDrop k a b : NR.Closing (side w k) -> w_px w' = after (w_px w) k (X.P (PW.drained (side w k) a b) (m_cs (w_px w)) None (q_src (m_cl (w_px w) k))) -> w_or w' = w_or w -> New_step w w'
| NewNine k n' : PW.nines cd1 (side w k) n' -> w_px w' = after (w_px w) k (X.P n' (m_cs (w_px w)) None (q_src (m_cl (w_px w) k))) -> w_or w' = w_or w -> New_step w w'
| NewHeadless k b u : PW.ServesNine (side w k) -> PW.answer9 b u (side w k) (side w' k) -> w_or w' = w_or w -> New_step w w'
| NewOrigin c : NR.last cd2 (w_or w c) (w_or w' c) -> w_px w' = w_px w -> (forall j, j <> c -> w_or w' j = w_or w j) -> New_step w w'
| NewOrDrop c : NR.Closing (w_or w c) -> NR.Frame (w_or w c) (w_or w' c) -> w_px w' = w_px w -> (forall j, j <> c -> w_or w' j = w_or w j) -> New_step w w'.
Theorem step_kinds w w' : pstep_r w w' -> pstep_w w w' \/ (w_ev w' = w_ev w /\ w_cl w' = w_cl w /\ New_step w w').
Proof.
  intros [k e k' K B F|k p' W Al Cv Cu|c u o' E S Cv].
  - left. exact (PwClient cc cd1 cd2 hostv w k e K B F).
  - remember (as_one (w_px w) k) as p eqn:Ep. destruct W as [p p' S _|n n' cs sr L N|n cs sr a b C Sh Go Lt Ea|n n' cs sr N|n n' cs sr no x p0 k0 ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f Aw|n n' cs sr N O|n n' cs sr no x p0 k0 ca u N E O|n n' cs sr no x p0 N O];
      [left; subst p; exact (PwPool cc cd1 cd2 hostv w k p' S Al Cv Cu)|right; split; [reflexivity|]; split; [reflexivity|]; injection Ep as -> -> Et ->..].
    + apply (NewRefuse _ _ k); [|reflexivity]. exists n'. rewrite <- Et. auto.
    + apply (NewDrop _ _ k a b C); reflexivity.
    + apply (NewNine _ _ k _ N); reflexivity.
    + eapply (NewHeadless _ _ k _ _ N); [|reflexivity]. cbn [w_px]. rewrite after_at. exact Aw.
    + destruct O as (m & r & A & _). eapply (NewHeadless _ _ k _ _ N); [|reflexivity]. cbn [w_px]. rewrite after_at. exact A.
    + destruct O as (m & r & A & _). eapply (NewHeadless _ _ k _ _ N); [|reflexivity]. cbn [w_px]. rewrite after_at. exact A.
    + destruct O as (m & r & A & _). eapply (NewHeadless _ _ k _ _ N); [|reflexivity]. cbn [w_px]. rewrite after_at. exact A.
  - destruct S as [S|L|a b C Sh Go Lt Ea Q]; [left; exact (PwOrigin cc cd1 cd2 hostv w c u o' E S Cv)|right; split; [reflexivity|]; split; [reflexivity|]..].
    + apply (NewOrigin _ _ c); cbn [w_or w_px]; [rewrite put_at; exact L|reflexivity|]. intros j N. now apply put_off.
    + apply (NewOrDrop _ _ c); cbn [w_or w_px]; [exact C| |reflexivity|intros j N; now apply put_off]. rewrite put_at, Q. split; cbn; auto using more_app. intros o Eo. exists o. auto.
Qed.

(** ** Each by itself, and the lines between them *)
Record Basic_r (w : world) : Prop := mkBasicR {
  br_px : wrun cd1 (zs hostv) (w_px w);
  br_own : forall k, Own (w_ev w k) (w_cl w k);
  br_up : forall k, exists z, octz (c_out (w_cl w k)) = D.s_got (side w k) ++ z;
  br_or : forall c, NR.wide_run cd2 (sized_step cd2) (w_or w c);
  br_none : forall c, con w c = None -> w_or w c = D.s0;
  br_sent : forall c u, con w c = Some u -> exists z, octz (X.u_wire u) = D.s_got (w_or w c) ++ z;
  br_got : forall c u, con w c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z }.
Lemma basic_start_r w : pstart_w w -> Basic_r w.
Proof.
  intros [A B C E]. split; rewrite ?C; try (intros c u Q; destruct c; discriminate Q).
  - constructor.
  - intros k. rewrite A, B. exact own_fresh.
  - intros k. rewrite B. exists []. reflexivity.
  - intros c. rewrite E. constructor.
  - auto.
Qed.
Lemma con_goes_r w k p' c : PW.pwide cd1 (zs hostv) (as_one (w_px w) k) p' -> match con w c with Some u => exists u', nth_error (X.p_cs p') c = Some u' /\ XF.UOn u u' | None => True end.
Proof. intros S. destruct (con w c) as [u|] eqn:E; [exact (wide_con _ _ _ _ S _ _ E)|exact Logic.I]. Qed.
Lemma basic_step_r w w' : pstep_r w w' -> Basic_r w -> Basic_r w'.
Proof.
  intros S [A B C E F G H]. destruct S as [k e k' K _ _|k p' S Al Cv Cu|c u o' Ec S (r & (z & Ez) & (z1 & Cv) & _)]; split; cbn [w_ev w_cl w_px w_or]; auto.
  - intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite !put_at; exact (ClientRun.own_step _ _ _ _ K (B k))|rewrite !put_off by exact N; apply B].
  - intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite put_at|rewrite put_off by exact N; apply C]. destruct (kapply_grows _ _ _ K) as ((x & Ex) & _). destruct (C k) as (z & Ez). unfold k'. rewrite Ex, octz_app, Ez, <- app_assoc. eauto.
  - exact (WRS _ _ _ _ _ A S Al).
  - intros j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|N]; [exact (proj1 Cv)|apply C].
  - intros c Q. apply F. pose proof (con_goes_r w k p' c S) as X1. destruct (con w c) as [u|]; [|reflexivity]. destruct X1 as (u' & X1 & _). cbn [after m_cs] in Q. congruence.
  - intros c u' Q. cbn [after m_cs] in Q. pose proof (con_goes_r w k p' c S) as X1. destruct (con w c) as [u|] eqn:Ec; [|rewrite (F _ Ec); exists (octz (X.u_wire u')); reflexivity].
    destruct X1 as (u1 & X1 & On). assert (u1 = u') as -> by congruence. destruct (XF.uo_wire _ _ On) as (x & ->). destruct (G _ _ Ec) as (z & Ez). rewrite octz_app, Ez, <- app_assoc. eauto.
  - intros j. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at; exact (NR.WRS _ _ _ _ (E c) S)|rewrite put_off by exact N; apply E].
  - intros j Q. rewrite put_off by congruence. exact (F _ Q).
  - intros j v Q. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact (G _ _ Q)]. assert (v = u) as -> by congruence. rewrite Ez, octz_app, Cv, <- app_assoc. eauto.
  - intros j v Q. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact (H _ _ Q)]. destruct (H _ _ Q) as (y & Ey).
    destruct (NF.on_wire _ _ (NR.wide_onward cd2 _ (RJ.sized_wide cd2) _ _ S)) as (x & ->). rewrite octz_app, Ey, <- app_assoc. eauto.
Qed.
Theorem basic_wide h M k : phist_r h M -> k <= M -> Basic_r (h k).
Proof. intros Hh K. exact (Hist.hist_all _ _ Basic_r h M basic_start_r (fun s s' J S => basic_step_r s s' S J) Hh k K). Qed.

(** ** A refusal by the proxy, in the joint state (D1-02) *)
Theorem px_refusal h M n k : phist_r h M -> n < M -> Refuses cd1 (w_px (h n)) k (w_px (h (S n))) -> w_or (h (S n)) = w_or (h n) ->
  let i := length (D.s_resp (side (h n) k)) in
  (* one whole final answer, for the request of client [k] behind those that were read whole *)
  (exists e, nth_error (D.s_resp (side (h (S n)) k)) i = Some e /\ D.e_no e = length (D.s_lives (side (h n) k)) /\ D.e_final e = true /\ D.e_upto e = D.Whole) /\
  (* the proxy has made it *)
  In (i, None) (q_src (m_cl (w_px (h (S n))) k)) /\
  (* no connection to an origin and no origin has taken part in it *)
  m_cs (w_px (h (S n))) = m_cs (w_px (h n)) /\ (forall j, j <> k -> m_cl (w_px (h (S n))) j = m_cl (w_px (h n)) j) /\
  Refused_client (w_px (h (S n))) k.
Proof.
  intros _ _ R _. destruct (refusal_apart _ _ _ _ R) as ((e & _ & _ & _ & _ & _ & _ & E1 & E2 & E3 & E4 & _) & Q1 & Q2 & Q3 & _ & Q4 & _). cbv zeta in *.
  split; [exists e; rewrite E1, nth_error_app2, Nat.sub_diag by lia; auto|]. split; [rewrite Q1; apply in_or_app; right; left; reflexivity|]. auto.
Qed.
(** It is always there to be taken: nothing but the client side is asked. *)
Theorem px_refusal_free w k n' : Basic_r w -> NR.last cd1 (side w k) n' -> ~ NE.Nine (side w k) -> q_tx (m_cl (w_px w) k) = None -> D.covers_down n' (c_out (w_cl w k)) ->
  exists w', pstep_r w w' /\ Refuses cd1 (w_px w) k (w_px w') /\ w_or w' = w_or w /\ w_cl w' = w_cl w.
Proof.
  intros B L N T Cv. eexists. split; [refine (RwPool w k (X.P n' (m_cs (w_px w)) None (q_src (m_cl (w_px w) k) ++ [(length (D.s_resp (side w k)), None)])) _ _ Cv _)|split; [exists n'; auto|split; reflexivity]].
  - unfold as_one. rewrite T. exact (PW.WRefuse _ _ _ _ _ _ L N).
  - intros j c Nj Tj. split; [reflexivity|discriminate].
  - exact (br_got _ B).
Qed.

(** ** A refusal by an origin (D1-03, D1-04) *)
Lemma open_run s : NR.wide_run cd2 (sized_step cd2) s -> ~ NR.Closing s -> O.origin_run cd2 s.
Proof.
  intros W N. destruct (NR.wide_split _ _ (RJ.sized_wide cd2) _ W) as [R|(_ & _ & _ & _ & _ & C & _)]; [|contradiction]. clear W. induction R as [|s s' _ IH S]; [constructor|].
  refine (O.ORS _ _ _ (IH _) S). intros C. apply N. destruct (RJ.sized_wide _ _ _ S) as [Sd|(h & b & u & A)]; [exact (proj1 (NR.side_closing _ _ _ Sd C))|].
  exfalso. destruct C as (o & E & Ho & _). destruct A. subst a. cbn in E. injection E as <-. discriminate Ho.
Qed.
Lemma or_before w c : Basic_r w -> ~ NR.Closing (w_or w c) -> O.origin_run cd2 (w_or w c).
Proof. intros B. exact (open_run _ (br_or _ B c)). Qed.
Lemma last_open s s' : NR.last cd2 s s' -> ~ NR.Closing s.
Proof. intros L (o & E & _ & _ & So & _). destruct L; cbn in E; injection E as <-; discriminate So. Qed.
(** The refusal: one whole final response, the last of that connection, for
    the request behind those that the origin has read whole.  The proxy, the
    clients and the other origins are as they were. *)
Theorem or_refusal h M n c : phist_r h M -> n < M -> NR.last cd2 (w_or (h n) c) (w_or (h (S n)) c) -> O.origin_run cd2 (w_or (h n) c) /\
  (exists e, D.s_resp (w_or (h (S n)) c) = D.s_resp (w_or (h n) c) ++ [e] /\ D.e_no e = length (D.s_lives (w_or (h n) c)) /\ D.e_final e = true /\ D.e_upto e = D.Whole) /\
  NR.Closing (w_or (h (S n)) c).
Proof.
  intros H L La. pose proof (basic_wide h M n H (Nat.lt_le_incl _ _ L)) as B. split; [exact (or_before _ _ B (last_open _ _ La))|]. split; [|exact (NR.last_closing _ _ _ La)].
  destruct (NR.last_at _ _ _ La) as (e & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _ & E3 & E4 & _). exists e. auto.
Qed.
(** Behind it the origin reads no request on this connection and gives no
    response. *)
Lemma or_stays w w' c : pstep_r w w' -> NR.Closing (w_or w c) -> NR.Closing (w_or w' c) /\ NR.Frame (w_or w c) (w_or w' c).
Proof.
  intros S C. destruct S as [k e k' _ _ _|k p' _ _ _ _|j u o' E S _]; cbn [w_or]; try (split; [exact C|apply NR.frame_refl]).
  destruct (Nat.eq_dec c j) as [->|N]; [rewrite put_at; exact (NR.closing_stays _ _ (RJ.sized_wide cd2) _ _ S C)|rewrite put_off by exact N; split; [exact C|apply NR.frame_refl]].
Qed.
Theorem or_refused_for_good h M n m c : phist_r h M -> n <= m -> m <= M -> NR.Closing (w_or (h n) c) -> NR.Closing (w_or (h m) c) /\ NR.Frame (w_or (h n) c) (w_or (h m) c).
Proof.
  intros H L Lm C. induction L as [|m L IH]; [split; [exact C|apply NR.frame_refl]|]. destruct (IH ltac:(lia)) as (C1 & F1). destruct (or_stays _ _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia)) C1) as (C2 & F2). split; [exact C2|exact (NR.frame_trans _ _ _ F1 F2)].
Qed.

Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
(** What the proxy read of each client can be passed on. *)
Definition Passable (s : mst) : Prop := forall k, Reach hostv (as_one s k).
(** The request that the origin refuses is there, and it is the one of the
    client that the connection was lent to for it: the place of the request on
    the connection is the same for both ends. *)
Theorem or_refusal_of w c s2 L : Basic_r w -> Passable (w_px w) -> No_nine (w_px w) -> wlrun cd1 (zs hostv) (w_px w) L -> NR.last cd2 (w_or w c) s2 -> ~ NE.Nine (w_or w c) ->
  let j := length (D.s_lives (w_or w c)) in
  exists u a k, con w c = Some u /\ nth_error (X.u_att u) j = Some a /\ nth_error (m_who (w_px w) c) j = Some k /\ nth_error (loans c L) j = Some (k, X.a_no a) /\ XF.Asked (zs hostv) (side w k) (X.a_no a) (X.a_text a).
Proof.
  intros B Do Nn RL La N9. cbv zeta. destruct (unrefused _ _ _ (br_px _ B) Nn) as (r & Rr & [E1 E2 E3]).
  assert (Dr : forall k, Reach hostv (as_one r k)) by (intros k; pose proof (Do k) as X; unfold Reach in *; cbn [as_one X.p_n] in *; destruct (E3 k) as [->|(_ & _ & ->)]; exact X).
  pose proof (or_before _ _ B (last_open _ _ La)) as R2.
  destruct (shape_all _ _ _ c Rr) as (t & _ & Sh).
  destruct (twin_sends cd1 hostv Ct1 Nh r Rr Dr c (w_or w c) t) as [(qs & Fq) _ (z & Ew) _].
  { intros u E. split; [exact (Sh _ E)|]. rewrite E1 in E. exact (br_sent _ B _ _ E). }
  { intros E. rewrite E1 in E. now rewrite (br_none _ B _ E). }
  pose proof (texts_read _ _ _ Fq) as Os.
  assert (Rf : exists o s3 code hd nine, D.s_cur (w_or w c) = Some o /\ D.o_left o = true /\ NR.refuses cd2 (D.o_c o) s3 code hd nine).
  { destruct La as [s0 s3 z0 hd nine kp bg at0 tb nx out g w0 t0 ls E F h b r0 H1|s0 v kp bg at0 tb nx out g w0 t0 ls E F h b H1]; [do 5 eexists; split; [reflexivity|]; split; [reflexivity|exact H1]|].
    exfalso. apply N9. do 2 eexists. split; [reflexivity|]. split; [reflexivity|exact H1]. }
  destruct Rf as (o & s3 & code & hd & nine & Eo & Lo & Rf). pose proof Ct2 as Cx. destruct Cx as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  destruct (RefusedReads.origin_refuses on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z o _ _ _ _ R2 Ew Eo Lo Rf) as (x & Ex & _).
  rewrite nth_error_map in Ex. unfold asked, twin in Ex. cbn [X.p_cs] in Ex. unfold con_at in Ex. rewrite E1 in Ex. destruct (con w c) as [u|] eqn:Eu; [|destruct (length _); discriminate Ex].
  set (j := length (D.s_lives (w_or w c))) in *.
  assert (Ea : exists a, nth_error (X.u_att u) j = Some a) by (destruct (nth_error (X.u_att u) j) as [a|] eqn:Q; [eauto|exfalso; cbn [X.u_att] in Ex; rewrite renum_nth, Q in Ex; discriminate Ex]).
  destruct Ea as (a & Ea). destruct (wide_asked _ _ _ _ _ _ _ (br_px _ B) Eu Ea) as (k & Wk & Ask). exists u, a, k. do 3 (split; [first [reflexivity|assumption]|]). split; [|exact Ask].
  apply (wide_loan _ _ _ _ _ _ _ _ RL). split; [exact Wk|]. eauto.
Qed.

(** ** Who made an answer (D1-06) *)
(** As the steps have it.  [Self]: nginx made it, and no connection was read
    for it.  [Passed c m r]: it was made from response [m] on connection [c],
    which was read for request [r] there. *)
Inductive maker := Self | Passed (c m r : nat).
Definition made_by (w : world) (k i : nat) (x : maker) : Prop := match x with
  | Self => In (i, None) (q_src (m_cl (w_px w) k))
  | Passed c m r => In (i, Some (c, m)) (q_src (m_cl (w_px w) k)) /\ exists u d, con w c = Some u /\ nth_error (X.u_rd u) m = Some d /\ X.r_for d = r end.
(** Each final answer that there is has its maker. *)
Theorem made_known w k i e : Basic_r w -> nth_error (D.s_resp (side w k)) i = Some e -> D.e_final e = true -> exists x, made_by w k i x.
Proof.
  intros B E F. destruct (wide_entry _ _ _ _ _ _ (br_px _ B) E F) as ([[c m]|] & I & _); [|exists Self; exact I].
  destruct (wide_from _ _ _ _ _ _ _ (br_px _ B) I) as (u & d & _ & _ & U & D & _). exists (Passed c m (X.r_for d)). split; [exact I|]. eauto.
Qed.
Lemma made_final w k i x : Basic_r w -> made_by w k i x -> exists e, nth_error (D.s_resp (side w k)) i = Some e /\ D.e_final e = true.
Proof.
  intros B I. destruct (po_seen _ _ (wide_all _ _ _ (br_px _ B)) k) as (vs & vt & vr & pl & A). pose proof (xw_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ A)) as G.
  assert (J : exists d, In (i, d) (q_src (m_cl (w_px w) k))) by (destruct x as [|c m r]; [eauto|destruct I as (I & _); eauto]). destruct J as (d & J). rewrite (se_src _ _ _ _ _ _ _ _ _ A) in J. apply in_map_iff in J as ([j0 o] & E & J).
  assert (j0 = i) as -> by (pose proof (src_place pl (j0, o)) as Q; rewrite E in Q; symmetry; exact Q).
  destruct o as [[v m1]|]; [destruct (XL.so_of _ _ _ (PW.go_src _ _ G) _ _ _ J) as (e & _ & (X1 & X2) & _)|destruct (XL.so_own _ _ _ (PW.go_src _ _ G) _ J) as (e & (X1 & X2) & _)]; exists e; auto.
Qed.
Theorem made_one w k i x y : Basic_r w -> made_by w k i x -> made_by w k i y -> x = y.
Proof.
  intros B I J. destruct (made_final _ _ _ _ B I) as (e & E & F). destruct (wide_entry _ _ _ _ _ _ (br_px _ B) E F) as (o & _ & U).
  destruct x as [|c m r], y as [|c' m' r']; cbn in I, J; [reflexivity|destruct J as (J & _); discriminate (eq_trans (U _ I) (eq_sym (U _ J)))|destruct I as (I & _); discriminate (eq_trans (U _ I) (eq_sym (U _ J)))|].
  destruct I as (I & u & d & E1 & E2 & <-), J as (J & u' & d' & E1' & E2' & <-). pose proof (eq_trans (U _ I) (eq_sym (U _ J))) as Q. injection Q as <- <-. congruence.
Qed.
(** One from a connection: whose request it was read for, and that it is the
    request that is answered. *)
Theorem made_for w L k i c m r : Basic_r w -> wlrun cd1 (zs hostv) (w_px w) L -> made_by w k i (Passed c m r) -> exists e, nth_error (D.s_resp (side w k)) i = Some e /\ nth_error (loans c L) r = Some (k, D.e_no e).
Proof.
  intros B RL (I & u & d & U & D & <-). destruct (wide_from _ _ _ _ _ _ _ (br_px _ B) I) as (u' & d' & a & e & U' & D' & _ & A & W & E & N & _). assert (u' = u) as -> by congruence. assert (d' = d) as -> by congruence.
  exists e. split; [exact E|]. apply (wide_loan _ _ _ _ _ _ _ _ RL). split; [exact W|]. eauto.
Qed.
(** An error page of the origin that the proxy has passed on, and one that the
    proxy has made itself, are told apart by this alone: the one was read for
    a loan, the other for none. *)
Corollary not_both w k i c m r : Basic_r w -> made_by w k i Self -> ~ made_by w k i (Passed c m r).
Proof. intros B I J. discriminate (made_one _ _ _ _ _ B I J). Qed.

(** ** A moment (D1-07) *)
(** An execution up to any moment is an execution. *)
Theorem front h M n : phist_r h M -> n <= M -> phist_r h n.
Proof. intros [I St] L. split; [exact I|]. intros j Lj. apply St. lia. Qed.
Lemma src_more s s' : PW.pwide cd1 (zs hostv) s s' -> More (X.p_src s) (X.p_src s').
Proof.
  intros W. destruct (PW.headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & _ & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & _ & -> & ->)|(s1 & S & _ & _ & _ & _ & ->)]]]]; try apply more_app; try apply more_refl; destruct S; cbn [X.p_src]; first [apply more_refl|apply more_app].
Qed.
(** What one moment says of who made an answer stays: it is read from that
    moment, and no later step changes it. *)
Lemma fact_step w w' k i x : pstep_r w w' -> made_by w k i x -> made_by w' k i x.
Proof.
  intros S. destruct S as [j e k' _ _ _|j p' W _ _ _|c u o' _ _ _]; try (intros I; exact I).
  assert (Sm : forall d, In (i, d) (q_src (m_cl (w_px w) k)) -> In (i, d) (q_src (m_cl (after (w_px w) j p') k))).
  { intros d I. destruct (Nat.eq_dec k j) as [->|N]; [rewrite after_at|rewrite after_off by exact N; exact I]. destruct (src_more _ _ W) as (z & E). cbn [as_one X.p_src q_src] in *. rewrite E. apply in_or_app. auto. }
  destruct x as [|c m r]; [exact (Sm None)|]. intros (I & u & d & U & D & <-). split; [exact (Sm _ I)|]. destruct (wide_con _ _ _ _ W _ _ U) as (u' & U' & On). destruct (XF.uo_rd _ _ On _ _ D) as (d' & D' & (_ & _ & Q & _)). exists u', d'. cbn. auto.
Qed.
Theorem fact_stays h M n m k i x : phist_r h M -> n <= m -> m <= M -> made_by (h n) k i x -> made_by (h m) k i x.
Proof. intros H L Lm I. induction L as [|m L IH]; [exact I|]. exact (fact_step _ _ _ _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia)) (IH ltac:(lia))). Qed.
(** And it was not said before the answer was there. *)
Theorem fact_when h M n k i x : phist_r h M -> n <= M -> made_by (h n) k i x -> exists e, nth_error (D.s_resp (side (h n) k)) i = Some e /\ D.e_final e = true.
Proof. intros H L. exact (made_final _ _ _ _ (basic_wide h M n H L)). Qed.
End WORLD.
