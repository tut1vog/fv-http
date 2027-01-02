(** * DELTA-O92 (file OldTwo): the older instances in the latest model

    Each instance of D1 and D2 that stands for a mechanism, with the limits and
    the time limits of nginx at their defaults.  A theorem has the statement of
    the instance as it was, and says besides that its execution, moment by
    moment, is one of [CacheWorld.qhist] ([OldOne.Kept_in]): the same states of
    the clients, the proxy and the origins, in the same order.

    - [two_clients_kept] ([PoolTwo.two_clients]);
    - [beside_a_refusal_kept], [refused_by_origin_kept] ([RefuseTwo]);
    - [chunks_beside_kept] ([ChunkTwo]);
    - [outside_beside_kept], [hundred_beside_kept], [loose_through_kept],
      [meant_else_kept] ([OuterTwo]).

    All of it is at time 0, and no note names a timer.  So this says that the
    limits do not take the instance away; it does not say how long it may
    last.  In the first five nginx closes the connection of client 0 at the
    start, while the connection to the origin stays: by [OldEnd.not_by_keep]
    this is not keepalive_timeout.  [ServeTwo.may_end] needs a timer and is not here:
    see [OldEnd].  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed Exec Sound.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyWide NgxProxyChunk.
From IVLife Require NgxJoint.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require ReqAgree ReqMade ChunkRun ChunkPass LooseRun WidePass.
From IVPair Require Import Near PoolView PoolLoans PoolWorld WholeWit PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require Import TryRule TryConn TryBook TcpLine TcpWorld TcpFail TcpLift LifeWorld LifeOld CapWorld CapTime CapOld CacheWorld CacheOld OldKept OldOne.
From IVPair Require ClientRun PoolTwo RefuseTwo ChunkTwo OuterTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module YW := DMNgxProxy.NgxProxyWide.
Module RQ := DMJoint.ReqAgree.
Module CX := DMJoint.ChunkRun.
Module LR := DMJoint.LooseRun.
Module NB := DMNginx.NgxChunk.
Module C2 := IVPair.ChunkTwo.

(** ** One client more *)

(** ** One connection, still open *)
Section ONE.
Variables (rd : nat -> reading) (cd1 cd2 : code) (hostv : bytes) (ph : nat).
Local Abbreviation Hist_o := (phist_o rd cd1 cd2 hostv).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation zh := (zs hostv).
Lemma near_gone n : Near n -> Tight n -> k_gone (s_ctl n) = false.
Proof. intros ([E|G] & _) [C|(N & _)]; [rewrite C; reflexivity|contradiction|rewrite C; reflexivity|exact G]. Qed.
(** What the last state has to say. *)
Record Slim (w : oworld) : Prop := mkSlim {
  sl_seen : forall k, seen (o_ev w k) = EOpen; sl_near : forall k, Near (side_o w k); sl_or : Near (o_or w 0);
  sl_one : len (m_cs (o_px w)) <= 1; sl_att : forall u, In u (m_cs (o_px w)) -> len (X.u_att u) <= 2 }.
Lemma slim_back h M i : Hist_o h M -> Slim (h M) -> Near (back (h M) i).
Proof.
  intros H S. destruct i as [k|[|c]]; cbn [back]; [exact (sl_near _ S k)|exact (sl_or _ S)|]. pose proof (outer_base _ _ _ _ _ _ M H (le_n M)) as B.
  assert (E : o_or (h M) (Datatypes.S c) = s0); [|rewrite E; exact near0]. refine (bo_none _ _ _ _ B (Datatypes.S c) _). apply nth_error_None. cbn. pose proof (sl_one _ S). lia.
Qed.
Theorem slim_kept h M : Hist_o h M -> Slim (h M) -> Settled h M -> Well_shut h M -> Kept_in rd cd1 cd2 hostv dcaps ph h M.
Proof.
  intros H S Se Ws. apply one_kept; [exact H| |exact Se|exact Ws|exact (sl_one _ S)| |].
  - split; [exact (sl_seen _ S)|]. intros i. exact (near_gone _ (slim_back _ _ i H S) (tight_all _ _ _ _ h M M i H (le_n M))).
  - intros i. pose proof (proj2 (slim_back _ _ i H S)). lia.
  - intros d. unfold CapWorld.asks, PoolView.asked_on. destruct (nth_error (m_cs (o_px (h M))) d) as [u|] eqn:E; [|lia]. pose proof (sl_att _ S u (nth_error_In _ _ E)). lia.
Qed.
(** The connection is still open at the end. *)
Corollary near_kept h M : Hist_o h M -> OuterTwo.All_near (h M) -> Kept_in rd cd1 cd2 hostv dcaps ph h M.
Proof.
  intros H (A & B & C & D). apply slim_kept; [exact H| | |left; intros u E; exact (proj1 (D u (nth_error_In _ _ E)))].
  - split; [intros k; exact (proj1 (A k))|intros k; exact (proj2 (A k))|exact B|exact C|intros u I; exact (proj2 (D u I))].
  - apply (none_settled _ _ _ _ _ _ H). intros c u E (O & _). rewrite (proj1 (D u (nth_error_In _ _ E))) in O. discriminate O.
Qed.

(** ** A response of known length on a connection that is then closed *)
Definition Long (t : option X.tx) (c : nat) : Prop := forall x, t = Some x -> X.tx_on t = Some c -> match X.t_ph x with X.TBody _ f _ _ => f <> X.FEnd | X.TDone _ _ => True | _ => False end.
Lemma eat_long f a m y f' : X.eat f a m y f' -> f <> X.FEnd -> f' <> X.FEnd.
Proof. intros E. destruct E; congruence. Qed.
Lemma long_step p p' c : Y.pbody cd1 zh p p' -> X.tx_on (X.p_tx p) = Some c -> Long (X.p_tx p) c -> X.tx_on (X.p_tx p') = Some c -> Long (X.p_tx p') c.
Proof.
  intros S T L T'. destruct (Y.conns_shadow _ _ _ _ S) as [(_ & E)|(s1 & S1 & _ & E)]; rewrite E in *; [exact L|]. clear S E. unfold Long in *.
  destruct S1; cbn [X.p_tx] in *; try exact L; try discriminate; intros z Ez Tz; injection Ez as <-; specialize (L _ eq_refl T); cbn [X.t_ph] in *; try exact L; try contradiction; try congruence.
  match goal with |- context [NgxProxy.over ?f] => destruct (NgxProxy.over f) end; [exact Logic.I|]. eapply eat_long; eassumption.
Qed.
(** Only the close of the origin ends a body without a length. *)
Lemma body_eof p p' c x f0 co cl : Y.pbody cd1 zh p p' -> FineAt p c -> X.p_tx p = Some x -> X.t_ph x = X.TBody c f0 co cl -> X.tx_on (X.p_tx p') = None -> fate_of p p' c = FDone -> f0 = X.FEnd.
Proof.
  intros S F E Ph T' Q. assert (T : X.tx_on (X.p_tx p) = Some c) by (rewrite E; cbn; now rewrite Ph).
  destruct (Y.conns_shadow _ _ _ _ S) as [(_ & X0)|(s1 & S1 & C & X0)]; [congruence|]. unfold fate_of in Q. rewrite C in Q. rewrite X0 in T'. rewrite E, Ph in Q. clear S C X0.
  destruct S1; cbn [X.p_tx X.p_cs X.p_n] in *; try congruence; try discriminate T'; injection E as <-; cbn [X.t_ph] in Ph; try discriminate Ph; subst; try (cbn in T', T; congruence).
  - destruct (NgxProxy.over f'); discriminate T'.
  - injection Ph as -> _ _ _. exfalso. pose proof (fc_on _ _ _ (F u H) _ eq_refl T) as O. unfold NgxProxyLife.On in O. cbn [X.t_ph] in O. destruct O as (_ & _ & l & r & El & _ & Er & _).
    destruct (s_shut n); [discriminate Q|]. unfold last_ended in Q. rewrite (NgxProxyFacts.setn_at _ _ _ _ H) in Q. cbn [X.closed X.u_rd] in Q. rewrite El, rev_app_distr in Q. cbn [rev app] in Q. rewrite Er in Q. discriminate Q.
  - rewrite H in Q. discriminate Q.
Qed.
Lemma one_settled h M n2 k : Hist_o h M -> n2 <= M -> (forall u, con_o (h n2) 0 = Some u -> X.u_open u = true) -> con_o (h n2) 0 <> None -> len (m_cs (o_px (h M))) <= 1 -> CapWorld.asks (h M) 0 <= CapWorld.asks (h n2) 0 ->
  (forall j, j <> k -> X.tx_on (tx_of (h n2) j) <> Some 0) -> Long (tx_of (h n2) k) 0 -> Settled h M.
Proof.
  intros H L2 Op Ex One Asks Oth Lo n j c Ln B. exfalso.
  pose proof (Hist.hi_step _ _ _ _ H n Ln) as St. pose proof (pool_run _ _ _ _ _ _ n H ltac:(lia)) as Rn.
  destruct (body_over _ _ _ _ _ _ _ _ Rn St B) as (u & U & Ov). destruct (over_on _ _ _ _ _ _ (Datatypes.S n) M c u H Ln (le_n M) U Ov) as (v & V & _).
  assert (c = 0) as -> by (destruct c as [|c]; [reflexivity|]; assert (Datatypes.S c < len (m_cs (o_px (h M)))) by (apply nth_error_Some; unfold con_o in V; congruence); lia).
  destruct (Nat.lt_ge_cases n n2) as [Lt|Ge].
  { destruct (over_on _ _ _ _ _ _ (Datatypes.S n) n2 0 u H Lt L2 U Ov) as (w & W & (O & _)). rewrite (Op w W) in O. discriminate O. }
  assert (Mono : forall a b, a <= b -> b <= M -> CapWorld.asks (h a) 0 <= CapWorld.asks (h b) 0).
  { intros a b Lab Lb. induction Lab as [|b Lab IH]; [lia|]. specialize (IH ltac:(lia)). destruct (lent_all _ _ _ _ _ _ 0 (Hist.hi_step _ _ _ _ H b Lb)) as [E _ _|E _ _ _]; lia. }
  assert (J : forall m, n2 <= m -> m <= n -> (forall j, j <> k -> X.tx_on (tx_of (h m) j) <> Some 0) /\ Long (tx_of (h m) k) 0).
  { intros m Lm. induction Lm as [|m Lm IH]; intros Lmn; [split; assumption|]. destruct (IH ltac:(lia)) as (IA & IB). pose proof (Hist.hi_step _ _ _ _ H m ltac:(lia)) as Sm.
    destruct (lent_all _ _ _ _ _ _ 0 Sm) as [_ _ Ho|E _ _ _]; [|pose proof (Mono n2 m Lm ltac:(lia)); pose proof (Mono (Datatypes.S m) M ltac:(lia) (le_n M)); lia].
    split; [intros i Ni T; exact (IA i Ni (Ho i T))|]. intros x Ex_ T. pose proof (Ho k T) as T0. revert x Ex_ T. unfold tx_of in *.
    destruct Sm as [i e ev _ _ _ _|i p' P _ _ _|d q o' _ _ _]; cbn [o_px] in *; try exact IB. destruct (Nat.eq_dec k i) as [->|Ni]; [|rewrite after_off by exact Ni; exact IB].
    rewrite after_at. cbn [q_tx]. intros x Ex_ T. exact (long_step _ _ 0 P T0 IB T x Ex_ T). }
  destruct (J n Ge (le_n n)) as (JA & JB). destruct B as (En & F & x & f0 & co & cl & E & Ph). destruct (Nat.eq_dec j k) as [->|Nj]; [|exact (JA j Nj (proj1 En))].
  specialize (JB x E (proj1 En)). rewrite Ph in JB. apply JB. destruct (ends_who _ _ _ _ _ _ _ _ St En) as (p' & P & Ew & T' & Aa).
  assert (Fa : FineAt (as_one (o_px (h n)) k) 0) by (apply (pool_fine _ _ _ Rn); intros i Ni Ti; apply Ni; exact (body_single _ _ _ Rn _ _ _ Ti (proj1 En))).
  rewrite Ew in F. cbn [o_px] in F. rewrite Aa in F. exact (body_eof _ _ _ x f0 co cl P Fa E Ph T' F).
Qed.
End ONE.

(** ** The instances *)
Section WIT.
Variables (ro : rrole) (lv : level) (ph : nat).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation made := made_by.
Local Abbreviation Took0 := (fun w k z => Took cdp w k 0 0 z).
Local Abbreviation Kept := (fun h M => Kept_in rfc cdp cdr hostb dcaps ph (fun n => OuterWorld.lift (h n)) M).
Import PoolTwo RefuseTwo ChunkTwo.
Local Abbreviation side_ := (fun w k => q_n (m_cl (w_px w) k)).

Lemma kept_c h M : phist_c cc cdp cdr hostb h M -> (forall k, Near (side_ (h M) k)) -> Near (w_or (h M) 0) -> (forall k, seen (outer (w_ev (h M) k)) = EOpen) -> (exists u, m_cs (w_px (h M)) = [u] /\ X.u_open u = true /\ len (X.u_att u) <= 2) -> Kept h M.
Proof.
  intros H Nk No Se (u & E & O & A). destruct (strict_outer _ _ _ _ _ _ H) as (Ho & _). apply near_kept; [exact Ho|]. split; [intros k; split; [exact (Se k)|exact (Nk k)]|]. split; [exact No|]. cbn [OuterWorld.lift o_px]. rewrite E. split; [cbn; lia|intros v [<-|[]]; split; assumption].
Qed.

(** DELTA-M1: two clients on one connection to the origin. *)
Theorem two_clients_kept : exists h M m L, phist_w cc cdp cdr hostb h M /\ Twice_used (h M) tB /\
  (* before client 1 did anything: the side to client 0 is closed, the connection to the origin is open *)
  m <= M /\ w_ev (h m) 1 = [] /\ s_shut (q_n (m_cl (w_px (h m)) 0)) = true /\ m_cs (w_px (h m)) = [first_] /\ X.u_open first_ = true /\
  (* the loans say whose each request is *)
  lrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\
  (* in the latest model *)
  Kept h M.
Proof.
  destruct (two_clients_near ro lv) as (h & M & m & L & H & Tw & Lm & Em & Sh & Cm & Uo & Lr & Ln & Nk & No).
  exists h, M, m, L. repeat (split; [assumption|]). apply kept_c; [exact (phist_chunks _ _ _ _ _ _ (phist_wide _ _ _ _ _ _ H))|exact Nk|exact No| |exists (both a2'); split; [exact (tu_conn _ _ Tw)|split; [reflexivity|cbn; lia]]].
  intros [|[|k]]; [rewrite (proj2 (proj2 (tu_first _ _ Tw)))|rewrite (proj2 (proj2 (tu_second _ _ Tw)))|rewrite (proj1 (tu_rest _ _ Tw (Datatypes.S (Datatypes.S k)) ltac:(lia)))]; vm_compute; reflexivity.
Qed.

(** DELTA-M2: a refusal of nginx, between the two. *)
Theorem beside_a_refusal_kept : exists h n0 n1 n2 M, phist_r cc cdp cdr hostb h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (* before the refusal: the request of client 2 has come, and no answer is there *)
  (w_ev (h n1) 2 = WF.u1 /\ (forall i x, ~ made (h n1) 2 i x)) /\
  (* the refusal: a page of the proxy, no connection used, the origin as it was *)
  (Refuses cdp (w_px (h n1)) 2 (w_px (h (Datatypes.S n1))) /\ made (h (Datatypes.S n1)) 2 0 Self /\ m_cs (w_px (h (Datatypes.S n1))) = [first_] /\ w_or (h (Datatypes.S n1)) = w_or (h n1)) /\
  (* client 2 has read the page and its side is closed; client 1 has done nothing so far *)
  (w_ev (h n2) 2 = WF.u2 /\ s_shut (side_ (h n2) 2) = true /\ w_ev (h n2) 1 = [] /\ m_cs (w_px (h n2)) = [first_]) /\
  (* client 1 has used the connection, and each answer has its own maker *)
  (w_ev (h M) 1 = tB /\ m_cs (w_px (h M)) = [both a2'] /\ m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = both_given /\
   made (h M) 0 0 (Passed 0 0 0) /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 2 0 Self /\ w_ev (h M) 2 = WF.u2) /\
  (* in the latest model *)
  Kept h M.
Proof.
  destruct (beside_a_refusal_near ro lv) as (h & n0 & n1 & n2 & M & H & L1 & L2 & L3 & A0 & A1 & A2 & A3 & A4 & Nk & No & Ev).
  exists h, n0, n1, n2, M. repeat (split; [assumption|]). apply kept_c; [exact (phist_chunks _ _ _ _ _ _ H)|exact Nk|exact No| |exists (both a2'); split; [exact (proj1 (proj2 A4))|split; [reflexivity|cbn; lia]]].
  intros k. destruct (Ev k) as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity.
Qed.

(** DELTA-M2: a refusal of the origin, in answer to client 1.  The connection is closed then. *)
Theorem refused_by_origin_kept : exists h n0 n1 n2 M L, phist_r cc cdp cdr hostb h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (* before the refusal: client 1's request is written on that connection, and nobody has made an answer *)
  (w_ev (h n1) 1 = OF.u1 /\ m_cs (w_px (h n1)) = [ucL (octz wdown) PairTwo.n1 [rd1] true] /\ (forall i x, ~ made (h n1) 1 i x)) /\
  (* the refusal: a response of the origin; the proxy knows nothing of it *)
  (NR.last cdr (w_or (h n1) 0) (w_or (h (Datatypes.S n1)) 0) /\ w_px (h (Datatypes.S n1)) = w_px (h n1) /\ s_resp (w_or (h (Datatypes.S n1)) 0) = [e1; eO] /\ (forall i x, ~ made (h (Datatypes.S n1)) 1 i x)) /\
  (* the answer is under way: its head is there and its maker is known *)
  (made (h n2) 1 0 (Passed 0 1 1) /\ s_resp (side_ (h n2) 1) = [OutEv 0 true RR.pdown NgxSide.Open] /\ s_shut (w_or (h n2) 0) = true /\ w_ev (h n2) 1 = OF.u1) /\
  (* the end: client 1 has the answer, and the connection is closed with two requests and two responses *)
  (w_ev (h M) 1 = OF.u2 /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 0 0 (Passed 0 0 0) /\ s_resp (side_ (h M) 1) = [OutEv 0 true RR.ptext Whole] /\ m_cs (w_px (h M)) = [shutL] /\ X.u_open shutL = false /\
   m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = [e1; eO] /\ s_shut (w_or (h M) 0) = true) /\
  (* whose each request was: each is request 0 of its client *)
  wlrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\
  (* in the latest model *)
  Kept h M.
Proof.
  destruct (refused_by_origin_near ro lv) as (h & n0 & n1 & n2 & M & L & H & L1 & L2 & L3 & A0 & A1 & A2 & A3 & A4 & Lr & Ln & (Cs & (x & Tx & Ph) & Oth) & Nk & No & Ev).
  exists h, n0, n1, n2, M, L. repeat (split; [assumption|]). destruct (strict_outer _ _ _ _ _ _ (phist_chunks _ _ _ _ _ _ H)) as (Ho & _). assert (Cm : m_cs (w_px (h M)) = [shutL]) by apply A4.
  apply slim_kept; [exact Ho| | |right; exists n2, 1; split; [exact L3|]; split; [cbn [quit]; unfold con_o; cbn [OuterWorld.lift o_px]; rewrite Cs; reflexivity|right; exists x; split; [exact Tx|rewrite Ph; exact Logic.I]]].
  - split; [|exact Nk|exact No|cbn [OuterWorld.lift o_px]; rewrite Cm; cbn; lia|cbn [OuterWorld.lift o_px]; rewrite Cm; intros u [<-|[]]; cbn; lia]. intros k. cbn [OuterWorld.lift o_ev]. destruct (Ev k) as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
  - assert (C0 : con_o (OuterWorld.lift (h n2)) 0 = Some (ucL (octz (wdown ++ eb)) (PairTwo.n1 + X.uh_len RR.ehead) [rd1; rdL None] true)) by (unfold con_o; cbn [OuterWorld.lift o_px]; rewrite Cs; reflexivity).
    apply (one_settled _ _ _ _ _ M n2 1 Ho L3); cbv beta.
    + intros u U. rewrite C0 in U. injection U as <-. reflexivity.
    + rewrite C0. discriminate.
    + cbn [OuterWorld.lift o_px]. rewrite Cm. cbn. lia.
    + unfold CapWorld.asks, PoolView.asked_on. cbn [OuterWorld.lift o_px]. rewrite Cm, Cs. cbn. lia.
    + intros j Nj. unfold tx_of. cbn [OuterWorld.lift o_px]. rewrite (Oth j Nj). discriminate.
    + unfold tx_of. cbn [OuterWorld.lift o_px]. rewrite Tx. intros y Ey _. injection Ey as <-. rewrite Ph. discriminate.
Qed.

(** DELTA-M3: a body in chunks, beside one that waits. *)
Theorem chunks_beside_kept : exists h n0 n1 n2 M L, phist_c cc cdp cdr hostb h M /\ n0 <= n1 /\ n1 <= n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ w_ev (h n0) 2 = []) /\
  (* client 2 is in its body: no connection is used for it *)
  (Halted (h n1) /\ m_cs (w_px (h n1)) = [first_] /\ w_ev (h n1) 1 = []) /\
  (* the body of client 1 is decoded, and its request written on the connection that client 0 had; the origin has read one request *)
  (w_ev (h n2) 1 = uq /\ (exists l, Decoded (side_ (h n2) 1) l) /\ (exists u, m_cs (w_px (h n2)) = [u] /\ X.u_wire u = up1 ++ up2 /\ X.u_att u = [a1; a2']) /\
   len (s_lives (w_or (h n2) 0)) = 1 /\ s_resp (side_ (h n2) 1) = [] /\ Halted (h n2)) /\
  (* client 1 has the response of the origin, and client 2 is where it was *)
  (w_ev (h M) 1 = uB /\ m_cs (w_px (h M)) = [both a2'] /\ m_who (w_px (h M)) 0 = [0; 1] /\ (exists l, Decoded (side_ (h M) 1) l) /\ len (s_lives (w_or (h M) 0)) = 2 /\ s_resp (w_or (h M) 0) = both_given /\
   made_by (h M) 1 0 (Passed 0 1 1) /\ Halted (h M)) /\
  blrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\ Sendable hostb (w_px (h M)) /\ (forall k, 3 <= k -> w_ev (h M) k = [] /\ m_cl (w_px (h M)) k = Cl s0 None []) /\
  (* in the latest model *)
  Kept h M.
Proof.
  destruct (chunks_beside_near ro lv) as (h & n0 & n1 & n2 & M & L & H & L1 & L2 & L3 & A0 & A1 & A2 & A3 & Lr & Ln & Sd & Fr & Nk & No & Ev).
  exists h, n0, n1, n2, M, L. repeat (split; [assumption|]). apply kept_c; [exact H|exact Nk|exact No| |exists (both a2'); split; [exact (proj1 (proj2 A3))|split; [reflexivity|cbn; lia]]].
  intros k. destruct (Ev k) as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity.
Qed.

(** ** Why the origin closes *)
(** In [refused_by_origin_kept] the origin closes while it lingers and nginx has
    not read its page yet.  By the sources that takes a timer, and no time
    passes there.  Here the origin lingers until nginx has closed: the end of
    the connection arrives, and the note of the close says so ([RePeer]).
    Each fact of the older instance about the two clients, the connection and
    the answers holds here too. *)
Theorem refused_closed_kept : exists h n0 n1 n2 M, phist_r cc cdp cdr hostb h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made_by (h n0) 0 0 (Passed 0 0 0)) /\
  (w_ev (h n1) 1 = OF.u1 /\ m_cs (w_px (h n1)) = [ucL (octz wdown) PairTwo.n1 [rd1] true] /\ (forall i x, ~ made_by (h n1) 1 i x)) /\
  (NR.last cdr (w_or (h n1) 0) (w_or (h (Datatypes.S n1)) 0) /\ w_px (h (Datatypes.S n1)) = w_px (h n1) /\ s_resp (w_or (h (Datatypes.S n1)) 0) = [e1; eO]) /\
  (w_ev (h M) 1 = OF.u2 /\ made_by (h M) 1 0 (Passed 0 1 1) /\ made_by (h M) 0 0 (Passed 0 0 0) /\ s_resp (side_ (h M) 1) = [OutEv 0 true RR.ptext Whole] /\ m_cs (w_px (h M)) = [shutL] /\ X.u_open shutL = false /\
   m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = [e1; eO] /\ k_ling (s_ctl (w_or (h M) 0)) = true /\ s_shut (w_or (h M) 0) = false) /\
  (* in the latest model: all of it, and then the close of the origin *)
  exists g N f, CacheWorld.qhist dcaps ph rfc cdp cdr hostb g N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ f M <= N /\ (forall n, n <= M -> z_w (g (f n)) = OuterWorld.lift (h n)) /\
    let d := z_t (g N) in o_px (t_w d) = w_px (h M) /\ (forall k, o_ev (t_w d) k = outer (w_ev (h M) k)) /\ s_shut (o_or (t_w d) 0) = true /\ s_resp (o_or (t_w d) 0) = [e1; eO] /\ told (t_l d) (Up 0) Front = Some Fin /\
    exists L, l_log (t_l d) = L ++ [NtShut (Up 0) RePeer] /\ Bare L.
Proof.
  destruct (refused_then_closed ro lv) as (h & n0 & n1 & n2 & M & L & H & L1 & L2 & L3 & A0 & A1 & A2 & (Cs & (x & Tx & Ph) & Oth) & (B1 & B2 & B3 & B4 & Cm & Wh & Rs & Sh & Lg & Ou) & _ & _ & Nk & No & Ev).
  exists h, n0, n1, n2, M. repeat (split; [assumption|]). split; [repeat (split; [first [assumption|reflexivity]|]); assumption|].
  destruct (strict_outer _ _ _ _ _ _ (phist_chunks _ _ _ _ _ _ H)) as (Ho & _). pose (hl := fun n => OuterWorld.lift (h n)). change (phist_o rfc cdp cdr hostb hl M) in Ho.
  assert (Sl : Slim (hl M)).
  { split; [|exact Nk|exact No|cbn [hl OuterWorld.lift o_px]; rewrite Cm; cbn; lia|cbn [hl OuterWorld.lift o_px]; rewrite Cm; intros u [<-|[]]; cbn; lia]. intros k. cbn [hl OuterWorld.lift o_ev]. destruct (Ev k) as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity. }
  assert (Se : Settled hl M).
  { assert (C0 : con_o (hl n2) 0 = Some (ucL (octz (wdown ++ eb)) (PairTwo.n1 + X.uh_len RR.ehead) [rd1; rdL None] true)) by (unfold con_o; cbn [hl OuterWorld.lift o_px]; rewrite Cs; reflexivity).
    apply (one_settled _ _ _ _ _ M n2 1 Ho L3).
    + intros u U. rewrite C0 in U. injection U as <-. reflexivity.
    + rewrite C0. discriminate.
    + cbn [hl OuterWorld.lift o_px]. rewrite Cm. cbn. lia.
    + unfold CapWorld.asks, PoolView.asked_on. cbn [hl OuterWorld.lift o_px]. rewrite Cm, Cs. cbn. lia.
    + intros j Nj. unfold tx_of. cbn [hl OuterWorld.lift o_px]. rewrite (Oth j Nj). discriminate.
    + unfold tx_of. cbn [hl OuterWorld.lift o_px]. rewrite Tx. intros y Ey _. injection Ey as <-. rewrite Ph. discriminate. }
  assert (Ut : Untroubled (hl M)) by (split; [exact (sl_seen _ Sl)|intros i; exact (near_gone _ (slim_back _ _ _ _ _ _ i Ho Sl) (tight_all _ _ _ _ hl M M i Ho (le_n M)))]).
  destruct (mild_lift _ _ _ _ hl M Ho Ut Se) as (g & N & f & G & Fm & Mo & A). destruct (A M (le_n M)) as (Ew & Sa & Ba & Cl_). rewrite Fm in *.
  (* the origin learns of it *)
  assert (Rg : TcpLift.Reach rfc cdp cdr hostb (g N)) by (exists g, N; auto).
  assert (Cq : m_cs (o_px (l_w (g N))) = [shutL]) by (rewrite Ew; exact Cm). assert (Qf : quit (l_w (g N)) (Up 0) Front = true) by (cbn [quit]; unfold con_o; rewrite Cq; reflexivity).
  assert (X1 : exists lb, TcpLift.Reach rfc cdp cdr hostb lb /\ star (lstep rfc cdp cdr hostb) (g N) lb /\ l_w lb = l_w (g N) /\ Clean lb /\ told lb (Up 0) Front = Some Fin /\ l_saw lb = l_saw (g N) /\ l_log lb = l_log (g N)).
  { destruct (told (g N) (Up 0) Front) as [z|] eqn:T.
    - exists (g N). split; [exact Rg|]. split; [apply star_refl|]. do 2 (split; [first [reflexivity|assumption]|]). split; [|auto]. destruct (cl_told _ Cl_ (Up 0) Front ltac:(rewrite T; discriminate)) as [Q|(c & _ & Q & _)]; [exact Q|discriminate Q].
    - destruct (fin_in _ _ _ _ (g N) (Up 0) Front Rg Cl_ Qf T) as (lb & R1 & S1 & W1 & C1 & T1 & _ & V1 & _ & Q1). exists lb. auto 8. }
  destruct X1 as (lb & Rb & Xb & Wb & Cb & Tb & Vb & Qb). rewrite Ew in Wb.
  (* and closes *)
  set (o := w_or (h M) 0) in *. set (w' := OWorld (o_ev (hl M)) (o_px (hl M)) (put 0 (closes o) (o_or (hl M)))). destruct (closes_read o) as (Cr & Cg).
  assert (Co : closes o = NgxSide.N (s_cur o) (s_next o) (s_out o) true (s_got o) (s_wire o) (s_test o) (s_ctl o) (s_lives o) (s_resp o) (s_octs o ++ [Closed])) by (destruct o; reflexivity).
  set (lc := LW w' (l_dir lb) (l_cut lb) (sent_next lb w') (l_saw lb) (l_log lb ++ [NtShut (Up 0) RePeer])).
  pose proof (outer_base _ _ _ _ _ _ M Ho (le_n M)) as Bw.
  assert (Sc : lstep rfc cdp cdr hostb lb lc).
  { apply LsDo.
    - rewrite Wb. apply (OwOrigin rfc cdp cdr hostb (hl M) 0 shutL (closes o)); [cbn [hl OuterWorld.lift o_px]; rewrite Cm; reflexivity|exact (side_body _ _ _ (closes_side _ _ Sh))|].
      exists (X.u_wire shutL). split; [apply starts_refl|]. assert (C0 : con_o (hl M) 0 = Some shutL) by (unfold con_o; cbn [hl OuterWorld.lift o_px]; rewrite Cm; reflexivity).
      split; [rewrite Cg; exact (bo_sent _ _ _ _ Bw 0 shutL C0)|]. rewrite Cr. pose proof (took_wrote _ _ _ _ _ _ M Ho (le_n M) (Up 0) Back) as Q. cbn [took wrote other] in Q. rewrite C0 in Q. change (o_or (hl M) 0) with o in Q. lia.
    - split.
      + intros i s. pose proof (fi_read _ (cl_fit _ Cb) i s) as Q. rewrite Wb in Q. destruct i as [k|[|e]], s; try exact Q; cbn [took w' o_or] in *; first [rewrite put_at, Cr; exact Q|rewrite put_off by discriminate; exact Q].
      + intros i s. left. rewrite Wb. destruct i as [k|[|e]], s; try reflexivity; cbn [wrote w' o_or]; first [rewrite put_at, Co; reflexivity|rewrite put_off by discriminate; reflexivity].
      + intros k. left. now rewrite Wb.
      + intros i Q Q' _. exfalso. rewrite Wb in Q. destruct i as [k|[|e]]; [discriminate (eq_trans (eq_sym Q) Q')| |discriminate (eq_trans (eq_sym Q) Q')]. cbn [back w' o_or] in Q'. rewrite put_at, Co in Q'. discriminate (eq_trans (eq_sym Q) Q').
      + intros k Q. rewrite Vb, Sa in Q. discriminate Q.
    - apply NsShut; rewrite ?Wb; [intros k c (Q1 & Q2); unfold tx_of in *; cbn [w' o_px] in Q2; congruence|split; cbn [back w' o_or]; [exact Sh|rewrite put_at, Co; reflexivity]|]. cbn [Shut_why]. rewrite Tb. discriminate. }
  destruct G as [Ig Sg]. destruct (star_on _ g N lc Sg (star_app _ _ _ _ Xb (star_one _ _ _ Sc))) as (g2 & N2 & LN & Ag & G2 & E2).
  assert (G2_ : lhist rfc cdp cdr hostb g2 N2) by (split; [rewrite Ag by lia; exact Ig|exact G2]).
  assert (Kp : forall i, CapWorld.kepts (back w' i) <= 2).
  { intros i. assert (Q : CapWorld.kepts (back w' i) = CapWorld.kepts (back (hl M) i)) by (destruct i as [k|[|e]]; cbn [back w' o_or]; [reflexivity|rewrite put_at, Co; unfold CapWorld.kepts; cbn [s_octs]; change (o_or (hl M) 0) with o; rewrite filter_app, length_app; cbn; lia|now rewrite put_off by discriminate]).
    rewrite Q. pose proof (lived_any _ _ _ _ hl M M i Ho (le_n M)). pose proof (proj2 (slim_back _ _ _ _ _ _ i Ho Sl)). lia. }
  assert (Sh2 : Never_idle_shut g2 N2).
  { assert (Lp : f n2 <= N) by (rewrite <- Fm; exact (Mo n2 M L3 (le_n M))). assert (E2_ : l_w (g2 (f n2)) = hl n2) by (rewrite (Ag _ Lp); exact (proj1 (A n2 L3))).
    apply (shut_held _ _ _ _ g2 N2 G2_ (f n2) 1); [lia| |]; cbv beta; rewrite E2_; [cbn [quit]; unfold con_o; cbn [hl OuterWorld.lift o_px]; rewrite Cs; reflexivity|right; exists x; split; [exact Tx|rewrite Ph; exact Logic.I]]. }
  destruct (one_enters rfc cdp cdr hostb dcaps ph g2 N2) as (d & K & f' & D & Fk & Mk & B); try (cbn [dcaps cp_req cu_req c_drain cu_room]; lia); rewrite ?E2; cbn [lc l_w]; [exact G2_|cbn [w' o_px hl OuterWorld.lift]; rewrite Cm; cbn; lia|exact Sh2| | |].
  { intros i. pose proof (Kp i). cbn [dcaps CapWorld.cp_req]. lia. }
  { intros e. unfold CapWorld.asks, PoolView.asked_on. cbn [w' o_px hl OuterWorld.lift]. rewrite Cm. destruct e as [|[|e]]; cbn; lia. }
  exists d, K, (fun n => f' (f n)). split; [exact (go_hist _ _ _ _ _ _ _ _ D)|]. split; [intros i j Lij Lj; apply Mk; [exact (Mo i j Lij Lj)|pose proof (Mo j M Lj (le_n M)); lia]|]. split; [rewrite <- Fk; apply Mk; [rewrite Fm; exact LN|lia]|].
  split.
  { intros n Ln. assert (Lf : f n <= N) by (rewrite <- Fm; exact (Mo n M Ln (le_n M))). destruct (B (f n) ltac:(lia)) as (_ & Et & _). unfold z_w, t_w. rewrite Et. cbn [with_log l_w]. rewrite (Ag _ Lf). exact (proj1 (A n Ln)). }
  destruct (B N2 (le_n N2)) as (_ & Et & _). rewrite Fk, E2 in Et. cbv zeta. assert (Wd : t_w (z_t (d K)) = w') by (unfold t_w; rewrite Et; reflexivity). rewrite Wd. split; [reflexivity|]. split; [reflexivity|]. cbn [w' o_or]. rewrite put_at, Co. cbn [s_shut s_resp]. split; [reflexivity|]. split; [exact Rs|].
  split; [rewrite Et; exact Tb|]. rewrite Et. cbn [with_log lc l_log]. rewrite map_app. exists (map plain (l_log lb)). split; [reflexivity|]. apply Forall_map, Forall_forall. intros y _. apply plain_untimed.
Qed.

Import OuterSides OuterTwo.
(** DELTA-D2-A: clients that no strict client can stand for, beside them. *)
Theorem outside_beside_kept n : (8 * NB.max_body + 4 <= Z.of_nat n)%Z -> exists h M, phist_o rfc cdp cdr hostb h M /\ let w := h M in
  (* the clients of before: client 1 has the answer of the origin, client 2 waits in its body *)
  (o_ev w 1 = outer C2.uB /\ made_by (shown w) 1 0 (Passed 0 1 1) /\ len (s_lives (o_or w 0)) = 2 /\ 
   o_ev w 2 = outer C2.uh /\ exists at0, In_body (shown w) 2 at0 (kh cpart)) /\
  (* a body that is none; too large; too much framing *)
  (o_ev w 3 = xbad /\ (exists c, Refuses cdp h M 3 400 c cbad)) /\
  (o_ev w 4 = xlarge /\ Refuses cdp h M 4 413 klarge zlarge) /\
  (o_ev w 5 = xframes n /\ Refuses cdp h M 5 400 (kframes n) (chead ++ zext n)) /\
  (forall k, 3 <= k <= 5 -> s_lives (side_o w k) = [] /\ Unlent (o_px w) k 0) /\
  (* a field behind the body *)
  (o_ev w 6 = xtrail /\ Took0 w 6 (len btrail) /\ what_meant (o_ev w 6) 0 (len btrail) = OuterFacts.Fact 0) /\
  (* no version *)
  (o_ev w 7 = xnine /\ exists l v, s_lives (side_o w 7) = [l] /\ c_ph (l_end l) = PEnd (E09 v)) /\
  (* the same octets, and three meanings *)
  (sent (o_ev w 8) = cmain /\ sent (o_ev w 9) = cmain /\ sent (o_ev w 10) = cmain /\ Took0 w 8 66 /\ Took0 w 9 66 /\ Took0 w 10 66 /\
   what_meant (o_ev w 8) 0 66 = OuterFacts.Fact 0 /\ what_meant (o_ev w 9) 0 66 = Nothing /\ what_meant (o_ev w 10) 0 66 = Unknown) /\ 
  (* in the latest model *)
  Kept_in rfc cdp cdr hostb dcaps ph h M.
Proof.
  intros Ln. destruct (outside_beside_near ro lv n Ln) as (h & M & H & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & An). pose proof (near_kept _ _ _ _ ph _ _ H An) as K. exists h, M. cbv zeta. repeat (split; [assumption|]). exact K.
Qed.

(** The test for Expect is an addition to the default ([cdh]); the limits are the defaults. *)
Theorem hundred_beside_kept : exists h M, phist_o (fun _ => by_rfc (cw ro lv)) cdh cdr hostb h M /\ let w := h M in
  o_ev w 0 = xafter /\ rsp_status r100 = 100 /\ sent (o_ev w 0) = bexpect ++ brest /\ ReqOctets strict (sent (o_ev w 0)) emsg false /\
  (* nginx wrote it, and is in the body still: it has read the head and no more *)
  s_wire (side_o w 0) = s100 /\ s_resp (side_o w 0) = [OutEv 0 false s100 Whole] /\ s_got (side_o w 0) = octz bexpect /\ s_lives (side_o w 0) = [] /\
  (exists o c, s_cur (side_o w 0) = Some o /\ o_left o = true /\ c_ph (o_c o) = PChunk c) /\
  (* the client used it for its message 0, which waits still for its last answer *)
  (forall p, p < 25 -> used_for (o_ev w 0) p = OuterFacts.Fact 0) /\ waits (o_ev w 0) = [Some emsg] /\ 
  (* in the latest model *)
  Kept_in (fun _ => by_rfc (cw ro lv)) cdh cdr hostb dcaps ph h M.
Proof.
  destruct (hundred_beside_near ro lv) as (h & M & H & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & An). pose proof (near_kept _ _ _ _ ph _ _ H An) as K. exists h, M. cbv zeta. repeat (split; [assumption|]). exact K.
Qed.

(** A request that no strict sender writes. *)
Theorem loose_through_kept rd : Lets rd -> exists h M, phist_o rd cdw cdw hostb h M /\ let w := h M in
  o_ev w 0 = [ExSends cloose] /\ (forall q c, ~ ReqOctets strict cloose q c) /\
  (* nginx took it for one request, and its client has said nothing of it *)
  Took cdw w 0 0 0 (len cloose) /\ what_meant (o_ev w 0) 0 (len cloose) = Unknown /\
  (* the attempt, and the origin has read it whole *)
  (exists a, Attempt (shown w) 0 0 a 0 /\ X.a_no a = 0 /\ X.a_text a = zoct LR.ureq) /\ Sendable hostb (o_px w) /\
  exists lo, s_lives (o_or w 0) = [lo] /\ whole (l_end lo) /\ got (c_ph (l_end lo)) = LR.ureq /\ c_ls (l_end lo) = LR.lls (SW.codes "backend") /\ 
  (* in the latest model *)
  Kept_in rd cdw cdw hostb dcaps ph h M.
Proof.
  intros Le. destruct (loose_through_near rd Le) as (h & M & H & A1 & A2 & A3 & A4 & A5 & A6 & lo & B1 & B2 & B3 & B4 & An). pose proof (near_kept _ _ _ _ ph _ _ H An) as K. exists h, M. cbv zeta. repeat (split; [assumption|]). exists lo. auto 6.
Qed.

(** The exchange of client 1, if it had meant something else. *)
Theorem meant_else_kept : exists h M, phist_o (fun _ => anyhow) cdp cdr hostb h M /\ let w := h M in
  sent (o_ev w 1) = CX.cclient /\ made_by (shown w) 1 0 (Passed 0 1 1) /\ len (s_lives (o_or w 0)) = 2 /\ (exists l, s_lives (side_o w 1) = [l] /\ whole (l_end l) /\ what_meant (o_ev w 1) (RQ.first_of cdp l) (RQ.end_of cdp l) = Nothing) /\ 
  (* in the latest model *)
  Kept_in (fun _ => anyhow) cdp cdr hostb dcaps ph h M.
Proof.
  destruct (meant_else_near ro lv) as (h & M & H & A1 & A2 & A3 & A4 & An). pose proof (near_kept _ _ _ _ ph _ _ H An) as K. exists h, M. cbv zeta. repeat (split; [assumption|]). exact K.
Qed.

End WIT.
