(** * DELTA-D1-B (file ChunkWorld): many clients, one nginx with its pool, and
      origins, with refusals and with bodies in chunks

    [RefuseWorld] with two rules more, and no other joint execution beside it.
    The proxy does the steps of [NgxProxyChunk.pbody] on its pool
    ([PoolChunk]); each origin those of [NgxChunk.body_step].  The clients, the
    lines and the pool are as they are there.

    - [phist_c] (D1-17): the executions; [phist_chunks]: each one of
      [RefuseWorld] is one of these, with the same states; [step_kinds_c]: a
      step that is not one of [RefuseWorld] is a chunk step of the proxy for
      one client, or a chunk step of one origin;
    - [pstep_any], [phist_any], [phist_open] (D2-02): the same proxy and
      origins with anything before them that sends octets; what is said below
      of [Basic_o] or [phist_any] does not rest on the client;
    - [basic_chunks]: each program does a run of its own, and on each line what
      is got is a front part of what was written;
    - [Lies], [lies_body]: the requests on a server connection lie one behind
      the other;
    - [Sendable]: what was sent can be passed on.  [sendable_sized]: of a
      client as it is here only one thing of it is open, the length of a
      content that came in chunks (DELTA-O41);
    - [origin_old], [no_origin_chunk] (D1-12, D1-13): then no origin takes a
      chunk step: the proxy has written a length, whatever the client wrote.
      It is found of the two together and is no rule of the origin;
    - [made_known_c], [made_one_c], [made_for_c], [fact_stays_c], [front_c]:
      who made an answer, as in [RefuseWorld].

    Nothing here says that a response goes to the right client or that a body
    is the right one: no execution is left out for it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree.
From DMJoint Require Refused RefusedReads NoChunk ChunkPass BodyPair WidePass.
From IVPair Require Import ClientRun PoolView PoolPick PoolSides PoolLoans PoolMade PoolWorld PoolLinked PoolRefuse RefuseWorld PoolChunk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Module Y := DMNgxProxy.NgxProxyChunk.
Module NB := DMNginx.NgxChunk.
Module NC := DMNginx.NgxBodies.
Module CP := DMJoint.ChunkPass.
Module BP := DMJoint.BodyPair.
Module WP := DMJoint.WidePass.

(** ** The requests on each connection *)
Lemma lies_same s s' c : m_cs s' = m_cs s -> (forall k, q_tx (m_cl s' k) = q_tx (m_cl s k)) -> Lies s c -> Lies s' c.
Proof.
  intros C T (t & H & Sh). exists t. split; [|rewrite C; exact Sh]. destruct H as [(k & A & B)|(A & B)]; [left; exists k; rewrite T; auto|right; split; [intros k; rewrite T; apply A|exact B]].
Qed.
Theorem lies_body cd host s c : brun cd (zs host) s -> Lies s c.
Proof.
  induction 1 as [|s k p' R IH S Al]; [apply lies_start|]. destruct (Y.conns_shadow _ _ _ _ S) as [(C & T)|(s1 & S1 & C & T)].
  - apply (lies_same s); [exact C| |exact IH]. intros j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|N]; [exact T|reflexivity].
  - assert (A1 : Alone s k s1) by (intros j c0 N0 T0; destruct (Al j c0 N0 T0) as (X1 & X2); rewrite C in X1; rewrite T in X2; auto).
    apply (lies_same (after s k s1)); [exact C| |exact (lies_step _ _ _ _ _ _ (body_single _ _ _ R) S1 A1 IH)]. intros j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|N]; [exact T|reflexivity].
Qed.

(** ** What can be passed on *)
(** Of each request that was sent on a connection of the pool: nginx's line
    and fields of it are ones that an HTTP message can have, and if its body
    came in chunks, the length of the content can be held in an [off_t]. *)
Definition Small_chunks (l : D.life) : Prop := X.body_chunked (life_obj l) = true -> (Z.of_nat (length (X.body_octs (life_obj l))) < 2 ^ 63)%Z.
Definition Of_sent (s : mst) (P : D.life -> Prop) : Prop := forall c u j a k l, nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> nth_error (m_who s c) j = Some k -> nth_error (D.s_lives (q_n (m_cl s k))) (X.a_no a) = Some l -> P l.
Definition Sendable (hostv : bytes) (s : mst) : Prop := Of_sent s (fun l => InDomain hostv (D.l_end l) /\ Small_chunks l).
Lemma sent_less cd host s k p' P : brun cd host s -> Y.pbody cd host (as_one s k) p' -> Of_sent (after s k p') P -> Of_sent s P.
Proof.
  intros R S H c u j a k0 l E A W L. destruct (pbody_con _ _ _ _ S _ _ E) as (u' & E' & On). apply (H c u' j a k0 l).
  - exact E'.
  - exact (more_nth _ _ _ _ (XF.uo_att _ _ On) A).
  - cbn [after m_who]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact W.
  - destruct (Nat.eq_dec k0 k) as [->|N]; [|rewrite after_off by exact N; exact L]. rewrite after_at. cbn [q_n]. destruct (Y.pbody_client _ _ _ _ S) as [->|C]; [exact L|]. exact (more_nth _ _ _ _ (proj1 (proj2 (NB.client_onward _ _ _ C))) L).
Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation pstep_r := (RefuseWorld.pstep_r cc cd1 cd2 hostv).
Local Abbreviation phist_r := (RefuseWorld.phist_r cc cd1 cd2 hostv).
Local Abbreviation Brun := (brun cd1 (zs hostv)).
Inductive pstep_c (w : world) : world -> Prop :=
| CwClient k e : let k' := kapply e (w_cl w k) in Kstep (cc k) e (w_cl w k) -> HFConn.Begins (c_all k') (D.s_wire (side w k)) ->
    HFConn.FinFrom (c_end (w_cl w k)) (c_end k') (D.s_shut (side w k) = true) (c_all k') (D.s_wire (side w k)) ->
    pstep_c w (World (put k (w_ev w k ++ [e]) (w_ev w)) (put k k' (w_cl w)) (w_px w) (w_or w))
| CwPool k p' : Y.pbody cd1 (zs hostv) (as_one (w_px w) k) p' -> Alone (w_px w) k p' -> D.covers_down (X.p_n p') (c_out (w_cl w k)) ->
    (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z) -> pstep_c w (World (w_ev w) (w_cl w) (after (w_px w) k p') (w_or w))
| CwOrigin c u o' : con w c = Some u -> NB.body_step cd2 (w_or w c) o' -> (exists r, starts r (X.u_wire u) /\ D.covers_down o' r) -> pstep_c w (World (w_ev w) (w_cl w) (w_px w) (put c o' (w_or w))).
Definition phist_c : (nat -> world) -> nat -> Prop := Hist.Hist pstart_w pstep_c.

(** ** The executions of [RefuseWorld] (D1-17) *)
Lemma step_c w w' : Basic_r cd1 cd2 hostv w -> pstep_r w w' -> pstep_c w w'.
Proof.
  intros B [k e k' K Bg F|k p' S Al Cv Cu|c u o' E S Cv].
  - exact (CwClient w k e K Bg F).
  - exact (CwPool w k p' (wide_body _ _ _ _ _ (br_px _ _ _ _ B) S) Al Cv Cu).
  - exact (CwOrigin w c u o' E (NB.BOld _ _ _ S (NB.calm_fits _ _ (NB.calm_run _ _ (br_or _ _ _ _ B c)))) Cv).
Qed.
Theorem phist_chunks h M : phist_r h M -> phist_c h M.
Proof.
  intros H. split; [exact (Hist.hi_start _ _ _ _ H)|]. intros n L. exact (step_c _ _ (basic_wide _ _ _ _ _ _ _ H (Nat.lt_le_incl _ _ L)) (Hist.hi_step _ _ _ _ H n L)).
Qed.
(** What a step is that [RefuseWorld] does not have: a chunk step of the
    proxy for one client, or one of an origin. *)
Inductive Chunk_step (w w' : world) : Prop :=
| AtProxy k n' : NB.chunk cd1 (side w k) n' -> w_px w' = chunks_on (w_px w) k n' -> w_or w' = w_or w -> Chunk_step w w'
| AtOrigin c : NB.chunk cd2 (w_or w c) (w_or w' c) -> w_px w' = w_px w -> (forall j, j <> c -> w_or w' j = w_or w j) -> Chunk_step w w'.
Theorem step_kinds_c w w' : pstep_c w w' -> pstep_r w w' \/ (w_ev w' = w_ev w /\ w_cl w' = w_cl w /\ Chunk_step w w').
Proof.
  intros [k e k' K B F|k p' [W _|n' C ->] Al Cv Cu|c u o' E [S _|S] Cv].
  - left. exact (RwClient cc cd1 cd2 hostv w k e K B F).
  - left. exact (RwPool cc cd1 cd2 hostv w k p' W Al Cv Cu).
  - right. split; [reflexivity|]. split; [reflexivity|]. exact (AtProxy w (World (w_ev w) (w_cl w) (chunks_on (w_px w) k n') (w_or w)) k n' C eq_refl eq_refl).
  - left. exact (RwOrigin cc cd1 cd2 hostv w c u o' E S Cv).
  - right. split; [reflexivity|]. split; [reflexivity|]. apply (AtOrigin _ _ c); cbn [w_or w_px]; [rewrite put_at; exact S|reflexivity|]. intros j N. now apply put_off.
Qed.
(** A chunk step of the proxy may be taken whatever the other clients and the
    pool are doing: only the octets of this client are asked. *)
Theorem chunk_free w k n' : Brun (w_px w) -> (forall c u, con w c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z) ->
  NB.chunk cd1 (side w k) n' -> D.covers_down n' (c_out (w_cl w k)) -> pstep_c w (World (w_ev w) (w_cl w) (chunks_on (w_px w) k n') (w_or w)).
Proof.
  intros R G C Cv. refine (CwPool w k (X.P n' (m_cs (w_px w)) (q_tx (m_cl (w_px w) k)) (q_src (m_cl (w_px w) k))) (Y.YChunk cd1 (zs hostv) (as_one (w_px w) k) _ n' C eq_refl) _ Cv G).
  intros j c N T. cbn [X.p_cs X.p_tx]. split; [reflexivity|]. intros T'. exact (N (body_single _ _ _ R _ _ _ T T')).
Qed.

(** ** The same with anything at all before the proxy (D2-02) *)
(** [pstep_any]: a client does what it likes, if what it sent before stays
    sent.  Each step above is one of these, so what is proved of [phist_any]
    does not rest on how a client sends or reads. *)
Inductive pstep_any (w : world) : world -> Prop :=
| CaClient ev cl : (forall k, exists x, c_out (cl k) = c_out (w_cl w k) ++ x) -> pstep_any w (World ev cl (w_px w) (w_or w))
| CaPool k p' : Y.pbody cd1 (zs hostv) (as_one (w_px w) k) p' -> Alone (w_px w) k p' -> D.covers_down (X.p_n p') (c_out (w_cl w k)) ->
    (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z) -> pstep_any w (World (w_ev w) (w_cl w) (after (w_px w) k p') (w_or w))
| CaOrigin c u o' : con w c = Some u -> NB.body_step cd2 (w_or w c) o' -> (exists r, starts r (X.u_wire u) /\ D.covers_down o' r) -> pstep_any w (World (w_ev w) (w_cl w) (w_px w) (put c o' (w_or w))).
Definition pstart_any (w : world) : Prop := w_px w = m0 /\ forall c, w_or w c = D.s0.
Definition phist_any : (nat -> world) -> nat -> Prop := Hist.Hist pstart_any pstep_any.
Lemma step_any w w' : pstep_c w w' -> pstep_any w w'.
Proof.
  intros [k e k' K _ _|k p' S Al Cv Cu|c u o' E S Cv]; [|exact (CaPool w k p' S Al Cv Cu)|exact (CaOrigin w c u o' E S Cv)].
  apply CaClient. intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite put_at; exact (proj1 (kapply_grows _ _ _ K))|rewrite put_off by exact N; exists []; symmetry; apply app_nil_r].
Qed.
Theorem phist_open h M : phist_c h M -> phist_any h M.
Proof. intros [[_ _ A B] St]. split; [split; [exact A|exact B]|]. intros n L. exact (step_any _ _ (St n L)). Qed.

(** ** Each by itself, and the lines between them *)
(** [Basic_o]: the proxy, the origins and the lines.  Nothing of a client is in
    it but the octets that it has sent. *)
Record Basic_o (w : world) : Prop := mkBasicO {
  bo_px : Brun (w_px w);
  bo_up : forall k, exists z, octz (c_out (w_cl w k)) = D.s_got (side w k) ++ z;
  bo_or : forall c, NB.body_run cd2 (w_or w c);
  bo_none : forall c, con w c = None -> w_or w c = D.s0;
  bo_sent : forall c u, con w c = Some u -> exists z, octz (X.u_wire u) = D.s_got (w_or w c) ++ z;
  bo_got : forall c u, con w c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z }.
Record Basic_c (w : world) : Prop := mkBasicC { bc_base :> Basic_o w; bc_own : forall k, Own (w_ev w k) (w_cl w k) }.
Definition bc_px w (B : Basic_c w) := bo_px w B.
Definition bc_up w (B : Basic_c w) := bo_up w B.
Definition bc_or w (B : Basic_c w) := bo_or w B.
Definition bc_none w (B : Basic_c w) := bo_none w B.
Definition bc_sent w (B : Basic_c w) := bo_sent w B.
Definition bc_got w (B : Basic_c w) := bo_got w B.
Lemma basic_start_any w : pstart_any w -> Basic_o w.
Proof.
  intros [C E]. split; rewrite ?C; try (intros c u Q; destruct c; discriminate Q).
  - constructor.
  - intros k. eexists. reflexivity.
  - intros c. rewrite E. constructor.
  - auto.
Qed.
Lemma con_goes_c w k p' c : Y.pbody cd1 (zs hostv) (as_one (w_px w) k) p' -> match con w c with Some u => exists u', nth_error (X.p_cs p') c = Some u' /\ XF.UOn u u' | None => True end.
Proof. intros S. destruct (con w c) as [u|] eqn:E; [exact (pbody_con _ _ _ _ S _ _ E)|exact Logic.I]. Qed.
Lemma basic_step_any w w' : pstep_any w w' -> Basic_o w -> Basic_o w'.
Proof.
  intros S [A C E F G H]. destruct S as [ev cl K|k p' S Al Cv Cu|c u o' Ec S (r & (z & Ez) & (z1 & Cv) & _)]; split; cbn [w_ev w_cl w_px w_or]; auto.
  - intros j. destruct (K j) as (x & Ex). destruct (C j) as (z & Ez). rewrite Ex, octz_app, Ez, <- app_assoc. eauto.
  - exact (BRS _ _ _ _ _ A S Al).
  - intros j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|N]; [exact (proj1 Cv)|apply C].
  - intros c Q. apply F. pose proof (con_goes_c w k p' c S) as X1. destruct (con w c) as [u|]; [|reflexivity]. destruct X1 as (u' & X1 & _). cbn [after m_cs] in Q. congruence.
  - intros c u' Q. cbn [after m_cs] in Q. pose proof (con_goes_c w k p' c S) as X1. destruct (con w c) as [u|] eqn:Ec; [|rewrite (F _ Ec); exists (octz (X.u_wire u')); reflexivity].
    destruct X1 as (u1 & X1 & On). assert (u1 = u') as -> by congruence. destruct (XF.uo_wire _ _ On) as (x & ->). destruct (G _ _ Ec) as (z & Ez). rewrite octz_app, Ez, <- app_assoc. eauto.
  - intros j. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at; exact (NB.BdRS _ _ _ (E c) S)|rewrite put_off by exact N; apply E].
  - intros j Q. rewrite put_off by congruence. exact (F _ Q).
  - intros j v Q. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact (G _ _ Q)]. assert (v = u) as -> by congruence. rewrite Ez, octz_app, Cv, <- app_assoc. eauto.
  - intros j v Q. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact (H _ _ Q)]. destruct (H _ _ Q) as (y & Ey).
    destruct (NF.on_wire _ _ (NB.body_onward _ _ _ S)) as (x & ->). rewrite octz_app, Ey, <- app_assoc. eauto.
Qed.
Theorem basic_any h M k : phist_any h M -> k <= M -> Basic_o (h k).
Proof. intros Hh K. exact (Hist.hist_all _ _ Basic_o h M basic_start_any (fun s s' J S => basic_step_any s s' S J) Hh k K). Qed.
Lemma basic_start_c w : pstart_w w -> Basic_c w.
Proof. intros [A B C E]. split; [exact (basic_start_any w (conj C E))|]. intros k. rewrite A, B. exact own_fresh. Qed.
Lemma basic_step_c w w' : pstep_c w w' -> Basic_c w -> Basic_c w'.
Proof.
  intros S [A B]. split; [exact (basic_step_any _ _ (step_any _ _ S) A)|]. destruct S as [k e k' K _ _|k p' _ _ _ _|c u o' _ _ _]; cbn [w_ev w_cl]; auto.
  intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite !put_at; exact (ClientRun.own_step _ _ _ _ K (B k))|rewrite !put_off by exact N; apply B].
Qed.
Theorem basic_chunks h M k : phist_c h M -> k <= M -> Basic_c (h k).
Proof. intros Hh K. exact (Hist.hist_all _ _ Basic_c h M basic_start_c (fun s s' J S => basic_step_c s s' S J) Hh k K). Qed.
(** The state of an execution without chunks is one of these. *)
Lemma basic_both w : Basic_r cd1 cd2 hostv w -> Basic_c w.
Proof. intros [A B C E F G H]. split; [split; auto; [exact (run_body _ _ _ A)|intros c; exact (NB.body_old _ _ (E c))]|exact B]. Qed.

(** ** What the proxy writes, and the origin does (D1-12, D1-13) *)
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Lemma side_made_at w c u j a k : Basic_o w -> Sendable hostv (w_px w) -> con w c = Some u -> nth_error (X.u_att u) j = Some a -> nth_error (m_who (w_px w) c) j = Some k ->
  exists q l, MadeOf hostv (as_one (w_px w) k) a q /\ nth_error (D.s_lives (side w k)) (X.a_no a) = Some l /\ req_body q = CP.body_held l /\ req_trailers q = [] /\
    ((exists W e x, c_ph (D.l_end l) = PEnd (EAcc W e x) /\ CP.body_held l = zoct x /\ x = map (fun z => nth (Z.to_nat z) W 0%Z) (NC.content_places (D.l_at l) W)) \/
     ((exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\ CP.body_held l = [])).
Proof.
  intros B Do E A W. destruct (body_asked _ _ _ _ _ _ _ (bo_px _ B) E A) as (k' & W' & As). assert (k' = k) as -> by congruence.
  exact (CP.side_made cd1 hostv (as_one (w_px w) k) a Ct1 Nh (all_side _ _ _ (bo_px _ B) k) As (fun l => Do _ _ _ _ _ l E A W)).
Qed.
Theorem body_sends w c : Basic_o w -> Sendable hostv (w_px w) -> Sends hostv (twin (w_px w) c) (w_or w c).
Proof.
  intros B Do. destruct (lies_body _ _ _ c (bo_px _ B)) as (t & _ & Sh). apply (twin_sends_by hostv (w_px w)) with (t := t).
  - intros c0 u j a. exact (body_asked _ _ _ _ _ _ _ (bo_px _ B)).
  - intros c0 u j a k E A W. destruct (side_made_at _ _ _ _ _ _ B Do E A W) as (q & _ & M & _). eauto.
  - intros u E. split; [exact (Sh _ E)|exact (bo_sent _ B _ _ E)].
  - intros E. now rewrite (bo_none _ B _ E).
Qed.
Lemma sendable_step w w' : Basic_o w -> pstep_any w w' -> Sendable hostv (w_px w') -> Sendable hostv (w_px w).
Proof. intros B [ev cl _|k p' S _ _ _|c u o' _ _ _]; cbn [w_px]; auto. exact (sent_less _ _ _ _ _ _ (bo_px _ B) S). Qed.
Theorem sendable_front_any h M n m : phist_any h M -> n <= m -> m <= M -> Sendable hostv (w_px (h m)) -> Sendable hostv (w_px (h n)).
Proof. clear cc.
  intros H L. induction L as [|m L IH]; intros Lm Do; [exact Do|]. apply IH; [lia|]. exact (sendable_step _ _ (basic_any _ _ m H ltac:(lia)) (Hist.hi_step _ _ _ _ H m ltac:(lia)) Do).
Qed.
Corollary sendable_front h M n m : phist_c h M -> n <= m -> m <= M -> Sendable hostv (w_px (h m)) -> Sendable hostv (w_px (h n)).
Proof. intros H. exact (sendable_front_any h M n m (phist_open _ _ H)). Qed.
Lemma origin_step_old w c o' : Basic_o w -> Sendable hostv (w_px w) -> NR.wide_run cd2 (sized_step cd2) (w_or w c) -> ~ NB.chunk cd2 (w_or w c) o'.
Proof.
  intros B Do R C. exact (BP.sent_no_chunk _ _ _ _ _ Ct2 (body_sends _ c B Do) (open_run _ _ R (BP.closing_no_chunk _ _ _ C)) C).
Qed.
(** Each origin is one of [RefuseWorld], whatever the clients have sent in
    chunks. *)
Theorem origin_old_any h M n c : phist_any h M -> n <= M -> Sendable hostv (w_px (h n)) -> NR.wide_run cd2 (sized_step cd2) (w_or (h n) c).
Proof. clear cc.
  intros H. induction n as [|n IH]; intros L Do; [rewrite (proj2 (Hist.hi_start _ _ _ _ H)); constructor|].
  pose proof (Hist.hi_step _ _ _ _ H n L) as S. pose proof (basic_any _ _ n H ltac:(lia)) as B. pose proof (sendable_step _ _ B S Do) as D0. specialize (IH ltac:(lia) D0).
  destruct S as [ev cl _|k p' _ _ _ _|j u o' _ S _]; cbn [w_or]; try exact IH. destruct (Nat.eq_dec c j) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact IH].
  destruct S as [S _|S]; [exact (NR.WRS _ _ _ _ IH S)|destruct (origin_step_old _ _ _ B D0 IH S)].
Qed.
Corollary origin_old h M n c : phist_c h M -> n <= M -> Sendable hostv (w_px (h n)) -> NR.wide_run cd2 (sized_step cd2) (w_or (h n) c).
Proof. intros H. exact (origin_old_any h M n c (phist_open _ _ H)). Qed.
Theorem no_origin_chunk_any h M n c o' : phist_any h M -> n <= M -> Sendable hostv (w_px (h n)) -> ~ NB.chunk cd2 (w_or (h n) c) o'.
Proof. clear cc. intros H L Do. exact (origin_step_old _ _ _ (basic_any _ _ _ H L) Do (origin_old_any _ _ _ _ H L Do)). Qed.
Corollary no_origin_chunk h M n c o' : phist_c h M -> n <= M -> Sendable hostv (w_px (h n)) -> ~ NB.chunk cd2 (w_or (h n) c) o'.
Proof. intros H. exact (no_origin_chunk_any h M n c o' (phist_open _ _ H)). Qed.
(** So all that is new in an execution is at the proxy, on the client's side. *)
Corollary new_is_proxy h M n : phist_c h M -> n < M -> Sendable hostv (w_px (h n)) -> pstep_r (h n) (h (S n)) \/
  exists k n', NB.chunk cd1 (side (h n) k) n' /\ w_px (h (S n)) = chunks_on (w_px (h n)) k n' /\ w_or (h (S n)) = w_or (h n) /\ w_ev (h (S n)) = w_ev (h n) /\ w_cl (h (S n)) = w_cl (h n).
Proof.
  intros H L Do. destruct (step_kinds_c _ _ (Hist.hi_step _ _ _ _ H n L)) as [S|(E1 & E2 & [k n' C P O|c C _ _])]; [left; exact S|right; exists k, n'; auto|].
  destruct (no_origin_chunk _ _ _ _ _ H (Nat.lt_le_incl _ _ L) Do C).
Qed.
(** Of clients as they are here, [Sendable] is the one thing that is open. *)
Theorem sendable_sized w : DMJoint.ReqMade.HostOk hostv -> Basic_o w -> (Sendable hostv (w_px w) <-> Of_sent (w_px w) Small_chunks).
Proof.
  intros Ho B. split; [intros Do c u j a k l E A W L; exact (proj2 (Do _ _ _ _ _ _ E A W L))|]. intros Sm c u j a k l E A W L. split; [|exact (Sm _ _ _ _ _ _ E A W L)].
  refine (WP.run_passed cd1 hostv (side w k) l Ct1 Ho (all_side _ _ _ (bo_px _ B) k) _ (nth_error_In _ _ L)). destruct (bo_up _ B k) as (z & Ez).
  assert (F : Forall NginxFV.SpecTarget.isb (octz (c_out (w_cl w k)))) by apply IVNgxTarget.isb_zs. rewrite Ez in F. apply Forall_app in F. apply F.
Qed.

(** ** Who made an answer *)
Theorem made_known_c w k i e : Basic_o w -> nth_error (D.s_resp (side w k)) i = Some e -> D.e_final e = true -> exists x, made_by w k i x.
Proof.
  intros B E F. destruct (body_entry _ _ _ _ _ _ (bo_px _ B) E F) as ([[c m]|] & I & _); [|exists Self; exact I].
  destruct (body_from _ _ _ _ _ _ _ (bo_px _ B) I) as (u & d & _ & _ & U & D & _). exists (Passed c m (X.r_for d)). split; [exact I|]. eauto.
Qed.
Lemma made_final_c w k i x : Basic_o w -> made_by w k i x -> exists e, nth_error (D.s_resp (side w k)) i = Some e /\ D.e_final e = true.
Proof.
  intros B I. destruct (po_seen _ _ (body_all _ _ _ (bo_px _ B)) k) as (vs & vt & vr & pl & A). pose proof (xb_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ A)) as G.
  assert (J : exists d, In (i, d) (q_src (m_cl (w_px w) k))) by (destruct x as [|c m r]; [eauto|destruct I as (I & _); eauto]). destruct J as (d & J). rewrite (se_src _ _ _ _ _ _ _ _ _ A) in J. apply in_map_iff in J as ([j0 o] & E & J).
  assert (j0 = i) as -> by (pose proof (src_place pl (j0, o)) as Q; rewrite E in Q; symmetry; exact Q).
  destruct o as [[v m1]|]; [destruct (XL.so_of _ _ _ (PW.go_src _ _ G) _ _ _ J) as (e & _ & (X1 & X2) & _)|destruct (XL.so_own _ _ _ (PW.go_src _ _ G) _ J) as (e & (X1 & X2) & _)]; exists e; auto.
Qed.
Theorem made_one_c w k i x y : Basic_o w -> made_by w k i x -> made_by w k i y -> x = y.
Proof.
  intros B I J. destruct (made_final_c _ _ _ _ B I) as (e & E & F). destruct (body_entry _ _ _ _ _ _ (bo_px _ B) E F) as (o & _ & U).
  destruct x as [|c m r], y as [|c' m' r']; cbn in I, J; [reflexivity|destruct J as (J & _); discriminate (eq_trans (U _ I) (eq_sym (U _ J)))|destruct I as (I & _); discriminate (eq_trans (U _ I) (eq_sym (U _ J)))|].
  destruct I as (I & u & d & E1 & E2 & <-), J as (J & u' & d' & E1' & E2' & <-). pose proof (eq_trans (U _ I) (eq_sym (U _ J))) as Q. injection Q as <- <-. congruence.
Qed.
Theorem made_for_c w L k i c m r : Basic_o w -> blrun cd1 (zs hostv) (w_px w) L -> made_by w k i (Passed c m r) -> exists e, nth_error (D.s_resp (side w k)) i = Some e /\ nth_error (loans c L) r = Some (k, D.e_no e).
Proof.
  intros B RL (I & u & d & U & D & <-). destruct (body_from _ _ _ _ _ _ _ (bo_px _ B) I) as (u' & d' & a & e & U' & D' & _ & A & W & E & N & _). assert (u' = u) as -> by congruence. assert (d' = d) as -> by congruence.
  exists e. split; [exact E|]. apply (body_loan _ _ _ _ _ _ _ _ RL). split; [exact W|]. eauto.
Qed.
(** A moment is read from its state, and what comes later takes nothing back. *)
Theorem front_c h M n : phist_c h M -> n <= M -> phist_c h n.
Proof. intros [I St] L. split; [exact I|]. intros j Lj. apply St. lia. Qed.
Lemma fact_step_any w w' k i x : pstep_any w w' -> made_by w k i x -> made_by w' k i x.
Proof.
  intros [ev cl _|j p' S _ _ _|c u o' _ _ _]; try exact (fun I => I).
  assert (Sm : forall d, In (i, d) (q_src (m_cl (w_px w) k)) -> In (i, d) (q_src (m_cl (after (w_px w) j p') k))).
  { intros d I. destruct (Nat.eq_dec k j) as [->|N]; [rewrite after_at|rewrite after_off by exact N; exact I]. destruct S as [W _|n' _ ->]; [|exact I].
    destruct (src_more _ _ _ _ W) as (z & E). cbn [as_one X.p_src q_src] in *. rewrite E. apply in_or_app. auto. }
  destruct x as [|c m r]; [exact (Sm None)|]. intros (I & u & d & U & D & <-). split; [exact (Sm _ I)|]. destruct (pbody_con _ _ _ _ S _ _ U) as (u' & U' & On). destruct (XF.uo_rd _ _ On _ _ D) as (d' & D' & (_ & _ & Q & _)). exists u', d'. cbn. auto.
Qed.
Lemma fact_step_c w w' k i x : pstep_c w w' -> made_by w k i x -> made_by w' k i x.
Proof. intros S. exact (fact_step_any _ _ _ _ _ (step_any _ _ S)). Qed.
Theorem fact_stays_any h M n m k i x : phist_any h M -> n <= m -> m <= M -> made_by (h n) k i x -> made_by (h m) k i x.
Proof. clear cc. intros H L Lm I. induction L as [|m L IH]; [exact I|]. exact (fact_step_any _ _ _ _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia)) (IH ltac:(lia))). Qed.
Theorem fact_stays_c h M n m k i x : phist_c h M -> n <= m -> m <= M -> made_by (h n) k i x -> made_by (h m) k i x.
Proof. intros H. exact (fact_stays_any h M n m k i x (phist_open _ _ H)). Qed.
End WORLD.
