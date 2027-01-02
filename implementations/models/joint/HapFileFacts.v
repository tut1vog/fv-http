(** * DELTA-D3-B (file HapFileFacts): one request on both sides

    About each execution of [HapFileWorld.jhist], with any keepalive_timeout,
    any limits, any writer and parsers of HAProxy, any clients.

    Without a condition:
    - [read_owned]: each octet that nginx has read on connection [c] is of
      exactly one message that HAProxy wrote there, and of exactly one request
      of exactly one client;
    - [made_traced]: so each response that the file server has made ([Made i n y])
      is for a request [n] whose first octet is of exactly one request of one
      client.  This is from the numbers of nginx to those of a client of
      HAProxy, and neither is asked if it takes this octet for a beginning;
    - [hap_says_on], [first_there], [lent_there], [own_pairing]: theorems of
      DELTA-D3-A, as they are;
    - [ended_told], [idle_end]: if HAProxy has lost a connection of its pool
      because the server closed it, then an end of nginx had arrived; and if
      it was the keepalive timer that closed it, it is [keep_ms] old by then.

    If what HAProxy has written on [c] is a row of whole requests, each of which
    begins where HAProxy has written down that it begins ([Texts]):
    - [same_number]: request [n] that nginx has read whole is message [n] of
      HAProxy, from its first octet to its last, and so for the client and the
      request that HAProxy has for message [n].

    If besides the two say the same about the responses ([PairsAsMade]):
    - [delivered]: a final response that HAProxy writes to a client for its
      request [q], and that it took from a connection to the server, is what the
      file server has made for a request that is this client's request [q].
      It asks for [Contracts], [Texts] and [PairsAsMade].  That the client gets
      it, and what it takes it for, is not said: there is no reader at the
      client.

    The number of a request of a client is the one of HAProxy, from its parser.
    Where the client itself begins and ends a request is not in the model.

    [Texts] and [PairsAsMade] are conditions here, not theorems.  [Texts] is
    about HAProxy's writer; [PairsAsMade] is the question of the pair, and is
    open (DELTA-O73, SK-Q3).  No model assumes either.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From HapFV Require Import HapInc HapDemux.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine HapPoolFacts HapOwner.
From DMNginx Require NgxSide NgxFacts NgxChunk NgxBytes NgxFile NgxFileRun NgxFileRole NgxServerFacts.
From DMNginx Require Import NgxTimes NgxCaps NgxServer.
From IVLife Require Import SentText.
From DMJoint Require Import ReqAgree ChunkPass HapFileWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module NG := DMNginx.NgxFacts.
Module NY := DMNginx.NgxBytes.

Section FACTS.
Context {Tm : times}.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Variables (ca : caps) (ph : nat) (cd : D.code) (date : bytes -> Z) (page : nat -> bytes) (etag : NgxFile.stat -> bytes).
Hypothesis One : 0 < cp_req ca.
Local Abbreviation Jhist := (jhist K Sg kf cap thr tries ca ph cd date page etag).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
Local Abbreviation tells_ := (FR.tells cd).
Implicit Types (h : nat -> joint K) (j : joint K).
Definition srv_at j c : D.st := side_of (line_at K j c).

(** ** Octets *)
Lemma joint_good h M n : Jhist h M -> n <= M -> Good ca ph cd date page etag (j_srv K (h n)).
Proof. apply (srv_good K Sg kf cap thr tries ca ph cd date page etag One). Qed.
Lemma joint_fine h M n c : Jhist h M -> n <= M -> exists k p, Fine ca ph cd date page etag k p (line_at K (h n) c).
Proof. intros H L. do 2 eexists. exact (go_ln _ _ _ _ _ _ _ (joint_good _ _ _ H L) c). Qed.
Lemma joint_role h M n c : Jhist h M -> n <= M -> or_run (FR.file_role cd date page etag) (a_or (line_at K (h n) c)).
Proof. intros H L. destruct (joint_fine _ _ _ c H L) as (k & p & F). exact (fn_run _ _ _ _ _ _ _ _ _ F). Qed.
(** What nginx has read is the front of what HAProxy has sent. *)
Theorem got_sent h M n c : Jhist h M -> n <= M -> exists z, D.octz (to_server K (j_hap K (h n)) c) = D.s_got (srv_at (h n) c) ++ z.
Proof.
  intros H L. destruct (joint_fine _ _ _ c H L) as (k & p & F). destruct (fn_in _ _ _ _ _ _ _ _ _ F) as ((y & Y) & _). destruct (ft_in _ _ (fit_all K Sg kf cap thr tries ca ph cd date page etag One _ _ _ H L) c) as (z & Ez).
  exists (y ++ D.octz z). unfold srv_at. rewrite Ez, app_assoc, <- Y. unfold D.octz. apply map_app.
Qed.
Lemma got_len h M n c : Jhist h M -> n <= M -> len (D.s_got (srv_at (h n) c)) <= len (to_server K (j_hap K (h n)) c).
Proof. intros H L. destruct (got_sent _ _ _ c H L) as (z & Ez). apply (f_equal (@List.length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia. Qed.
Theorem read_owned h M n c p : Jhist h M -> n <= M -> p < len (D.s_got (srv_at (h n) c)) ->
  exists i k q, Owner K (j_hap K (h n)) c p i k q /\ forall i' k' q', Owner K (j_hap K (h n)) c p i' k' q' -> i' = i /\ k' = k /\ q' = q.
Proof.
  intros H L P. pose proof (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ _ H L) as R. pose proof (got_len _ _ _ c H L) as Le. destruct (owner_of _ _ _ _ _ _ _ c p R ltac:(lia)) as (i & k & q & O). exists i, k, q. split; [exact O|].
  intros i' k' q' O'. destruct (owner_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O O') as (-> & -> & ->). auto.
Qed.
(** It is no other's afterwards. *)
Theorem owner_kept h M n m c p i k q : Jhist h M -> n <= m -> m <= M -> p < len (D.s_got (srv_at (h n) c)) -> Owner K (j_hap K (h n)) c p i k q -> Owner K (j_hap K (h m)) c p i k q.
Proof.
  intros H L Lm P O. enough (Q : p < len (to_server K (j_hap K (h m)) c) /\ Owner K (j_hap K (h m)) c p i k q) by apply Q. induction L as [|m L IHq]; [split; [pose proof (got_len _ _ _ c H Lm); lia|exact O]|]. destruct (IHq ltac:(lia)) as (Lp & IH).
  pose proof (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ m H ltac:(lia)) as R. destruct (hi_step _ _ _ _ H m Lm) as [m' S _|s' S _]; cbn [j_hap]; [|auto]. split.
  - destruct (lo_sent _ _ (proj1 (m_onward _ _ _ _ _ _ _ _ S) c)) as (z & Ez). unfold to_server in *. rewrite Ez, length_app. lia.
  - exact (owner_stays _ _ _ _ _ _ _ _ _ _ _ _ _ R S Lp (sent_put _ _ _ _ _ _ _ c R) IH).
Qed.

(** ** A response and its request *)
(** By the contracts of keepalive in nginx, as in [NgxBytes]. *)
Hypothesis KeptOk : forall x, D.cd_set cd x -> D.SE.kept_ok x.
Hypothesis LateOk : forall x, D.cd_late cd x -> D.SE.copied_ok x.
Definition Handled (y : FR.why) : Prop := y <> FR.ByCaller /\ y <> FR.Hundred.
Lemma head_begins s n c : NB.client_run cd s -> FR.head_of s n = Some c -> exists p, NG.ngx_says (D.cd_mem cd) s (Begins (NG.rq n) p) /\ p < len (D.s_got s).
Proof.
  intros R E. unfold FR.head_of in E. destruct (nth_error (D.s_lives s) n) as [l|] eqn:El.
  - destruct (NY.first_life _ KeptOk LateOk _ _ R (nth_error_In _ _ El)) as (A & B). eexists. split; [eapply NG.SayBegin; unfold NG.begun; rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; congruence); rewrite nth_error_map, El; reflexivity|]. lia.
  - destruct (Nat.eqb_spec n (len (D.s_lives s))) as [->|]; [|discriminate E]. destruct (D.s_cur s) as [o|] eqn:Eo; [|discriminate E]. destruct (D.o_hand o) eqn:Hh, (D.o_left o) eqn:Hl; try discriminate E.
    destruct (NY.first_open _ KeptOk LateOk _ _ R Eo Hh Hl) as (A & B). eexists. split; [eapply NG.SayBegin; unfold NG.begun; rewrite nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; lia); rewrite Eo, Hl; reflexivity|]. lia.
Qed.
Theorem made_traced h M n c i r y : Jhist h M -> n <= M -> tells_ (a_or (line_at K (h n) c)) (FR.Made i r y) -> Handled y ->
  exists p, tells_ (a_or (line_at K (h n) c)) (FR.Plain (Begins (NG.rq r) p)) /\ p < len (D.s_got (srv_at (h n) c)) /\
  exists m k q, Owner K (j_hap K (h n)) c p m k q /\ forall m' k' q', Owner K (j_hap K (h n)) c p m' k' q' -> m' = m /\ k' = k /\ q' = q.
Proof.
  intros H L T (N1 & N2). pose proof (joint_role _ _ _ c H L) as R. destruct (FR.made_why _ _ _ _ _ _ _ _ R T) as (e & _ & En & Ex & _).
  assert (X : exists x, FR.head_of (srv_at (h n) c) r = Some x) by (rewrite <- En; destruct y; cbn in Ex; [destruct Ex as (_ & _ & _ & _ & x & m & E & _)|destruct Ex as (_ & _ & x & m & E & _)|destruct Ex as (_ & _ & _ & x & m & E & _)|destruct (N1 eq_refl)|destruct (N2 eq_refl)]; exists x; exact E).
  destruct X as (x & X). destruct (head_begins _ _ _ (FR.role_client _ _ _ _ _ R) X) as (p & B & P). exists p. split; [exact (FR.TlPlain _ _ _ B)|]. split; [exact P|]. exact (read_owned _ _ _ _ _ H L P).
Qed.

(** ** DELTA-D3-A, in the same execution *)
Theorem hap_says_on h M n m k f : Jhist h M -> n <= m -> m <= M -> m_says K k (j_hap K (h n)) f -> m_says K k (j_hap K (h m)) f.
Proof.
  intros H L Lm S. induction L as [|m L IH]; [exact S|]. specialize (IH ltac:(lia)). pose proof (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ m H ltac:(lia)) as R.
  destruct (hi_step _ _ _ _ H m Lm) as [m' S' _|s' S' _]; cbn [j_hap]; [exact (m_grows _ _ _ _ _ _ _ _ _ _ R S' IH)|exact IH].
Qed.
(** The first request of a client connection is the first on its connection to
    the server too. *)
Theorem first_there h M n c i k : Jhist h M -> n <= M -> nth_error (u_for (m_up (j_hap K (h n)) c)) i = Some (k, 0) -> i = 0.
Proof. intros H L. exact (first_new _ _ _ _ _ _ _ _ _ _ (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ _ H L)). Qed.
(** A connection gets another request only when HAProxy has done with the last. *)
Theorem lent_there h M n c i k q : Jhist h M -> n <= M -> nth_error (u_for (m_up (j_hap K (h n)) c)) (S i) = Some (k, q) -> Done (rec_of_up (m_up (j_hap K (h n)) c)) i.
Proof. intros H L. exact (line_all _ _ _ _ _ _ _ _ _ _ _ (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ _ H L)). Qed.
(** HAProxy's own pairing. *)
Theorem own_pairing h M n k i c r q u : Jhist h M -> n <= M -> let says := m_says K k (j_hap K (h n)) in
  says (Answers (cs i) q) -> says (MadeFrom (cs i) (usc c r)) -> says (Answers (usc c r) u) -> says (MadeFrom u q).
Proof. intros H L says. exact (m_paired _ _ _ _ _ _ _ _ _ _ _ _ _ (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ _ H L)). Qed.

(** ** The end of a connection *)
Lemma told_stays j j' c : jstep K Sg kf cap thr tries ca ph cd date page etag j j' -> a_told (line_at K j c) <> None -> a_told (line_at K j' c) <> None.
Proof.
  intros S T. destruct S as [m' _ _|s' S _]; [exact T|]. unfold line_at in *. cbn [j_srv]. destruct (step_line _ _ _ _ _ _ _ _ c S) as [->|O|V _ Wk _ _|V e1 e2 _ _ -> _ _ _|V _ _ ->|V wr e x _ _ _ -> _ _]; try exact T.
  - destruct O; cbn; first [exact T|discriminate|congruence].
  - destruct Wk. exact T.
  - destruct wr; exact T.
Qed.
Theorem ended_told h M n c : Jhist h M -> n <= M -> l_gone (m_pool (j_hap K (h n))) c = Some Ended -> a_told (line_at K (h n) c) <> None.
Proof.
  intros H. induction n as [|n IH]; intros L E.
  - destruct (hi_start _ _ _ _ H) as [(B & E0) _]. rewrite E0 in E. discriminate E.
  - specialize (IH ltac:(lia)). pose proof (hi_step _ _ _ _ H n L) as S. pose proof (told_stays _ _ c S) as Ts. destruct S as [m' S [_ _ J3]|s' S J]; cbn [j_hap] in E.
    + destruct (J3 c E) as [X|X]; [exact (IH X)|exact X].
    + exact (Ts (IH E)).
Qed.
(** What that end is. *)
Theorem ended_why h M n c : Jhist h M -> n <= M -> l_gone (m_pool (j_hap K (h n))) c = Some Ended -> let a := line_at K (h n) c in
  (no_more (side_of a) = true /\ a_out a = wrote a) \/ (D.s_shut (side_of a) = true /\ took a < len (a_in a)) \/ a_cut a = true.
Proof.
  intros H L E a. pose proof (ended_told _ _ _ _ H L E) as T. destruct (joint_srv K Sg kf cap thr tries ca ph cd date page etag _ _ H) as (g & N & f & G & Fm & Mo & A & _).
  destruct (NF.line_fits ca ph cd date page etag One g N (f n) c G ltac:(rewrite <- Fm; apply Mo; lia)) as (_ & _ & _ & F1 & F2 & F3). rewrite (A n L) in F1, F2, F3. fold a in T. change (w_ln (j_srv K (h n)) c) with a in F1, F2, F3.
  destruct (a_told a) as [[]|]; [left; auto|right; left; auto|right; right; auto|destruct (T eq_refl)].
Qed.
(** If it was the keepalive timer: for so long no request had begun there. *)
Theorem idle_end h M n c : Jhist h M -> n < M -> a_why (line_at K (h n) c) = None -> a_why (line_at K (h (S n)) c) = Some (ReTimer KKeep) ->
  exists m W, m < n /\ a_acc (line_at K (h m) c) = Some W /\ a_acc (line_at K (h n) c) = Some W /\ w_clk (j_srv K (h m)) W + keep_ms <= w_now (j_srv K (h n)).
Proof.
  intros H L N E. destruct (joint_srv K Sg kf cap thr tries ca ph cd date page etag _ _ H) as (g & N0 & f & G & Fm & Mo & A & Sl & On). unfold line_at in *.
  assert (St : f (S n) = S (f n)) by (pose proof (Sl n L); pose proof (Mo n (S n) ltac:(lia) L); destruct (Nat.eq_dec (f (S n)) (f n)) as [X|X]; [|lia]; pose proof (A (S n) L) as Y; rewrite X, (A n ltac:(lia)) in Y; congruence).
  assert (Ln : f n < N0) by (rewrite <- Fm; pose proof (Mo (S n) M L (le_n M)); lia). rewrite <- (A n ltac:(lia)) in N. rewrite <- (A (S n) L), St in E.
  destruct (NF.keep_closes ca ph cd date page etag One g N0 (f n) c G Ln N E) as (m & W & Lm & A1 & A2 & _ & _ & T1 & T2). destruct (On m ltac:(lia)) as (m' & Lm' & <-). rewrite (A m' Lm') in *. rewrite (A n ltac:(lia)) in *.
  exists m', W. split; [destruct (Nat.le_gt_cases n m') as [Q|Q]; [pose proof (Mo n m' Q Lm'); lia|exact Q]|]. do 2 (split; [assumption|]). rewrite (A n ltac:(lia)) in T2. rewrite (A n ltac:(lia)) in T1. exact (Nat.le_trans _ _ _ T1 T2).
Qed.

(** ** If HAProxy writes whole requests *)
Record Texts (m : mst K) (c : nat) (os : list bytes) (qs : list request) : Prop := mkTexts {
  tx_read : Forall2 (fun o a => exists e, Text o a e) os qs;
  tx_sent : starts (to_server K m c) (concat os);
  tx_put : u_put (m_up m c) = map (CR.behind os) (seq 0 (len os)) }.
Lemma put_at_ m c os qs i : Texts m c os qs -> i < len os -> nth_error (u_put (m_up m c)) i = Some (CR.behind os i).
Proof. intros T L. rewrite (tx_put _ _ _ _ T), nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. reflexivity. Qed.
Lemma behind_next os n u : nth_error os n = Some u -> CR.behind os (S n) = CR.behind os n + len u.
Proof. intros E. unfold CR.behind. rewrite (NG.firstn_snoc _ _ _ E), concat_app, length_app. cbn. rewrite app_nil_r. reflexivity. Qed.
(** Request [n] of nginx is message [n] of HAProxy. *)
Theorem same_number h M t c os qs : Contracts cd -> Jhist h M -> t <= M -> Texts (j_hap K (h t)) c os qs ->
  forall n l, nth_error (D.s_lives (srv_at (h t) c)) n = Some l -> D.whole (D.l_end l) ->
  exists u a k q, nth_error os n = Some u /\ nth_error qs n = Some a /\ CR.IsMessage (D.cd_mem cd) l (CR.behind os n) u a /\ nth_error (u_for (m_up (j_hap K (h t)) c)) n = Some (k, q) /\
    forall p, first_of cd l <= p -> p < end_of cd l -> Owner K (j_hap K (h t)) c p n k q.
Proof.
  intros Ct H L T n l El Wh. pose proof (joint_role _ _ _ c H L) as R. destruct (got_sent _ _ _ c H L) as (z & Ez). destruct (tx_sent _ _ _ _ T) as (y & Y).
  assert (Ew : ReqLineStep.zs (concat os) = D.s_got (srv_at (h t) c) ++ (z ++ D.octz y)) by (rewrite app_assoc, <- Ez, Y; unfold ReqLineStep.zs, D.octz; apply map_app).
  destruct (places_of cd _ os qs _ Ct (FR.role_client _ _ _ _ _ R) (tx_read _ _ _ _ T) Ew n l El Wh) as (u & a & Eu & Ea & I & Le). assert (Ln : n < len os) by (apply nth_error_Some; congruence).
  pose proof (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ _ H L) as Rh. pose proof (li_len _ _ _ (lined_all _ _ _ _ _ _ _ c Rh)) as Lf.
  destruct (nth_error (u_for (m_up (j_hap K (h t)) c)) n) as [(k, q)|] eqn:F; [|apply nth_error_None in F; rewrite <- Lf, (tx_put _ _ _ _ T), length_map, length_seq in F; lia].
  exists u, a, k, q. do 3 (split; [assumption|]). split; [reflexivity|]. intros p P1 P2. destruct I as [I1 I2 _]. unfold first_of in P1. unfold end_of in P2. rewrite I1 in P1. rewrite I2 in P2.
  split; [|exact F]. split; [exists (CR.behind os n); split; [exact (put_at_ _ _ _ _ _ T Ln)|lia]|]. intros b B. assert (Ls : S n < len os) by (assert (X : S n < len (u_put (m_up (j_hap K (h t)) c))) by (apply nth_error_Some; congruence); rewrite (tx_put _ _ _ _ T), length_map, length_seq in X; exact X).
  rewrite (put_at_ _ _ _ _ _ T Ls), (behind_next _ _ _ Eu) in B. injection B as <-. lia.
Qed.

(** ** If the two say the same about the responses *)
(** Each final response that HAProxy has read on [c] begins where one of nginx
    begins, and both have it for the request with the same number. *)
Definition PairsAsMade (j : joint K) (c : nat) : Prop := forall r e, nth_error (u_rd (m_up (j_hap K j) c)) r = Some e -> rv_fin e = true ->
  exists i x, nth_error (D.s_resp (srv_at j c)) i = Some x /\ D.e_final x = true /\ fst (rv_at e) = len (NG.texts (firstn i (D.s_resp (srv_at j c)))) /\ D.e_no x = rv_no e.
(** What HAProxy writes to client [k] as the final response to its request [q],
    if it is from the server, was made for this request. *)
Theorem delivered h M t k w r os qs : Contracts cd -> Jhist h M -> t <= M -> In w (cs_wr (m_cl (j_hap K (h t)) k)) -> wv_fin w = true -> wv_src w = Some r ->
  let c := m_src (j_hap K (h t)) k (wv_no w) in PairsAsMade (h t) c -> Texts (j_hap K (h t)) c os qs ->
  exists i n y, tells_ (a_or (line_at K (h t) c)) (FR.Made i n y) /\ nth_error (u_for (m_up (j_hap K (h t)) c)) n = Some (k, wv_no w) /\
    forall l, nth_error (D.s_lives (srv_at (h t) c)) n = Some l -> D.whole (D.l_end l) -> forall p, first_of cd l <= p -> p < end_of cd l -> Owner K (j_hap K (h t)) c p n k (wv_no w).
Proof.
  intros Ct H L I Fi Sr c P T. pose proof (hap_run K Sg kf cap thr tries ca ph cd date page etag _ _ _ H L) as Rh. destruct (pool_paired _ _ _ _ _ _ _ _ _ _ Rh I Sr) as (e & Er & Ef & Eu). fold c in Er, Eu. rewrite Fi in Ef.
  destruct (P r e Er Ef) as (i & x & Ex & _ & _ & No). pose proof (joint_role _ _ _ c H L) as R. destruct (FR.all_made _ _ _ _ _ _ _ R Ex) as (y & Ty). rewrite No in Ty. exists i, (rv_no e), y. split; [exact Ty|]. split; [exact Eu|].
  intros l El Wh p P1 P2. destruct (same_number _ _ _ _ _ _ Ct H L T _ _ El Wh) as (u & a & k' & q' & _ & _ & _ & Eu' & O). rewrite Eu in Eu'. injection Eu' as <- <-. exact (O p P1 P2).
Qed.
End FACTS.
