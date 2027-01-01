(** * DELTA65, DELTA66: nginx as a proxy, with chunked bodies of the client

    [NgxProxyWide] with the steps of [NgxChunk] on the client side:

    - [YOld]: all that [NgxProxyWide.pwide] does; the answer to a body that was
      refused is the error page for it;
    - [YChunk]: the reader and the discarder of a chunked body.  The server
      connections, the transaction and the sources stay as they are.

    The request to the server is made by the writer that was there
    ([NgxProxy.up_text]): it takes the content that the reader kept, and
    writes its length.  The chunks of the client are not on that connection.

    - [wide_is_body]: every execution of [NgxProxyWide] is one of these, state
      by state;
    - [pbody_client_run]: the client side is a run of [NgxChunk.client], so
      [NgxBodies] holds of it: where the content lies, and what was processed,
      discarded or not used;
    - [pbody_good], [pbody_request], [pbody_source]: what was proved of
      requests to servers and of the sources of the answers goes on to hold;
    - [sent_read], [sent_content]: a request to a server is for a request of the
      client that was read to its end, and its body is the content of that
      request: the octets at its content places, in their order;
    - [unread_unsent]: a request whose body nginx refused, or stopped reading,
      is never sent to a server.
    With [proxy_request_buffering off] the body goes on while it is read:
    outside the default configuration, and not here.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxInst NgxContent NgxChunk NgxBodies.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma answer9_same b u n n' : answer9 b u n n' -> Same n n'.
Proof. intros A. destruct A. split; try reflexivity. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. repeat split; auto. Qed.
Lemma piece_same x u n n' : piece x u n n' -> Same n n'.
Proof. intros A. destruct A. split; try reflexivity. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. repeat split; destruct u; auto. Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pwide := (pwide cd host).
Inductive pbody (s s' : pst) : Prop :=
| YOld : Pwide s s' -> Answers_error (p_n s) (p_n s') -> pbody s s'
| YChunk n' : chunk cd (p_n s) n' -> s' = P n' (p_cs s) (p_tx s) (p_src s) -> pbody s s'.
Inductive pbody_run : pst -> Prop := PB0 : pbody_run p0 | PBS s s' : pbody_run s -> pbody s s' -> pbody_run s'.
Definition nginx_proxy_body : proxy := Proxy pst (fun s => s = p0) pbody (Port (fun s c => covers_down (p_n s) c) (fun s => s_wire (p_n s))) (Port up_covers up_gives).

(** ** The client side *)
Theorem pwide_client s s' : Pwide s s' -> p_n s' = p_n s \/ client cd (p_n s) (p_n s').
Proof.
  intros W. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh G Lt E|n n' cs sr S|n n' cs sr no x p k ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N (m & r & A & _)|n n' cs sr no x p k ca u N E (m & r & A & _)|n n' cs sr no x p N (m & r & A & _)]; cbn [p_n].
  - destruct (pstep_moves _ _ _ _ S) as [E|[Sd|h b u A|x u Pc]]; [left; exact E|right..]; [exact (KSide _ _ _ Sd)|exact (KSame _ _ _ (answer_same _ _ _ _ _ A))|exact (KSame _ _ _ (piece_same _ _ _ _ Pc))].
  - right. exact (KLast _ _ _ L).
  - right. exact (KDrain _ _ _ a b C Sh G Lt E eq_refl).
  - right. destruct S as [s v kp bg at0 tb nx out g w t ls E F H]. eapply KNine; [exact H|reflexivity|reflexivity].
  - right. exact (KSame _ _ _ (answer9_same _ _ _ _ A)).
  - right. exact (KSame _ _ _ (answer9_same _ _ _ _ A)).
  - right. exact (KSame _ _ _ (answer9_same _ _ _ _ A)).
  - right. exact (KSame _ _ _ (answer9_same _ _ _ _ A)).
Qed.
Theorem pbody_client s s' : pbody s s' -> p_n s' = p_n s \/ client cd (p_n s) (p_n s').
Proof. intros [W _|n' C ->]; [exact (pwide_client _ _ W)|right; exact (KChunk _ _ _ C)]. Qed.
Theorem pbody_client_run s : pbody_run s -> client_run cd (p_n s).
Proof. induction 1 as [|s s' _ IH S]; [constructor|]. destruct (pbody_client _ _ S) as [->|C]; [exact IH|exact (KRS _ _ _ IH C)]. Qed.

(** ** The old executions *)
(** In them a body did not end short at a handler. *)
Definition Mild (n : st) : Prop := forall o e, s_cur n = Some o -> o_hand o = true -> c_ph (o_c o) = PEnd e -> match e with EBody _ | EEarly _ _ => False | _ => True end.
Lemma mild_side n n' : side cd n n' -> Mild n -> Mild n'.
Proof.
  intros S C o e E H P. destruct S; cbn [s_cur] in *; try discriminate E; try exact (C _ e E H P); try (injection E as <-); cbn [o_hand o_c] in *; try discriminate H; try exact (C _ e eq_refl H P); try exact (C _ e eq_refl eq_refl P).
  - unfold by_length in *. rewrite P in *. destruct e; tauto.
  - unfold by_length in *. rewrite P in *. destruct e; tauto.
Qed.
Lemma mild_same n n' : Same n n' -> Mild n -> Mild n'.
Proof. intros [(o & o' & E & E' & (Q1 & Q2 & _)) _ _ _ _ _ _] C x e Ex H P. rewrite E' in Ex. injection Ex as <-. apply (C _ e E); congruence. Qed.
Lemma mild_pwide s s' : Pwide s s' -> Mild (p_n s) -> Mild (p_n s').
Proof.
  intros W C. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b _ _ _ _ _|n n' cs sr S|n n' cs sr no x p k ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N (m & r & A & _)|n n' cs sr no x p k ca u N E (m & r & A & _)|n n' cs sr no x p N (m & r & A & _)]; cbn [p_n] in *.
  - destruct (pstep_moves _ _ _ _ S) as [->|[Sd|h b u A|x u Pc]]; [exact C|exact (mild_side _ _ Sd C)|exact (mild_same _ _ (answer_same _ _ _ _ _ A) C)|exact (mild_same _ _ (piece_same _ _ _ _ Pc) C)].
  - intros o e E H. destruct L; cbn [s_cur] in E; injection E as <-; discriminate H.
  - exact C.
  - destruct S as [s v kp bg at0 tb nx out g w t ls E F H]. intros o e Eo _ P. cbn [s_cur] in Eo. injection Eo as <-. cbn [o_c] in P. rewrite H in P. injection P as <-. exact Logic.I.
  - exact (mild_same _ _ (answer9_same _ _ _ _ A) C).
  - exact (mild_same _ _ (answer9_same _ _ _ _ A) C).
  - exact (mild_same _ _ (answer9_same _ _ _ _ A) C).
  - exact (mild_same _ _ (answer9_same _ _ _ _ A) C).
Qed.
Lemma mild_run s : pwide_run cd host s -> Mild (p_n s).
Proof. induction 1 as [|s s' _ IH S]; [intros o e E; discriminate E|exact (mild_pwide _ _ S IH)]. Qed.
Lemma mild_fits n n' : Mild n -> Answers_error n n'.
Proof. intros C o e x E H P _ _. specialize (C _ e E H P). destruct e; tauto. Qed.
Theorem wide_is_body s : pwide_run cd host s -> pbody_run s.
Proof. induction 1 as [|s s' R IH S]; [constructor|]. exact (PBS _ _ IH (YOld _ _ S (mild_fits _ _ (mild_run _ R)))). Qed.
Theorem old_is_body s : prun cd host s -> pbody_run s.
Proof. intros R. exact (wide_is_body _ (old_is_wide _ _ _ R)). Qed.

(** ** What holds of all *)
(** A chunk step at an exchange that is open, or the end of the exchange. *)
Lemma chunk_cur n n' : chunk cd n n' -> (exists o o', s_cur n = Some o /\ s_cur n' = Some o' /\ o_left o' = o_left o /\ o_sent o' = o_sent o /\ o_more o' = o_more o /\ (o_keep o = false -> o_hand o = true -> o_keep o' = false) /\
    ((o_hand o = false /\ o_hand o' = true /\ s_ctl n = c0) \/ (o_hand o' = o_hand o /\ (o_left o = true \/ o' = o) /\ (o_hand o = true \/ exists h, k_call (s_ctl n) = Inside h)))) \/
  (exists o, s_cur n = Some o /\ s_cur n' = None /\ o_hand o = true /\ o_left o = false /\ o_sent o = true /\ o_more o = false /\ o_keep o = true).
Proof.
  intros S. destruct S; cbn [s_cur s_ctl].
  - left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. repeat (split; [reflexivity|]). split; [discriminate|]. left. auto.
  - left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. repeat (split; [reflexivity|]). split; [auto|]. right. split; [reflexivity|]. auto.
  - left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. repeat (split; [reflexivity|]). split; [auto|]. right. split; [reflexivity|]. split; [auto|]. right. eauto.
  - left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. repeat (split; [reflexivity|]). right. split; [reflexivity|]. auto.
  - right. eexists. split; [reflexivity|]. cbn. auto 9.
Qed.
Lemma chunk_held n n' : chunk cd n n' -> Held n -> Held n'.
Proof.
  intros S H x Ex. destruct (chunk_still _ _ _ S) as (_ & _ & _ & _ & L & _). destruct (chunk_cur _ _ S) as [(o & o' & E & E' & Lf & _ & _ & _ & C)|(o & _ & E' & _)]; [|congruence]. rewrite E' in Ex. injection Ex as <-. destruct (H _ E) as (H1 & H2). rewrite L, Lf.
  destruct C as [(C1 & C2 & _)|(C1 & [C2| ->] & _)]; [split; [congruence|rewrite (H1 C1); discriminate]|rewrite C1; split; [exact H1|rewrite C2; discriminate]|split; [exact H1|exact H2]].
Qed.
Lemma chunk_turns n n' : chunk cd n n' -> Turns n -> Turns n'.
Proof.
  intros S T. pose proof (chunk_held _ _ S (tu_held _ T)) as Hd. destruct T as [T1 T2 T3 T4 T5]. destruct (chunk_still _ _ _ S) as (_ & _ & R & _ & L & _). assert (Fi : finals n' = finals n) by (unfold finals; rewrite R; reflexivity).
  destruct (chunk_cur _ _ S) as [(o & o' & E & E' & Lf & Se & Mo & Ke & C)|(o & E & E' & Ha & Lf & Se & Mo & Kp)].
  - assert (Nw : now n' = now n) by (unfold now; rewrite E, E', Lf, L; reflexivity). destruct (T3 _ E) as (X1 & X2 & X3). split; [| | |exact Hd|].
    + rewrite Fi, T1. unfold given. rewrite E, E', Se, Nw. reflexivity.
    + rewrite Fi. intros e I. destruct (T2 _ I) as [W|(x & Ex & Y1 & Y2 & Y3)]; [left; exact W|right]. rewrite E in Ex. injection Ex as <-. exists o'. rewrite Se, Mo, Nw. do 3 (split; [assumption|]). destruct (e_upto e); auto. destruct Y3 as (Y3 & Y4). split; [exact Y3|]. apply (Ke Y4). destruct (o_hand o); [reflexivity|]. rewrite (X1 eq_refl) in Y1. discriminate Y1.
    + intros x Ex. rewrite E' in Ex. injection Ex as <-. rewrite Lf, Se, Mo. destruct C as [(C1 & C2 & _)|(C1 & _)]; [rewrite C2; split; [discriminate|auto]|rewrite C1; auto].
    + intros x Ex M. rewrite E' in Ex. injection Ex as <-. rewrite Mo in M. rewrite Fi. exact (T5 _ E M).
  - assert (Nn : s_lives n <> []) by (destruct (T4 _ E) as (_ & X); destruct (X Ha Lf) as (a & b & -> & _); destruct a; discriminate). split; [| | |exact Hd|].
    + rewrite Fi, T1. unfold given, now. rewrite E, E', Se, Lf, L. f_equal. destruct (s_lives n); [congruence|reflexivity].
    + rewrite Fi. intros e I. destruct (T2 _ I) as [W|(x & Ex & Y1 & Y2 & Y3)]; [left; exact W|]. rewrite E in Ex. injection Ex as <-. left. destruct (e_upto e); first [reflexivity|congruence|destruct Y3; congruence].
    + intros x Ex. congruence.
    + intros x Ex. congruence.
Qed.
Lemma chunk_awaits n n' no : chunk cd n n' -> Awaits n no -> Awaits n' no.
Proof.
  intros S (x & Ex & X1 & X2 & X3 & X4). destruct (chunk_still _ _ _ S) as (_ & _ & _ & _ & L & _). destruct (chunk_cur _ _ S) as [(o & o' & E & E' & Lf & Se & Mo & Ke & C)|(o & E & _ & _ & _ & Se & _)]; rewrite E in Ex; injection Ex as <-; [|congruence].
  exists o'. rewrite Lf, Se. do 3 (split; [assumption|]). split; [destruct C as [(C & _)|(C & _)]; congruence|]. unfold now in *. rewrite E in X4. rewrite E', Lf, L. exact X4.
Qed.
Lemma chunk_refusal n n' : chunk cd n n' -> ~ Closing n.
Proof.
  intros S (x & Ex & Ha & Lf & _ & _ & _ & _ & K). destruct (chunk_cur _ _ S) as [(o & o' & E & _ & _ & _ & _ & _ & C)|(o & E & _ & H & _)]; rewrite E in Ex; injection Ex as <-; [|congruence].
  destruct C as [(_ & _ & C)|(_ & _ & [C|(h & C)])]; [rewrite C in K; discriminate K|congruence..].
Qed.
Lemma chunk_good n n' cs t sr : chunk cd n n' -> Good host (P n cs t sr) -> Good host (P n' cs t sr).
Proof.
  intros S [I Ru Sr F T]. destruct (chunk_still _ _ _ S) as (Sh & Sh' & R & _ & L & _). cbn [p_n p_cs p_src p_tx] in *.
  assert (Tu : Turns n) by (destruct T as [T|(C & _)]; [exact T|destruct (chunk_refusal _ _ S C)]). assert (Fe : forall i e, FE n' i e <-> FE n i e) by (intros i e; unfold FE; rewrite R; tauto). split; cbn [p_n p_cs p_src p_tx].
  - destruct I as [I1 I2 I3 I4]. split; cbn [p_n p_cs p_src p_tx] in *.
    + exact (chunk_held _ _ S I1).
    + intros k u E. destruct (I2 _ _ E) as (X & Y). split; [exact X|]. apply (attok_more _ n); [rewrite L; apply more_refl|exact Y].
    + intros x E. destruct (I3 _ E) as (X1 & X2 & X3 & X4). split; [destruct X1 as (l & o & X); exists l, o; rewrite L; exact X|]. split; [exact X2|]. split; [exact X3|]. destruct (t_ph x); auto; exact (chunk_awaits _ _ _ S X4).
    + intros i k m J. rewrite R. exact (I4 _ _ _ J).
  - intros k u E. destruct (Ru _ _ E) as [X Y]. split; cbn [p_n p_cs p_tx] in *; [intros x Ex Tx; destruct (X x Ex Tx) as (X1 & X2); split; [exact X1|]; intros Op; rewrite (X2 Op) in Sh; discriminate Sh|exact Y].
  - exact (src_quiet _ _ _ _ _ Fe (fun k m r => iff_refl _) Sr).
  - intros x k f c cl E Q. destruct (F _ _ _ _ _ E Q) as (i & m & e & r & X1 & X2 & X3). exists i, m, e, r. split; [exact X1|]. split; [apply Fe; exact X2|exact X3].
  - left. exact (chunk_turns _ _ S Tu).
Qed.
Theorem pbody_good s : pbody_run s -> Good host s.
Proof.
  induction 1 as [|s s' _ IH [W _|n' C ->]]; [exact (wide_good _ _ _ (PW0 cd host))|exact (wide_step_good _ _ _ _ W IH)|]. destruct s as [n cs t sr]. exact (chunk_good _ _ _ _ _ C IH).
Qed.
Theorem pbody_request s k u m a : pbody_run s -> nth_error (p_cs s) k = Some u -> nth_error (u_att u) m = Some a -> Asked host (p_n s) (a_no a) (a_text a) /\ a_beg a = length (whole_of (firstn m (u_att u))).
Proof. intros R E Q. exact (proj2 (iv_conn _ _ (go_inv _ _ (pbody_good _ R)) _ _ E) _ _ Q). Qed.
Theorem pbody_source s i e : pbody_run s -> nth_error (s_resp (p_n s)) i = Some e -> e_final e = true -> exists o, In (i, o) (p_src s) /\ forall o', In (i, o') (p_src s) -> o' = o.
Proof.
  intros R E F. destruct (go_src _ _ (pbody_good _ R)) as [S1 S2 _ _ _ _]. pose proof (S2 i e (conj E F)) as I. apply in_map_iff in I as ([j o] & <- & I). exists o. split; [exact I|]. intros o' I'. exact (fst_unique _ _ _ _ S1 I' I).
Qed.

(** ** The body on its way to the server *)
(** Said of the client side alone ([life_forms], [life_content]): many clients
    have one pool of servers (pair/PoolChunk), and each has its own side. *)
Lemma life_forms n l : client_run cd n -> In l (s_lives n) -> Form (l_at l) (l_end l) /\ (whole (l_end l) \/ exists v, c_ph (l_end l) = PEnd (E09 v)) /\ SameAsk (l_at l) (l_end l).
Proof. intros C I. destruct (bo_lives _ (body_forms _ _ C) _ I) as (F & W). split; [exact F|]. split; [exact W|exact (he_lives _ (heads_run _ _ C) _ I)]. Qed.
Lemma read_forms s l : pbody_run s -> In l (s_lives (p_n s)) -> Form (l_at l) (l_end l) /\ (whole (l_end l) \/ exists v, c_ph (l_end l) = PEnd (E09 v)) /\ SameAsk (l_at l) (l_end l).
Proof. intros R. exact (life_forms _ _ (pbody_client_run _ R)). Qed.
(** What the writer takes as the body is the content of the request: the
    octets at its content places, in their order, and no other. *)
Theorem life_content n l o W p x : client_run cd n -> In l (s_lives n) -> o_c o = l_end l -> o_at o = Some (l_at l) -> c_ph (l_end l) = PEnd (EAcc W p x) ->
  body_octs o = map (fun z => nth (Z.to_nat z) W 0%Z) (content_places (l_at l) W) /\ body_octs o = x /\ Z.max 0 (up_len o) = Z.of_nat (length x) /\ body_chunked o = chunked (l_at l).
Proof.
  intros R I Eo Ea Ep. pose proof (content_whole _ _ _ _ _ _ R I Ep) as Cw. destruct (life_forms _ _ R I) as (F & _ & (Rq & _)). rewrite <- Cw.
  assert (Ch : body_chunked o = chunked (l_at l)) by (unfold body_chunked, chunked; rewrite Eo; destruct Rq as [->|(r & ->)]; reflexivity). assert (Cl : Q.rq_cl (c_rq (l_end l)) = Q.rq_cl (c_rq (l_at l))) by (destruct Rq as [->|(r & ->)]; reflexivity).
  assert (B : body_octs o = x).
  { assert (Es : stands (l_end l) = p) by (unfold stands; rewrite Ep; reflexivity). unfold body_octs. rewrite Ch, Eo, Ea, Es, Ep. destruct F as [v Pv Q|k _ Pk _|W1 p1 x1 C Pk _ _ _|e _ Pe N _|k _ Pk _ _ _ _ _|W1 p1 x1 C Pk L Q L' O]; try congruence.
    - rewrite C. reflexivity.
    - rewrite Pk in Ep. injection Ep as -> -> ->. rewrite C, O. reflexivity. }
  split; [exact B|]. split; [exact B|]. split; [|exact Ch]. unfold up_len. rewrite B, Ch, Eo, Cl. destruct F as [v Pv Q|k _ Pk _|W1 p1 x1 C Pk _ _ _|e _ Pe N _|k _ Pk _ _ _ _ _|W1 p1 x1 C Pk L Q L' O]; try congruence; rewrite C; [lia|].
  rewrite Pk in Ep. injection Ep as -> -> ->. rewrite O, wire_len by (unfold the_len in Q; lia). unfold the_len in Q. lia.
Qed.
Theorem sent_content s l o W p x : pbody_run s -> In l (s_lives (p_n s)) -> o_c o = l_end l -> o_at o = Some (l_at l) -> c_ph (l_end l) = PEnd (EAcc W p x) ->
  body_octs o = map (fun z => nth (Z.to_nat z) W 0%Z) (content_places (l_at l) W) /\ body_octs o = x /\ Z.max 0 (up_len o) = Z.of_nat (length x) /\ body_chunked o = chunked (l_at l).
Proof. intros R. exact (life_content _ _ _ _ _ _ (pbody_client_run _ R)). Qed.
(** Every request to a server is for a request of the client that was read to
    its end. *)
Theorem sent_read s k u m a : pbody_run s -> nth_error (p_cs s) k = Some u -> nth_error (u_att u) m = Some a -> a_no a < length (s_lives (p_n s)) /\
  exists l o, nth_error (s_lives (p_n s)) (a_no a) = Some l /\ o_c o = l_end l /\ o_at o = Some (l_at l) /\ up_text host o (a_text a) /\ (whole (l_end l) \/ exists v, c_ph (l_end l) = PEnd (E09 v)).
Proof.
  intros R E Q. destruct (pbody_request _ _ _ _ _ R E Q) as ((l & o & El & Eo & Ea & Ut) & _). split; [apply nth_error_Some; congruence|]. exists l, o. do 4 (split; [assumption|]). exact (proj1 (proj2 (read_forms _ _ R (nth_error_In _ _ El)))).
Qed.
(** To the connections of the servers a step is one of [NgxProxy], or
    nothing. *)
Lemma conns_shadow s s' : pbody s s' -> (p_cs s' = p_cs s /\ p_tx s' = p_tx s) \/ exists s1, pstep cd host s s1 /\ p_cs s' = p_cs s1 /\ p_tx s' = p_tx s1.
Proof.
  intros [W _|n' _ ->]; [|left; split; reflexivity]. destruct (headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & _ & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & _ & -> & ->)|(s1 & S & _ & _ & C & T & _)]]]]; try (left; split; reflexivity); right; [exists s'; auto|exists s1; auto].
Qed.
Inductive pgoes (s : pst) : pst -> Prop := PG0 : pgoes s s | PGS s1 s2 : pgoes s s1 -> pbody s1 s2 -> pgoes s s2.
Lemma pgoes_run s s' : pgoes s s' -> pbody_run s -> pbody_run s'.
Proof. induction 1 as [|s1 s2 _ IH S]; intros R; [exact R|exact (PBS _ _ (IH R) S)]. Qed.
Lemma pgoes_goes s s' : pgoes s s' -> goes cd (p_n s) (p_n s').
Proof. induction 1 as [|s1 s2 _ IH S]; [constructor|]. destruct (pbody_client _ _ S) as [->|C]; [exact IH|exact (GoS _ _ _ _ IH C)]. Qed.
(** A body that nginx refused, or stopped reading: this request is never sent
    to a server, whatever comes later. *)
Theorem unread_unsent s s' o at0 : pbody_run s -> Stopped (p_n s) o -> o_at o = Some at0 -> pgoes s s' ->
  length (s_lives (p_n s')) = length (s_lives (p_n s)) /\ forall k u m a, nth_error (p_cs s') k = Some u -> nth_error (u_att u) m = Some a -> a_no a <> length (s_lives (p_n s)).
Proof.
  intros R St A G. destruct (abandoned_stays_pending cd _ _ _ _ 0%Z St A (pgoes_goes _ _ G)) as (L & _). split; [exact L|]. intros k u m a E Q. destruct (sent_read _ _ _ _ _ (pgoes_run _ _ G R) E Q) as (Lt & _). lia.
Qed.
End PROXY.
