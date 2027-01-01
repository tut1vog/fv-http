(** * DELTA-D1-B (file PoolChunk): one pool of server connections, many
      clients, and bodies in chunks

    [PoolRefuse] with the steps of [NgxProxyChunk.pbody] for each client: all
    that it has, and the reader and the discarder of a chunked body
    ([NgxChunk.chunk]).  A chunk step is one of the client side: it changes no
    server connection, no transaction and no source.

    Three things are kept apart, each with its own place in the state:
    - what the client has sent in chunks is on the line to nginx (not here:
      [ChunkWorld]);
    - what nginx has read and decoded of it is the phase [PChunk c] of the
      current request: where the reader stands is [place], what it has is
      [BSC.k_out c];
    - what nginx writes to the server is the text that its writer makes when
      the body is there whole ([NgxProxy.up_text]): with Content-Length, or
      with no body.  The client's framing is not looked at for it.

    - [brun]: the executions; [run_body] (D1-17): each one of [PoolRefuse] is
      one of these;
    - [body_all] (D1-17): each client still sees an execution of a proxy that
      it has for itself, chunks in it; [body_side]: and its side alone is a
      run of [NgxChunk.client], so that all of [NgxBodies] holds of it (D1-11);
    - [body_from], [body_asked], [body_once], [body_entry] (D1-16): whose each
      request and each response is;
    - [pbody_deal], [body_book], [body_loans], [body_loan] (D1-17): the loans
      of the connections stay in order;
    - [chunk_apart] (D1-12): a chunk step of one client leaves the pool and
      all other clients as they are;
    - [reading_unlent] (D1-12): while the body of a request is being read there
      is no connection lent for it, and no octet of it is on one;
    - [lent_content] (D1-13): the body of a request on a shared connection is
      the content of the client's body, octet by octet, and its length is the
      one that is written;
    - [cut_step], [cut_unsent] (D1-15): nginx refuses a body in
      the middle: why, what it changes, and that this request is never sent to
      a server whatever the others do; [cut_answer]: what it can be answered;
    - [stopped_unsent] (D1-15): the same when the client went away.

    Default configuration: proxy_request_buffering on.  With it off the
    request goes on while it is read, and [reading_unlent] does not hold:
    that is another configuration, and not here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolRefuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pwide := (pwide cd host).
Local Abbreviation Pbody := (pbody cd host).
Local Abbreviation wrun := (PoolRefuse.wrun cd host).

(** ** The connections in one step *)
Lemma pbody_cs s s' : Pbody s s' -> p_cs s' = p_cs s \/ Pwide s s'.
Proof. intros [W _|n' _ ->]; auto. Qed.
Lemma pbody_con s s' : Pbody s s' -> COn (p_cs s) (p_cs s').
Proof. intros S. destruct (pbody_cs _ _ S) as [->|W]; [intros c u E; exists u; split; [exact E|apply uon_refl]|exact (wide_con _ _ _ _ W)]. Qed.
Lemma pbody_fits s s' : Pbody s s' -> Fits_ (p_cs s) -> Fits_ (p_cs s').
Proof. intros S F. destruct (pbody_cs _ _ S) as [->|W]; [exact F|exact (wide_fits _ _ _ _ W F)]. Qed.

(** ** A client that has the proxy for itself *)
Inductive xbstep : pst -> pst -> Prop :=
| XbOne s s' : Pbody s s' -> xbstep s s'
| XbCached n cs sr no x : xbstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (cs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length cs) true))) sr).
Inductive xbrun : pst -> Prop := XB0 : xbrun p0 | XBS s s' : xbrun s -> xbstep s s' -> xbrun s'.
Lemma xwstep_body s s' : xwstep cd host s s' -> Answers_error (p_n s) (p_n s') -> xbstep s s'.
Proof. intros [s0 s1 W|n cs sr no x] A; [exact (XbOne _ _ (YOld _ _ _ _ W A))|apply XbCached]. Qed.
Lemma xb_good s : xbrun s -> Good host s.
Proof.
  induction 1 as [|s s' _ IH S]; [exact (wide_good cd host _ (PW0 cd host))|]. destruct S as [s s' [W _|n' C ->]|n cs sr no x].
  - exact (wide_step_good _ _ _ _ W IH).
  - destruct s as [n cs t sr]. exact (chunk_good _ _ _ _ _ _ _ C IH).
  - apply (good_flag host _ _ _ _ _ _ false). refine (wide_step_good _ _ _ _ (WBase _ _ _ _ (PConnect cd host n cs sr no x) _) IH). intros _. apply unmoved.
Qed.

(** ** Many clients *)
Inductive brun : mst -> Prop :=
| BR0 : brun m0
| BRS s k p' : brun s -> Pbody (as_one s k) p' -> Alone s k p' -> brun (after s k p').
(** D1-17: the executions of [PoolRefuse] are among them. *)
Lemma all_mild s : wrun s -> forall k, Mild (q_n (m_cl s k)).
Proof.
  induction 1 as [|s k p' _ IH W _]; intros j; [intros o e E; discriminate E|]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at; cbn [q_n]; exact (mild_pwide _ _ _ _ W (IH k))|rewrite after_off by exact N; apply IH].
Qed.
Lemma wide_body s k p' : wrun s -> Pwide (as_one s k) p' -> Pbody (as_one s k) p'.
Proof. intros R W. exact (YOld _ _ _ _ W (mild_fits _ _ (all_mild _ R k))). Qed.
Theorem run_body s : wrun s -> brun s.
Proof. induction 1 as [|s k p' R IH W A]; [constructor|]. exact (BRS _ _ _ IH (wide_body _ _ _ R W) A). Qed.

(** ** What one client sees of a step *)
Lemma view_body cz who k q vs vt vr pl p' : SeenBy xbrun cz who k q vs vt vr pl -> Fits_ cz -> (forall c, length (who c) = asked_on cz c) -> Pbody (P (q_n q) cz (q_tx q) (q_src q)) p' ->
  exists vs' vt' vr' pl', SeenBy xbrun (p_cs p') (who_next who k cz (p_cs p')) k (Cl (p_n p') (p_tx p') (p_src p')) vs' vt' vr' pl'.
Proof.
  intros A Fi Lw S. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as R0. destruct S as [W An|n' C ->].
  - destruct (sight_wide cd host xbrun xb_good _ _ _ _ _ _ _ _ _ A Fi Lw W) as (vs' & vt' & vr' & pl' & M & B). exists vs', vt', vr', pl'. apply B. destruct M as [->|M]; [exact R0|exact (XBS _ _ R0 (xwstep_body _ _ M An))].
  - cbn [p_n p_cs p_tx p_src] in *. exists vs, vt, vr, pl. assert (R : xbrun (P n' vs vt vr)) by exact (XBS _ _ R0 (XbOne _ _ (YChunk _ _ (P (q_n q) vs vt vr) _ n' C eq_refl))).
    destruct A as [A1 A2 A3 A4 A5 A6 A7 A8]. assert (Wh : forall j, who_next who k cz cz j = who j) by (intros j; now apply who_same). split; cbn [q_n q_tx q_src]; auto.
    + intros. rewrite Wh. eauto.
    + intros c0 j. rewrite Wh. apply A8.
Qed.
Theorem body_all s : brun s -> PooledBy xbrun s.
Proof.
  induction 1 as [|s k p' _ IH S Al]; [exact (by_start _ XB0)|]. pose proof IH as [F Lw _ _]. apply by_step; [exact IH|exact (pbody_con _ _ S)|exact (pbody_fits _ _ S F)|exact Al|]. intros vs vt vr pl A. exact (view_body _ _ _ _ _ _ _ _ _ A F Lw S).
Qed.
(** D1-11: the side of one client is a run of the reader by itself. *)
Lemma all_side s : brun s -> forall k, client_run cd (q_n (m_cl s k)).
Proof.
  induction 1 as [|s k p' _ IH S _]; intros j; [constructor|]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at; cbn [q_n]|rewrite after_off by exact N; apply IH].
  destruct (pbody_client _ _ _ _ S) as [->|C]; [exact (IH k)|exact (KRS _ _ _ (IH k) C)].
Qed.
Theorem body_side s k : brun s -> client_run cd (q_n (m_cl s k)) /\ Body (q_n (m_cl s k)) /\ Ledger (q_n (m_cl s k)) /\ Bounded (q_n (m_cl s k)).
Proof. intros R. pose proof (all_side _ R k) as C. split; [exact C|]. split; [exact (body_forms _ _ C)|]. split; [exact (ledger_run _ _ C)|exact (content_bounded _ _ C)]. Qed.
Theorem body_client_good s k : brun s -> exists vs vt vr, xbrun (P (q_n (m_cl s k)) vs vt vr) /\ Good host (P (q_n (m_cl s k)) vs vt vr).
Proof. intros R. destruct (po_seen _ _ (body_all _ R) k) as (vs & vt & vr & pl & A). exists vs, vt, vr. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as X. split; [exact X|exact (xb_good _ X)]. Qed.

(** ** Whose request, whose response (D1-16) *)
Theorem body_from s k i c m : brun s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> exists w r a e,
  nth_error (m_cs s) c = Some w /\ nth_error (u_rd w) m = Some r /\ r_fin r = true /\ nth_error (u_att w) (r_for r) = Some a /\
  nth_error (m_who s c) (r_for r) = Some k /\ nth_error (s_resp (q_n (m_cl s k))) i = Some e /\ a_no a = e_no e /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof. intros R. exact (by_source host _ xb_good _ _ _ _ _ (body_all _ R)). Qed.
Theorem body_asked s c w j a : brun s -> nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> exists k, nth_error (m_who s c) j = Some k /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof. intros R. exact (by_request host _ xb_good _ _ _ _ _ (body_all _ R)). Qed.
Theorem body_once s k i k' i' c m : brun s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> In (i', Some (c, m)) (q_src (m_cl s k')) -> k = k' /\ i = i'.
Proof. intros R. exact (by_once host _ xb_good _ _ _ _ _ _ _ (body_all _ R)). Qed.
Theorem body_entry s k i e : brun s -> nth_error (s_resp (q_n (m_cl s k))) i = Some e -> e_final e = true -> exists o, In (i, o) (q_src (m_cl s k)) /\ forall o', In (i, o') (q_src (m_cl s k)) -> o' = o.
Proof.
  intros R E F. destruct (po_seen _ _ (body_all _ R) k) as (vs & vt & vr & pl & A). pose proof (xb_good _ (se_run _ _ _ _ _ _ _ _ _ A)) as G. destruct (go_src _ _ G) as [S1 S2 _ _ _ _]. cbn [p_src p_n] in *.
  assert (Q : map fst (q_src (m_cl s k)) = map fst vr) by (rewrite (se_src _ _ _ _ _ _ _ _ _ A), map_map; apply map_ext; apply src_place).
  pose proof (S2 i e (conj E F)) as I. rewrite <- Q in I, S1. apply in_map_iff in I as ([j o] & <- & I). exists o. split; [exact I|]. intros o' I'. exact (fst_unique _ _ _ _ S1 I' I).
Qed.

(** ** The loans (D1-17) *)
Theorem pbody_deal p p' : Pbody p p' -> Dealt p p'.
Proof. intros [W _|n' _ ->]; [exact (pwide_deal _ _ _ _ W)|]. left. split; [reflexivity|]. split; [reflexivity|left; reflexivity]. Qed.
Inductive blrun : mst -> list deal -> Prop :=
| BL0 : blrun m0 []
| BLS s L k p' : blrun s L -> Pbody (as_one s k) p' -> Alone s k p' -> blrun (after s k p') (L ++ deals k (as_one s k) p').
Lemma blrun_run s L : blrun s L -> brun s. Proof. induction 1; [constructor|now constructor]. Qed.
Theorem run_blrun s : brun s -> exists L, blrun s L.
Proof. induction 1 as [|s k p' _ (L & IH) S A]; [exists []; constructor|]. eexists. exact (BLS _ _ _ _ IH S A). Qed.
Lemma wlrun_body s L : wlrun cd host s L -> blrun s L.
Proof. induction 1 as [|s L k p' R IH W A]; [constructor|]. exact (BLS _ _ _ _ IH (wide_body _ _ _ (wlrun_run _ _ _ _ R) W) A). Qed.
Lemma body_single s : brun s -> Single s. Proof. intros R. exact (po_one _ _ (body_all _ R)). Qed.
Theorem body_book s L c : blrun s L -> exists a, book c New L = Some a /\ Stands s c a.
Proof.
  intros R. induction R as [|s L k p' R (a & B & A) S Al]; [exists New; split; [reflexivity|]; destruct c; reflexivity|].
  destruct (book_deal _ _ _ _ _ (body_single _ (blrun_run _ _ R)) (pbody_deal _ _ S) Al A) as (b & B' & A'). exists b. split; [|exact A']. now rewrite book_app, B.
Qed.
Theorem body_loans s L c : blrun s L -> loans c L = combine (m_who s c) (nos (m_cs s) c).
Proof.
  intros R. induction R as [|s L k p' R IH S Al]; [destruct c; reflexivity|]. destruct (deal_loans k _ _ c (pbody_deal _ _ S)) as (N & F & Le). cbn [as_one p_cs] in N. rewrite loans_app, IH. cbn [after m_who m_cs]. rewrite !asked_nos, N.
  pose proof (po_who _ _ (body_all _ (blrun_run _ _ R)) c) as Lw. rewrite asked_nos in Lw. destruct (loans c (deals k (as_one s k) p')) as [|[k0 i] [|? ?]]; cbn in F, Le |- *; [|injection F as ->|lia].
  - rewrite !app_nil_r, Nat.sub_diag. cbn. now rewrite app_nil_r.
  - rewrite length_app. cbn. replace (length (nos (m_cs s) c) + 1 - length (nos (m_cs s) c)) with 1 by lia. cbn. symmetry. now apply combine_snoc.
Qed.
Corollary body_loan s L c j k i : blrun s L -> nth_error (loans c L) j = Some (k, i) <-> nth_error (m_who s c) j = Some k /\ exists w a, nth_error (m_cs s) c = Some w /\ nth_error (u_att w) j = Some a /\ a_no a = i.
Proof.
  intros R. rewrite (body_loans _ _ _ R), combine_nth. unfold nos. split.
  - destruct (nth_error (m_who s c) j) as [k'|]; [|discriminate]. destruct (nth_error (m_cs s) c) as [w|]; [|destruct j; discriminate]. rewrite nth_error_map. destruct (nth_error (u_att w) j) as [a|] eqn:E; [|discriminate]. intros [= <- <-]. eauto 7.
  - intros (-> & w & a & -> & E & <-). now rewrite nth_error_map, E.
Qed.

(** ** The body is read, and no server has any of it (D1-12) *)
(** Request [i] of client [k] is not on any connection: none was lent for it,
    and no text of it was given to the writer. *)
Definition Unlent (s : mst) (k i : nat) : Prop := forall c w j a, nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> nth_error (m_who s c) j = Some k -> a_no a <> i.
Lemma lent_read s c w j a k : brun s -> nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> nth_error (m_who s c) j = Some k -> a_no a < length (s_lives (q_n (m_cl s k))).
Proof. intros R W A Wh. destruct (body_asked _ _ _ _ _ R W A) as (k' & Wk & (l & o & El & _)). assert (k' = k) as -> by congruence. exact (nth_error_Some_lt _ _ _ El). Qed.
Theorem reading_unlent s k : brun s -> Unlent s k (length (s_lives (q_n (m_cl s k)))).
Proof. intros R c w j a W A Wh. pose proof (lent_read _ _ _ _ _ _ R W A Wh). lia. Qed.
Corollary reading_loan s L k c j i : blrun s L -> nth_error (loans c L) j = Some (k, i) -> i < length (s_lives (q_n (m_cl s k))).
Proof. intros R E. apply (body_loan _ _ _ _ _ _ R) in E as (Wh & w & a & W & A & <-). exact (lent_read _ _ _ _ _ _ (blrun_run _ _ R) W A Wh). Qed.
(** A chunk step of one client: the pool, the loans and the others are as they
    were, and it may be taken whatever the others have. *)
Definition chunks_on (s : mst) (k : nat) (n' : st) : mst := after s k (P n' (m_cs s) (q_tx (m_cl s k)) (q_src (m_cl s k))).
Theorem chunk_apart s k n' : brun s -> chunk cd (q_n (m_cl s k)) n' -> let s' := chunks_on s k n' in brun s' /\ m_cs s' = m_cs s /\ (forall c, m_who s' c = m_who s c) /\ (forall j, j <> k -> m_cl s' j = m_cl s j) /\
  m_cl s' k = Cl n' (q_tx (m_cl s k)) (q_src (m_cl s k)) /\ s_resp n' = s_resp (q_n (m_cl s k)) /\ s_lives n' = s_lives (q_n (m_cl s k)) /\ deals k (as_one s k) (as_one s' k) = [].
Proof.
  intros R C. cbv zeta. unfold chunks_on. destruct (chunk_still _ _ _ C) as (_ & _ & Rs & _ & Li & _). split; [|split; [reflexivity|split; [|split; [|split; [apply after_at|split; [exact Rs|split; [exact Li|]]]]]]].
  - refine (BRS _ _ _ R (YChunk cd host (as_one s k) _ n' C eq_refl) _). intros j c N T. cbn [p_cs p_tx]. split; [reflexivity|]. intros T'. exact (N (body_single _ R _ _ _ T T')).
  - intros c. cbn. now rewrite Nat.sub_diag, app_nil_r.
  - intros j N. now apply after_off.
  - set (p' := P n' _ _ _). assert (Q : as_one (after s k p') k = p') by (unfold as_one; rewrite after_at; reflexivity). rewrite Q. unfold deals. rewrite lent_same by reflexivity. cbn [as_one p' p_tx p_cs app].
    rewrite (filter_ext_in _ (fun _ => false)); [|intros c _; apply idled_same; reflexivity]. match goal with |- context [filter _ ?y] => induction y as [|x l IH]; [reflexivity|exact IH] end.
Qed.

(** ** What is written is the content (D1-13) *)
(** A request on a shared connection: whose it is, the request of the client
    that it is made of, and its body.  [body_chunked]: if the client sent it in
    chunks; the text has the length of the content either way. *)
Theorem lent_content s c w j a : brun s -> nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> exists k l o, nth_error (m_who s c) j = Some k /\ nth_error (s_lives (q_n (m_cl s k))) (a_no a) = Some l /\
  o_c o = l_end l /\ o_at o = Some (l_at l) /\ up_text host o (a_text a) /\ (whole (l_end l) \/ exists v, c_ph (l_end l) = PEnd (E09 v)) /\
  forall W p x, c_ph (l_end l) = PEnd (EAcc W p x) -> body_chunked o = chunked (l_at l) /\ body_octs o = x /\ x = map (fun z => nth (Z.to_nat z) W 0%Z) (content_places (l_at l) W) /\ Z.max 0 (up_len o) = Z.of_nat (length x).
Proof.
  intros R W A. destruct (body_asked _ _ _ _ _ R W A) as (k & Wh & (l & o & El & Eo & Ea & Tx)). exists k, l, o. do 5 (split; [assumption|]). pose proof (all_side _ R k) as C. pose proof (nth_error_In _ _ El) as I.
  split; [exact (proj1 (proj2 (life_forms _ _ _ C I)))|]. intros W0 p x Ep. destruct (life_content _ _ _ o W0 p x C I Eo Ea Ep) as (B1 & B2 & B3 & B4). split; [exact B4|]. split; [exact B2|]. split; [congruence|exact B3].
Qed.

(** ** A body that is not read to its end (D1-15) *)
Inductive goes_b (s : mst) : mst -> Prop := GB0 : goes_b s s | GBS s1 k p' : goes_b s s1 -> Pbody (as_one s1 k) p' -> Alone s1 k p' -> goes_b s (after s1 k p').
Lemma goes_b_run s s' : goes_b s s' -> brun s -> brun s'.
Proof. induction 1 as [|s1 k p' _ IH S A]; intros R; [exact R|exact (BRS _ _ _ (IH R) S A)]. Qed.
Lemma goes_b_side s s' k : goes_b s s' -> goes cd (q_n (m_cl s k)) (q_n (m_cl s' k)).
Proof.
  induction 1 as [|s1 j p' _ IH S _]; [constructor|]. destruct (Nat.eq_dec k j) as [<-|N]; [rewrite after_at; cbn [q_n]|rewrite after_off by exact N; exact IH].
  destruct (pbody_client _ _ _ _ S) as [->|C]; [exact IH|exact (GoS _ _ _ _ IH C)].
Qed.
(** The reading stopped in the body, for whatever reason: the client is gone,
    the connection is shut, or nginx refused the body.  The request is never
    one that was read, and no server ever has an octet of it, whatever this
    client and the others do. *)
Lemma stopped_lives n n' o : Stopped n o -> goes cd n n' -> exists o', Stopped n' o' /\ o_c o' = o_c o /\ s_lives n' = s_lives n.
Proof.
  intros St G. induction G as [|n1 n2 _ (o1 & S1 & C1 & L1) S]; [eauto|]. destruct (stopped_step _ _ _ _ S S1) as (o2 & S2 & C2 & _ & L2 & _). exists o2. split; [exact S2|]. split; congruence.
Qed.
Theorem stopped_unsent s s' k o : brun s -> Stopped (q_n (m_cl s k)) o -> goes_b s s' ->
  s_lives (q_n (m_cl s' k)) = s_lives (q_n (m_cl s k)) /\ (exists o', Stopped (q_n (m_cl s' k)) o' /\ o_c o' = o_c o) /\ Unlent s' k (length (s_lives (q_n (m_cl s k)))).
Proof.
  intros R St G. destruct (stopped_lives _ _ _ St (goes_b_side _ _ k G)) as (o' & S' & C' & L). split; [exact L|]. split; [eauto|]. pose proof (reading_unlent _ k (goes_b_run _ _ G R)) as U. rewrite L in U. exact U.
Qed.
(** nginx refuses the body that it is reading: [z] is the status that the
    reader gives up with. *)
Definition Cuts (n n' : st) (z : nat) : Prop := exists o o' at0 c e, s_cur n = Some o /\ o_hand o = true /\ o_left o = true /\ o_at o = Some at0 /\ c_ph (o_c o) = PChunk c /\
  refuses_body (way (s_ctl n)) (stands at0) c e z /\ s_cur n' = Some o' /\ o_hand o' = true /\ o_left o' = true /\ o_at o' = Some at0 /\ c_ph (o_c o') = PEnd e /\ o_keep o' = false.
(** A chunk step gives the reader's end of a body, good or bad, or goes on. *)
Theorem cut_step n n' o' e : chunk cd n n' -> s_cur n' = Some o' -> o_hand o' = true -> c_ph (o_c o') = PEnd e -> whole (o_c o') \/ exists z, Cuts n n' z.
Proof.
  intros S E H P. destruct S as [h i q lh tr lf sn rs mo kp bg at0 tb nx out g w t k ls E0 F r s s' K Q _|s s' sn rs mo kp bg at0 tb nx out g w t k ls E0 F d St G I W Wi Aw|c q lh tr hd lf sn rs mo kp bg at0 tb nx out g w t k ls E0 F h kb q1 sz C Ca|c e0 z q lh tr sn rs mo kp bg at0 tb nx out g w t k ls E0 F Rf Aw|]; cbn [s_cur] in E; try discriminate E; injection E as <-; cbn [o_c o_hand] in *.
  - unfold s' in P. cbn [c_ph] in P. unfold body_of in P. rewrite Q in P. discriminate P.
  - left. destruct W as [(c & W)|W]; [congruence|exact W].
  - discriminate P.
  - right. exists z. cbn [c_ph] in P. injection P as <-. do 5 eexists. cbn [s_cur s_ctl]. split; [reflexivity|]. cbn [o_hand o_left o_at o_c c_ph o_keep]. do 4 (split; [reflexivity|]). split; [exact Rf|]. repeat (split; [reflexivity|]). reflexivity.
Qed.
Lemma cut_stopped n n' z : Cuts n n' z -> (exists o', Stopped n' o') /\ (z = 400 \/ z = 413).
Proof.
  intros (o & o' & at0 & c & e & _ & _ & _ & _ & _ & R & E' & H' & L' & _ & P & _). split; [|destruct R; auto]. exists o'.
  split; [exact E'|]. split; [split; assumption|]. right. right. right. exists e. split; [exact P|]. destruct R; discriminate.
Qed.
(** Such a request is not sent on. *)
Theorem cut_unsent s k n' z s' : brun s -> chunk cd (q_n (m_cl s k)) n' -> Cuts (q_n (m_cl s k)) n' z -> goes_b (chunks_on s k n') s' ->
  m_cs (chunks_on s k n') = m_cs s /\ s_lives (q_n (m_cl s' k)) = s_lives (q_n (m_cl s k)) /\ Unlent s' k (length (s_lives (q_n (m_cl s k)))).
Proof.
  intros R C Cu G. destruct (chunk_apart _ _ _ R C) as (R' & Cs & _ & _ & Q & _ & Li & _). split; [exact Cs|].
  assert (St : exists o', Stopped (q_n (m_cl (chunks_on s k n') k)) o') by (rewrite Q; exact (proj1 (cut_stopped _ _ _ Cu))). destruct St as (o' & St).
  destruct (stopped_unsent _ _ _ _ R' St G) as (L & _ & U). rewrite Q in L, U. cbn [q_n] in L, U. rewrite Li in L, U. auto.
Qed.
(** What it is answered with, when it is: an error page, the last answer of
    that connection. *)
Theorem cut_answer s k p' o e x : Pbody (as_one s k) p' -> s_cur (q_n (m_cl s k)) = Some o -> o_hand o = true -> c_ph (o_c o) = PEnd e -> match e with EBody _ | EEarly _ _ => True | _ => False end ->
  s_resp (p_n p') = s_resp (q_n (m_cl s k)) ++ [x] -> e_final x = true -> exists m r, e_text x = resp_text m r /\ body_error e (r_code r) /\ r_keep r = false.
Proof.
  intros S E H P Ce Rs Fi. destruct S as [_ A|n' C ->].
  - specialize (A _ _ _ E H P Rs Fi). destruct e; try contradiction; exact A.
  - exfalso. destruct (chunk_still _ _ _ C) as (_ & _ & Q & _). cbn [p_n as_one] in *. rewrite Q in Rs. apply (f_equal (@length _)) in Rs. rewrite length_app in Rs. cbn in Rs. lia.
Qed.
(** An answer for a request that was not read whole is nginx's own: no server
    was asked for it. *)
Theorem unread_own s k i x : brun s -> nth_error (s_resp (q_n (m_cl s k))) i = Some x -> e_final x = true -> length (s_lives (q_n (m_cl s k))) <= e_no x -> In (i, None) (q_src (m_cl s k)).
Proof.
  intros R E F Le. destruct (body_entry _ _ _ _ R E F) as ([[c m]|] & I & _); [|exact I]. exfalso. destruct (body_from _ _ _ _ _ R I) as (w & r & a & e & _ & _ & _ & _ & _ & E' & No & (l & o & El & _)). pose proof (nth_error_Some_lt _ _ _ El). assert (e = x) as -> by congruence. lia.
Qed.

(** ** Refusals of D1-A beside it (D1-17) *)
Lemma last_error n n' : last cd n n' -> Answers_error n n'.
Proof. intros L o e x E H. destruct L; cbn in E; injection E as <-; discriminate H. Qed.
(** A request that is refused before its body is refused here as there, and
    [PoolRefuse.refusal_apart] says of the step what it is. *)
Theorem refusal_body s k s' : brun s -> Refuses cd s k s' -> brun s'.
Proof.
  intros R (n' & L & N & T & ->). refine (BRS _ _ _ R _ _).
  - unfold as_one. rewrite T. exact (YOld _ _ _ _ (WRefuse _ _ _ _ _ _ L N) (last_error _ _ L)).
  - intros j c Nj Tj. split; [reflexivity|discriminate].
Qed.
Theorem refused_for_good_b s s' k : Refused_client s k -> goes_b s s' -> Left_at s s' k.
Proof.
  intros C G. induction G as [|s1 j p' _ IH S _]; [split; [exact C|reflexivity|apply frame_refl]|]. destruct S as [W _|n' Ck ->].
  - destruct IH as [I1 I2 I3]. destruct (Nat.eq_dec k j) as [<-|N].
    + destruct (closed_step _ _ _ _ _ W I1) as (A1 & A2 & A3 & A4 & _). split; unfold Refused_client; rewrite ?after_at; cbn [q_n q_tx q_src]; [auto|congruence|exact (frame_trans _ _ _ I3 A4)].
    + split; unfold Refused_client; rewrite ?after_off by exact N; assumption.
  - destruct (Nat.eq_dec k j) as [<-|N]; [destruct (chunk_refusal _ _ _ Ck (proj1 (la_end _ _ _ IH)))|]. destruct IH as [I1 I2 I3]. split; unfold Refused_client; rewrite ?after_off by exact N; assumption.
Qed.
End PROXY.
