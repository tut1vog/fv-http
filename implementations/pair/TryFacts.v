(** * DELTA-D2-B (file TryFacts): many attempts for one request, in the joint
      executions

    [TryBook] with its pool between clients that send any octets and origins
    that run by themselves ([ChunkWorld.phist_any]).  So all of it holds with
    refusals, with bodies in chunks and with the strict clients too, and in
    [OuterWorld.phist_o] by [OuterWorld.phist_shown].

    Of an attempt the state has, each in its own place:
    - its text, and where it begins on its connection ([u_att]);
    - what of it nginx has written there ([on_wire], from [u_wire]);
    - what of it has come to the origin ([at_origin], from what that one got);
    - if the origin has read it whole (a life of the origin);
    - the response that the origin wrote, what of it came to nginx, and what
      nginx used ([u_got], [u_used], [u_rd]).
    None of these is taken from another.

    - [world_book], [book_grows], [end_stays] (D2-15): each moment has a book,
      a later one begins with it;
    - [lost_still] (D2-12, D2-16): what nginx wrote and read on a connection
      that failed never changes again; its origin is not bound by that;
    - [attempt_lines] (D2-16): arrived is a front part of written, written is a
      front part of the text; [read_arrived]: an attempt that the origin has
      read had come whole;
    - [once_unsent], [once_read_once] (D2-14, D2-16): of a POST, LOCK or PATCH
      at most one attempt has an octet on a connection, and at most one origin
      reads it.  Of the other methods nothing like that holds
      ([TryTwo.retry_beside]);
    - [source_attempt], [given_up_no_source] (D2-17): the response that a
      client has from a server is the one to one attempt for that request; all
      the others were given up, and none of these is the source of anything;
    - [ended_source] (D2-17): and each attempt whose response was read, or cut,
      is the source of the answer to its request;
    - [chunk_no_entry], [refusal_no_entry], [unread_untried] (D2-18): a step in
      chunks and a refusal write nothing in the book, and a request that was
      not read whole is never tried.

    What a client meant by its octets is not asked here, and nothing of it is
    filled in from what nginx read.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxBodies.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree.
From DMJoint Require ChunkPass.
From IVLife Require NgxJoint.
From IVPair Require Import ClientRun PoolView PoolLoans PoolWorld PoolLinked PoolMade RefuseWorld PoolRefuse PoolChunk ChunkWorld ChunkFacts TryRule TryConn TryBook.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Module XL := DMNgxProxy.NgxProxyLife.
Module XW := DMNgxProxy.NgxProxyWide.
Module TC := IVPair.TryConn.
Module TB := IVPair.TryBook.

(** ** The octets of one attempt *)
Definition on_wire (u : X.uconn) (a : X.att) : bytes := firstn (length (X.a_text a)) (skipn (X.a_beg a) (X.u_wire u)).
Definition at_origin (o : D.st) (a : X.att) : list Z := firstn (length (X.a_text a)) (skipn (X.a_beg a) (D.s_got o)).
Lemma wire_of u l a0 p j a : XF.Sent u l a0 p -> TC.Begs u -> nth_error (X.u_att u) j = Some a -> exists q, on_wire u a = firstn q (X.a_text a) /\ (S j < length (X.u_att u) -> on_wire u a = X.a_text a).
Proof.
  intros (S1 & S2 & S3) Bg E. pose proof (Bg _ _ E) as B. unfold on_wire. rewrite B, S3, S1. rewrite S1 in E. destruct (Nat.lt_ge_cases j (length l)) as [L|L].
  - rewrite nth_error_app1 in E by exact L. apply nth_error_split in E as (l1 & l2 & -> & <-). assert (Q : skipn (length (XF.whole_of (firstn (length l1) ((l1 ++ a :: l2) ++ [a0])))) (XF.whole_of (l1 ++ a :: l2) ++ firstn p (X.a_text a0)) = X.a_text a ++ XF.whole_of l2 ++ firstn p (X.a_text a0)).
    { rewrite <- app_assoc, firstn_app, firstn_all, Nat.sub_diag, app_nil_r. rewrite XF.whole_app. change (XF.whole_of (a :: l2)) with (X.a_text a ++ XF.whole_of l2). rewrite <- !app_assoc, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite Q. exists (length (X.a_text a)). rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. auto.
  - rewrite nth_error_app2 in E by exact L. destruct (j - length l) as [|z] eqn:D0; [|destruct z; discriminate E]. injection E as <-. assert (j = length l) as -> by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
    exists p. split; [|rewrite length_app; cbn; lia]. apply firstn_all2. rewrite length_firstn. lia.
Qed.
Lemma text_nonempty n no t host : XF.Asked host n no t -> 0 < length t.
Proof. intros (l1 & o & _ & _ & _ & (lo & _ & ->)). unfold D.zoct, X.up_head, X.PR.request. rewrite length_map, !length_app. cbn. lia. Qed.
Lemma meth_one s m m' : D.Meth s m -> D.Meth s m' -> m = m'.
Proof. intros (l & L & ->) (l' & L' & ->). now rewrite (shown_one _ _ _ L L'). Qed.

(** ** Where the record of a response comes from *)
Section POOL.
Variables (cd : D.code) (host : list Z).
Lemma rd_step p p' c w' m r' : Y.pbody cd host p p' -> nth_error (X.p_cs p') c = Some w' -> nth_error (X.u_rd w') m = Some r' -> X.r_fin r' = true ->
  (exists w r, nth_error (X.p_cs p) c = Some w /\ nth_error (X.u_rd w) m = Some r /\ X.r_fin r = true /\ X.r_for r = X.r_for r') \/
  (exists i w, In (i, Some (c, m)) (X.p_src p') /\ X.tx_on (X.p_tx p) = Some c /\ nth_error (X.p_cs p) c = Some w /\ X.r_for r' = pred (length (X.u_att w))).
Proof.
  intros S W R Fi. assert (Same : forall u v k cs, nth_error cs k = Some u -> X.u_rd v = X.u_rd u -> nth_error (X.setn k v cs) c = Some w' -> exists w r, nth_error cs c = Some w /\ nth_error (X.u_rd w) m = Some r /\ X.r_fin r = true /\ X.r_for r = X.r_for r').
  { intros u v k cs E Q W'. destruct (XF.setn_find _ _ _ _ _ _ E W') as [(-> & ->)|(_ & W0)]; [exists u, r'; rewrite Q in R; auto|exists w', r'; auto]. }
  assert (Fins : forall u v k cs e, nth_error cs k = Some u -> X.u_rd v = X.fin_at (X.u_rd u) e -> nth_error (X.setn k v cs) c = Some w' -> exists w r, nth_error cs c = Some w /\ nth_error (X.u_rd w) m = Some r /\ X.r_fin r = true /\ X.r_for r = X.r_for r').
  { intros u v k cs e E Q W'. destruct (XF.setn_find _ _ _ _ _ _ E W') as [(-> & ->)|(_ & W0)]; [|exists w', r'; auto]. rewrite Q in R. destruct (XF.last_split (X.u_rd u)) as [N|(a & x & N)]; rewrite N in R; [destruct m; discriminate R|]. rewrite XF.fin_snoc in R. destruct (Nat.lt_ge_cases m (length a)) as [L|L].
    - rewrite nth_error_app1 in R by exact L. exists u, r'. rewrite N, nth_error_app1 by exact L. auto.
    - rewrite nth_error_app2 in R by exact L. destruct (m - length a) as [|z] eqn:D0; [|destruct z; discriminate R]. injection R as <-. exists u, x. rewrite N, nth_error_app2, D0 by exact L. cbn in *. auto. }
  assert (Snoc : forall u v k cs r0, nth_error cs k = Some u -> X.u_rd v = X.u_rd u ++ [r0] -> nth_error (X.setn k v cs) c = Some w' ->
    (exists w r, nth_error cs c = Some w /\ nth_error (X.u_rd w) m = Some r /\ X.r_fin r = true /\ X.r_for r = X.r_for r') \/ (c = k /\ m = length (X.u_rd u) /\ r' = r0)).
  { intros u v k cs r0 E Q W'. destruct (XF.setn_find _ _ _ _ _ _ E W') as [(-> & ->)|(_ & W0)]; [|left; exists w', r'; auto]. rewrite Q in R. destruct (Nat.lt_ge_cases m (length (X.u_rd u))) as [L|L]; [rewrite nth_error_app1 in R by exact L; left; eauto 8|]. rewrite nth_error_app2 in R by exact L. destruct (m - length (X.u_rd u)) as [|z] eqn:D0; [|destruct z; discriminate R]. injection R as <-. right. repeat split. lia. }
  revert W. destruct S as [[s s' S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 k ca u h d m0 o l c1 fr mk _ E _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p0 k ca u _ E _|n n' cs sr no x1 p0 _ _] _|n' _ ->]; intros W; cbn [X.p_cs X.p_tx X.p_src] in *; try (left; exists w', r'; auto; fail).
  - revert W. destruct S; intros W; cbn [X.p_cs X.p_tx X.p_src] in *; try (left; exists w', r'; auto; fail); try (left; eapply Same; [eassumption| |eassumption]; reflexivity).
    + (* a new one *) left. destruct (Nat.lt_ge_cases c (length cs)) as [L|L]; [rewrite nth_error_app1 in W by exact L; exists w', r'; auto|]. rewrite nth_error_app2 in W by exact L. destruct (c - length cs) as [|z]; [|destruct z; discriminate W]. injection W as <-. destruct m; discriminate R.
    + destruct ((fun Q => Snoc _ _ _ _ _ H Q W) eq_refl) as [Q|(-> & -> & ->)]; [left; exact Q|discriminate Fi].
    + destruct ((fun Q => Snoc _ _ _ _ _ H Q W) eq_refl) as [Q|(-> & -> & ->)]; [left; exact Q|]. right. exists (length (D.s_resp n)), u. split; [apply in_or_app; right; now left|]. split; [reflexivity|]. split; [exact H|reflexivity].
    + left. destruct (X.over f'); [(eapply Fins; [exact H| |exact W]; reflexivity)|(eapply Same; [exact H| |exact W]; reflexivity)].
    + left. eapply Fins; [exact H| |exact W]; reflexivity.
  - destruct ((fun Q => Snoc _ _ _ _ _ E Q W) eq_refl) as [Q|(-> & -> & ->)]; [left; exact Q|]. right. exists (length (D.s_resp n)), u. split; [apply in_or_app; right; now left|]. split; [reflexivity|]. split; [exact E|reflexivity].
  - left. eapply Same; [exact E| |exact W]; reflexivity.
Qed.
End POOL.
Section READ.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation Brun := (brun cd (zs hostv)).
(** Each final response that nginx has read is the source of an answer to the
    client of its request. *)
Theorem read_used s c w m r : Brun s -> nth_error (m_cs s) c = Some w -> nth_error (X.u_rd w) m = Some r -> X.r_fin r = true -> exists k i, nth_error (m_who s c) (X.r_for r) = Some k /\ In (i, Some (c, m)) (q_src (m_cl s k)).
Proof.
  intros R. revert w r. induction R as [|s k p' R IH S Al]; intros w r W Rd Fi; [destruct c; discriminate W|]. cbn [after m_cs] in W. assert (Keep : forall j i x, In (i, x) (q_src (m_cl s j)) -> In (i, x) (q_src (m_cl (after s k p') j))).
  { intros j i x I. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at|rewrite after_off by exact N; exact I]. cbn [q_src]. destruct S as [W0 _|n' _ ->]; [|exact I]. destruct (src_more _ _ _ _ W0) as (z & E). cbn [as_one X.p_src] in E. rewrite E. apply in_or_app. auto. }
  assert (Who : forall j i, nth_error (m_who s c) j = Some i -> nth_error (m_who (after s k p') c) j = Some i) by (intros j i E; cbn [after m_who]; rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]).
  destruct (rd_step _ _ _ _ _ _ _ _ S W Rd Fi) as [(w0 & r0 & W0 & R0 & F0 & Q)|(i & w0 & I & T & W0 & Q)].
  - destruct (IH _ _ W0 R0 F0) as (j & i & Wj & I). exists j, i. rewrite <- Q. split; [exact (Who _ _ Wj)|exact (Keep _ _ _ I)].
  - exists k, i. split; [|rewrite after_at; exact I]. rewrite Q. apply Who. cbn [as_one X.p_tx X.p_cs] in T, W0. destruct (run_trun _ _ _ R) as (L & T0 & RT). destruct (q_tx (m_cl s k)) as [x|] eqn:Ex; [|discriminate T].
    destruct (bk_live _ _ _ (book_all _ _ _ _ _ RT) _ _ _ Ex T) as (J & _). apply (begins_are _ _ _ _ _ RT) in J as (w1 & a & W1 & _ & Wh & _). unfold asked_on in Wh. rewrite W0 in Wh. exact Wh.
Qed.
End READ.

Section WORLD.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation Open_ := (Basic_o cd1 cd2 hostv).
Local Abbreviation hist := (phist_any cd1 cd2 hostv).
Local Abbreviation Trun := (trun cd1 (zs hostv)).

(** ** The book of a moment *)
Theorem world_book w : Open_ w -> exists L T, Trun (w_px w) L T.
Proof. intros B. exact (run_trun _ _ _ (bo_px _ _ _ _ B)). Qed.
Theorem book_grows h M n m L T : hist h M -> n <= m -> m <= M -> Trun (w_px (h n)) L T -> exists L' T', Trun (w_px (h m)) (L ++ L') (T ++ T').
Proof.
  intros H Le Lm R. induction Le as [|m Le IH]; [exists [], []; rewrite !app_nil_r; exact R|]. destruct (IH ltac:(lia)) as (L' & T' & R').
  destruct (Hist.hi_step _ _ _ _ H m ltac:(lia)) as [ev cl _|k p' S Al _ _|c u o' _ _ _]; cbn [w_px]; try (exists L', T'; exact R'). pose proof (TRS _ _ _ _ _ _ _ R' S Al) as Z. rewrite <- !app_assoc in Z. do 2 eexists. exact Z.
Qed.
Lemma attempt_tried w c j k n : Tried (w_px w) c j k n <-> exists a, Attempt w c j a k /\ X.a_no a = n.
Proof. split; [intros (u & a & U & A & W & N); exists a; split; [exists u; auto|exact N]|intros (a & (u & U & A & W) & N); exists u, a; auto]. Qed.
Corollary end_stays h M n m L T c j k i f : hist h M -> n <= m -> m <= M -> Trun (w_px (h n)) L T -> In (End c j k i f) T ->
  exists L' T', Trun (w_px (h m)) (L ++ L') (T ++ T') /\ Ended (w_px (h m)) c j k i f /\ forall f', In (End c j k i f') (T ++ T') -> f' = f.
Proof.
  intros H Le Lm R I. destruct (book_grows _ _ _ _ _ _ H Le Lm R) as (L' & T' & R'). exists L', T'. split; [exact R'|]. assert (J : In (End c j k i f) (T ++ T')) by (apply in_or_app; auto).
  split; [exact (proj2 (end_says _ _ _ _ _ R' _ _ _ _ _ J))|]. intros f' J'. exact (bk_one _ _ _ (book_all _ _ _ _ _ R') _ _ _ _ _ _ _ _ J' J).
Qed.
(** nginx leaves a connection that failed as it is.  Its origin may still read
    what was written there. *)
Theorem lost_still h M n m L T c j k i f : hist h M -> n <= m -> m <= M -> Trun (w_px (h n)) L T -> In (End c j k i f) T -> f <> FDone -> con (h m) c = con (h n) c.
Proof.
  intros H Le Lm R I Nf. destruct (end_says _ _ _ _ _ R _ _ _ _ _ I) as (_ & u & U & E). assert (Lo : Lost_at (w_px (h n)) c j u) by (destruct f; [contradiction| | | |]; apply E). destruct Lo as (O & _ & N). rewrite U. clear E.
  enough (Go : con (h m) c = Some u /\ forall q, X.tx_on (q_tx (m_cl (w_px (h m)) q)) <> Some c) by apply Go. clear I R. induction Le as [|m Le IH]; [auto|]. destruct (IH ltac:(lia)) as (U' & N').
  destruct (Hist.hi_step _ _ _ _ H m ltac:(lia)) as [ev cl _|q p' S Al _ _|d v o' _ _ _]; cbn [w_px]; auto. exact (frozen _ _ _ _ _ _ _ S Al U' O N').
Qed.

(** ** What was written, what came, what was read *)
Lemma conn_sent w c u : Open_ w -> con w c = Some u -> exists l a p, XF.Sent u l a p /\ TC.Begs u.
Proof.
  intros B U. pose proof (bo_px _ _ _ _ B) as R. destruct (holder _ _ _ c R) as [(k & T)|N]; [pose proof (held_fine _ _ _ _ _ _ R T U) as F|pose proof (free_fine _ _ _ _ _ R N U) as F]; destruct (fc_ok _ _ _ F) as (l & a & p & S & _); exists l, a, p; split; [exact S|exact (fc_beg _ _ _ F)|exact S|exact (fc_beg _ _ _ F)].
Qed.
Theorem attempt_lines w c j a k u : Open_ w -> Attempt w c j a k -> con w c = Some u -> (exists z, X.a_text a = on_wire u a ++ z) /\ (exists z, octz (on_wire u a) = at_origin (w_or w c) a ++ z) /\ (S j < length (X.u_att u) -> on_wire u a = X.a_text a).
Proof.
  intros B (u' & U' & A & _) U. assert (u' = u) as -> by congruence. destruct (conn_sent _ _ _ B U) as (l & a0 & p & S & Bg). destruct (wire_of _ _ _ _ _ _ S Bg A) as (q & Q & La). split; [|split; [|exact La]].
  - exists (skipn q (X.a_text a)). rewrite Q. symmetry. apply firstn_skipn.
  - destruct (bo_sent _ _ _ _ B _ _ U) as (z & Ez). unfold on_wire, at_origin. unfold D.octz in *. rewrite <- firstn_map, <- skipn_map, Ez, skipn_app, firstn_app. eauto.
Qed.
Theorem response_lines w c u : Open_ w -> con w c = Some u -> (exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z) /\ X.u_used u <= length (X.u_got u).
Proof. intros B U. split; [exact (bo_got _ _ _ _ B _ _ U)|exact (po_fits _ _ (body_all _ _ _ (bo_px _ _ _ _ B)) _ _ U)]. Qed.
(** What the origin has read whole had come whole. *)
Theorem read_arrived w c j lo : Open_ w -> Sendable hostv (w_px w) -> nth_error (D.s_lives (w_or w c)) j = Some lo -> exists a k u, Attempt w c j a k /\ con w c = Some u /\ at_origin (w_or w c) a = octz (X.a_text a) /\ on_wire u a = X.a_text a.
Proof.
  intros B Do El. pose proof (body_sends _ _ _ Ct1 Nh w c B Do) as [(qs & Fq) Bg (z & Ew) _]. pose proof (texts_read _ _ _ Fq) as Os. pose proof (NB.body_client_run _ _ (bo_or _ _ _ _ B c)) as R2.
  pose proof (CP.whole_of_texts _ _ _ _ _ Ct2 R2 Os Ew lo (nth_error_In _ _ El)) as Wh. destruct (CP.places_of _ _ _ _ _ Ct2 R2 Os Ew j lo El Wh) as (t & q & Et & Eq & _ & Le).
  destruct (con w c) as [u|] eqn:Eu; [|unfold asked, twin in Et; cbn [X.p_cs] in Et; rewrite Eu in Et; destruct j; discriminate Et]. pose proof (twin_asked _ _ _ Eu) as As.
  rewrite nth_error_map in Et. destruct (nth_error (asked (twin (w_px w) c)) j) as [b|] eqn:Eb; [|discriminate Et]. injection Et as <-. pose proof (Bg _ _ Eb) as Bb. rewrite As, renum_nth in Eb. destruct (nth_error (X.u_att u) j) as [a|] eqn:Ea; [|discriminate Eb]. injection Eb as <-. cbn [X.a_beg X.a_text] in *.
  destruct (attempt_known _ _ _ w c u j a B Eu Ea) as (k & At). exists a, k, u. split; [exact At|]. split; [reflexivity|]. destruct (attempt_lines w c j a k u B At Eu) as ((z1 & Z1) & (z2 & Z2) & _).
  assert (Be : X.a_beg a = length (concat (firstn j (map X.a_text (asked (twin (w_px w) c)))))) by exact Bb. change (RC.behind (map X.a_text (asked (twin (w_px w) c))) j) with (length (concat (firstn j (map X.a_text (asked (twin (w_px w) c)))))) in Le. rewrite <- Be in Le.
  assert (Ln : length (at_origin (w_or w c) a) = length (X.a_text a)) by (unfold at_origin; rewrite length_firstn, length_skipn; lia).
  assert (L1 : length (on_wire u a) = length (at_origin (w_or w c) a) + length z2) by (rewrite <- length_app, <- Z2; unfold D.octz; now rewrite length_map). assert (L2 : length (X.a_text a) = length (on_wire u a) + length z1) by (rewrite <- length_app, <- Z1; reflexivity).
  assert (z1 = []) as -> by (destruct z1; [reflexivity|cbn in L2; lia]). assert (z2 = []) as -> by (destruct z2; [reflexivity|cbn in L1; lia]). rewrite app_nil_r in Z1, Z2. split; [congruence|congruence].
Qed.

(** ** A method that is sent once *)
Theorem once_unsent w L T c j a k u c' j' a' : Open_ w -> Trun (w_px w) L T -> Attempt w c j a k -> Attempt w c' j' a' k -> X.a_no a' = X.a_no a -> (c, j) <> (c', j') ->
  (exists l m, nth_error (D.s_lives (side w k)) (X.a_no a) = Some l /\ D.Meth (D.l_end l) m /\ X.once m) -> con w c = Some u -> In (End c j k (X.a_no a) FAgain) T -> on_wire u a = [].
Proof.
  intros B R A A' N Ne (l & m & L1 & M1 & O1) U I. destruct (given_up _ _ _ _ _ R _ _ _ _ I) as (u1 & l1 & m1 & U1 & _ & Q & _ & _ & L2 & M2 & W). assert (u1 = u) as -> by congruence. assert (l1 = l) as -> by congruence. rewrite (meth_one _ _ _ M2 M1) in W. destruct (W O1) as (b & a0 & Ea & Wl).
  destruct A as (u2 & U2 & Aj & _). assert (u2 = u) as -> by congruence. rewrite Ea in Aj, Q. rewrite length_app in Q. cbn in Q. rewrite nth_error_app2 in Aj by lia. replace (j - length b) with 0 in Aj by lia. injection Aj as ->. unfold on_wire. rewrite <- Wl, skipn_all. apply firstn_nil.
Qed.
Theorem once_read_once w c j k n c' j' m : Open_ w -> Sendable hostv (w_px w) -> Tried (w_px w) c j k n -> Tried (w_px w) c' j' k n -> (exists l, nth_error (D.s_lives (side w k)) n = Some l /\ D.Meth (D.l_end l) m) -> X.once m ->
  (exists lo, nth_error (D.s_lives (w_or w c)) j = Some lo) -> (exists lo, nth_error (D.s_lives (w_or w c')) j' = Some lo) -> c = c' /\ j = j'.
Proof.
  intros B Do A A' (l & Ll & M) O (lo & Lo) (lo' & Lo'). destruct (list_eq_dec Nat.eq_dec [c; j] [c'; j']) as [E|Ne]; [injection E as -> ->; auto|exfalso]. assert (N1 : (c, j) <> (c', j')) by congruence.
  destruct (world_book _ B) as (L & T & R). assert (Go : forall c j c' j' lo, Tried (w_px w) c j k n -> Tried (w_px w) c' j' k n -> (c, j) <> (c', j') -> nth_error (D.s_lives (w_or w c)) j = Some lo -> ~ In (End c j k n FAgain) T).
  { intros d i d' i' lo0 Q Q' Nq Lq I. destruct (read_arrived _ _ _ _ B Do Lq) as (a & k0 & u & At & U & _ & W). destruct (proj1 (attempt_tried _ _ _ _ _) Q) as (a1 & At1 & N2), (proj1 (attempt_tried _ _ _ _ _) Q') as (a2 & At2 & N3).
    assert (a1 = a /\ k0 = k) as (-> & ->) by (destruct At as (x & X1 & X2 & X3), At1 as (y & Y1 & Y2 & Y3); split; congruence).
    pose proof (once_unsent w L T d i a k u d' i' a2 B R At At2 ltac:(congruence) Nq ltac:(exists l, m; rewrite N2; auto) U ltac:(rewrite N2; exact I)) as Z. rewrite Z in W. destruct At as (x & X1 & X2 & _). destruct (body_asked _ _ _ _ _ _ _ (bo_px _ _ _ _ B) X1 X2) as (k1 & _ & As). pose proof (text_nonempty _ _ _ _ As) as Lt. rewrite <- W in Lt. cbn in Lt. lia. }
  destruct (one_not_given_up _ _ _ _ _ R _ _ _ _ _ _ A A' N1) as [I|I]; [exact (Go _ _ _ _ _ A A' N1 Lo I)|exact (Go _ _ _ _ _ A' A ltac:(congruence) Lo' I)].
Qed.

(** ** Where an answer is from *)
Theorem given_up_no_source w L T c j k n f : Open_ w -> Trun (w_px w) L T -> In (End c j k n f) T -> f = FAgain \/ f = FOwn -> forall k' i m, ~ made_by w k' i (Passed c m j).
Proof.
  intros B R I F k' i m (J & u & d & U & D0 & Fo). destruct (body_from _ _ _ _ _ _ _ (bo_px _ _ _ _ B) J) as (u' & d' & a & e & U' & D' & Fi & _). assert (u' = u) as -> by congruence. assert (d' = d) as -> by congruence.
  destruct (end_says _ _ _ _ _ R _ _ _ _ _ I) as (_ & u1 & U1 & E). assert (u1 = u) as -> by congruence. assert (H : Lost_at (w_px w) c j u /\ XL.AtHead u) by (destruct F as [-> | ->]; split; apply E). destruct H as ((_ & Q & _) & (_ & Fs & _)).
  pose proof (XL.in_for _ _ (nth_error_In _ _ D0) Fi) as K. rewrite Fs, Fo in K. apply in_seq in K. lia.
Qed.
Theorem source_attempt w L T k i c m r : Open_ w -> Trun (w_px w) L T -> made_by w k i (Passed c m r) -> exists e a, nth_error (D.s_resp (side w k)) i = Some e /\ Attempt w c r a k /\ X.a_no a = D.e_no e /\
  ~ In (End c r k (D.e_no e) FAgain) T /\ forall c' j', Tried (w_px w) c' j' k (D.e_no e) -> (c', j') <> (c, r) -> In (End c' j' k (D.e_no e) FAgain) T.
Proof.
  intros B R J. pose proof J as (J0 & u & d & U & D0 & Fo). destruct (body_from _ _ _ _ _ _ _ (bo_px _ _ _ _ B) J0) as (u' & d' & a & e & U' & D' & Fi & A & W & E & N & _). assert (u' = u) as -> by congruence. assert (d' = d) as -> by congruence. rewrite Fo in *.
  assert (At : Attempt w c r a k) by (exists u; auto). exists e, a. split; [exact E|]. split; [exact At|]. split; [exact N|]. assert (Ng : ~ In (End c r k (D.e_no e) FAgain) T) by (intros I; exact (given_up_no_source _ _ _ _ _ _ _ _ B R I (or_introl eq_refl) _ _ _ J)). split; [exact Ng|].
  intros c' j' T' Ne. destruct (one_not_given_up _ _ _ _ _ R _ _ _ _ _ _ T' (proj2 (attempt_tried _ _ _ _ _) (ex_intro _ a (conj At N))) Ne) as [I|I]; [exact I|contradiction].
Qed.
Theorem ended_source w L T c j k n f : Open_ w -> Trun (w_px w) L T -> In (End c j k n f) T -> f = FDone \/ f = FCut -> exists i m e, made_by w k i (Passed c m j) /\ nth_error (D.s_resp (side w k)) i = Some e /\ D.e_no e = n.
Proof.
  intros B R I F. destruct (end_says _ _ _ _ _ R _ _ _ _ _ I) as ((u0 & a & U0 & A & W & N) & u & U & E). assert (u0 = u) as -> by congruence.
  assert (Rd : exists r, In r (X.u_rd u) /\ X.r_fin r = true /\ X.r_for r = j).
  { destruct F as [-> | ->]; [destruct E as (r & R1 & R2 & R3 & _); eauto|]. destruct E as ((_ & Q & _) & (_ & Fs & _)). apply XL.for_in. rewrite Fs. apply in_seq. lia. }
  destruct Rd as (r & Ir & Fi & Fo). apply In_nth_error in Ir as (m & Ir). destruct (read_used _ _ _ _ _ _ _ (bo_px _ _ _ _ B) U Ir Fi) as (k' & i & W' & J). rewrite Fo in W'. assert (k' = k) as -> by congruence.
  destruct (body_from _ _ _ _ _ _ _ (bo_px _ _ _ _ B) J) as (u1 & r1 & a1 & e & U1 & R1 & _ & A1 & _ & E1 & N1 & _). assert (u1 = u) as -> by congruence. assert (r1 = r) as -> by congruence. rewrite Fo in A1. assert (a1 = a) as -> by congruence.
  exists i, m, e. split; [split; [exact J|exists u, r; auto]|]. split; [exact E1|congruence].
Qed.

(** ** What writes nothing in the book *)
Lemma chunk_no_entry s k n' : NB.chunk cd1 (q_n (m_cl s k)) n' -> tries k (as_one s k) (X.P n' (m_cs s) (q_tx (m_cl s k)) (q_src (m_cl s k))) = [].
Proof. intros _. unfold tries. cbn [as_one X.p_tx]. destruct (X.tx_on _); reflexivity. Qed.
Lemma refusal_no_entry s k p' : q_tx (m_cl s k) = None -> X.p_tx p' = None -> tries k (as_one s k) p' = [].
Proof. intros E E'. unfold tries. cbn [as_one X.p_tx]. now rewrite E, E'. Qed.
Theorem unread_untried w L T c j k n : Open_ w -> Trun (w_px w) L T -> In (Beg c j k n) T -> n < length (D.s_lives (side w k)).
Proof. intros B R I. apply (begins_are _ _ _ _ _ R) in I as (u & a & U & A & W & <-). exact (lent_read _ _ _ _ _ _ _ _ (bo_px _ _ _ _ B) U A W). Qed.
End WORLD.
