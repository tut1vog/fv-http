(** * DELTA07: what HAProxy tells of its two connections

    [hap_says] reads facts off a state of [HapProxy].  The client connection
    is [Down], the server connection [Up 0].

    - [hap_grows]: along a step the facts only grow;
    - [hap_paired]: HAProxy's own pairing: if a response written to the
      client for request [q] was made from a response of the server, and
      HAProxy took that one for its message [u], then [u] was made from [q].
      It is about HAProxy's pointers.  Whether the server meant its response
      for [u] is not said, and cannot be said here.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section FACTS.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Local Abbreviation Hrun := (hrun K Sg kf cap).
Definition cq (n : nat) : msg := Msg Down Into n.
Definition cs (n : nat) : msg := Msg Down Outof n.
Definition uq (n : nat) : msg := Msg (Up 0) Outof n.
Definition us (n : nat) : msg := Msg (Up 0) Into n.
Definition kind_of (b : bool) : kind := if b then Final else Interim.

Inductive hap_says (s : st K) : fact -> Prop :=
| HsReq n a : nth_error (c_from (h_c s)) n = Some a -> hap_says s (Begins (cq n) a)
| HsReqEnd n a : In (n, a) (c_upto (h_c s)) -> hap_says s (Ends (cq n) a)
| HsRead n : n <= length (c_had (h_c s)) -> hap_says s (Passed Down Into n)
| HsWrote n : n <= length (h_out K s) -> hap_says s (Passed Down Outof n)
| HsSent n : n <= length (h_sent K s) -> hap_says s (Passed (Up 0) Outof n)
| HsCame n : n <= length (p_in (h_p s)) -> hap_says s (Passed (Up 0) Into n)
| HsFor m q : nth_error (g_for (h_log s)) m = Some q -> hap_says s (MadeFrom (uq m) (cq q))
| HsPut m a : nth_error (g_put (h_log s)) m = Some a -> hap_says s (Begins (uq m) a)
| HsPutEnd m a : In (m, a) (g_whole (h_log s)) -> hap_says s (Ends (uq m) a)
| HsUpKept m a : In (m, a) (g_whole (h_log s)) -> hap_says s (GoesOn (Up 0) m)
| HsRd m e : nth_error (g_rd (h_log s)) m = Some e -> hap_says s (Begins (us m) (fst (rv_at e)))
| HsRdEnd m e : nth_error (g_rd (h_log s)) m = Some e -> hap_says s (Ends (us m) (snd (rv_at e)))
| HsRdKind m e : nth_error (g_rd (h_log s)) m = Some e -> hap_says s (IsKind (us m) (kind_of (rv_fin e)))
| HsRdFor m e : nth_error (g_rd (h_log s)) m = Some e -> hap_says s (Answers (us m) (uq (rv_no e)))
| HsWr i e : nth_error (g_wr (h_log s)) i = Some e -> hap_says s (Begins (cs i) (fst (wv_at e)))
| HsWrEnd i e : nth_error (g_wr (h_log s)) i = Some e -> hap_says s (Ends (cs i) (snd (wv_at e)))
| HsWrKind i e : nth_error (g_wr (h_log s)) i = Some e -> hap_says s (IsKind (cs i) (kind_of (wv_fin e)))
| HsWrFor i e : nth_error (g_wr (h_log s)) i = Some e -> hap_says s (Answers (cs i) (cq (wv_no e)))
| HsWrFrom i e m : nth_error (g_wr (h_log s)) i = Some e -> wv_src e = Some m -> hap_says s (MadeFrom (cs i) (us m))
| HsWrOwn i e : nth_error (g_wr (h_log s)) i = Some e -> wv_src e = None -> hap_says s (OwnMade (cs i))
| HsKept n : n < c_n (h_c s) -> hap_says s (GoesOn Down n)
| HsShut : p_fend (h_p s) = true -> hap_says s (Shut Down)
| HsUpShut : b_ph (p_back (h_p s)) = CClosed -> hap_says s (Shut (Up 0)).

Record Onward (s s' : st K) : Prop := mkOnward {
  on_from : More (c_from (h_c s)) (c_from (h_c s')); on_upto : More (c_upto (h_c s)) (c_upto (h_c s')); on_had : More (c_had (h_c s)) (c_had (h_c s')); on_n : c_n (h_c s) <= c_n (h_c s');
  on_out : More (h_out K s) (h_out K s'); on_sent : More (h_sent K s) (h_sent K s'); on_in : More (p_in (h_p s)) (p_in (h_p s'));
  on_for : More (g_for (h_log s)) (g_for (h_log s')); on_put : More (g_put (h_log s)) (g_put (h_log s')); on_whole : More (g_whole (h_log s)) (g_whole (h_log s'));
  on_rd : More (g_rd (h_log s)) (g_rd (h_log s')); on_wr : More (g_wr (h_log s)) (g_wr (h_log s'));
  on_end : p_fend (h_p s) = true -> p_fend (h_p s') = true; on_shut : b_ph (p_back (h_p s)) = CClosed -> b_ph (p_back (h_p s')) = CClosed }.
Lemma more_nil {T : Type} (l : list T) : More l (l ++ []). Proof. exists []. reflexivity. Qed.
Local Hint Resolve more_refl more_app more_nil : core.
Lemma back_onward b v b' : bstep b v b' -> More (b_sent b) (b_sent b') /\ (b_ph b = CClosed -> b_ph b' = CClosed) /\ (~ attaches v -> b_log b' = b_log b).
Proof.
  intros S. destruct S; cbn [b_sent b_ph b_log]; (split; [auto|split; [|intros N; try reflexivity; destruct (N I)]]); intros E; try congruence.
  - rewrite E. reflexivity.
  - unfold keeps. rewrite E. reflexivity.
Qed.
Lemma hstep_onward s s' : Hstep s s' -> Onward s s'.
Proof.
  intros S. destruct S; try (match goal with B : bstep _ _ _ |- _ => pose proof (back_onward _ _ _ B) as (B1 & B2 & _) end);
    split; unfold h_out, h_sent, feed, open_stream, with_heap, more_back; cbn [h_c h_p h_log c_from c_upto c_had c_n p_out p_back p_in p_fend g_for g_put g_whole g_rd g_wr b_sent b_ph] in *; auto; congruence.
Qed.
Theorem hap_grows : Grows Hstep hap_says.
Proof.
  intros s s' f S X. destruct (hstep_onward _ _ S) as [O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14].
  destruct X; try (econstructor; first [eapply more_nth; eassumption|eapply more_in; eassumption|eassumption|lia]; fail).
  all: first [eapply HsWrFrom; [eapply more_nth; eassumption|assumption]|eapply HsWrOwn; [eapply more_nth; eassumption|assumption]|apply HsShut; auto; fail|apply HsUpShut; auto; fail|
    apply more_len in O3, O5, O6, O7; constructor; lia].
Qed.

(** ** HAProxy's pairing *)
(** Read number [m] was taken for a message that was made from request [q]. *)
Definition Src (g : log) (q : nat) (f : bool) (m : nat) : Prop := exists e, nth_error (g_rd g) m = Some e /\ rv_fin e = f /\ nth_error (g_for g) (rv_no e) = Some q.
Definition SrcOk (g : log) (s : stream) : Prop := (forall m, so_fin s = Some m -> Src g (so_no s) true m) /\ Forall (Src g (so_no s) false) (so_lab s).
Record Pair (p : prog) (g : log) : Prop := mkPair {
  pa_len : length (g_for g) = length (b_log (p_back p));
  pa_up : forall a, p_bcur p = Some a -> exists s, p_heap p a = Some s /\ 0 < length (g_for g) /\ nth_error (g_for g) (no_msg (p_back p)) = Some (so_no s);
  pa_down : forall a, p_fcur p = Some a -> exists s, p_heap p a = Some s /\ S (so_no s) = p_got p;
  pa_heap : forall a s, p_heap p a = Some s -> SrcOk g s;
  pa_wr : forall w m, In w (g_wr g) -> wv_src w = Some m -> Src g (wv_no w) (wv_fin w) m }.
Lemma src_more g g' q f m : More (g_rd g) (g_rd g') -> More (g_for g) (g_for g') -> Src g q f m -> Src g' q f m.
Proof. intros R F (e & E & Q & N). exists e. split; [exact (more_nth _ _ _ _ R E)|]. split; [exact Q|exact (more_nth _ _ _ _ F N)]. Qed.
Lemma srcok_more g g' s : More (g_rd g) (g_rd g') -> More (g_for g) (g_for g') -> SrcOk g s -> SrcOk g' s.
Proof. intros R F (A & B). split; [intros m E; exact (src_more _ _ _ _ _ R F (A m E))|]. eapply Forall_impl; [|exact B]. intros m. exact (src_more _ _ _ _ _ R F). Qed.
Lemma upd_at h a o : upd h a o a = o. Proof. unfold upd. now rewrite Nat.eqb_refl. Qed.
Lemma upd_off h a o b : b <> a -> upd h a o b = h b. Proof. intros N. unfold upd. destruct (Nat.eqb_spec b a); [contradiction|reflexivity]. Qed.
(** The stream at [a] is changed, and keeps its number. *)
Lemma upd_find h a s s1 b sb : h a = Some s -> so_no s1 = so_no s -> h b = Some sb -> exists sb', upd h a (Some s1) b = Some sb' /\ so_no sb' = so_no sb.
Proof. intros E N B. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; exists s1; split; [reflexivity|congruence]|rewrite upd_off by exact Q; eauto]. Qed.
Lemma last_len h (l : list (phi * htx)) : length (last_msg h l) = length l.
Proof. unfold last_msg. rewrite <- (length_rev l). destruct (rev l) as [|(p, x) t]; [reflexivity|]. rewrite length_app, length_rev. cbn. lia. Qed.
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out g_for g_put g_whole g_rd g_wr] in *.
(** Only a stream object changes, and what it holds stays accounted for. *)
Lemma pair_put p g p' g' a s s1 : Pair p g -> p_heap p' = upd (p_heap p) a (Some s1) -> p_heap p a = Some s -> so_no s1 = so_no s -> p_bcur p' = p_bcur p -> p_fcur p' = p_fcur p -> p_got p' = p_got p -> p_back p' = p_back p ->
  g_for g' = g_for g -> More (g_rd g) (g_rd g') -> SrcOk g' s1 -> (forall w m, In w (g_wr g') -> wv_src w = Some m -> In w (g_wr g) \/ Src g' (wv_no w) (wv_fin w) m) -> Pair p' g'.
Proof.
  intros [A B C D E] Hp Ha N Hb Hf Hg Hk Gf Gr So W. assert (Mf : More (g_for g) (g_for g')) by (rewrite Gf; auto). split; rewrite ?Hp, ?Hb, ?Hf, ?Hg, ?Hk, ?Gf; auto.
  - intros b Eb. destruct (B b Eb) as (sb & H1 & H2 & H3). destruct (upd_find _ _ _ _ _ _ Ha N H1) as (sb' & E1 & E2). exists sb'. rewrite E2. auto.
  - intros b Eb. destruct (C b Eb) as (sb & H1 & H2). destruct (upd_find _ _ _ _ _ _ Ha N H1) as (sb' & E1 & E2). exists sb'. rewrite E2. auto.
  - intros b sb Eb. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in Eb; injection Eb as <-; exact So|]. rewrite upd_off in Eb by exact Q. exact (srcok_more _ _ _ Gr Mf (D b sb Eb)).
  - intros w m Iw Sw. destruct (W w m Iw Sw) as [Iw'|X]; [exact (src_more _ _ _ _ _ Gr Mf (E w m Iw' Sw))|exact X].
Qed.
(** The heap and the numbers stay. *)
Lemma pair_same p g p' g' : Pair p g -> p_heap p' = p_heap p -> (forall a, p_bcur p' = Some a -> p_bcur p = Some a) -> (forall a, p_fcur p' = Some a -> p_fcur p = Some a) -> p_got p' = p_got p -> length (b_log (p_back p')) = length (b_log (p_back p)) ->
  g_for g' = g_for g -> g_rd g' = g_rd g -> (forall w m, In w (g_wr g') -> wv_src w = Some m -> In w (g_wr g)) -> Pair p' g'.
Proof.
  intros [A B C D E] Hp Hb Hf Hg Hk Gf Gr W. split; unfold no_msg in *; rewrite ?Hp, ?Hg, ?Hk, ?Gf; auto.
  - intros a s Ea. specialize (D a s Ea). unfold SrcOk, Src in *. rewrite Gf, Gr. exact D.
  - intros w m Iw Sw. specialize (E w m (W w m Iw Sw) Sw). unfold Src in *. rewrite Gf, Gr. exact E.
Qed.
Lemma nth_last {T : Type} (l : list T) x : nth_error (l ++ [x]) (length l) = Some x. Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Theorem pair_step s s' : Hstep s s' -> Pair (h_p s) (h_log s) -> Pair (h_p s') (h_log s').
Proof.
  intros S P. destruct S; cbn [h_p h_log] in *.
  - exact P.
  - (* a stream is made *) destruct P as [A B C D E]. unfold open_stream. split; flat; auto.
    + intros b Eb. destruct (B b Eb) as (sb & X1 & X2). exists sb. rewrite upd_off by congruence. auto.
    + intros b [= <-]. rewrite upd_at. eexists. split; reflexivity.
    + intros b sb Eb. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in Eb; injection Eb as <-; split; [discriminate|constructor]|]. rewrite upd_off in Eb by exact Q. exact (D b sb Eb).
  - eapply (pair_put _ _ _ _ a s _ P); try eassumption; try reflexivity; auto. exact (pa_heap _ _ P a s ltac:(eassumption)).
  - eapply (pair_same _ _ _ _ P); try reflexivity; auto. unfold with_heap, more_back. flat. cbn [b_log]. apply last_len.
  - exact P.
  - (* the server connection is taken *) destruct P as [A B C D E]. flat. inversion H1; subst. cbn [b_log] in *. split; flat; cbn [b_log].
    + rewrite !length_app, A. reflexivity.
    + intros b [= <-]. exists s. split; [assumption|]. rewrite length_app. cbn. split; [lia|]. unfold no_msg. cbn [b_log]. rewrite length_app. cbn. replace (pred (length (b_log bk) + 1)) with (length (g_for g)) by lia. apply nth_last.
    + exact C.
    + intros b sb Eb. eapply srcok_more; [| |exact (D b sb Eb)]; flat; auto.
    + intros w m Iw Sw. eapply src_more; [| |exact (E w m Iw Sw)]; flat; auto.
  - eapply (pair_same _ _ _ _ P); try reflexivity; auto.
  - eapply (pair_same _ _ _ _ P); try reflexivity; flat; auto; [destruct v; auto; discriminate|]. rewrite (proj2 (proj2 (back_onward _ _ _ H))); auto.
  - eapply (pair_same _ _ _ _ P); try reflexivity; auto.
  - (* a final response *) pose proof (pa_len _ _ P) as A. destruct (pa_up _ _ P a eq_refl) as (s1 & E1 & Ln & Nn). flat. rewrite E1 in H. injection H as ->.
    eapply (pair_put _ _ _ _ a s _ P); try reflexivity; flat; auto. destruct (pa_heap _ _ P a s E1) as (S1 & S2). flat. split; cbn [so_fin so_no so_lab].
    + intros m [= <-]. eexists. flat. split; [apply nth_last|]. split; [reflexivity|exact Nn].
    + eapply Forall_impl; [|exact S2]. intros m. apply src_more; flat; auto.
  - (* a 100 *) pose proof (pa_len _ _ P) as A. destruct (pa_up _ _ P a eq_refl) as (s1 & E1 & Ln & Nn). flat. rewrite E1 in H. injection H as ->.
    eapply (pair_put _ _ _ _ a s _ P); try reflexivity; flat; auto. destruct (pa_heap _ _ P a s E1) as (S1 & S2). flat. split; cbn [so_fin so_no so_lab].
    + intros m Em. eapply src_more; [| |exact (S1 m Em)]; flat; auto.
    + apply Forall_app. split; [eapply Forall_impl; [|exact S2]; intros m; apply src_more; flat; auto|]. repeat constructor. eexists. flat. split; [apply nth_last|]. split; [reflexivity|exact Nn].
  - (* a 100 to the client *) destruct (pa_down _ _ P a eq_refl) as (s1 & E1 & Gn). flat. rewrite E1 in H. injection H as ->. destruct (pa_heap _ _ P a s E1) as (S1 & S2). flat.
    eapply (pair_put _ _ _ _ a s _ P); try reflexivity; flat; auto.
    + split; cbn [so_fin so_no so_lab]; [exact S1|]. destruct (so_lab s); [exact S2|inversion S2; assumption].
    + intros w m Iw Sw. apply in_app_or in Iw as [Iw|[<-|[]]]; [auto|]. right. cbn [wv_src wv_no wv_fin] in *. rewrite <- Gn. cbn [pred]. destruct (so_lab s); [discriminate Sw|]. injection Sw as ->. inversion S2; assumption.
  - (* the final one *) destruct (pa_down _ _ P a eq_refl) as (s1 & E1 & Gn). flat. rewrite E1 in H. injection H as ->. destruct (pa_heap _ _ P a s E1) as (S1 & S2). flat.
    eapply (pair_put _ _ _ _ a s _ P); try reflexivity; flat; auto.
    + split; cbn [so_fin so_no so_lab]; [discriminate|exact S2].
    + intros w m Iw Sw. apply in_app_or in Iw as [Iw|[<-|[]]]; [auto|]. right. cbn [wv_src wv_no wv_fin] in *. rewrite <- Gn. exact (S1 m Sw).
  - eapply (pair_same _ _ _ _ P); try reflexivity; flat; auto. intros w m Iw Sw. apply in_app_or in Iw as [Iw|[<-|[]]]; [exact Iw|discriminate Sw].
  - eapply (pair_same _ _ _ _ P); try reflexivity; flat; auto; discriminate.
  - eapply (pair_same _ _ _ _ P); try reflexivity; flat; auto; discriminate.
  - eapply (pair_same _ _ _ _ P); try reflexivity; auto.
  - (* freed *) destruct P as [A B C D E]. flat. split; flat; auto.
    + intros b Eb. destruct (B b Eb) as (sb & X). exists sb. rewrite upd_off by congruence. exact X.
    + intros b Eb. destruct (C b Eb) as (sb & X). exists sb. rewrite upd_off by congruence. exact X.
    + intros b sb Eb. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in Eb; discriminate|]. rewrite upd_off in Eb by exact Q. exact (D b sb Eb).
Qed.
Theorem pair_run s : Hrun s -> Pair (h_p s) (h_log s).
Proof.
  induction 1 as [s (B & ->)|s s' _ IH S]; [|exact (pair_step _ _ S IH)]. split; cbn; try discriminate; try reflexivity. intros w m [].
Qed.
Theorem hap_paired s i m q u : Hrun s -> hap_says s (Answers (cs i) q) -> hap_says s (MadeFrom (cs i) (us m)) -> hap_says s (Answers (us m) u) -> hap_says s (MadeFrom u q).
Proof.
  intros R A F U. pose proof (pa_wr _ _ (pair_run _ R)) as W.
  inversion A as [| | | | | | | | | | | | | | | | |i1 w E1| | | | |]; subst. inversion F as [| | | | | | | | | | | | | | | | | |i2 w2 m2 E2 Sw| | | |]; subst. rewrite E1 in E2. injection E2 as <-.
  destruct (W w m (nth_error_In _ _ E1) Sw) as (e & Er & _ & Ef). inversion U as [| | | | | | | | | | | | |m3 e3 E3| | | | | | | | |]; subst. rewrite Er in E3. injection E3 as <-. apply HsFor. exact Ef.
Qed.
End FACTS.
