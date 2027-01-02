(** * DELTA-D3-B (file HapOwner): whose octet is this

    HAProxy writes its messages on a connection to the server one behind the
    other, and keeps where each begins ([u_put]) and for which client and which
    request it is ([u_for]).  So each octet that it has sent there is of one
    message ([owner_of]), and of one request of one client ([owner_one]),
    whoever reads it and whatever he takes it for.

    And what a step does to one connection, in the terms of [HapBack]
    ([m_back]): so a connection that is closed has no more octets
    ([closed_sent]), and one that no request ever had has none
    ([unused_none]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine HapPoolFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Message number [i] has octet [p] *)
Definition Within (starts_ : list nat) (i p : nat) : Prop := (exists a, nth_error starts_ i = Some a /\ a <= p) /\ forall a, nth_error starts_ (S i) = Some a -> p < a.
Definition Rising (l : list nat) : Prop := forall i j a b, i <= j -> nth_error l i = Some a -> nth_error l j = Some b -> a <= b.
Lemma within_some l p : nth_error l 0 = Some 0 -> Rising l -> exists i, Within l i p.
Proof.
  intros Z R. assert (G : forall n, n < len l -> (exists i, Within l i p) \/ exists a, nth_error l n = Some a /\ a <= p).
  { induction n as [|n IH]; intros L; [right; exists 0; split; [exact Z|lia]|]. destruct (IH ltac:(lia)) as [X|(a & A & Q)]; [auto|]. destruct (nth_error l (S n)) as [b|] eqn:B; [|apply nth_error_None in B; lia].
    destruct (Nat.le_gt_cases b p) as [Q'|Q']; [right; eauto|left]. exists n. split; [eauto|]. intros c C. congruence. }
  destruct l as [|x l]; [discriminate Z|]. destruct (G (len l)) as [X|(a & A & Q)]; [cbn; lia|exact X|]. exists (len l). split; [eauto|]. intros b B. assert (S (len l) < len (x :: l)) by (apply nth_error_Some; congruence). cbn in H. lia.
Qed.
Lemma within_one l i j p : Rising l -> Within l i p -> Within l j p -> i = j.
Proof.
  intros R (A & B) (A' & B'). destruct (Nat.lt_trichotomy i j) as [L|[E|L]]; [exfalso|exact E|exfalso].
  - destruct A' as (a & Ea & La). destruct (nth_error l (S i)) as [b|] eqn:Eb; [|apply nth_error_None in Eb; assert (j < len l) by (apply nth_error_Some; congruence); lia]. pose proof (B _ eq_refl). pose proof (R (S i) j _ _ L Eb Ea). lia.
  - destruct A as (a & Ea & La). destruct (nth_error l (S j)) as [b|] eqn:Eb; [|apply nth_error_None in Eb; assert (i < len l) by (apply nth_error_Some; congruence); lia]. pose proof (B' _ eq_refl). pose proof (R (S j) i _ _ L Eb Ea). lia.
Qed.
Lemma rising_app l a : Rising l -> (forall x, In x l -> x <= a) -> Rising (l ++ [a]).
Proof.
  intros R B i j x y L X Y. destruct (Nat.lt_ge_cases j (len l)) as [Q|Q].
  - rewrite nth_error_app1 in X, Y by lia. exact (R _ _ _ _ L X Y).
  - rewrite nth_error_app2 in Y by lia. destruct (j - len l) as [|d] eqn:E; [|destruct d; discriminate Y]. injection Y as <-. destruct (Nat.lt_ge_cases i (len l)) as [Q'|Q'].
    + rewrite nth_error_app1 in X by lia. exact (B _ (nth_error_In _ _ X)).
    + rewrite nth_error_app2 in X by lia. replace (i - len l) with 0 in X by lia. injection X as <-. lia.
Qed.

(** ** What holds of one connection *)
Record Lined (b : bst) (n : nat) (starts_ : list nat) : Prop := mkLined {
  li_len : len starts_ = n; li_zero : n <> 0 -> nth_error starts_ 0 = Some 0; li_up : Rising starts_; li_top : forall x, In x starts_ -> x <= len (b_put b);
  li_none : n = 0 -> b_buf b = [] /\ b_sent b = [] /\ b_put b = [] /\ b_cur b = None }.
Lemma lined_step b v b' n l : bstep b v b' -> ~ attaches v -> Lined b n l -> Lined b' n l.
Proof.
  intros S N [A B C D E]. destruct S; try (destruct (N Logic.I)); split; cbn [b_buf b_sent b_put b_cur] in *; auto; try (intros Z; destruct (E Z) as (E1 & E2 & E3 & E4); auto; fail).
  - intros x I. specialize (D x I). rewrite length_app. lia.
  - intros Z. destruct (E Z) as (_ & _ & _ & E4). congruence.
  - intros Z. destruct (E Z) as (E1 & E2 & E3 & E4). rewrite E1 in H. symmetry in H. apply app_eq_nil in H as (-> & _). contradiction.
Qed.
Lemma lined_take b p h b' n l : bstep b (EAttach p h) b' -> Lined b n l -> Lined b' (S n) (l ++ [len (b_put b)]).
Proof.
  intros S [A B C D E]. inversion S; subst. split; cbn [b_put] in *.
  - rewrite length_app. cbn. lia.
  - intros _. destruct l as [|x l]; [cbn; destruct (E eq_refl) as (_ & _ & -> & _); reflexivity|]. rewrite nth_error_app1 by (cbn; lia). apply B. discriminate.
  - exact (rising_app _ _ C D).
  - intros x I. apply in_app_or in I as [I|[<-|[]]]; [exact (D x I)|lia].
  - discriminate.
Qed.

Section ALL.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
Local Abbreviation as_one := (as_one K).
Local Abbreviation after := (after K).

(** What a step does to the connection, and to the two lists. *)
Inductive backs (b : bst) (f p : list nat) (b' : bst) (f' p' : list nat) : Prop :=
| BkSame : b_put b' = b_put b -> b_sent b' = b_sent b -> b_buf b' = b_buf b -> b_ph b' = b_ph b -> (b_cur b' = None <-> b_cur b = None) -> f' = f -> p' = p -> backs b f p b' f' p'
| BkStep v : bstep b v b' -> ~ attaches v -> f' = f -> p' = p -> backs b f p b' f' p'
| BkTake ph h n : bstep b (EAttach ph h) b' -> f' = f ++ [n] -> p' = p ++ [len (b_put b)] -> backs b f p b' f' p'.
Lemma h_back x y : Hstep x y -> backs (p_back (h_p x)) (g_for (h_log x)) (g_put (h_log x)) (p_back (h_p y)) (g_for (h_log y)) (g_put (h_log y)).
Proof.
  intros S. destruct S; cbn; try (apply BkSame; try reflexivity; fail).
  - apply BkSame; try reflexivity. cbn. destruct (b_cur (p_back p)); cbn; split; discriminate || auto.
  - eapply BkTake; [eassumption|reflexivity|reflexivity].
  - eapply BkStep; [eassumption|assumption|reflexivity|reflexivity].
Qed.
Lemma m_back m m' c : Mstep m m' -> m_up m' c = m_up m c \/ backs (u_back (m_up m c)) (map snd (u_for (m_up m c))) (u_put (m_up m c)) (u_back (m_up m' c)) (map snd (u_for (m_up m' c))) (u_put (m_up m' c)).
Proof.
  intros S. destruct S as [k d y L A S T Hl|k d a s sv r b' O Wt Cu H Cs Pu Tr B F|t l d b r E]; [| |auto].
  - destruct (Nat.eq_dec c d) as [->|D]; [|left; exact (up_there _ _ _ _ _ _ _ D)]. right. pose proof (h_back _ _ S) as Q. rewrite up_here. cbn [up_of u_back u_put u_for]. pose proof (for_up _ _ _ _ _ _ _ _ S) as Fo. unfold up_of in Fo. cbn [u_for] in Fo. rewrite Fo. exact Q.
  - cbn. unfold put. destruct (Nat.eqb_spec c d) as [->|]; [right|auto]. cbn [let_go u_back u_for u_put]. eapply BkStep; [exact B|intros []|reflexivity|reflexivity].
Qed.
Theorem lined_all m c : Mrun m -> Lined (u_back (m_up m c)) (len (u_for (m_up m c))) (u_put (m_up m c)).
Proof.
  induction 1 as [m (B & ->)|m m' _ IH S].
  - split; cbn; [reflexivity|intros N; contradiction N; reflexivity|intros i j x y _ X; destruct i; discriminate X|intros x []|auto].
  - destruct (m_back _ _ c S) as [->|Q]; [exact IH|]. rewrite <- (length_map snd (u_for (m_up m c))) in IH. rewrite <- (length_map snd (u_for (m_up m' c))). destruct Q as [E1 E2 E3 E4 E5 -> ->|v S1 N -> ->|p h n S1 -> ->].
    + destruct IH as [A B C D E]. split; auto; [rewrite E1; exact D|]. intros Z. destruct (E Z) as (X1 & X2 & X3 & X4). rewrite E1, E2, E3. split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. tauto.
    + exact (lined_step _ _ _ _ _ S1 N IH).
    + rewrite length_app. cbn. rewrite Nat.add_1_r. exact (lined_take _ _ _ _ _ _ S1 IH).
Qed.
Theorem unused_none m c : Mrun m -> u_for (m_up m c) = [] -> to_server K m c = [].
Proof. intros R E. apply (li_none _ _ _ (lined_all _ c R)). now rewrite E. Qed.
Theorem closed_sent m m' c : Mstep m m' -> b_ph (u_back (m_up m c)) = CClosed -> to_server K m' c = to_server K m c.
Proof.
  intros S P. unfold to_server. destruct (m_back _ _ c S) as [->|[_ E _ _ _ _ _|v S1 N _ _|p h n S1 _ _]]; [reflexivity|exact E|..]; inversion S1; subst; cbn; congruence || reflexivity.
Qed.

(** No octet is sent that was not put there before. *)
Theorem sent_put m c : Mrun m -> len (to_server K m c) <= len (b_put (u_back (m_up m c))).
Proof.
  intros R. enough (Q : len (b_sent (u_back (m_up m c))) + len (b_buf (u_back (m_up m c))) <= len (b_put (u_back (m_up m c)))) by (unfold to_server; lia).
  induction R as [m (B & ->)|m m' _ IH S]; [cbn; lia|]. destruct (m_back _ _ c S) as [->|[E1 E2 E3 _ _ _ _|v S1 _ _ _|p h n S1 _ _]]; [exact IH|rewrite E1, E2, E3; exact IH|..].
  - destruct S1; cbn [b_sent b_buf b_put] in *; try match goal with Q : b_buf _ = _ ++ _ |- _ => rewrite Q in IH end; rewrite ?length_app in *; cbn [List.length] in *; lia.
  - inversion S1; subst; exact IH.
Qed.

(** ** The owner of an octet *)
(** It is in message [i] on connection [c], which HAProxy made from request [q]
    of client [k]. *)
Definition Owner (m : mst K) (c p i k q : nat) : Prop := Within (u_put (m_up m c)) i p /\ nth_error (u_for (m_up m c)) i = Some (k, q).
Theorem owner_of m c p : Mrun m -> p < len (to_server K m c) -> exists i k q, Owner m c p i k q.
Proof.
  intros R L. pose proof (lined_all _ c R) as [A B C D E]. assert (N : len (u_for (m_up m c)) <> 0) by (intros Z; destruct (E Z) as (_ & Q & _); unfold to_server in L; rewrite Q in L; cbn in L; lia).
  destruct (within_some _ p (B N) C) as (i & W). pose proof W as ((a & Ea & _) & _). assert (Li : i < len (u_for (m_up m c))) by (rewrite <- A; apply nth_error_Some; congruence).
  apply nth_error_Some in Li. destruct (nth_error (u_for (m_up m c)) i) as [(k, q)|] eqn:F; [|contradiction Li; reflexivity]. exists i, k, q. split; assumption.
Qed.
Theorem owner_one m c p i k q i' k' q' : Mrun m -> Owner m c p i k q -> Owner m c p i' k' q' -> i = i' /\ k = k' /\ q = q'.
Proof. intros R (W & F) (W' & F'). pose proof (within_one _ _ _ _ (li_up _ _ _ (lined_all _ c R)) W W') as ->. split; [reflexivity|]. split; congruence. Qed.
(** And it stays so, for an octet that was sent. *)
Theorem owner_stays m m' c p i k q : Mrun m -> Mstep m m' -> p < len (to_server K m c) -> len (to_server K m c) <= len (b_put (u_back (m_up m c))) -> Owner m c p i k q -> Owner m' c p i k q.
Proof.
  intros R St L T ((X & Y) & F). destruct (m_onward _ _ _ _ _ _ _ _ St) as (U & _). specialize (U c). pose proof (lo_put _ _ U) as Mp. pose proof (lo_for _ _ U) as Mf. destruct X as (a & Ea & La). split; [|exact (more_nth _ _ _ _ Mf F)]. split; [exists a; split; [exact (more_nth _ _ _ _ Mp Ea)|exact La]|].
  intros b Eb. destruct (nth_error (u_put (m_up m c)) (S i)) as [b'|] eqn:Eb'; [pose proof (more_nth _ _ _ _ Mp Eb') as Q; rewrite Q in Eb; injection Eb as <-; exact (Y _ eq_refl)|].
  destruct (m_back _ _ c St) as [Q|[_ _ _ _ _ _ Q|v _ _ _ Q|p0 h n _ _ Q]]; [rewrite Q in Eb; congruence|rewrite Q in Eb; congruence|rewrite Q in Eb; congruence|]. rewrite Q in Eb. apply nth_error_None in Eb'. rewrite nth_error_app2 in Eb by exact Eb'. destruct (S i - _) as [|z]; [|destruct z; discriminate Eb]. injection Eb as <-. lia.
Qed.
End ALL.
