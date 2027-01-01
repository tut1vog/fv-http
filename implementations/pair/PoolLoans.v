(** * DELTA-V (file PoolLoans): what the pool lends, and what that says of the
      requests

    In [PoolView] the client that a request on a shared connection was sent
    for is noted beside the state ([m_who]).  Here it is read off what the
    program does with its connections: a connection is lent to a client for
    one request ([Takes]), given back to the pool ([Backs]), closed at the end
    of a loan ([Shuts]), or closed while no one has it ([Idles]).  Each is
    seen in the states before and after a step ([deals]), from three things:
    which connection the transaction of the client has, if it is open, and the
    number of the request that the transaction is for.  [m_who] is not looked
    at, and nothing is said of whose the octets on a connection are.

    - [pstep_deal]: what a step of the proxy does to its connections;
    - [book_right]: on each connection the entries come in order (it is lent
      only when it is free, given back only by him who has it, and not lent
      again when it is closed), and the last entry says how it stands now;
      a connection that is free has nothing left on it that was not used;
    - [loans_requests]: request [j] on connection [c] is that of loan [j] of
      [c].  So the loans determine whom each request was sent for;
    - [loan_response]: a client is answered from the response that nginx read
      for the loan which it had for that very request;
    - [side_apart], [idle_apart]: what goes on between a client and nginx, its
      close too, changes no connection of the pool; and a connection that is
      closed while no one has it changes no client;
    - [only_one]: if one client does all the steps, the execution is one of
      the proxy with one client.

    That the C program does with its connections what [NgxProxy.pstep] says,
    and that no other takes a connection in use ([PoolView.Alone]), is read
    from its source and not proved.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife.
From IVPair Require Import PoolView.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What is seen of a connection *)
Definition open_at (cs : list uconn) (c : nat) : bool := match nth_error cs c with Some u => u_open u | None => false end.
Definition nos (cs : list uconn) (c : nat) : list nat := match nth_error cs c with Some u => map a_no (u_att u) | None => [] end.
Definition holds_c (t : option tx) (c : nat) : bool := match tx_on t with Some c' => c' =? c | None => false end.
Definition no_of (t : option tx) : nat := match t with Some x => t_no x | None => 0 end.

(** [c]: the connection; [k]: the client; [i]: which of its requests. *)
Inductive deal := Takes (c k i : nat) | Backs (c k i : nat) | Shuts (c k i : nat) | Idles (c : nat).
Definition idled (cs cs' : list uconn) (t : option tx) (c : nat) : bool := open_at cs c && negb (open_at cs' c) && negb (holds_c t c).
Definition lent (k : nat) (p p' : pst) : list deal := match tx_on (p_tx p), tx_on (p_tx p') with
  | None, Some c => [Takes c k (no_of (p_tx p'))]
  | Some c, None => [if open_at (p_cs p') c then Backs c k (no_of (p_tx p)) else Shuts c k (no_of (p_tx p))]
  | _, _ => [] end.
Definition deals (k : nat) (p p' : pst) : list deal := lent k p p' ++ map Idles (filter (idled (p_cs p) (p_cs p') (p_tx p)) (seq 0 (length (p_cs p)))).

(** ** The entries of one connection *)
Inductive stand := New | Free | Lent (k i : nat) | Gone.
Definition next (c : nat) (a : stand) (d : deal) : option stand := match d with
  | Takes c' k i => if c' =? c then match a with New | Free => Some (Lent k i) | _ => None end else Some a
  | Backs c' k i => if c' =? c then match a with Lent k' i' => if (k' =? k) && (i' =? i) then Some Free else None | _ => None end else Some a
  | Shuts c' k i => if c' =? c then match a with Lent k' i' => if (k' =? k) && (i' =? i) then Some Gone else None | _ => None end else Some a
  | Idles c' => if c' =? c then match a with Free => Some Gone | _ => None end else Some a end.
Fixpoint book (c : nat) (a : stand) (L : list deal) : option stand := match L with [] => Some a | d :: L => match next c a d with Some a => book c a L | None => None end end.
Lemma book_app c a L L' : book c a (L ++ L') = match book c a L with Some b => book c b L' | None => None end.
Proof. revert a. induction L as [|d L IH]; intros a; [reflexivity|]. cbn. destruct (next c a d); [apply IH|reflexivity]. Qed.
Lemma book_idles c a f n : book c a (map Idles (filter f (seq 0 n))) = if (c <? n) && f c then match a with Free => Some Gone | _ => None end else Some a.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite seq_S, filter_app, map_app, book_app, IH. cbn [Nat.add filter]. clear IH.
  destruct (Nat.ltb_spec c n) as [L|L], (Nat.ltb_spec c (S n)) as [L'|L']; try lia; cbn [andb].
  - destruct (f c); [destruct a; try reflexivity|]; destruct (f n); cbn; try (destruct (Nat.eqb_spec n c); [lia|]); reflexivity.
  - assert (n = c) as -> by lia. destruct (f c); cbn; [rewrite Nat.eqb_refl; destruct a; reflexivity|reflexivity].
  - destruct (f n); cbn; [destruct (Nat.eqb_spec n c); [lia|]|]; reflexivity.
Qed.
(** Whom it was lent to, in the order of the loans. *)
Definition loan_of (c : nat) (d : deal) : list (nat * nat) := match d with Takes c' k i => if c' =? c then [(k, i)] else [] | _ => [] end.
Definition loans (c : nat) (L : list deal) : list (nat * nat) := flat_map (loan_of c) L.
Lemma loans_app c L L' : loans c (L ++ L') = loans c L ++ loans c L'. Proof. apply flat_map_app. Qed.
Lemma loans_idles c l : loans c (map Idles l) = []. Proof. induction l; [reflexivity|assumption]. Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).

(** ** What one step does to the connections *)
Definition Else (cs cs' : list uconn) (c : nat) : Prop := forall j, j <> c -> nth_error cs' j = nth_error cs j.
Lemma else_set cs c v : Else cs (setn c v cs) c. Proof. intros j N. now apply setn_off. Qed.
Record Goes (p p' : pst) (c : nat) (u v : uconn) : Prop := mkGoes { gs_was : nth_error (p_cs p) c = Some u; gs_is : nth_error (p_cs p') c = Some v; gs_else : Else (p_cs p) (p_cs p') c; gs_att : u_att v = u_att u }.
(** It goes on as it was, and no loan begins or ends. *)
Definition Stays (p p' : pst) : Prop := tx_on (p_tx p') = tx_on (p_tx p) /\ (tx_on (p_tx p) <> None -> no_of (p_tx p') = no_of (p_tx p)) /\
  (p_cs p' = p_cs p \/ exists c u v, tx_on (p_tx p) = Some c /\ Goes p p' c u v).
Definition Lends (p p' : pst) : Prop := exists c v, tx_on (p_tx p) = None /\ p_tx p <> None /\ tx_on (p_tx p') = Some c /\ no_of (p_tx p') = no_of (p_tx p) /\ nth_error (p_cs p') c = Some v /\ u_open v = true /\ Else (p_cs p) (p_cs p') c /\
  nos (p_cs p') c = nos (p_cs p) c ++ [no_of (p_tx p)] /\ (nth_error (p_cs p) c = None \/ exists u, nth_error (p_cs p) c = Some u /\ u_open u = true /\ there u = []).
Definition Ends (p p' : pst) : Prop := exists c u v, tx_on (p_tx p) = Some c /\ tx_on (p_tx p') = None /\ Goes p p' c u v /\ (u_open v = false \/ there v = []).
Definition Rests (p p' : pst) : Prop := exists c u, tx_on (p_tx p) <> Some c /\ p_tx p' = p_tx p /\ p_n p' = p_n p /\ Goes p p' c u (closed u).
Lemma goes_set n n' cs t t' sr sr' c u v : nth_error cs c = Some u -> u_att v = u_att u -> Goes (P n cs t sr) (P n' (setn c v cs) t' sr') c u v.
Proof. intros E A. split; cbn [p_cs]; [exact E|exact (setn_at _ _ _ _ E)|apply else_set|exact A]. Qed.
Lemma goes_not n n' cs t t' sr sr' c u : nth_error cs c = Some u -> Goes (P n cs t sr) (P n' cs t' sr') c u u.
Proof. intros E. split; cbn [p_cs]; [exact E|exact E|intros j _; reflexivity|reflexivity]. Qed.
Lemma emptied_there u : there (emptied u) = [].
Proof. unfold emptied, there, reads. cbn. apply skipn_all2. rewrite length_skipn. lia. Qed.
Lemma lent_same k p p' : tx_on (p_tx p') = tx_on (p_tx p) -> lent k p p' = [].
Proof. unfold lent. intros ->. destruct (tx_on (p_tx p)); reflexivity. Qed.
Definition Dealt (p p' : pst) : Prop := Stays p p' \/ Lends p p' \/ Ends p p' \/ Rests p p'.
Theorem pstep_deal p p' : Pstep p p' -> Dealt p p'.
Proof.
  assert (St : forall n n' cs t t' sr sr', tx_on t' = tx_on t -> (tx_on t <> None -> no_of t' = no_of t) -> Stays (P n cs t sr) (P n' cs t' sr')) by (intros; split; [assumption|]; split; [assumption|left; reflexivity]).
  assert (Sc : forall n n' cs t t' sr sr' c u v, tx_on t = Some c -> tx_on t' = tx_on t -> no_of t' = no_of t -> nth_error cs c = Some u -> u_att v = u_att u -> Stays (P n cs t sr) (P n' (setn c v cs) t' sr')).
  { intros n n' cs t t' sr sr' c u v T T' N E A. split; [exact T'|]. split; [intros _; exact N|]. right. exists c, u, v. split; [exact T|exact (goes_set _ _ _ _ _ _ _ _ _ _ E A)]. }
  assert (En : forall n n' cs t t' sr sr' c u v, tx_on t = Some c -> tx_on t' = None -> nth_error cs c = Some u -> u_att v = u_att u -> (u_open v = false \/ there v = []) -> Ends (P n cs t sr) (P n' (setn c v cs) t' sr')).
  { intros n n' cs t t' sr sr' c u v T T' E A O. exists c, u, v. split; [exact T|]. split; [exact T'|]. split; [exact (goes_set _ _ _ _ _ _ _ _ _ _ E A)|exact O]. }
  intros S. destruct S.
  - left. now apply St.
  - left. now apply St.
  - left. apply St; [reflexivity|intros X; destruct (X eq_refl)].
  - (* a new one *) right. left. exists (length cs), (asks uc0 no x). assert (Q : nth_error (cs ++ [asks uc0 no x]) (length cs) = Some (asks uc0 no x)) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). assert (Q0 : nth_error cs (length cs) = None) by (apply nth_error_None; lia).
    cbn [p_tx p_cs no_of t_no]. repeat (split; [first [reflexivity|discriminate|exact Q|exact H0]|]). split; [|split; [unfold nos; rewrite Q, Q0; reflexivity|left; exact Q0]].
    intros j N. destruct (Nat.lt_ge_cases j (length cs)) as [L|L]; [now apply nth_error_app1|]. rewrite (proj2 (nth_error_None cs j) L). apply nth_error_None. rewrite length_app. cbn. lia.
  - (* one that is there *) right. left. exists k, (asks u no x). pose proof (setn_at _ (asks u no x) _ _ H) as Q.
    cbn [p_tx p_cs no_of t_no]. repeat (split; [first [reflexivity|discriminate|exact Q|exact H0]|]). split; [apply else_set|]. split; [unfold nos; rewrite Q, H; cbn; rewrite map_app; reflexivity|right; eauto].
  - left. eapply Sc; [exact H| |reflexivity|exact H0|reflexivity]. reflexivity.
  - left. eapply Sc; eauto.
  - left. eapply Sc; [reflexivity|reflexivity|reflexivity|exact H|reflexivity].
  - left. eapply Sc; [reflexivity| |reflexivity|exact H|reflexivity]. cbn. now destruct (over f).
  - left. eapply Sc; [reflexivity| |reflexivity|exact H|reflexivity]. cbn. now destruct (over f').
  - right. right. left. eapply En; [reflexivity|reflexivity|exact H|reflexivity|left; reflexivity].
  - right. right. left. eapply En; [reflexivity|reflexivity|exact H|reflexivity|left; reflexivity].
  - (* kept *) right. right. left. exists k, u, u. split; [reflexivity|]. split; [reflexivity|]. split; [exact (goes_not _ _ _ _ _ _ _ _ _ H)|right; exact H0].
  - right. right. left. eapply En; [reflexivity|reflexivity|exact H|reflexivity|right; apply emptied_there].
  - right. right. left. eapply En; [reflexivity|reflexivity|exact H|reflexivity|left; reflexivity].
  - right. right. right. exists k, u. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|]. apply goes_set; [exact H0|reflexivity].
  - right. right. left. eapply En; [reflexivity|reflexivity|exact H|reflexivity|left; reflexivity].
  - right. right. left. eapply En; [reflexivity|reflexivity|exact H|reflexivity|left; reflexivity].
  - left. apply St; [reflexivity|intros X; destruct (X eq_refl)].
  - (* the client is gone *) destruct (tx_on (Some t)) as [c|] eqn:T; [|left; apply St; [cbn [p_tx]; now rewrite T|intros X; destruct (X T)]].
    destruct (H0 _ eq_refl) as (u & E & O). right. right. left. exists c, u, u. split; [exact T|]. split; [reflexivity|]. split; [exact (goes_not _ _ _ _ _ _ _ _ _ E)|left; exact O].
  - left. eapply Sc; [exact H0|reflexivity|reflexivity|exact H1|reflexivity].
Qed.

(** ** The book of an execution *)
Inductive lrun : mst -> list deal -> Prop :=
| LR0 : lrun m0 []
| LRS s L k p' : lrun s L -> Pstep (as_one s k) p' -> Alone s k p' -> lrun (after s k p') (L ++ deals k (as_one s k) p').
Lemma lrun_run s L : lrun s L -> mrun cd host s. Proof. induction 1; [constructor|now constructor]. Qed.
Theorem run_lrun s : mrun cd host s -> exists L, lrun s L.
Proof. induction 1 as [|s k p' _ (L & IH) S A]; [exists []; constructor|]. eexists. exact (LRS _ _ _ _ IH S A). Qed.

(** How a connection stands: seen in the state, without the book. *)
Definition Stands (s : mst) (c : nat) (a : stand) : Prop := match a with
  | New => nth_error (m_cs s) c = None
  | Free => (exists u, nth_error (m_cs s) c = Some u /\ u_open u = true /\ there u = []) /\ forall k, tx_on (q_tx (m_cl s k)) <> Some c
  | Lent k i => (exists u, nth_error (m_cs s) c = Some u) /\ tx_on (q_tx (m_cl s k)) = Some c /\ no_of (q_tx (m_cl s k)) = i
  | Gone => (exists u, nth_error (m_cs s) c = Some u /\ u_open u = false) /\ forall k, tx_on (q_tx (m_cl s k)) <> Some c end.
(** No two clients have one connection. *)
Definition Single (s : mst) : Prop := forall k k' c, tx_on (q_tx (m_cl s k)) = Some c -> tx_on (q_tx (m_cl s k')) = Some c -> k = k'.
Lemma run_single s : mrun cd host s -> Single s. Proof. intros R. exact (po_one _ _ (pool_all _ _ _ R)). Qed.
Lemma stands_one s c a b : Single s -> Stands s c a -> Stands s c b -> a = b.
Proof.
  intros R. destruct a, b; cbn; try reflexivity; intros A B;
    repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end; try congruence; try (match goal with H : forall k, tx_on _ <> Some c, T : tx_on _ = Some c |- _ => destruct (H _ T) end).
  match goal with H : tx_on (q_tx (m_cl s ?x)) = Some c, G : tx_on (q_tx (m_cl s ?y)) = Some c |- _ => pose proof (R _ _ _ H G) as -> end. congruence.
Qed.
Lemma holds_is t c : holds_c t c = true <-> tx_on t = Some c.
Proof. unfold holds_c. destruct (tx_on t) as [c'|]; [|split; discriminate]. rewrite Nat.eqb_eq. split; congruence. Qed.
Lemma holds_not t c : holds_c t c = false <-> tx_on t <> Some c.
Proof. rewrite <- holds_is. destruct (holds_c t c); split; congruence. Qed.
Lemma tx_is s k p' c j : tx_on (q_tx (m_cl (after s k p') j)) = Some c -> (j = k /\ tx_on (p_tx p') = Some c) \/ (j <> k /\ tx_on (q_tx (m_cl s j)) = Some c).
Proof. cbn. destruct (Nat.eqb_spec j k); auto. Qed.
Lemma after_k s k p' : q_tx (m_cl (after s k p') k) = p_tx p'. Proof. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma after_j s k p' j : j <> k -> m_cl (after s k p') j = m_cl s j. Proof. intros N. cbn. now destruct (Nat.eqb_spec j k). Qed.
(** Where the step does nothing to a connection, that stands as it did. *)
Lemma stands_still s k p' c a : Alone s k p' -> nth_error (p_cs p') c = nth_error (m_cs s) c -> (tx_on (p_tx p') = Some c <-> tx_on (q_tx (m_cl s k)) = Some c) -> (tx_on (q_tx (m_cl s k)) = Some c -> no_of (p_tx p') = no_of (q_tx (m_cl s k))) ->
  Stands s c a -> Stands (after s k p') c a.
Proof.
  intros Al E T N. destruct a as [| |j i|]; cbn [Stands]; change (m_cs (after s k p')) with (p_cs p'); rewrite ?E; auto.
  - intros (A & B). split; [exact A|]. intros j X. apply tx_is in X as [(-> & X)|(_ & X)]; [apply T in X|]; exact (B _ X).
  - intros (A & B & C). split; [exact A|]. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite after_k; split; [now apply T|rewrite N; assumption]|rewrite after_j by exact Nj; auto].
  - intros (A & B). split; [exact A|]. intros j X. apply tx_is in X as [(-> & X)|(_ & X)]; [apply T in X|]; exact (B _ X).
Qed.
Lemma idled_len cs cs' t c : idled cs cs' t c = true -> c <? length cs = true.
Proof. unfold idled, open_at. destruct (nth_error cs c) eqn:E; [|discriminate]. intros _. apply Nat.ltb_lt, nth_error_Some. congruence. Qed.
Lemma deals_book c a k p p' : book c a (deals k p p') = match book c a (lent k p p') with Some b => if idled (p_cs p) (p_cs p') (p_tx p) c then match b with Free => Some Gone | _ => None end else Some b | None => None end.
Proof.
  unfold deals. rewrite book_app. destruct (book c a (lent k p p')) as [b|]; [|reflexivity]. rewrite book_idles. destruct (idled _ _ _ c) eqn:I; [rewrite (idled_len _ _ _ _ I)|rewrite andb_false_r]; reflexivity.
Qed.
Lemma idled_same cs cs' t c : nth_error cs' c = nth_error cs c -> idled cs cs' t c = false.
Proof. intros E. unfold idled, open_at. rewrite E. destruct (nth_error cs c) as [u|]; [destruct (u_open u); reflexivity|reflexivity]. Qed.
Lemma idled_held cs cs' t c : tx_on t = Some c -> idled cs cs' t c = false.
Proof. intros E. unfold idled. rewrite (proj2 (holds_is t c) E). apply andb_false_r. Qed.
Lemma book_deal s k p' c a : Single s -> Dealt (as_one s k) p' -> Alone s k p' -> Stands s c a -> exists b, book c a (deals k (as_one s k) p') = Some b /\ Stands (after s k p') c b.
Proof.
  intros R S Al A. rewrite deals_book. pose proof R as One. destruct S as [D|[D|[D|D]]].
  - (* no loan begins or ends *) destruct D as (T & N & D). assert (Ln : lent k (as_one s k) p' = []) by exact (lent_same _ _ _ T). rewrite Ln. cbn [book]. cbn [as_one p_tx p_cs] in *.
    assert (Tc : tx_on (p_tx p') = Some c <-> tx_on (q_tx (m_cl s k)) = Some c) by (rewrite T; reflexivity). assert (Nc : tx_on (q_tx (m_cl s k)) = Some c -> no_of (p_tx p') = no_of (q_tx (m_cl s k))) by (intros X; apply N; congruence).
    destruct D as [D|(c0 & u & v & T0 & [G1 G2 G3 _])]; [rewrite idled_same by (now rewrite D); exists a; split; [reflexivity|]; apply stands_still; auto; now rewrite D|]. cbn [as_one p_cs] in *.
    destruct (Nat.eq_dec c c0) as [->|Nq]; [|rewrite idled_same by exact (G3 _ Nq); exists a; split; [reflexivity|]; apply stands_still; auto]. rewrite idled_held by exact T0. exists a. split; [reflexivity|].
    assert (a = Lent k (no_of (q_tx (m_cl s k)))) as -> by (apply (stands_one s c0 _ _ R A); cbn; eauto). cbn. rewrite Nat.eqb_refl. cbn. split; [eauto|]. split; [congruence|]. apply N. congruence.
  - (* lent *) destruct D as (c0 & v & T0 & _ & T1 & N & E1 & Ov & El & _ & Was). cbn [as_one p_tx p_cs] in *. unfold lent. cbn [as_one p_tx p_cs]. rewrite T0, T1. cbn [book next].
    destruct (Nat.eq_dec c c0) as [->|Nq].
    + rewrite Nat.eqb_refl. assert (Nob : forall j, tx_on (q_tx (m_cl s j)) <> Some c0).
      { intros j X. destruct (Nat.eq_dec j k) as [->|Nj]; [congruence|]. exact (proj2 (Al _ _ Nj X) T1). }
      assert (B : a = New \/ a = Free) by (destruct Was as [W|(u & W1 & W2 & W3)]; [left|right]; apply (stands_one s c0 _ _ R A); cbn; eauto 6).
      assert (I : idled (m_cs s) (p_cs p') (q_tx (m_cl s k)) c0 = false).
      { unfold idled, open_at. rewrite E1. destruct Was as [->|_]; [reflexivity|].
        rewrite Ov. cbn. rewrite andb_false_r. reflexivity. }
      rewrite I. exists (Lent k (no_of (p_tx p'))). split; [destruct B as [-> | ->]; reflexivity|]. cbn. rewrite Nat.eqb_refl. cbn. eauto.
    + destruct (Nat.eqb_spec c0 c) as [->|_]; [congruence|]. rewrite idled_same by exact (El _ Nq). exists a. split; [reflexivity|]. apply stands_still; auto; first [split; congruence|congruence].
  - (* the end of a loan *) destruct D as (c0 & u & v & T0 & T1 & [G1 G2 G3 _] & O). cbn [as_one p_tx p_cs] in *. unfold lent. cbn [as_one p_tx p_cs]. rewrite T0, T1. unfold open_at. rewrite G2. cbn [book].
    destruct (Nat.eq_dec c c0) as [->|Nq].
    + rewrite idled_held by exact T0. assert (a = Lent k (no_of (q_tx (m_cl s k)))) as -> by (apply (stands_one s c0 _ _ R A); cbn; eauto).
      assert (Nob : forall j, tx_on (q_tx (m_cl (after s k p') j)) <> Some c0) by (intros j X; apply tx_is in X as [(-> & X)|(Nj & X)]; [congruence|exact (Nj (One _ _ _ X T0))]).
      destruct (u_open v) eqn:Ov; cbn [next]; rewrite !Nat.eqb_refl; cbn [andb]; eexists; (split; [reflexivity|]); cbn [Stands after m_cs]; (split; [|exact Nob]); [destruct O as [O|O]; [congruence|eauto]|eauto].
    + assert (Nx : next c a (if u_open v then Backs c0 k (no_of (q_tx (m_cl s k))) else Shuts c0 k (no_of (q_tx (m_cl s k)))) = Some a) by (destruct (u_open v); cbn; destruct (Nat.eqb_spec c0 c); congruence). rewrite Nx.
      rewrite idled_same by exact (G3 _ Nq). exists a. split; [reflexivity|]. apply stands_still; auto; first [split; congruence|congruence].
  - (* closed while no one has it *) destruct D as (c0 & u & T0 & T1 & _ & [G1 G2 G3 _]). cbn [as_one p_tx p_cs] in *. assert (Ln : lent k (as_one s k) p' = []) by (apply lent_same; cbn [as_one p_tx]; now rewrite T1). rewrite Ln. cbn [book].
    destruct (Nat.eq_dec c c0) as [->|Nq]; [|rewrite idled_same by exact (G3 _ Nq); exists a; split; [reflexivity|]; apply stands_still; auto; rewrite T1; tauto].
    destruct (u_open u) eqn:Ou.
    + assert (I : idled (m_cs s) (p_cs p') (q_tx (m_cl s k)) c0 = true) by (unfold idled, open_at; rewrite G1, G2, Ou, (proj2 (holds_not _ _) T0); reflexivity). rewrite I.
      assert (Nob : forall j, tx_on (q_tx (m_cl s j)) <> Some c0).
      { intros j X. destruct (Nat.eq_dec j k) as [->|Nj]; [contradiction|]. destruct (Al _ _ Nj X) as (Q & _). rewrite G1, G2 in Q. assert (closed u = u) as Q' by congruence. apply (f_equal u_open) in Q'. cbn in Q'. congruence. }
      destruct a as [| |j i|]; cbn [Stands] in A.
      * congruence.
      * exists Gone. split; [reflexivity|]. cbn [Stands after m_cs]. split; [eauto|]. intros j X. apply tx_is in X as [(-> & X)|(_ & X)]; [rewrite T1 in X|]; exact (Nob _ X).
      * destruct A as (_ & A & _). destruct (Nob _ A).
      * destruct A as ((u1 & A & B) & _). congruence.
    + assert (Q : closed u = u) by (destruct u; cbn in *; now subst). rewrite Q in G2. rewrite idled_same by congruence. exists a. split; [reflexivity|]. apply stands_still; auto; first [congruence|rewrite T1; tauto].
Qed.
Lemma book_step s k p' c a : mrun cd host s -> Pstep (as_one s k) p' -> Alone s k p' -> Stands s c a -> exists b, book c a (deals k (as_one s k) p') = Some b /\ Stands (after s k p') c b.
Proof. intros R S. exact (book_deal _ _ _ _ _ (run_single _ R) (pstep_deal _ _ S)). Qed.
(** The entries of each connection are in order, and say how it stands. *)
Theorem book_right s L c : lrun s L -> exists a, book c New L = Some a /\ Stands s c a.
Proof.
  intros R. induction R as [|s L k p' R (a & B & A) S Al]; [exists New; split; [reflexivity|]; destruct c; reflexivity|]. destruct (book_step _ _ _ _ _ (lrun_run _ _ R) S Al A) as (b & B' & A'). exists b. split; [|exact A']. now rewrite book_app, B.
Qed.

(** ** The loans are the requests *)
Lemma asked_nos cs c : asked_on cs c = length (nos cs c). Proof. unfold asked_on, nos. destruct (nth_error cs c); [now rewrite length_map|reflexivity]. Qed.
Lemma nos_same cs cs' c : nth_error cs' c = nth_error cs c -> nos cs' c = nos cs c. Proof. unfold nos. now intros ->. Qed.
Lemma nos_goes p p' c0 u v c : Goes p p' c0 u v -> nos (p_cs p') c = nos (p_cs p) c.
Proof. intros [G1 G2 G3 G4]. destruct (Nat.eq_dec c c0) as [->|N]; [unfold nos; now rewrite G1, G2, G4|exact (nos_same _ _ _ (G3 _ N))]. Qed.
Lemma combine_snoc {A B : Type} (l : list A) (m : list B) x y : length l = length m -> combine (l ++ [x]) (m ++ [y]) = combine l m ++ [(x, y)].
Proof. revert m. induction l as [|a l IH]; intros [|b m] E; try discriminate E; [reflexivity|]. cbn in *. now rewrite IH by congruence. Qed.
Lemma deal_loans k p p' c : Dealt p p' -> nos (p_cs p') c = nos (p_cs p) c ++ map snd (loans c (deals k p p')) /\ map fst (loans c (deals k p p')) = repeat k (length (loans c (deals k p p'))) /\ length (loans c (deals k p p')) <= 1.
Proof.
  intros S. assert (E : loans c (deals k p p') = loans c (lent k p p')) by (unfold deals; rewrite loans_app, loans_idles, app_nil_r; reflexivity). rewrite E. clear E.
  assert (Z : loans c (lent k p p') = [] -> nos (p_cs p') c = nos (p_cs p) c -> nos (p_cs p') c = nos (p_cs p) c ++ map snd (loans c (lent k p p')) /\ map fst (loans c (lent k p p')) = repeat k (length (loans c (lent k p p'))) /\ length (loans c (lent k p p')) <= 1).
  { intros -> ->. cbn. rewrite app_nil_r. auto. }
  destruct S as [D|[D|[D|D]]].
  - destruct D as (T & _ & D). apply Z; [rewrite (lent_same _ _ _ T); reflexivity|]. destruct D as [->|(c0 & u & v & _ & G)]; [reflexivity|exact (nos_goes _ _ _ _ _ _ G)].
  - destruct D as (c0 & v & T0 & _ & T1 & N & _ & _ & El & Nn & _). assert (Q : lent k p p' = [Takes c0 k (no_of (p_tx p'))]) by (unfold lent; now rewrite T0, T1). rewrite Q in *. cbn [loans flat_map loan_of] in *. destruct (Nat.eqb_spec c0 c) as [<-|Ne]; [cbn; rewrite Nn, N; auto|]. apply Z; [reflexivity|]. apply nos_same, El. auto.
  - destruct D as (c0 & u & v & T0 & T1 & G & _). apply Z; [unfold lent; rewrite T0, T1; destruct (open_at _ _); reflexivity|exact (nos_goes _ _ _ _ _ _ G)].
  - destruct D as (c0 & u & _ & T1 & _ & G). apply Z; [rewrite lent_same by (now rewrite T1); reflexivity|exact (nos_goes _ _ _ _ _ _ G)].
Qed.
Lemma lent_loans k p p' c : Pstep p p' -> nos (p_cs p') c = nos (p_cs p) c ++ map snd (loans c (deals k p p')) /\ map fst (loans c (deals k p p')) = repeat k (length (loans c (deals k p p'))) /\ length (loans c (deals k p p')) <= 1.
Proof. intros S. exact (deal_loans _ _ _ _ (pstep_deal _ _ S)). Qed.
(** Request [j] on [c] was sent for the client, and is the request of it, that
    [c] was lent to for the time [j].  What [PoolView] notes beside the state
    is what the loans say. *)
Theorem loans_requests s L c : lrun s L -> loans c L = combine (m_who s c) (nos (m_cs s) c).
Proof.
  intros R. induction R as [|s L k p' R IH S Al]; [destruct c; reflexivity|]. destruct (lent_loans k _ _ c S) as (N & F & Le). cbn [as_one p_cs] in N. rewrite loans_app, IH. cbn [after m_who m_cs]. rewrite !asked_nos, N.
  pose proof (po_who _ _ (pool_all _ _ _ (lrun_run _ _ R)) c) as Lw. rewrite asked_nos in Lw. destruct (loans c (deals k (as_one s k) p')) as [|[k0 i] [|? ?]]; cbn in F, Le |- *; [|injection F as ->|lia].
  - rewrite !app_nil_r, Nat.sub_diag. cbn. now rewrite app_nil_r.
  - rewrite length_app. cbn. replace (length (nos (m_cs s) c) + 1 - length (nos (m_cs s) c)) with 1 by lia. cbn. symmetry. now apply combine_snoc.
Qed.
Lemma combine_nth {A B : Type} (l : list A) (m : list B) j : nth_error (combine l m) j = match nth_error l j, nth_error m j with Some x, Some y => Some (x, y) | _, _ => None end.
Proof. revert m j. induction l as [|a l IH]; intros [|b m] [|j]; cbn; try reflexivity; [now destruct (nth_error l j)|apply IH]. Qed.
Corollary loan_request s L c j k i : lrun s L -> nth_error (loans c L) j = Some (k, i) <-> nth_error (m_who s c) j = Some k /\ exists w a, nth_error (m_cs s) c = Some w /\ nth_error (u_att w) j = Some a /\ a_no a = i.
Proof.
  intros R. rewrite (loans_requests _ _ _ R), combine_nth. unfold nos. split.
  - destruct (nth_error (m_who s c) j) as [k'|]; [|discriminate]. destruct (nth_error (m_cs s) c) as [w|]; [|destruct j; discriminate]. rewrite nth_error_map. destruct (nth_error (u_att w) j) as [a|] eqn:E; [|discriminate]. intros [= <- <-]. eauto 7.
  - intros (-> & w & a & -> & E & <-). now rewrite nth_error_map, E.
Qed.
(** Two executions with the same loans sent the requests for the same. *)
Corollary loans_decide s L s' L' c : lrun s L -> lrun s' L' -> loans c L = loans c L' -> m_who s c = m_who s' c /\ nos (m_cs s) c = nos (m_cs s') c.
Proof.
  intros R R' E. rewrite (loans_requests _ _ _ R), (loans_requests _ _ _ R') in E.
  assert (Le : forall s L, lrun s L -> length (m_who s c) = length (nos (m_cs s) c)) by (intros s0 L0 R0; rewrite <- asked_nos; exact (po_who _ _ (pool_all _ _ _ (lrun_run _ _ R0)) c)).
  assert (X := f_equal (@split _ _) E). rewrite !combine_split in X by (eapply Le; eassumption). injection X as -> ->. auto.
Qed.
(** The response from which a client is answered was read for the loan that it
    had for that request. *)
Corollary loan_response s L k i c m : lrun s L -> In (i, Some (c, m)) (q_src (m_cl s k)) -> exists w r e, nth_error (m_cs s) c = Some w /\ nth_error (u_rd w) m = Some r /\ nth_error (s_resp (q_n (m_cl s k))) i = Some e /\ nth_error (loans c L) (r_for r) = Some (k, e_no e).
Proof.
  intros R I. destruct (pool_source _ _ _ _ _ _ _ (lrun_run _ _ R) I) as (w & r & a & e & W & Rm & _ & At & Wh & E & No & _). exists w, r, e. repeat (split; [assumption|]). apply (loan_request _ _ _ _ _ _ R). split; [exact Wh|]. eauto.
Qed.

(** ** A client and a connection each have a life of their own *)
(** What goes on between a client and nginx, up to its close, leaves the pool
    as it is; and that step may be taken. *)
Theorem side_apart s k n' : mrun cd host s -> side cd (q_n (m_cl s k)) n' -> let s' := after s k (P n' (m_cs s) (q_tx (m_cl s k)) (q_src (m_cl s k))) in mrun cd host s' /\ m_cs s' = m_cs s /\ forall c, m_who s' c = m_who s c.
Proof.
  intros R S. cbv zeta. split; [|split; [reflexivity|intros c; cbn; rewrite Nat.sub_diag; apply app_nil_r]]. refine (MRS _ _ _ _ _ R (PSide _ _ _ _ _ _ _ S) _). intros j c N T. cbn [p_cs p_tx]. split; [reflexivity|]. intros T'. exact (N (po_one _ _ (pool_all _ _ _ R) _ _ _ T T')).
Qed.
(** A connection that no one has may be closed at any time, and no client is
    changed. *)
Theorem idle_apart s k c u : mrun cd host s -> nth_error (m_cs s) c = Some u -> (forall j, tx_on (q_tx (m_cl s j)) <> Some c) ->
  let s' := after s k (P (q_n (m_cl s k)) (setn c (closed u) (m_cs s)) (q_tx (m_cl s k)) (q_src (m_cl s k))) in mrun cd host s' /\ open_at (m_cs s') c = false /\ forall j, m_cl s' j = m_cl s j.
Proof.
  intros R E Nob. cbv zeta. split; [|split].
  - refine (MRS _ _ _ _ _ R (PIdle _ _ _ _ _ _ _ _ (Nob k) E) _). intros j c' N T. cbn [p_cs p_tx]. split; [apply setn_off; intros ->; exact (Nob _ T)|]. intros T'. exact (N (po_one _ _ (pool_all _ _ _ R) _ _ _ T T')).
  - cbn [after m_cs p_cs]. unfold open_at. now rewrite (setn_at _ _ _ _ E).
  - intros j. cbn. destruct (Nat.eqb_spec j k) as [->|_]; [now destruct (m_cl s k)|reflexivity].
Qed.

(** ** One client *)
Theorem only_one (h : nat -> mst) M : h 0 = m0 -> (forall n, n < M -> exists p', Pstep (as_one (h n) 0) p' /\ h (S n) = after (h n) 0 p') -> prun cd host (as_one (h M) 0).
Proof.
  intros I St. induction M as [|M IH]; [rewrite I; constructor|]. destruct (St M (Nat.lt_succ_diag_r M)) as (p' & S & E). assert (Q : as_one (h (Datatypes.S M)) 0 = p') by (rewrite E; now destruct p'). rewrite Q. exact (PRS _ _ _ _ (IH (fun n L => St n (Nat.lt_lt_succ_r _ _ L))) S).
Qed.
End PROXY.
