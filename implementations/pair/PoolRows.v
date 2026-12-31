(** * IV1407 (file PoolRows): how far the responses on a shared connection
      were read

    [XO.Rows] says it of a proxy with one client.  Here it is said of the
    pool, by the steps themselves: whichever clients had the connection, a
    response that was not read to its end is the last one, and then either the
    client that has the connection is in it, or the connection is closed and
    nobody has it.  Nothing is said of what is read there.

    - [step_rows], [step_lost]: one step of one client;
    - [pool_rows] (IV1407): all states of the pool.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts.
From IVPair Require Import PoolView PoolPick.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition Unended (u : uconn) : Prop := exists i r, nth_error (u_rd u) i = Some r /\ r_end r = None.
Record Rows_ok (u : uconn) : Prop := mkRowsOk {
  rk_last : forall i r, nth_error (u_rd u) i = Some r -> r_end r = None -> S i = length (u_rd u);
  rk_end : forall i r e, nth_error (u_rd u) i = Some r -> r_end r = Some e -> e <= u_used u }.
(** The transaction is in a body on connection [c]. *)
Definition In_body (c : nat) (t : option tx) : Prop := exists x f d cl, t = Some x /\ t_ph x = TBody c f d cl.
Definition Stands (c : nat) (t : option tx) (u : uconn) : Prop := Rows_ok u /\ (Unended u -> In_body c t \/ (tx_on t <> Some c /\ u_open u = false)).
Lemma rows_same u u' : u_rd u' = u_rd u -> u_used u <= u_used u' -> Rows_ok u -> Rows_ok u'.
Proof. intros E L [A B]. split; rewrite E; [exact A|]. intros i r e N Q. pose proof (B _ _ _ N Q). lia. Qed.
Lemma rows_none u : u_rd u = [] -> Rows_ok u /\ ~ Unended u.
Proof. intros E. split; [split; rewrite E; intros [|i] r; discriminate|intros (i & r & N & _); rewrite E in N; destruct i; discriminate N]. Qed.
Lemma ended_add u r m : Rows_ok u -> ~ Unended u -> (forall e, r_end r = Some e -> e <= u_used u + m) -> Rows_ok (reads u m (u_rd u ++ [r])) /\ (r_end r <> None -> ~ Unended (reads u m (u_rd u ++ [r]))).
Proof.
  intros [A B] N H. assert (Q : forall i x, nth_error (u_rd u ++ [r]) i = Some x -> (nth_error (u_rd u) i = Some x /\ r_end x <> None) \/ (i = length (u_rd u) /\ x = r)).
  { intros i x E. destruct (Nat.lt_ge_cases i (length (u_rd u))) as [L|L]; [rewrite nth_error_app1 in E by exact L; left; split; [exact E|intros Z; apply N; exists i, x; auto]|]. rewrite nth_error_app2 in E by exact L. destruct (i - _) as [|z] eqn:D; [injection E as <-; right; split; [lia|reflexivity]|destruct z; discriminate E]. }
  split; [split; cbn [reads u_rd u_used]|].
  - intros i x E Z. destruct (Q _ _ E) as [(_ & Y)|(-> & _)]; [contradiction|]. rewrite length_app. cbn. lia.
  - intros i x e E Z. destruct (Q _ _ E) as [(E0 & _)|(_ & ->)]; [pose proof (B _ _ _ E0 Z); lia|exact (H _ Z)].
  - intros Z (i & x & E & Y). cbn [reads u_rd] in E. destruct (Q _ _ E) as [(_ & W)|(_ & ->)]; contradiction.
Qed.
Lemma ended_fin u m : Rows_ok u -> Rows_ok (reads u m (fin_at (u_rd u) (u_used u + m))) /\ ~ Unended (reads u m (fin_at (u_rd u) (u_used u + m))).
Proof.
  intros [A B]. unfold Unended. cbn [reads u_rd u_used]. destruct (last_split (u_rd u)) as [Z|(l & r & Z)]; [rewrite Z; cbn; split; [split; cbn; intros [|i] x; discriminate|intros ([|i] & x & Q & _); discriminate Q]|].
  rewrite Z, fin_snoc in *. set (r' := Rd _ _ _ _).
  assert (Q : forall i x, nth_error (l ++ [r']) i = Some x -> exists e, r_end x = Some e /\ e <= u_used u + m).
  { intros i x E. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
    - rewrite nth_error_app1 in E by exact L. assert (E0 : nth_error (l ++ [r]) i = Some x) by (rewrite nth_error_app1 by exact L; exact E). destruct (r_end x) as [e|] eqn:Ex; [exists e; split; [reflexivity|]; pose proof (B _ _ _ E0 Ex); lia|]. pose proof (A _ _ E0 Ex) as W. rewrite length_app in W. cbn in W. lia.
    - rewrite nth_error_app2 in E by exact L. destruct (i - _) as [|z]; [|destruct z; discriminate E]. injection E as <-. unfold r'. cbn [r_end]. destruct (r_end r) as [e|] eqn:Er; eexists; (split; [reflexivity|]); [|lia].
      assert (E0 : nth_error (l ++ [r]) (length l) = Some r) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). pose proof (B _ _ _ E0 Er). lia. }
  split; [split; cbn [reads u_rd u_used]|]; [intros i x E W|intros i x e E W|intros (i & x & E & W)]; destruct (Q _ _ E) as (e' & E' & L'); congruence.
Qed.

Section POOL.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Section STEP.
Variables (c : nat) (p p' : pst).
Hypotheses (S : Pstep p p') (St : forall u, nth_error (p_cs p) c = Some u -> Stands c (p_tx p) u).
Lemma carry t t' u : Stands c t u -> (In_body c t -> In_body c t' \/ (tx_on t' <> Some c /\ u_open u = false)) -> (tx_on t <> Some c -> u_open u = false -> tx_on t' <> Some c) -> Stands c t' u.
Proof. intros (A & B) H1 H2. split; [exact A|]. intros U. destruct (B U) as [I|(N & O)]; [exact (H1 I)|right; auto]. Qed.
Lemma none_left t u : Stands c t u -> tx_on t = Some c -> ~ In_body c t -> ~ Unended u.
Proof. intros (_ & B) O N U. destruct (B U) as [I|(Q & _)]; [exact (N I)|exact (Q O)]. Qed.
Lemma none_open t u : Stands c t u -> u_open u = true -> ~ In_body c t -> ~ Unended u.
Proof. intros (_ & B) O N U. destruct (B U) as [I|(_ & Q)]; [exact (N I)|congruence]. Qed.
Lemma whole_ok t u u' : Stands c t u -> ~ Unended u -> u_rd u' = u_rd u -> u_used u <= u_used u' -> forall t', Stands c t' u'.
Proof. intros (A & _) N E L t'. split; [exact (rows_same _ _ E L A)|]. intros (i & r & Q & Z). destruct N. exists i, r. now rewrite <- E. Qed.
Lemma same_ok t t' u u' : Stands c t u -> u_rd u' = u_rd u -> u_used u <= u_used u' -> (In_body c t -> In_body c t' \/ (tx_on t' <> Some c /\ u_open u' = false)) -> (tx_on t <> Some c -> u_open u = false -> tx_on t' <> Some c /\ u_open u' = false) -> Stands c t' u'.
Proof. intros (A & B) E L H1 H2. split; [exact (rows_same _ _ E L A)|]. intros (i & r & Q & Z). destruct B as [I|(N & O)]; [exists i, r; now rewrite <- E|exact (H1 I)|right; auto]. Qed.
Ltac nob := let H := fresh in intros (? & ? & ? & ? & H & ?); cbn in *; try discriminate H; try (injection H as <-; cbn in *; congruence).
Theorem step_rows : forall u', nth_error (p_cs p') c = Some u' -> Stands c (p_tx p') u'.
Proof.
  intros u' E'. destruct S; cbn [p_n p_cs p_tx p_src] in *;
    try (match type of E' with nth_error (setn ?k ?v _) _ = _ => destruct (Nat.eq_dec c k) as [Ck|Nk]; [subst k; match goal with Q : nth_error _ c = Some _ |- _ => rewrite (setn_at _ _ _ _ Q) in E'; injection E' as <-; specialize (St _ Q) end|rewrite setn_off in E' by exact Nk; specialize (St _ E')] end);
    try (match type of E' with nth_error ?z _ = _ => specialize (St _ E') end).
  all: try exact St.
  all: try (apply (carry _ _ _ St); [solve [nob]|cbn; congruence]).
  - destruct (Nat.lt_ge_cases c (length cs)) as [L|L]; [rewrite nth_error_app1 in E' by exact L; apply (carry _ _ _ (St _ E')); [nob|cbn; intros _ _ Q; injection Q; lia]|].
    rewrite nth_error_app2 in E' by exact L. destruct (c - length cs) as [|z]; [|destruct z; discriminate E']. injection E' as <-. destruct (rows_none (asks uc0 no x) eq_refl) as (A & N). split; [exact A|]. intros U. destruct (N U).
  - refine (whole_ok _ _ (asks u no x) St (none_open _ _ St H0 _) eq_refl (le_n _) _). nob.
  - apply (same_ok _ _ _ _ St); [reflexivity|apply le_n| |]; [intros I; left|cbn in *; intros N; destruct (N H)]. destruct I as (x0 & f & d & cl & [= <-] & Q). do 4 eexists. split; [reflexivity|exact Q].
  - apply (carry _ _ _ St); [|auto]. intros I. left. destruct I as (x0 & f & d & cl & [= <-] & Q). do 4 eexists. split; [reflexivity|exact Q].
  - apply (same_ok _ _ _ _ St); [reflexivity|apply le_n| |]; [auto|intros N; destruct (N H)].
  - assert (Nu : ~ Unended u) by (apply (none_left _ _ St); [reflexivity|nob]). destruct (ended_add u (Rd (u_used u) (Some (u_used u + uh_len h)) false (pred (length (u_att u)))) (uh_len h) (proj1 St) Nu) as (A & B); [cbn; intros e [= <-]; lia|]. split; [exact A|]. intros U. destruct (B ltac:(discriminate) U).
  - assert (Nu : ~ Unended u) by (apply (none_left _ _ St); [reflexivity|nob]). destruct (ended_add u (Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))) (uh_len h) (proj1 St) Nu) as (A & B); [cbn; destruct (over f); [intros e [= <-]; lia|discriminate]|]. split; [exact A|]. intros U.
    destruct (over f); [destruct (B ltac:(discriminate) U)|left]. do 4 eexists. split; reflexivity.
  - apply (carry _ _ _ St); [nob|cbn; destruct (over f); cbn; auto].
  - destruct (over f') eqn:O; [destruct (ended_fin u m (proj1 St)) as (A & B); split; [exact A|intros U; destruct (B U)]|]. apply (same_ok _ _ _ _ St); [reflexivity|cbn; lia| |cbn; intros N; destruct (N eq_refl)]. intros _. left. do 4 eexists. split; reflexivity.
  - apply (carry _ _ _ St); [nob|cbn; destruct (over f'); cbn; auto].
  - destruct (ended_fin u 0 (proj1 St)) as (A & B). rewrite Nat.add_0_r in A, B. split; [refine (rows_same _ _ _ _ A); [reflexivity|apply le_n]|intros U; destruct (B U)].
  - apply (same_ok _ _ _ _ St); [reflexivity|apply le_n| |]; intros; [right|]; (split; [discriminate|reflexivity]).
  - refine (whole_ok _ _ (emptied u) St (none_left _ _ St eq_refl _) eq_refl _ _); [nob|cbn; lia].
  - refine (whole_ok _ _ (closed u) St (none_left _ _ St eq_refl _) eq_refl (le_n _) _). nob.
  - apply (same_ok _ _ _ _ St); [reflexivity|apply le_n| |]; intros; [auto|split; [assumption|reflexivity]].
  - refine (whole_ok _ _ (closed u) St (none_left _ _ St eq_refl _) eq_refl (le_n _) _). nob.
  - refine (whole_ok _ _ (closed u) St (none_left _ _ St eq_refl _) eq_refl (le_n _) _). nob.
  - apply (carry _ _ _ St); [|discriminate]. intros (x0 & f & d & cl & [= <-] & Q). right. split; [discriminate|]. match goal with H : forall k, _ -> exists u, _ |- _ => destruct (H c) as (v & Ev & Cv); [cbn; now rewrite Q|congruence] end.
  - apply (same_ok _ _ _ _ St); [reflexivity|apply le_n| |]; intros; [auto|split; [assumption|reflexivity]].
Qed.
(** If a response is left unended, that step reads nothing of it. *)
Theorem step_lost u' : nth_error (p_cs p') c = Some u' -> tx_on (p_tx p') <> Some c -> Unended u' -> exists u, nth_error (p_cs p) c = Some u /\ u_rd u' = u_rd u /\ u_used u' = u_used u.
Proof.
  intros E' N' U. destruct S; cbn [p_n p_cs p_tx p_src] in *;
    try (match type of E' with nth_error (setn ?k ?v _) _ = _ => destruct (Nat.eq_dec c k) as [Ck|Nk]; [subst k; match goal with Q : nth_error _ c = Some _ |- _ => rewrite (setn_at _ _ _ _ Q) in E'; injection E' as <-; specialize (St _ Q) end|rewrite setn_off in E' by exact Nk] end);
    try (eexists; split; [eassumption|split; reflexivity]).
  all: try (cbn in N'; destruct (N' eq_refl)).
  all: try (cbn in N'; match goal with H : context [over ?f] |- _ => destruct (over f); destruct (N' eq_refl) end).
  - destruct (Nat.lt_ge_cases c (length cs)) as [L|L]; [rewrite nth_error_app1 in E' by exact L; eauto|]. rewrite nth_error_app2 in E' by exact L. destruct (c - length cs) as [|z] eqn:D; [|destruct z; discriminate E']. exfalso. apply N'. cbn. f_equal. lia.
  - exfalso. destruct (ended_fin u 0 (proj1 St)) as (_ & B). rewrite Nat.add_0_r in B. exact (B U).
  - exfalso. refine (none_left _ _ St eq_refl _ U). nob.
Qed.
End STEP.
Lemma body_on c t : In_body c t -> tx_on t = Some c. Proof. intros (x & f & d & cl & -> & Q). cbn. now rewrite Q. Qed.
Definition Pool_stands (s : mst) (c : nat) (u : uconn) : Prop := Rows_ok u /\ (Unended u -> (exists k, In_body c (q_tx (m_cl s k))) \/ ((forall k, tx_on (q_tx (m_cl s k)) <> Some c) /\ u_open u = false)).
(** What one client sees of a connection that no other has. *)
Lemma stands_one s k c u : Pool_stands s c u -> (forall j, j <> k -> tx_on (q_tx (m_cl s j)) <> Some c) -> Stands c (q_tx (m_cl s k)) u.
Proof.
  intros (A & B) O. split; [exact A|]. intros U. destruct (B U) as [(j & I)|(N & Cl)]; [left|right; auto]. destruct (Nat.eq_dec j k) as [->|Ne]; [exact I|]. destruct (O _ Ne (body_on _ _ I)).
Qed.
(** Nobody else has it, if this step begins or ends with it. *)
Lemma others_off s k p' c : mrun cd host s -> Alone s k p' -> tx_on (q_tx (m_cl s k)) = Some c \/ tx_on (p_tx p') = Some c -> forall j, j <> k -> tx_on (q_tx (m_cl s j)) <> Some c.
Proof. intros R Al [O|O] j Ne Oj; [exact (Ne (po_one _ _ _ (pool_all _ _ _ R) _ _ _ Oj O))|exact (proj2 (Al _ _ Ne Oj) O)]. Qed.
(** IV1407 *)
Theorem pool_rows s : mrun cd host s -> forall c u, nth_error (m_cs s) c = Some u -> Pool_stands s c u.
Proof.
  induction 1 as [|s k p' R IH S Al]; intros c u' E'; [destruct c; discriminate E'|]. cbn [after m_cs] in E'.
  assert (Dc : (tx_on (q_tx (m_cl s k)) = Some c \/ tx_on (p_tx p') = Some c) \/ (tx_on (q_tx (m_cl s k)) <> Some c /\ tx_on (p_tx p') <> Some c)).
  { assert (D : forall o : option nat, o = Some c \/ o <> Some c) by (intros [j|]; [destruct (Nat.eq_dec j c); [left|right]; congruence|right; discriminate]). destruct (D (tx_on (q_tx (m_cl s k)))), (D (tx_on (p_tx p'))); auto. }
  assert (At : m_cl (after s k p') k = Cl (p_n p') (p_tx p') (p_src p')) by (cbn; now rewrite Nat.eqb_refl). assert (Of : forall j, j <> k -> m_cl (after s k p') j = m_cl s j) by (intros j N; cbn; destruct (Nat.eqb_spec j k); [contradiction|reflexivity]).
  destruct Dc as [Dc|(N & N')].
  - pose proof (others_off s k p' c R Al Dc) as Oth. destruct (step_rows c _ _ S (fun u E => stands_one s k c u (IH c u E) Oth) _ E') as (A & B). split; [exact A|]. intros U. destruct (B U) as [I|(N & Cl)]; [left; exists k; rewrite At; exact I|right]. split; [|exact Cl].
    intros j. destruct (Nat.eq_dec j k) as [->|Ne]; [rewrite At; exact N|rewrite (Of _ Ne); exact (Oth _ Ne)].
  - assert (Q : exists v, nth_error (m_cs s) c = Some v /\ u_rd u' = u_rd v /\ u_used u' = u_used v /\ (u_open v = false -> u_open u' = false)).
    { destruct (pick_other _ _ c _ _ S N N' _ E') as [Q|(v & Q & ->)]; cbn [as_one p_cs] in Q; [exists u'; auto|exists v; auto]. }
    destruct Q as (v & Ev & Rr & Us & Op). destruct (IH _ _ Ev) as (A & B). split; [apply (rows_same v); [exact Rr|lia|exact A]|]. intros (i & r & E & Z). rewrite Rr in E. destruct (B (ex_intro _ i (ex_intro _ r (conj E Z)))) as [(j & I)|(No & Cl)].
    + left. exists j. assert (j <> k) as Ne by (intros ->; exact (N (body_on _ _ I))). now rewrite (Of _ Ne).
    + right. split; [|auto]. intros j. destruct (Nat.eq_dec j k) as [->|Ne]; [rewrite At; exact N'|rewrite (Of _ Ne); apply No].
Qed.
End POOL.
