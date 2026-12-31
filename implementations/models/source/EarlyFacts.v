(** * DELTA-IV (B1): facts on rows of pieces, places of items, and the two histories.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma snoc_split {T} (l : list T) x a y b : l ++ [x] = a ++ y :: b -> (b = [] /\ a = l /\ y = x) \/ exists b', b = b' ++ [x] /\ l = a ++ y :: b'.
Proof.
  destruct (@exists_last _ (y :: b) ltac:(discriminate)) as (b0 & z & E). intros H. rewrite E, app_assoc in H. apply app_inj_tail in H as (H & <-).
  destruct b0 as [|w b0]; cbn in E; injection E as -> ->; [left; rewrite app_nil_r in H; auto|right; eauto].
Qed.
Lemma takes_app a b : takes (a ++ b) = takes a ++ takes b. Proof. apply flat_map_app. Qed.
Lemma emits_app a b : emits (a ++ b) = emits a ++ emits b. Proof. apply flat_map_app. Qed.
Lemma puts_app a b : puts (a ++ b) = puts a ++ puts b. Proof. apply flat_map_app. Qed.
Lemma gots_app a b : gots (a ++ b) = gots a ++ gots b. Proof. apply flat_map_app. Qed.
Lemma comes_app a b : comes (a ++ b) = comes a ++ comes b. Proof. apply flat_map_app. Qed.
Lemma claims_app a b : claims (a ++ b) = claims a ++ claims b. Proof. apply flat_map_app. Qed.
Lemma fins_app a b : fins (a ++ b) = fins a + fins b. Proof. unfold fins. rewrite filter_app, length_app. reflexivity. Qed.
Lemma in_puts p h : In p (puts h) -> exists a b, h = a ++ Put p :: b.
Proof. unfold puts. intros I. apply in_flat_map in I as (e & I & J). destruct e as [q|k|j k|]; cbn in J; try contradiction. destruct J as [->|[]]. apply in_split, I. Qed.

(** ** Rows *)
Lemma row_cut l p : row (l ++ [p]) -> row l.
Proof. intros R. inversion R as [H|g H|l0 n g g' R0 _ _ H|l0 n g' R0 H]; [destruct l; discriminate H|destruct l as [|? [|]]; try discriminate H; constructor| |]; apply app_inj_tail in H as (<- & _); exact R0. Qed.
Lemma row_front a b : row (a ++ b) -> row a.
Proof. induction b as [|p b IH] using rev_ind; [rewrite app_nil_r; auto|]. rewrite app_assoc. intros R. apply IH, (row_cut _ _ R). Qed.
(** The numbers go up, and what is before the last piece is done. *)
Lemma row_last l p : row (l ++ [p]) -> (forall q, In q l -> p_no q <= p_no p) /\ (forall n, n < p_no p -> In (Piece n Last) l) /\ (forall q, In q l -> p_no q = p_no p -> p_at q <> Last).
Proof.
  revert p. induction l as [|z l IH] using rev_ind; intros p R.
  - inversion R as [H|g H|l0 n g g' R0 _ _ H|l0 n g' R0 H]; [subst p; cbn; repeat split; intros; try contradiction; lia| |]; apply (f_equal (@length _)) in H; rewrite !length_app in H; cbn in H; lia.
  - inversion R as [H|g H|l0 n g g' R0 G _ H|l0 n g' R0 H]; [destruct l; discriminate H|apply (f_equal (@length _)) in H; rewrite !length_app in H; cbn in H; lia| |]; apply app_inj_tail in H as (H & <-); apply app_inj_tail in H as (-> & <-); destruct (IH _ R0) as (A & B & C); cbn [p_no p_at] in *.
    + repeat split.
      * intros q I. apply in_app_or in I as [I|[<-|[]]]; [exact (A _ I)|cbn; lia].
      * intros m Lt. apply in_or_app. left. auto.
      * intros q I E. apply in_app_or in I as [I|[<-|[]]]; [exact (C _ I E)|exact G].
    + repeat split.
      * intros q I. apply in_app_or in I as [I|[<-|[]]]; [specialize (A _ I); lia|cbn; lia].
      * intros m Lt. apply in_or_app. destruct (Nat.eq_dec m n) as [->|Ne]; [right; left; reflexivity|left; apply B; lia].
      * intros q I E. apply in_app_or in I as [I|[<-|[]]]; [specialize (A _ I); lia|cbn in E; lia].
Qed.
Lemma row_done l p n : row l -> In p l -> n < p_no p -> In (Piece n Last) l.
Proof. intros R I Lt. apply in_split in I as (a & b & ->). change (p :: b) with ([p] ++ b) in *. rewrite app_assoc in *. apply row_front in R. destruct (row_last _ _ R) as (_ & B & _). apply in_or_app. left. apply in_or_app. left. auto. Qed.
Lemma row_up a p b q : row (a ++ p :: b) -> In q b -> p_no p <= p_no q.
Proof. intros R I. apply in_split in I as (c & d & ->). replace (a ++ p :: c ++ q :: d) with (((a ++ p :: c) ++ [q]) ++ d) in R by (rewrite <- !app_assoc; reflexivity). apply row_front in R. destruct (row_last _ _ R) as (A & _). apply A, in_or_app. right. left. reflexivity. Qed.
Lemma row_has l p n : row l -> In p l -> n <= p_no p -> exists q, In q l /\ p_no q = n.
Proof. intros R I Le. destruct (Nat.eq_dec n (p_no p)) as [->|Ne]; [eauto|]. exists (Piece n Last). split; [apply (row_done _ p); auto; lia|reflexivity]. Qed.

(** ** Places *)
(** Each item was made for the request whose turn it is. *)
Fixpoint placed (n : nat) (l : list item) : bool :=
  match l with [] => true | i :: r => (match i_cause i with Some c => c =? n | None => false end) && placed (if is_fin (i_kind i) then S n else n) r end.
Lemma placed_app n a b : placed n (a ++ b) = placed n a && placed (n + fins (map i_kind a)) b.
Proof.
  revert n. induction a as [|i a IH]; intros n; [cbn; rewrite Nat.add_0_r; reflexivity|]. cbn [app placed map]. rewrite IH, andb_assoc. f_equal. unfold fins. cbn [filter]. destruct (is_fin (i_kind i)); cbn [length]; f_equal; lia.
Qed.
Lemma placed_snoc a i : placed 0 (a ++ [i]) = true <-> placed 0 a = true /\ i_cause i = Some (fins (map i_kind a)).
Proof. rewrite placed_app, andb_true_iff. cbn [placed]. rewrite andb_true_r. destruct (i_cause i) as [c|]; [rewrite Nat.eqb_eq|]; split; intros (A & B); split; auto; cbn in *; congruence. Qed.
Lemma placed_front n a b : placed n (a ++ b) = true -> placed n a = true. Proof. rewrite placed_app, andb_true_iff. tauto. Qed.
Lemma nth_cut {T} (l : list T) m x : nth_error l m = Some x -> exists r, l = (firstn m l ++ [x]) ++ r.
Proof. intros E. destruct (nth_error_split _ _ E) as (a & b & -> & <-). exists b. rewrite firstn_app, firstn_all, Nat.sub_diag, <- app_assoc. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma placed_nth l m i : placed 0 l = true -> nth_error l m = Some i -> i_cause i = Some (fins (firstn m (map i_kind l))).
Proof. intros P E. destruct (nth_cut _ _ _ E) as (r & H). rewrite firstn_map. rewrite H in P. apply placed_front, placed_snoc in P. apply P. Qed.
(** With each item in its place, the requests that are answered are just the first ones. *)
Lemma placed_fin l : placed 0 l = true -> forall n, In (Item (Some n) Fin) l <-> n < fins (map i_kind l).
Proof.
  induction l as [|i l IH] using rev_ind; [cbn; intros _ n; split; [contradiction|lia]|]. intros H n. apply placed_snoc in H as (P & C). rewrite map_app, fins_app, in_app_iff, (IH P). cbn [map In]. destruct i as [c k]; cbn [i_cause i_kind] in *; subst c.
  destruct k; cbn [fins filter is_fin length app]; (split; [intros [L|[E|[]]]; [lia|]; try discriminate E; injection E as <-; lia|intros L]); try (left; lia).
  destruct (Nat.eq_dec n (fins (map i_kind l))) as [->|Ne]; [right; left; reflexivity|left; lia].
Qed.
Lemma ended_app a b n : ended a n -> ended (a ++ b) n. Proof. unfold ended. rewrite emits_app, in_app_iff. auto. Qed.

(** ** The two histories *)
Lemma nth_more {T} (l m z : list T) x : l = m ++ z -> nth_error l (length m) = Some x -> exists z', l = (m ++ [x]) ++ z'.
Proof. intros -> E. rewrite nth_error_app2, Nat.sub_diag in E by lia. destruct z as [|y z]; [discriminate E|]. injection E as ->. exists z. rewrite <- app_assoc. reflexivity. Qed.
Section JOINT.
Variables (P : proxy) (S : source).
Lemma joint_said ph sh : joint P S ph sh -> (ph = [] \/ P ph) /\ (sh = [] \/ S sh). Proof. induction 1; intuition. Qed.
Ltac hist := rewrite ?puts_app, ?comes_app, ?gots_app, ?claims_app, ?takes_app, ?emits_app, ?map_app; cbn [puts comes gots claims takes emits flat_map app map]; rewrite ?app_nil_r.
(** What was taken is a front part of what was put; what came is one of what
    was given, and what is used one of what came. *)
Record Wire (ph : list pev) (sh : list sev) : Prop := mkWire {
  wi_up : exists z, puts ph = takes sh ++ z;
  wi_down : exists z, map i_kind (emits sh) = comes ph ++ z;
  wi_use : exists z, comes ph = gots ph ++ z;
  wi_len : length (claims ph) = length (gots ph) }.
Lemma joint_wire ph sh : joint P S ph sh -> Wire ph sh.
Proof.
  induction 1 as [|ph sh p _ [(a & A) (b & B) (c & C) D] _|ph sh i _ [(a & A) (b & B) (c & C) D] _ N|ph sh j k _ [(a & A) (b & B) (c & C) D] _ N|ph sh _ [(a & A) (b & B) (c & C) D] _|ph sh p _ [(a & A) (b & B) (c & C) D] _ N|ph sh i _ [(a & A) (b & B) (c & C) D] _|ph sh _ [(a & A) (b & B) (c & C) D] _]; split; hist; eauto; try (eexists; reflexivity).
  - exists (a ++ [p]). rewrite A, app_assoc. reflexivity.
  - apply (map_nth_error i_kind) in N. exact (nth_more _ _ _ _ B N).
  - exists (c ++ [i_kind i]). rewrite C, app_assoc. reflexivity.
  - exact (nth_more _ _ _ _ C N).
  - rewrite !length_app, D. reflexivity.
  - exact (nth_more _ _ _ _ A N).
  - exists (b ++ [i_kind i]). rewrite B, app_assoc. reflexivity.
Qed.
Lemma or_all ph : orderly P -> ph = [] \/ P ph -> row (puts ph). Proof. intros O [->|H]; [constructor|exact (or_row _ O _ H)]. Qed.
Lemma or_front a b : orderly P -> P (a ++ b) -> a = [] \/ P a.
Proof. intros O. induction b as [|e b IH] using rev_ind; [rewrite app_nil_r; auto|]. rewrite app_assoc. intros H. destruct (or_cut _ O _ _ H) as [E|H']; [apply app_eq_nil in E as (-> & _); auto|auto]. Qed.
Lemma put_cut ph p : orderly P -> ph = [] \/ P ph -> In p (puts ph) -> exists a b, ph = a ++ Put p :: b /\ P (a ++ [Put p]).
Proof.
  intros O [->|H] I; [destruct I|]. destruct (in_puts _ _ I) as (a & b & ->). exists a, b. split; [reflexivity|].
  change (Put p :: b) with ([Put p] ++ b) in H. rewrite app_assoc in H. destruct (or_front _ _ O H) as [E|Q]; [destruct a; discriminate E|exact Q].
Qed.
(** A piece of request n is out only when n final responses were used. *)
Lemma put_turn ph p : orderly P -> ph = [] \/ P ph -> In p (puts ph) -> p_no p <= fins (gots ph).
Proof. intros O H I. destruct (put_cut _ _ O H I) as (a & b & -> & Q). pose proof (or_turn _ O _ _ Q). rewrite gots_app, fins_app. lia. Qed.
End JOINT.
