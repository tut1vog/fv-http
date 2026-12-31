(** * DELTA-IV-C (file HcUnits): messages by their lengths, as units

    [ConnUnits] has the units of whole requests and of final responses.  A
    connection between HAProxy and nginx also has a request that is still
    being written, responses that are not final, and one that was read in
    part.  Here are the units for these, and nothing of an implementation:
    - [units ls s]: the first [s] octets of requests of lengths [ls] and of
      one more that has no end yet;
    - [items_e l]: the octets of responses [(number, final, length)].
    Where the head of a request ends is not told apart here: SD 2.1 does not
    look at it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnBook ConnUnits ConnReal.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Requests *)
Definition flat (ls : list nat) : list (nat * nat) := map (pair 0) ls.
Definition units (ls : list nat) (s : nat) : list piece := firstn s (pieces 0 (flat ls ++ [(0, S (S s))])).
Lemma flat_snd ls : map snd (flat ls) = ls. Proof. unfold flat. rewrite map_map. cbn. apply map_id. Qed.
Lemma flat_len ls : length (flat ls) = length ls. Proof. apply length_map. Qed.
Lemma flat_first i ls : map snd (firstn i (flat ls)) = firstn i ls. Proof. rewrite <- firstn_map, flat_snd. reflexivity. Qed.
Lemma units_all ls s : length (pieces 0 (flat ls ++ [(0, S (S s))])) = total ls + S (S s).
Proof. rewrite pieces_len, map_app, flat_snd, total_app. cbn. lia. Qed.
Lemma units_len ls s : length (units ls s) = s.
Proof. unfold units. rewrite length_firstn, units_all. lia. Qed.
Lemma some_flat ls z : Forall (lt 0) ls -> 0 < z -> Forall (lt 0) (map snd (flat ls ++ [(0, z)])).
Proof. intros F L. rewrite map_app, flat_snd. apply Forall_app. split; [exact F|]. repeat constructor. exact L. Qed.
Theorem units_row ls s : Forall (lt 0) ls -> row (units ls s).
Proof. intros F. pose proof (pieces_row _ (some_flat ls (S (S s)) F ltac:(lia))) as R. unfold units. rewrite <- (firstn_skipn s (pieces 0 (flat ls ++ [(0, S (S s))]))) in R. exact (row_front _ _ R). Qed.
Lemma seq_first t z : t <= z -> firstn t (seq 0 z) = seq 0 t.
Proof. intros L. replace z with (t + (z - t)) by lia. rewrite seq_app, firstn_app, length_seq, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all2. rewrite length_seq. lia. Qed.
Lemma first_open n z t : t < z -> firstn t (msg_p n 0 z) = map (fun _ => Piece n Headed) (seq 0 t).
Proof.
  intros L. unfold msg_p. rewrite firstn_map, seq_first by lia. apply map_ext_in. intros i I. apply in_seq in I. unfold mark. destruct (Nat.eqb_spec (S i) z); [lia|reflexivity].
Qed.
(** What is known of the first units does not depend on what follows. *)
Lemma units_same ls a b r r' t : t < a -> t < b -> firstn (total ls + t) (pieces 0 (flat ls ++ (0, a) :: r)) = firstn (total ls + t) (pieces 0 (flat ls ++ (0, b) :: r')).
Proof.
  intros La Lb. rewrite !pieces_app. assert (E : length (pieces 0 (flat ls)) = total ls) by (rewrite pieces_len, flat_snd; reflexivity). rewrite !(firstn_app (total ls + t)), E. replace (total ls + t - total ls) with t by lia. f_equal.
  cbn [pieces]. rewrite !firstn_app, !msg_p_len. replace (t - a) with 0 by lia. replace (t - b) with 0 by lia. rewrite !firstn_O, !app_nil_r, !first_open by lia. reflexivity.
Qed.
Lemma units_early ls s r : s <= total ls -> units ls s = firstn s (pieces 0 (flat ls ++ r)).
Proof. intros L. unfold units. rewrite !pieces_app, !firstn_app, pieces_len, flat_snd. replace (s - total ls) with 0 by lia. reflexivity. Qed.
Theorem units_grow ls y s s' : s <= s' -> s <= total ls \/ (match y with [] => True | u :: _ => s < total ls + u end) -> units ls s = firstn s (units (ls ++ y) s').
Proof.
  intros L C. unfold units at 2. rewrite firstn_firstn, Nat.min_l by exact L. unfold flat. rewrite map_app, <- app_assoc. fold (flat ls) (flat y). destruct (Nat.le_gt_cases s (total ls)) as [Le|Gt]; [exact (units_early _ _ _ Le)|].
  destruct C as [C|C]; [lia|]. unfold units. replace s with (total ls + (s - total ls)) at 1 3 by lia. destruct y as [|u y]; cbn [flat map app]; apply units_same; lia.
Qed.
Lemma units_more ls y s s' : s <= s' -> s <= total ls \/ (match y with [] => True | u :: _ => s < total ls + u end) -> exists x, units (ls ++ y) s' = units ls s ++ x.
Proof. intros L C. exists (skipn s (units (ls ++ y) s')). rewrite (units_grow ls y s s' L C). symmetry. apply firstn_skipn. Qed.
(** The units of request [i]. *)
Lemma units_low ls s p : In p (units ls s) -> p_no p <= length ls /\ total (firstn (p_no p) ls) < s.
Proof.
  intros I. apply In_nth_error in I as (q & N). pose proof (nth_low _ _ _ N) as Lq. rewrite units_len in Lq. unfold units in N. rewrite nth_error_firstn in N. destruct (q <? s); [|discriminate N].
  pose proof (piece_low _ _ _ (nth_error_In _ _ N)) as Lo. rewrite length_app, flat_len in Lo. cbn in Lo. split; [lia|].
  pose proof (piece_where _ _ _ _ N) as W. rewrite Nat.sub_0_r, firstn_app, flat_len in W. replace (p_no p - length ls) with 0 in W by lia. rewrite firstn_O, app_nil_r, flat_first in W. lia.
Qed.
Lemma units_there ls s i : Forall (lt 0) ls -> i <= length ls -> total (firstn i ls) < s -> exists p, In p (units ls s) /\ p_no p = i.
Proof.
  intros F Li L. assert (E : exists z, nth_error (flat ls ++ [(0, S (S s))]) i = Some (0, z) /\ 0 < z).
  { destruct (Nat.eq_dec i (length ls)) as [->|N]; [exists (S (S s)); rewrite nth_error_app2 by (rewrite flat_len; lia); rewrite flat_len, Nat.sub_diag; split; [reflexivity|lia]|].
    destruct (nth_error ls i) as [z|] eqn:Ez; [|apply nth_error_None in Ez; lia]. exists z. rewrite nth_error_app1 by (rewrite flat_len; lia). split; [unfold flat; now rewrite nth_error_map, Ez|]. rewrite Forall_forall in F. exact (F _ (nth_error_In _ _ Ez)). }
  destruct E as (z & E & Z). destruct (piece_there _ _ _ _ s E Z) as (g & I); [|exists (Piece i g); auto]. rewrite firstn_app, flat_len. replace (i - length ls) with 0 by lia. rewrite firstn_O, app_nil_r, flat_first. exact L.
Qed.
(** Request [j] begins behind those before it, if any octet of it is there. *)
Theorem units_begin g ls s j a : n_put g = units ls s -> Forall (lt 0) ls -> (begins g j a <-> j <= length ls /\ a = total (firstn j ls) /\ a < s).
Proof.
  intros E F. assert (R : row (n_put g)) by (rewrite E; now apply units_row).
  assert (B : forall j, j <= length ls -> total (firstn j ls) < s -> begins g j (total (firstn j ls))).
  { clear j a. intros j Lj L. destruct (units_there _ _ _ F Lj L) as (p & Ip & Ep). apply begins_place; [exact R|rewrite E, units_len; exact L| |].
    - rewrite E. unfold units. set (l := flat ls ++ [(0, S (S s))]). assert (Lm : lasts (firstn s (pieces 0 l)) = firstn s (cuts (map snd l))) by (unfold lasts; rewrite <- firstn_map; f_equal; apply (cuts_pieces l 0)). rewrite Lm. apply opens_first; [lia|].
      assert (Fl : Forall (lt 0) (map snd l)) by (apply some_flat; [exact F|lia]). assert (Ll : j <= length (map snd l)) by (unfold l; rewrite length_map, length_app, flat_len; lia). pose proof (cuts_open _ j Fl Ll) as O.
      replace (firstn j (map snd l)) with (firstn j ls) in O; [exact O|]. unfold l. rewrite map_app, flat_snd, firstn_app. replace (j - length ls) with 0 by lia. rewrite firstn_O. now rewrite app_nil_r.
    - destruct (nth_error (n_put g) (total (firstn j ls))) as [x|] eqn:N; [|apply nth_error_None in N; rewrite E, units_len in N; lia]. exists x. split; [reflexivity|].
      rewrite E in N. unfold units in N. rewrite nth_error_firstn in N. destruct (Nat.ltb_spec (total (firstn j ls)) s); [|lia]. assert (Z : exists z, nth_error (flat ls ++ [(0, S (S s))]) j = Some (0, z) /\ 0 < z).
      { destruct (Nat.eq_dec j (length ls)) as [->|Ne]; [exists (S (S s)); rewrite nth_error_app2 by (rewrite flat_len; lia); rewrite flat_len, Nat.sub_diag; split; [reflexivity|lia]|].
        destruct (nth_error ls j) as [z|] eqn:Ez; [|apply nth_error_None in Ez; lia]. exists z. rewrite nth_error_app1 by (rewrite flat_len; lia). split; [unfold flat; now rewrite nth_error_map, Ez|]. rewrite Forall_forall in F. exact (F _ (nth_error_In _ _ Ez)). }
      destruct Z as (z & Ez & Z). pose proof (piece_nth _ 0 _ _ _ 0 Ez Z) as Q. rewrite firstn_app, flat_len in Q. replace (j - length ls) with 0 in Q by lia. rewrite firstn_O, app_nil_r, flat_first, Nat.add_0_r in Q. rewrite Q in N. injection N as <-. reflexivity. }
  split; [|intros (Lj & -> & L); exact (B j Lj L)].
  intros (As & Nu). pose proof As as [Op La]. unfold put_marks, lasts in La. rewrite of_puts, length_map in La. destruct (nth_error (n_put g) a) as [x|] eqn:N; [|apply nth_error_None in N; lia].
  assert (Ex : p_no x = j) by (rewrite <- Nu, <- (row_number _ R _ _ N); unfold number, put_marks; now rewrite of_puts). pose proof N as I. rewrite E in I. apply nth_error_In in I. destruct (units_low _ _ _ I) as (L1 & L2). rewrite Ex in L1, L2.
  pose proof (B j L1 L2) as (As' & Nu'). split; [exact L1|]. assert (Q : a = total (firstn j ls)) by (apply (number_one (ph_of g) a _ As As'); congruence). split; [exact Q|lia].
Qed.

(** ** Responses *)
Definition rsp : Type := nat * bool * nat.
Definition r_no (e : rsp) : nat := fst (fst e). Definition r_fin (e : rsp) : bool := snd (fst e). Definition r_len (e : rsp) : nat := snd e.
Definition kind_e (f : bool) (z : nat) : list kind := if f then msg_k z else repeat Inter z.
Definition kinds_e (l : list rsp) : list kind := flat_map (fun e => kind_e (r_fin e) (r_len e)) l.
Definition items_e (l : list rsp) : list item := flat_map (fun e => map (Item (Some (r_no e))) (kind_e (r_fin e) (r_len e))) l.
Definition ends_e (l : list rsp) : nat := length (filter r_fin l).
Definition far_e (l : list rsp) (k : nat) : nat := total (map r_len (firstn k l)).
Record In_turn (l : list rsp) : Prop := mkTurn { it_no : forall k x, nth_error l k = Some x -> r_no x = ends_e (firstn k l); it_some : forall x, In x l -> 0 < r_len x }.
Lemma kind_len f z : length (kind_e f z) = z. Proof. destruct f; [apply msg_k_len|apply repeat_length]. Qed.
Lemma fins_inter z : fins (repeat Inter z) = 0. Proof. induction z as [|z IH]; [reflexivity|exact IH]. Qed.
Lemma kind_fins f z : 0 < z -> fins (kind_e f z) = if f then 1 else 0. Proof. intros L. destruct f; [now apply msg_k_fins|apply fins_inter]. Qed.
Lemma kinds_app_e a b : kinds_e (a ++ b) = kinds_e a ++ kinds_e b. Proof. apply flat_map_app. Qed.
Lemma items_app_e a b : items_e (a ++ b) = items_e a ++ items_e b. Proof. apply flat_map_app. Qed.
Lemma kinds_len_e l : length (kinds_e l) = total (map r_len l).
Proof. induction l as [|e l IH]; [reflexivity|]. unfold kinds_e in *. cbn [flat_map map]. rewrite length_app, kind_len, IH. reflexivity. Qed.
Lemma items_kinds_e l : map i_kind (items_e l) = kinds_e l.
Proof. induction l as [|e l IH]; [reflexivity|]. unfold items_e, kinds_e in *. cbn [flat_map]. rewrite map_app, IH, map_map. cbn [i_kind]. now rewrite map_id. Qed.
Lemma items_len_e l : length (items_e l) = total (map r_len l). Proof. now rewrite <- (length_map i_kind), items_kinds_e, kinds_len_e. Qed.
Lemma ends_app a b : ends_e (a ++ b) = ends_e a + ends_e b. Proof. unfold ends_e. now rewrite filter_app, length_app. Qed.
Lemma kinds_fins_e l : (forall x, In x l -> 0 < r_len x) -> fins (kinds_e l) = ends_e l.
Proof.
  induction l as [|e l IH]; intros P; [reflexivity|]. unfold kinds_e, ends_e in *. cbn [flat_map filter]. rewrite fins_app, kind_fins by (apply P; now left). rewrite IH by (intros x I; apply P; now right). now destruct (r_fin e).
Qed.
Lemma turn_front a b : In_turn (a ++ b) -> In_turn a.
Proof.
  intros [N P]. split; [|intros x I; apply P, in_or_app; now left]. intros k x E. rewrite (N k x (nth_app _ _ _ _ E)). f_equal. rewrite firstn_app. pose proof (nth_low _ _ _ E). replace (k - length a) with 0 by lia. now rewrite firstn_O, app_nil_r.
Qed.
Lemma placed_msg n f z : 0 < z -> placed n (map (Item (Some n)) (kind_e f z)) = true.
Proof.
  destruct f; cbn [kind_e].
  - destruct z as [|z]; [lia|]. intros _. rewrite msg_k_snoc, map_app, placed_app.
    assert (Q : placed n (map (Item (Some n)) (repeat Part z)) = true /\ fins (map i_kind (map (Item (Some n)) (repeat Part z))) = 0).
    { induction z as [|z [I1 I2]]; [split; reflexivity|]. split; [|exact I2]. cbn. now rewrite Nat.eqb_refl. }
    destruct Q as [-> ->]. cbn. now rewrite Nat.add_0_r, Nat.eqb_refl.
  - intros _. induction z as [|z IH]; [reflexivity|]. cbn. now rewrite Nat.eqb_refl.
Qed.
Theorem items_placed_e l : In_turn l -> placed 0 (items_e l) = true.
Proof.
  induction l as [|e l IH] using rev_ind; [reflexivity|]. intros T. rewrite items_app_e, placed_app, (IH (turn_front _ _ T)), items_kinds_e. destruct T as [N P].
  rewrite kinds_fins_e by (intros x I; apply P, in_or_app; now left). unfold items_e at 1. cbn [flat_map]. rewrite app_nil_r. assert (E : r_no e = ends_e l).
  { rewrite (N (length l) e) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). f_equal. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r. }
  cbn [plus]. rewrite <- E, placed_msg by (apply P, in_or_app; right; now left). reflexivity.
Qed.
Lemma far_next l k e : nth_error l k = Some e -> far_e l (S k) = far_e l k + r_len e.
Proof. intros E. unfold far_e. rewrite (firstn_next _ _ _ E), map_app, total_app. cbn. lia. Qed.
Lemma far_mono l a b : a <= b -> far_e l a <= far_e l b.
Proof. intros L. unfold far_e. rewrite <- !firstn_map. now apply total_mono. Qed.
Lemma far_all l : far_e l (length l) = total (map r_len l). Proof. unfold far_e. now rewrite firstn_all. Qed.
Lemma far_more l y k : k <= length l -> far_e (l ++ y) k = far_e l k.
Proof. intros L. unfold far_e. rewrite firstn_app. replace (k - length l) with 0 by lia. now rewrite firstn_O, app_nil_r. Qed.
(** The octet [m] is of the response [k]. *)
Definition Lies (l : list rsp) (m k : nat) (e : rsp) : Prop := nth_error l k = Some e /\ far_e l k <= m < far_e l k + r_len e.
Lemma lies_there l m : m < total (map r_len l) -> exists k e, Lies l m k e.
Proof.
  intros L. destruct (total_find _ _ L) as (k & z & E & R). rewrite nth_error_map in E. destruct (nth_error l k) as [e|] eqn:Ee; [|discriminate E]. injection E as <-. exists k, e. split; [exact Ee|]. unfold far_e. rewrite <- firstn_map. exact R.
Qed.
Lemma lies_one l m k e k' e' : Lies l m k e -> Lies l m k' e' -> k = k' /\ e = e'.
Proof.
  intros [N R] [N' R']. assert (k = k') as <-.
  { destruct (Nat.lt_trichotomy k k') as [L|[L|L]]; [|exact L|].
    - pose proof (far_mono l (S k) k' L). rewrite (far_next _ _ _ N) in H. lia.
    - pose proof (far_mono l (S k') k L). rewrite (far_next _ _ _ N') in H. lia. }
  split; [reflexivity|congruence].
Qed.
Lemma lies_split l m k e : Lies l m k e -> exists a b, l = a ++ e :: b /\ length a = k /\ far_e l k = total (map r_len a).
Proof. intros [N R]. destruct (nth_error_split _ _ N) as (a & b & -> & L). exists a, b. split; [reflexivity|]. split; [exact L|]. rewrite far_more by lia. rewrite <- L, far_all. reflexivity. Qed.
Theorem lies_item l m k e : Lies l m k e -> exists i, nth_error (items_e l) m = Some i /\ i_cause i = Some (r_no e).
Proof.
  intros Li. pose proof Li as [N R]. destruct (lies_split _ _ _ _ Li) as (a & b & -> & L & Ef). rewrite items_app_e, nth_error_app2 by (rewrite items_len_e; lia). rewrite items_len_e, <- Ef. unfold items_e. cbn [flat_map]. rewrite nth_error_app1 by (rewrite length_map, kind_len; lia).
  destruct (nth_error (kind_e (r_fin e) (r_len e)) (m - far_e (a ++ e :: b) k)) as [kd|] eqn:Ek; [|apply nth_error_None in Ek; rewrite kind_len in Ek; lia]. exists (Item (Some (r_no e)) kd). rewrite nth_error_map, Ek. auto.
Qed.
Lemma kind_front f z t : t < z -> fins (firstn t (kind_e f z)) = 0.
Proof.
  intros L. destruct f; cbn [kind_e].
  - destruct z as [|z]; [lia|]. rewrite msg_k_snoc, firstn_app, repeat_length. replace (t - z) with 0 by lia. rewrite firstn_O, app_nil_r. replace z with (t + (z - t)) by lia. rewrite repeat_app, firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by (rewrite repeat_length; lia). apply fins_parts.
  - replace z with (t + (z - t)) by lia. rewrite repeat_app, firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by (rewrite repeat_length; lia). apply fins_inter.
Qed.
(** Its number is the number of the ends before it. *)
Theorem lies_fins l m k e : In_turn l -> Lies l m k e -> fins (firstn m (kinds_e l)) = r_no e.
Proof.
  intros T Li. pose proof Li as [N R]. destruct (lies_split _ _ _ _ Li) as (a & b & -> & L & Ef). rewrite (it_no _ T k e N), firstn_app. replace (k - length a) with 0 by lia. rewrite firstn_O, app_nil_r, (firstn_all2 a) by lia.
  rewrite kinds_app_e, (firstn_app m), kinds_len_e, fins_app, (firstn_all2 (kinds_e a)) by (rewrite kinds_len_e; lia). rewrite kinds_fins_e by (intros x I; apply (it_some _ T), in_or_app; now left). unfold kinds_e. cbn [flat_map]. rewrite firstn_app, kind_len, <- Ef.
  replace (m - far_e (a ++ e :: b) k - r_len e) with 0 by lia. rewrite firstn_O, app_nil_r, kind_front by lia. lia.
Qed.

(** *** What was read: some of them whole, and of the next a part *)
Definition part_k (f : bool) (z : nat) : list kind := if f then msg_k z else repeat Part z.   (* [f]: the reader has its end *)
Lemma part_len f z : length (part_k f z) = z. Proof. destruct f; [apply msg_k_len|apply repeat_length]. Qed.
Lemma part_front f z t : t < z -> firstn t (part_k f z) = repeat Part t.
Proof.
  intros L. destruct f; cbn [part_k].
  - destruct z as [|z]; [lia|]. rewrite msg_k_snoc, firstn_app, repeat_length. replace (t - z) with 0 by lia. rewrite firstn_O, app_nil_r. replace z with (t + (z - t)) by lia. rewrite repeat_app, firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all2. rewrite repeat_length. lia.
  - replace z with (t + (z - t)) by lia. rewrite repeat_app, firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all2. rewrite repeat_length. lia.
Qed.
Lemma part_all f z : part_k f z = firstn z (part_k f z). Proof. symmetry. apply firstn_all2. rewrite part_len. lia. Qed.
Definition read_k (l : list rsp) (c : option (bool * nat)) : list kind := kinds_e l ++ match c with Some (f, z) => part_k f z | None => [] end.
(** The part is of the next response of [l'], which is final. *)
Definition Part_ok (l l' : list rsp) (c : option (bool * nat)) : Prop := (exists y, l' = l ++ y) /\ forall f z, c = Some (f, z) -> 0 < z /\ exists e, nth_error l' (length l) = Some e /\ r_fin e = true /\ z <= r_len e /\ (f = true -> z = r_len e).
Lemma read_len l c : length (read_k l c) = total (map r_len l) + match c with Some (_, z) => z | None => 0 end.
Proof. unfold read_k. rewrite length_app, kinds_len_e. destruct c as [[f z]|]; [now rewrite part_len|reflexivity]. Qed.
Lemma read_in l l' c : Part_ok l l' c -> length (read_k l c) <= length (items_e l').
Proof.
  intros ((y & ->) & P). rewrite read_len, items_len_e, map_app, total_app. destruct c as [[f z]|]; [|lia]. destruct (P f z eq_refl) as (_ & e & N & _ & L & _). rewrite nth_error_app2, Nat.sub_diag in N by lia. destruct y as [|x y]; [discriminate N|]. injection N as ->. cbn. lia.
Qed.
(** But for its last unit it is the same as what was made. *)
Lemma read_same l l' c m : Part_ok l l' c -> S m < length (read_k l c) -> nth_error (read_k l c) m = nth_error (kinds_e l') m.
Proof.
  intros ((y & ->) & P) L. unfold read_k in *. rewrite kinds_app_e. destruct (Nat.lt_ge_cases m (length (kinds_e l))) as [Q|Q]; [rewrite !nth_error_app1 by exact Q; reflexivity|]. rewrite !nth_error_app2 by exact Q. rewrite length_app in L.
  destruct c as [[f z]|]; [|cbn in L; lia]. rewrite part_len in L. destruct (P f z eq_refl) as (_ & e & N & Fe & Lz & _). rewrite nth_error_app2, Nat.sub_diag in N by lia. destruct y as [|x y]; [discriminate N|]. injection N as ->. unfold kinds_e at 2. cbn [flat_map]. rewrite nth_error_app1 by (rewrite kind_len; lia). rewrite Fe.
  set (t := m - length (kinds_e l)) in *. change (kind_e true (r_len e)) with (part_k true (r_len e)). assert (H : forall g w, t < w -> S t < w -> nth_error (part_k g w) t = Some Part).
  { intros g w _ Lw. transitivity (nth_error (firstn (S t) (part_k g w)) t); [rewrite nth_error_firstn; destruct (Nat.ltb_spec t (S t)); [reflexivity|lia]|]. rewrite part_front by exact Lw. apply nth_error_repeat. lia. }
  rewrite !H by lia. reflexivity.
Qed.
Lemma read_last l l' c m : Part_ok l l' c -> m < length (read_k l c) -> nth_error (read_k l c) m = Some Fin -> nth_error (kinds_e l') m = Some Fin.
Proof.
  intros P L N. destruct (Nat.lt_ge_cases (S m) (length (read_k l c))) as [Q|Q]; [rewrite <- (read_same _ _ _ _ P Q); exact N|]. destruct P as ((y & ->) & P). unfold read_k in *. rewrite kinds_app_e. destruct (Nat.lt_ge_cases m (length (kinds_e l))) as [Q0|Q0]; [rewrite nth_error_app1 in * by exact Q0; exact N|]. rewrite nth_error_app2 in * by exact Q0.
  destruct c as [[f z]|]; [|destruct (m - length (kinds_e l)); discriminate N]. destruct (P f z eq_refl) as (_ & e & Ne & Fe & Lz & E). destruct f; [|cbn [part_k] in N; apply nth_error_In, repeat_spec in N; discriminate N].
  rewrite nth_error_app2, Nat.sub_diag in Ne by lia. destruct y as [|x y]; [discriminate Ne|]. injection Ne as ->. unfold kinds_e at 1. cbn [flat_map]. rewrite nth_error_app1 by (rewrite kind_len; rewrite length_app, part_len in L; lia). rewrite Fe, <- (E eq_refl). exact N.
Qed.
Theorem read_fit l l' c q : Part_ok l l' c -> Fit (finals (kinds_e l')) (finals (read_k l c)) q.
Proof.
  intros P m L. unfold finals in *. rewrite length_map in *. rewrite !nth_error_map. split.
  - intros R _. destruct (nth_error (read_k l c) m) as [k|] eqn:N; [|discriminate R]. destruct k; try discriminate R. now rewrite (read_last _ _ _ _ P L N).
  - intros R S. rewrite length_map in S. now rewrite (read_same _ _ _ _ P S).
Qed.
Lemma firstn_nth {T} (a b : list T) m : (forall i, i < m -> nth_error a i = nth_error b i) -> firstn m a = firstn m b.
Proof.
  revert a b. induction m as [|m IH]; intros a b H; [reflexivity|]. pose proof (H 0 ltac:(lia)) as H0. destruct a as [|x a], b as [|y b]; cbn in H0; try discriminate H0; [reflexivity|]. injection H0 as ->. cbn. f_equal. apply IH. intros i L. exact (H (S i) ltac:(lia)).
Qed.
Lemma read_first l l' c m : Part_ok l l' c -> m < length (read_k l c) -> firstn m (read_k l c) = firstn m (kinds_e l').
Proof. intros P L. apply firstn_nth. intros i Li. apply read_same; [exact P|lia]. Qed.
(** For which request each octet is used. *)
Theorem read_who l l' c m : Part_ok l l' c -> In_turn l' -> m < length (read_k l c) -> exists k e, Lies l' m k e /\ fins (firstn m (read_k l c)) = r_no e.
Proof.
  intros P T L. pose proof (read_in _ _ _ P) as Li. rewrite items_len_e in Li. destruct (lies_there l' m ltac:(lia)) as (k & e & H). exists k, e. split; [exact H|]. rewrite (read_first _ _ _ _ P L). exact (lies_fins _ _ _ _ T H).
Qed.
Lemma read_ends l c l' : Part_ok l l' c -> In_turn l' -> fins (read_k l c) = ends_e l + match c with Some (true, _) => 1 | _ => 0 end.
Proof.
  intros ((y & ->) & P) T. unfold read_k. rewrite fins_app, kinds_fins_e by (intros x I; apply (it_some _ T), in_or_app; now left). f_equal. destruct c as [[[|] z]|]; [|apply fins_parts|reflexivity]. destruct (P true z eq_refl) as (Z & _). now apply msg_k_fins.
Qed.
