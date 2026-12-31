(** * DELTA-IV (B3): messages as units

    An octet is a unit.  A request is known by where its head ends and how
    long it is, a response by its length; [pieces] and [items] are the units
    of a list of such messages, in the terms of [EarlyConn].  This is all
    that an implementation needs to fill in [ConnBook.snap] octet by octet.

    - [pieces_row]: the units of requests are in a [row];
    - [items_placed]: the units of responses are [placed];
    - [piece_there]: a request has a unit among the first [k]
      exactly if it begins before [k];
    - [kinds_past]: a response that lies before [k] has its last unit there;
    - [awaited_front]: what is used is for a request that was begun, if it
      was so for the source and the proxy uses what came;
    - [cuts], [opens_first], [piece_where], [kinds_at]: at which unit a message
      begins and ends, in the terms of [LineCuts]. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnBook.
Import ListNotations.
Set Default Goal Selector "!".

Definition mark (h z i : nat) : stage := if S i =? z then Last else if i <? h then Early else Headed.
Definition msg_p (n h z : nat) : list piece := map (fun i => Piece n (mark h z i)) (seq 0 z).
Fixpoint pieces (n : nat) (l : list (nat * nat)) : list piece := match l with [] => [] | (h, z) :: l => msg_p n h z ++ pieces (S n) l end.
Definition msg_k (z : nat) : list kind := map (fun i => if S i =? z then Fin else Part) (seq 0 z).
Definition msg_i (n z : nat) : list item := map (Item (Some n)) (msg_k z).
Fixpoint items (n : nat) (l : list nat) : list item := match l with [] => [] | z :: l => msg_i n z ++ items (S n) l end.
Definition kinds (l : list nat) : list kind := flat_map msg_k l.
Definition total (l : list nat) : nat := list_sum l.

Lemma total_app a b : total (a ++ b) = total a + total b. Proof. apply list_sum_app. Qed.
Lemma total_firstn l n : total (firstn n l) <= total l. Proof. rewrite <- (firstn_skipn n l) at 2. rewrite total_app. lia. Qed.
Lemma total_next l n z : nth_error l n = Some z -> total (firstn (S n) l) = total (firstn n l) + z.
Proof. revert n. induction l as [|x l IH]; intros [|n] E; try discriminate E; cbn [nth_error] in E.
  - injection E as ->. cbn [firstn]. unfold total. cbn. lia.
  - specialize (IH n E). change (firstn (S (S n)) (x :: l)) with (x :: firstn (S n) l). change (firstn (S n) (x :: l)) with (x :: firstn n l). unfold total in *. cbn [list_sum fold_right]. unfold list_sum in IH. lia.
Qed.
Lemma total_mono l a b : a <= b -> total (firstn a l) <= total (firstn b l).
Proof. intros L. replace (firstn a l) with (firstn a (firstn b l)) by (rewrite firstn_firstn; f_equal; lia). apply total_firstn. Qed.
Lemma msg_p_len n h z : length (msg_p n h z) = z. Proof. unfold msg_p. now rewrite length_map, length_seq. Qed.
Lemma msg_k_len z : length (msg_k z) = z. Proof. unfold msg_k. now rewrite length_map, length_seq. Qed.
Lemma pieces_app a : forall n b, pieces n (a ++ b) = pieces n a ++ pieces (n + length a) b.
Proof. induction a as [|[h z] a IH]; intros n b; cbn [app pieces length]; [now rewrite Nat.add_0_r|]. rewrite IH, <- app_assoc. do 3 f_equal. lia. Qed.
Lemma pieces_len l : forall n, length (pieces n l) = total (map snd l).
Proof. induction l as [|[h z] l IH]; intros n; [reflexivity|]. cbn [pieces map snd]. rewrite length_app, msg_p_len, IH. reflexivity. Qed.
Lemma items_app a : forall n b, items n (a ++ b) = items n a ++ items (n + length a) b.
Proof. induction a as [|z a IH]; intros n b; cbn [app items length]; [now rewrite Nat.add_0_r|]. rewrite IH, <- app_assoc. do 3 f_equal. lia. Qed.
Lemma items_kinds l : forall n, map i_kind (items n l) = kinds l.
Proof. induction l as [|z l IH]; intros n; [reflexivity|]. cbn [items]. rewrite map_app, IH. unfold msg_i. rewrite map_map. cbn [i_kind]. now rewrite map_id. Qed.
Lemma kinds_app a b : kinds (a ++ b) = kinds a ++ kinds b. Proof. apply flat_map_app. Qed.
Lemma kinds_len l : length (kinds l) = total l.
Proof. induction l as [|z l IH]; [reflexivity|]. unfold kinds. cbn [flat_map]. rewrite length_app, msg_k_len. fold (kinds l). rewrite IH. reflexivity. Qed.
Lemma items_len l n : length (items n l) = total l. Proof. now rewrite <- (length_map i_kind), items_kinds, kinds_len. Qed.
Lemma msg_p_snoc n h z : msg_p n h (S z) = map (fun i => Piece n (if i <? h then Early else Headed)) (seq 0 z) ++ [Piece n Last].
Proof.
  unfold msg_p. rewrite seq_S, map_app. cbn [map]. f_equal.
  - apply map_ext_in. intros i I. apply in_seq in I. unfold mark. destruct (Nat.eqb_spec (S i) (S z)); [lia|reflexivity].
  - unfold mark. cbn [plus]. now rewrite Nat.eqb_refl.
Qed.
Lemma msg_k_snoc z : msg_k (S z) = repeat Part z ++ [Fin].
Proof.
  unfold msg_k. rewrite seq_S, map_app. cbn [map plus]. rewrite Nat.eqb_refl. f_equal. replace (repeat Part z) with (map (fun _ => Part) (seq 0 z)) by (now rewrite map_const, length_seq). apply map_ext_in. intros i I. apply in_seq in I. destruct (Nat.eqb_spec (S i) (S z)); [lia|reflexivity].
Qed.
Lemma fins_parts n : fins (repeat Part n) = 0. Proof. induction n as [|n IH]; [reflexivity|exact IH]. Qed.
Lemma msg_k_fins z : 0 < z -> fins (msg_k z) = 1.
Proof. destruct z as [|z]; [lia|]. intros _. rewrite msg_k_snoc, fins_app, fins_parts. reflexivity. Qed.
Lemma kinds_fins l : Forall (lt 0) l -> fins (kinds l) = length l.
Proof. induction 1 as [|z l Z F IH]; [reflexivity|]. unfold kinds. cbn [flat_map length]. rewrite fins_app, (msg_k_fins _ Z). fold (kinds l). now rewrite IH. Qed.

(** ** The rules *)
Lemma firstn_next {T} (l : list T) : forall i x, nth_error l i = Some x -> firstn (S i) l = firstn i l ++ [x].
Proof. induction l as [|y l IH]; intros [|i] x E; try discriminate E; cbn in E; [injection E as ->; reflexivity|]. change (firstn (S (S i)) (y :: l)) with (y :: firstn (S i) l). now rewrite (IH _ _ E). Qed.
(** The units of one message, one after the other, behind those before it. *)
Lemma row_msg l n h z : row l -> (l = [] /\ n = 0 \/ exists a m, l = a ++ [Piece m Last] /\ n = S m) -> forall k, k <= z -> row (l ++ firstn k (msg_p n h z)).
Proof.
  intros R H k. induction k as [|k IH]; intros L; [rewrite firstn_O, app_nil_r; exact R|]. specialize (IH ltac:(lia)).
  assert (N : forall i, i < z -> nth_error (msg_p n h z) i = Some (Piece n (mark h z i))) by (intros i I; unfold msg_p; rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact I); rewrite seq_nth by exact I; reflexivity).
  assert (Sn : forall i, i < z -> firstn (S i) (msg_p n h z) = firstn i (msg_p n h z) ++ [Piece n (mark h z i)]).
  { intros i I. exact (firstn_next _ _ _ (N i I)). }
  rewrite Sn, app_assoc by lia. destruct k as [|k].
  - rewrite firstn_O, app_nil_r in *. destruct H as [(-> & ->)|(a & m & -> & ->)]; [apply RowFirst|now apply RowNext].
  - rewrite Sn, app_assoc in * by lia. apply RowMore; [exact IH| |].
    + unfold mark. destruct (Nat.eqb_spec (S k) z); [lia|]. destruct (k <? h); discriminate.
    + unfold mark. destruct (Nat.eqb_spec (S k) z); [lia|]. destruct (Nat.ltb_spec k h); [discriminate|]. intros _. destruct (S (S k) =? z); [discriminate|]. destruct (Nat.ltb_spec (S k) h); [lia|discriminate].
Qed.
Lemma pieces_end l : Forall (lt 0) (map snd l) -> l = [] \/ exists a, pieces 0 l = a ++ [Piece (pred (length l)) Last].
Proof.
  destruct l as [|x l] using rev_ind; [auto|]. right. clear IHl. rewrite map_app in H. apply Forall_app in H as [_ H]. destruct x as [h z]. inversion H as [|? ? Z _]; subst. cbn [snd] in Z. destruct z as [|z]; [lia|].
  rewrite pieces_app. cbn [pieces plus]. rewrite msg_p_snoc, app_nil_r, app_assoc, length_app. cbn [length]. rewrite Nat.add_1_r. eexists. reflexivity.
Qed.
Theorem pieces_row l : Forall (lt 0) (map snd l) -> row (pieces 0 l).
Proof.
  induction l as [|x l IH] using rev_ind; [constructor|]. intros F. pose proof F as F0. rewrite map_app in F. apply Forall_app in F as [F _]. destruct x as [h z]. rewrite pieces_app. cbn [pieces plus]. rewrite app_nil_r.
  rewrite <- (firstn_all (msg_p _ h z)), msg_p_len. apply row_msg; [exact (IH F)| |lia]. destruct (pieces_end _ F) as [->|(a & E)]; [left; auto|]. right. exists a, (pred (length l)). split; [exact E|]. destruct l; [destruct a; discriminate E|reflexivity].
Qed.
Theorem items_placed l : Forall (lt 0) l -> placed 0 (items 0 l) = true.
Proof.
  assert (P : forall z n, 0 < z -> placed n (msg_i n z) = true).
  { intros [|z] n Z; [lia|]. unfold msg_i. rewrite msg_k_snoc, map_app, placed_app. clear Z. assert (Q : placed n (map (Item (Some n)) (repeat Part z)) = true /\ fins (map i_kind (map (Item (Some n)) (repeat Part z))) = 0).
    { induction z as [|z [I1 I2]]; [split; reflexivity|]. split; [|exact I2]. cbn. now rewrite Nat.eqb_refl. }
    destruct Q as [-> ->]. cbn. now rewrite Nat.add_0_r, Nat.eqb_refl. }
  assert (G : forall l n, Forall (lt 0) l -> placed n (items n l) = true); [|apply G].
  clear l. induction l as [|z l IH]; intros n F; [reflexivity|]. inversion F as [|? ? Z F']; subst. cbn [items]. rewrite placed_app, (P _ _ Z). unfold msg_i. rewrite map_map. cbn [i_kind]. rewrite map_id, (msg_k_fins _ Z), Nat.add_1_r. exact (IH _ F').
Qed.

(** ** What is among the first units *)
Lemma piece_nth l : forall n i h z k, nth_error l i = Some (h, z) -> k < z -> nth_error (pieces n l) (total (map snd (firstn i l)) + k) = Some (Piece (n + i) (mark h z k)).
Proof.
  induction l as [|[h0 z0] l IH]; intros n i h z k E L; [destruct i; discriminate E|]. destruct i as [|i]; cbn [nth_error firstn map] in *.
  - injection E as -> ->. cbn [pieces total list_sum fold_right plus]. rewrite nth_error_app1 by (rewrite msg_p_len; exact L). unfold msg_p. rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. cbn. now rewrite Nat.add_0_r.
  - cbn [pieces snd]. change (total (z0 :: map snd (firstn i l))) with (z0 + total (map snd (firstn i l))). rewrite nth_error_app2, msg_p_len by (rewrite msg_p_len; lia). replace (z0 + total (map snd (firstn i l)) + k - z0) with (total (map snd (firstn i l)) + k) by lia.
    rewrite (IH (S n) i h z k E L). do 2 f_equal. lia.
Qed.
Lemma piece_there l i h z k : nth_error l i = Some (h, z) -> 0 < z -> total (map snd (firstn i l)) < k -> exists g, In (Piece i g) (firstn k (pieces 0 l)).
Proof.
  intros E Z L. pose proof (piece_nth l 0 i h z 0 E Z) as N. rewrite Nat.add_0_r in N. eexists. apply (nth_error_In _ (total (map snd (firstn i l)))). rewrite nth_error_firstn. destruct (Nat.ltb_spec (total (map snd (firstn i l))) k); [exact N|lia].
Qed.
Lemma piece_low l : forall n p, In p (pieces n l) -> n <= p_no p < n + length l.
Proof.
  induction l as [|[h z] l IH]; intros n p I; [destruct I|]. cbn [pieces length] in *. apply in_app_or in I as [I|I]; [|specialize (IH _ _ I); lia]. unfold msg_p in I. apply in_map_iff in I as (i & <- & _). cbn. lia.
Qed.
Lemma item_nth l : forall n i z k, nth_error l i = Some z -> k < z -> exists kd, nth_error (items n l) (total (firstn i l) + k) = Some (Item (Some (n + i)) kd).
Proof.
  induction l as [|z0 l IH]; intros n i z k E L; [destruct i; discriminate E|]. destruct i as [|i]; cbn [nth_error firstn] in *.
  - injection E as ->. cbn [items total list_sum fold_right plus]. rewrite nth_error_app1 by (unfold msg_i; rewrite length_map, msg_k_len; exact L). unfold msg_i, msg_k. rewrite !nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact L). cbn. rewrite Nat.add_0_r. eexists. reflexivity.
  - cbn [items]. change (total (z0 :: firstn i l)) with (z0 + total (firstn i l)). rewrite nth_error_app2 by (unfold msg_i; rewrite length_map, msg_k_len; lia). unfold msg_i. rewrite length_map, msg_k_len. replace (z0 + total (firstn i l) + k - z0) with (total (firstn i l) + k) by lia.
    destruct (IH (S n) i z k E L) as (kd & N). exists kd. rewrite N. do 3 f_equal. lia.
Qed.
Lemma item_low l : forall n i, In i (items n l) -> exists m, i_cause i = Some m /\ n <= m < n + length l.
Proof.
  induction l as [|z l IH]; intros n i I; [destruct I|]. cbn [items length] in *. apply in_app_or in I as [I|I]; [|destruct (IH _ _ I) as (m & C & L); exists m; split; [exact C|lia]]. unfold msg_i in I. apply in_map_iff in I as (k & <- & _). exists n. split; [reflexivity|lia].
Qed.
(** All of the first [n] responses lie before [k]. *)
Lemma kinds_past l n k : Forall (lt 0) l -> n <= length l -> total (firstn n l) <= k -> n <= fins (firstn k (kinds l)).
Proof.
  intros F L T. rewrite <- (firstn_skipn n l), kinds_app, firstn_app, kinds_len, fins_app. rewrite (firstn_all2 (kinds (firstn n l))) by (rewrite kinds_len; exact T).
  rewrite kinds_fins by (apply Forall_forall; intros z I; rewrite Forall_forall in F; apply F; rewrite <- (firstn_skipn n l); apply in_or_app; now left). rewrite length_firstn. lia.
Qed.
Lemma firstn_grow {T} (a b : list T) j k : j <= k -> j <= length a -> exists x, firstn k (a ++ b) = firstn j a ++ x.
Proof. intros L La. exists (firstn (k - j) (skipn j (a ++ b))). replace (firstn j a) with (firstn j (a ++ b)) by (rewrite firstn_app; replace (j - length a) with 0 by lia; now rewrite firstn_O, app_nil_r). rewrite firstn_skipn_comm. replace (j + (k - j)) with k by lia. rewrite <- (firstn_skipn j (firstn k (a ++ b))) at 1. rewrite firstn_firstn. f_equal. f_equal. lia. Qed.
Theorem awaited_front s k : Good s -> (forall p, In p (n_take s) -> exists q, In q (n_put s) /\ p_no q = p_no p) -> k <= length (n_emit s) -> awaited (n_put s) (firstn k (map i_kind (n_emit s))).
Proof.
  intros G T Lk m L. rewrite length_firstn, length_map in L. destruct (nth_in (n_emit s) m ltac:(lia)) as [i N]. destruct (gd_begun _ G i (nth_error_In _ _ N)) as (p & Ip & C). destruct (T p Ip) as (q & Iq & Eq). exists q. split; [exact Iq|].
  rewrite (placed_nth _ _ _ (gd_placed _ G) N) in C. injection C as C. rewrite firstn_firstn, Nat.min_l by lia. congruence.
Qed.

(** ** The marks, and where a message lies *)
Definition cuts (l : list nat) : list bool := flat_map (fun z => map (fun i => S i =? z) (seq 0 z)) l.
Lemma cuts_pieces l : forall n, lasts (pieces n l) = cuts (map snd l).
Proof.
  induction l as [|[h z] l IH]; intros n; [reflexivity|]. cbn [pieces map snd]. unfold lasts in *. rewrite map_app, IH. unfold cuts. cbn [flat_map]. f_equal. unfold msg_p. rewrite map_map. apply map_ext. intros i. cbn [p_at]. unfold mark. destruct (S i =? z); [reflexivity|]. now destruct (i <? h).
Qed.
Lemma cuts_kinds l : finals (kinds l) = cuts l.
Proof.
  induction l as [|z l IH]; [reflexivity|]. unfold finals, kinds, cuts in *. cbn [flat_map]. rewrite map_app, IH. f_equal. unfold msg_k. rewrite map_map. apply map_ext. intros i. now destruct (S i =? z).
Qed.
Lemma cut_nth l : forall i z k, nth_error l i = Some z -> k < z -> nth_error (cuts l) (total (firstn i l) + k) = Some (S k =? z).
Proof.
  induction l as [|z0 l IH]; intros i z k E L; [destruct i; discriminate E|]. unfold cuts. cbn [flat_map]. destruct i as [|i]; cbn [nth_error firstn] in *.
  - injection E as ->. cbn [total list_sum fold_right plus]. rewrite nth_error_app1 by (now rewrite length_map, length_seq). rewrite nth_error_map, (nth_error_nth' _ 0) by (now rewrite length_seq). now rewrite seq_nth by exact L.
  - change (total (z0 :: firstn i l)) with (z0 + total (firstn i l)). rewrite nth_error_app2, length_map, length_seq by (rewrite length_map, length_seq; lia). replace (z0 + total (firstn i l) + k - z0) with (total (firstn i l) + k) by lia. exact (IH i z k E L).
Qed.
Lemma cuts_open l i : Forall (lt 0) l -> i <= length l -> opens (cuts l) (total (firstn i l)).
Proof.
  intros F L. destruct i as [|i]; [exact I|]. destruct (nth_in l i L) as [z E]. rewrite (total_next _ _ _ E). assert (Z : 0 < z) by (rewrite Forall_forall in F; exact (F _ (nth_error_In _ _ E))). destruct z as [|z]; [lia|]. rewrite Nat.add_succ_r. cbn. rewrite (cut_nth l i (S z) z E) by lia. now rewrite Nat.eqb_refl.
Qed.
Lemma opens_first w a m : a <= m -> opens w a -> opens (firstn m w) a.
Proof. intros L O. destruct a as [|a]; [exact I|]. cbn in *. rewrite nth_error_firstn. destruct (Nat.ltb_spec a m); [exact O|lia]. Qed.
(** A message, or the first [k] of its units, among the first [m]. *)
Theorem cuts_block l i z k m : Forall (lt 0) l -> nth_error l i = Some z -> 0 < k <= z -> total (firstn i l) + k <= m -> block (firstn m (cuts l)) (total (firstn i l)) (total (firstn i l) + k) /\ nth_error (firstn m (cuts l)) (pred (total (firstn i l) + k)) = Some (k =? z).
Proof.
  intros F E K M. assert (N : forall q, q < k -> nth_error (firstn m (cuts l)) (total (firstn i l) + q) = Some (S q =? z)) by (intros q Q; rewrite nth_error_firstn; destruct (Nat.ltb_spec (total (firstn i l) + q) m); [apply cut_nth; [exact E|lia]|lia]).
  assert (Li : i < length l) by (apply nth_error_Some; congruence). split.
  - constructor; [apply opens_first; [lia|apply cuts_open; [exact F|lia]]|lia| |].
    + assert (X : nth_error (firstn m (cuts l)) (total (firstn i l) + pred k) <> None) by (rewrite N by lia; discriminate). apply nth_error_Some in X. lia.
    + intros q A Q. replace q with (total (firstn i l) + (q - total (firstn i l))) by lia. rewrite N by lia. f_equal. apply Nat.eqb_neq. lia.
  - replace (pred (total (firstn i l) + k)) with (total (firstn i l) + pred k) by lia. rewrite N by lia. do 2 f_equal. lia.
Qed.
Lemma total_find l : forall m, m < total l -> exists i z, nth_error l i = Some z /\ total (firstn i l) <= m < total (firstn i l) + z.
Proof.
  induction l as [|z0 l IH]; intros m L; [cbn in L; lia|]. change (total (z0 :: l)) with (z0 + total l) in L. destruct (Nat.lt_ge_cases m z0) as [Q|Q]; [exists 0, z0; cbn; split; [reflexivity|lia]|]. destruct (IH (m - z0) ltac:(lia)) as (i & z & E & R). exists (S i), z. split; [exact E|]. cbn [firstn]. change (total (z0 :: firstn i l)) with (z0 + total (firstn i l)). lia.
Qed.
Lemma piece_where l : forall n q x, nth_error (pieces n l) q = Some x -> total (map snd (firstn (p_no x - n) l)) <= q.
Proof.
  induction l as [|[h z] l IH]; intros n q x E; [destruct q; discriminate E|]. cbn [pieces] in E. destruct (Nat.lt_ge_cases q z) as [L|L].
  - rewrite nth_error_app1 in E by (now rewrite msg_p_len). apply nth_error_In in E. unfold msg_p in E. apply in_map_iff in E as (i & <- & _). cbn [p_no]. rewrite Nat.sub_diag. cbn. lia.
  - rewrite nth_error_app2, msg_p_len in E by (now rewrite msg_p_len). pose proof (piece_low _ _ _ (nth_error_In _ _ E)) as (Lo & _). specialize (IH _ _ _ E). replace (p_no x - n) with (S (p_no x - S n)) by lia. cbn [firstn map snd]. change (total (z :: map snd (firstn (p_no x - S n) l))) with (z + total (map snd (firstn (p_no x - S n) l))). lia.
Qed.
Lemma kinds_at l i z k : Forall (lt 0) l -> nth_error l i = Some z -> k < z -> fins (firstn (total (firstn i l) + k) (kinds l)) = i.
Proof.
  intros F E K. destruct (item_nth l 0 i z k E K) as (kd & N). pose proof (placed_nth _ _ _ (items_placed _ F) N) as C. rewrite items_kinds in C. cbn [i_cause plus] in C. congruence.
Qed.
