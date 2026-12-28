(** What the HTTP/3 programs write and how they tell what is missing.

    Frames with lengths of one or two octets (RFC 9114 §7.1), encoder
    instructions and field sections (RFC 9204 §§4.3, 4.5) without Huffman
    codes.  HF's readers get back what went in.

    A reader that has no complete instruction either has to wait or has
    been sent something that nothing can complete.  [short] tells the two
    apart: when it is false no further octets help ([hopeless]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec QpackStatic HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackCompletion
  HFH3ControlWire RefH3Message.
Import ListNotations.

(** ** Frames *)
Definition oct3 (n : nat) : byte := match Byte.of_nat n with Some b => b | None => x00 end.
Lemma oct3_nat n : n < 256 -> bnat (oct3 n) = n.
Proof.
  intros L. unfold oct3, bnat. destruct (Byte.of_nat n) eqn:E; [now apply Byte.to_of_nat|]. apply Byte.of_nat_None_iff in E. lia.
Qed.
Definition vint n := if n <? 64 then [oct3 n] else [oct3 (64 + n / 256); oct3 (n mod 256)].
Definition vlimit := 64 * 256.
Lemma vint_read n r : n < vlimit -> take_integer (vint n ++ r) = Some (n,r).
Proof.
  unfold vlimit, vint. intros L. destruct (n <? 64) eqn:C.
  - apply Nat.ltb_lt in C. cbn [app take_integer]. unfold width. rewrite oct3_nat by lia. rewrite (proj2 (Nat.ltb_lt _ _) C). cbn [Nat.sub Nat.leb firstn skipn fold_left].
    rewrite Nat.mod_small by exact C. reflexivity.
  - apply Nat.ltb_ge in C. assert (D : n / 256 < 64) by (apply Nat.Div0.div_lt_upper_bound; lia). assert (M : n mod 256 < 256) by (apply Nat.mod_upper_bound; lia).
    cbn [app take_integer]. unfold width. rewrite oct3_nat by lia. rewrite (proj2 (Nat.ltb_ge (64 + n / 256) 64)) by lia. rewrite (proj2 (Nat.ltb_lt (64 + n / 256) 128)) by lia.
    cbn [Nat.sub length Nat.leb firstn skipn fold_left]. unfold accumulate. rewrite oct3_nat by exact M.
    replace ((64 + n / 256) mod 64) with (n / 256).
    + f_equal. f_equal. symmetry. apply Nat.div_mod_eq.
    + replace (64 + n / 256) with (n / 256 + 1 * 64) by lia. rewrite Nat.Div0.mod_add. symmetry. now apply Nat.mod_small.
Qed.
Definition put_frame ty (pl : bytes) := vint ty ++ vint (length pl) ++ pl.
Theorem frame_back ty pl r : ty < vlimit -> length pl < vlimit -> envelope (put_frame ty pl ++ r) = Some (Raw ty pl,r).
Proof.
  intros T L. unfold envelope, put_frame. rewrite <- !app_assoc, (vint_read _ _ T), (vint_read _ _ L).
  rewrite (proj2 (Nat.leb_le _ _)) by (rewrite length_app; lia). now rewrite firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all, app_nil_r.
Qed.
Lemma headers_back e b r : length b < vlimit -> read_one e (put_frame 1 b ++ r) = Next (FHeaders b) r.
Proof. intros L. unfold read_one. rewrite frame_back by (trivial; unfold vlimit; lia). reflexivity. Qed.
Lemma data_back e b r : length b < vlimit -> read_one e (put_frame 0 b ++ r) = Next (FData b) r.
Proof. intros L. unfold read_one. rewrite frame_back by (trivial; unfold vlimit; lia). reflexivity. Qed.
Lemma goaway_back e n r : n < vlimit -> read_one e (put_frame 7 (vint n) ++ r) = Next (FGoaway n) r.
Proof.
  intros L. unfold read_one. rewrite frame_back.
  - unfold decode, singleton. cbn [payload tag]. rewrite <- (app_nil_r (vint n)). now rewrite (vint_read _ _ L).
  - unfold vlimit; lia.
  - unfold vint. destruct (_ <? _); cbn [length]; unfold vlimit; lia.
Qed.
(** The content in DATA frames of at most [piece] octets. *)
Definition piece := 63 * 256 + 255.
Fixpoint chop fuel (b : bytes) : list bytes :=
  match fuel, b with
  | _, [] => []
  | 0, _ => [b]
  | S n, _ => firstn piece b :: chop n (skipn piece b) end.
Definition pieces (b : bytes) := chop (length b) b.
Lemma chop_all fuel : forall b, concat (chop fuel b) = b.
Proof. induction fuel as [|n IH]; intros [|x b]; try reflexivity; [cbn; now rewrite app_nil_r|]. cbn [chop concat]. rewrite IH. apply firstn_skipn. Qed.
Lemma chop_short fuel : forall b, length b <= fuel -> Forall (fun p => p <> [] /\ length p < vlimit) (chop fuel b).
Proof.
  induction fuel as [|n IH]; intros [|x b] L; try constructor; try (cbn in L; lia).
  - split; [discriminate|]. rewrite length_firstn. unfold piece, vlimit. lia.
  - apply IH. rewrite length_skipn. unfold piece. cbn [length] in *. lia.
Qed.
Definition put_content (b : bytes) := flat_map (put_frame 0) (pieces b).

(** ** Prefixed integers and strings *)
Definition small (n : N) := (n <= 2 ^ 62 - 1)%N.
Lemma number_back k tag n r : 1 <= k <= 8 -> (tag mod (2 ^ N.of_nat k) = 0)%N -> (tag + 2 ^ N.of_nat k <= 256)%N -> small (N.of_nat n) ->
  number lim k (prefixed tag k (N.of_nat n) ++ r) = Some (n,r).
Proof. intros K M B L. unfold number. rewrite (canonical_range _ _ _ _ _ lim_range K M B L). cbn [option_map fst snd]. now rewrite Nat2N.id. Qed.
Lemma text_back k tag v r : 1 <= k <= 7 -> (tag mod (2 ^ N.of_nat k) = 0)%N -> (tag + 2 ^ N.of_nat k <= 256)%N -> small (N.of_nat (length v)) ->
  (forall i, (i < 2 ^ N.of_nat k)%N -> flag (put (tag + i)) (N.of_nat k) = false) ->
  literal lim k (prefixed tag k (N.of_nat (length v)) ++ v ++ r) = Some (v,r).
Proof.
  intros K M B L F. pose proof (canonical_range lim tag k (N.of_nat (length v)) (v ++ r) lim_range (conj (proj1 K) (Nat.le_trans _ _ _ (proj2 K) (le_S _ _ (le_n _)))) M B L) as X.
  unfold literal. unfold prefixed in *. cbn [app] in *. rewrite X. rewrite (proj2 (N.leb_le _ _)) by (rewrite length_app; lia).
  rewrite F. 2: { assert (0 < 2 ^ N.of_nat k)%N by (apply N.neq_0_lt_0, N.pow_nonzero; lia). lia. }
  now rewrite Nat2N.id, firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all, app_nil_r.
Qed.
(** The high bits of the first octet. *)
Definition high tag k n := forallb (fun i => let b := put (tag + N.of_nat i) in
  forallb (fun j => (j <? N.of_nat k)%N || Bool.eqb (flag b j) (N.testbit tag j)) [7;6;5;4;3]%N) (seq 0 n) && (N.of_nat n =? 2 ^ N.of_nat k)%N.
Lemma high_bits tag k n i : high tag k n = true -> (i < 2 ^ N.of_nat k)%N -> forall j, In j [7;6;5;4;3]%N -> (N.of_nat k <= j)%N -> flag (put (tag + i)) j = N.testbit tag j.
Proof.
  unfold high. rewrite andb_true_iff, N.eqb_eq. intros [H E] L j I G. rewrite <- E in L.
  pose proof (finite_check (fun i => forallb (fun j => (j <? N.of_nat k)%N || Bool.eqb (flag (put (tag + i)) j) (N.testbit tag j)) [7;6;5;4;3]%N) n H i L) as X. cbv beta in X.
  rewrite forallb_forall in X. specialize (X _ I). rewrite (proj2 (N.ltb_ge _ _) G) in X. now apply eqb_prop.
Qed.

(** ** Field sections *)
Definition put_text tag k (v : bytes) := prefixed tag k (N.of_nat (length v)) ++ v.
Definition put_line l :=
  match l with
  | Indexed (Static i) => prefixed 192 6 (N.of_nat i)
  | Indexed (Before i) => prefixed 128 6 (N.of_nat i)
  | Literal _ (n,v) => put_text 32 3 n ++ put_text 0 7 v
  | _ => [] end.
Definition tame l :=
  match l with
  | Indexed (Static i) | Indexed (Before i) => small (N.of_nat i)
  | Literal false (n,v) => small (N.of_nat (length n)) /\ small (N.of_nat (length v))
  | _ => False end.
Local Lemma low_sum tag k n : (1 <= k)%nat -> exists i, (i < 2 ^ N.of_nat k)%N /\ exists t, prefixed tag k n = put (tag + i) :: t.
Proof.
  intros K. exists (N.min n (N.pred (2 ^ N.of_nat k))). split; [|unfold prefixed; eauto].
  assert (0 < 2 ^ N.of_nat k)%N by (apply N.neq_0_lt_0, N.pow_nonzero; lia). lia.
Qed.
Theorem line_back l r : tame l -> read_line lim (put_line l ++ r) = Some (l,r).
Proof.
  assert (Seven : forall v s, small (N.of_nat (length v)) -> literal lim 7 (put_text 0 7 v ++ s) = Some (v,s)).
  { intros v s L. unfold put_text. rewrite <- app_assoc. apply text_back; [lia|reflexivity|cbn; lia|exact L|].
    intros i Li. exact (high_bits 0 7 128 i ltac:(vm_compute; reflexivity) Li 7%N ltac:(cbn; tauto) ltac:(cbn; lia)). }
  destruct l as [[i|i|i]|? ? ?|[|] [n v]]; cbn [tame put_line]; try contradiction; intros T.
  - pose proof (number_back 6 192 i r ltac:(lia) eq_refl ltac:(cbn; lia) T) as N.
    destruct (low_sum 192 6 (N.of_nat i) ltac:(lia)) as (j & J & t & E). rewrite E in *. cbn [app] in *. cbn [read_line].
    pose proof (high_bits 192 6 64 j ltac:(vm_compute; reflexivity) J) as H. rewrite (H 7%N), (H 6%N) by (cbn; first [tauto|lia]). cbn [N.testbit Pos.testbit]. cbv iota.
    unfold index_line. now rewrite N.
  - pose proof (number_back 6 128 i r ltac:(lia) eq_refl ltac:(cbn; lia) T) as N.
    destruct (low_sum 128 6 (N.of_nat i) ltac:(lia)) as (j & J & t & E). rewrite E in *. cbn [app] in *. cbn [read_line].
    pose proof (high_bits 128 6 64 j ltac:(vm_compute; reflexivity) J) as H. rewrite (H 7%N), (H 6%N) by (cbn; first [tauto|lia]). cbn [N.testbit Pos.testbit]. cbv iota.
    unfold index_line. now rewrite N.
  - destruct T as [T1 T2]. unfold put_text at 1. rewrite <- !app_assoc.
    assert (H : forall i, (i < 2 ^ N.of_nat 3)%N -> forall j, In j [7;6;5;4;3]%N -> (N.of_nat 3 <= j)%N -> flag (put (32 + i)) j = N.testbit 32 j) by (intros i Li; now apply (high_bits 32 3 8)).
    pose proof (text_back 3 32 n (put_text 0 7 v ++ r) ltac:(lia) eq_refl ltac:(cbn; lia) T1 (fun i Li => H i Li 3%N ltac:(cbn; tauto) ltac:(cbn; lia))) as X.
    destruct (low_sum 32 3 (N.of_nat (length n)) ltac:(lia)) as (j & J & t & E). rewrite E in *. cbn [app] in *. cbn [read_line].
    rewrite (H _ J 7%N), (H _ J 6%N), (H _ J 5%N), (H _ J 4%N) by (cbn; first [tauto|lia]). cbn [N.testbit Pos.testbit]. cbv iota. unfold literal_line. now rewrite X, (Seven _ _ T2).
Qed.
Lemma lines_back ls : Forall tame ls -> parses lim (flat_map put_line ls) ls.
Proof.
  induction 1 as [|l ls T _ IH]; [constructor|]. cbn [flat_map]. eapply one_more; [now apply line_back|exact IH].
Qed.
(** The base is the required count, so that every reference is backwards. *)
Definition put_section max count ls := prefixed 0 8 (N.of_nat (encode_required max count)) ++ prefixed 0 7 0 ++ flat_map put_line ls.
Theorem plain_back t id ls : Forall tame ls -> parse_section lim t id (put_section (maximum t) 0 ls) = Some (SectionData id 0 0 ls).
Proof.
  intros T. unfold parse_section, put_section. change (encode_required (maximum t) 0) with 0.
  rewrite (number_back 8 0 0) by (first [lia|reflexivity|cbn; lia|unfold small; cbn; lia]).
  pose proof (number_back 7 0 0 (flat_map put_line ls) ltac:(lia) eq_refl ltac:(cbn; lia) ltac:(unfold small; cbn; lia)) as N.
  change (N.of_nat 0) with 0%N in *. change (prefixed 0 7 0) with [x00] in *. cbn [app] in *. rewrite N. cbn [reconstruct]. change (flag x00 7) with false.
  cbn [section_base Nat.add]. now rewrite (enough_fuel _ _ _ (lines_back _ T) _ (le_n _)).
Qed.

(** The static table, or the field itself. *)
Definition static_row (f : field) := find (fun i => match rfc_sget i with Some g => bytes_eqb (fst g) (fst f) && bytes_eqb (snd g) (snd f) | None => false end) (seq 0 99).
Lemma static_right f i : static_row f = Some i -> rfc_sget i = Some f /\ i < 99.
Proof.
  intros H. apply find_some in H as [I H]. apply in_seq in I. split; [|lia]. destruct (rfc_sget i) as [[n v]|]; [|discriminate].
  destruct f as [a b]. cbn [fst snd] in H. apply andb_true_iff in H as [A B]. apply bytes_eqb_eq in A, B. now subst.
Qed.
Definition plain_line (f : field) := match static_row f with Some i => Indexed (Static i) | None => Literal false f end.
Definition sized (f : field) := (length (fst f) <? vlimit) && (length (snd f) <? vlimit).
Lemma plain_tame f : sized f = true -> tame (plain_line f).
Proof.
  unfold sized, plain_line. rewrite andb_true_iff, !Nat.ltb_lt. unfold vlimit. intros [A B]. destruct (static_row f) as [i|] eqn:E.
  - apply static_right in E as [_ E]. cbn [tame]. unfold small. lia.
  - destruct f as [n v]. cbn [tame fst snd] in *. unfold small. lia.
Qed.
Lemma plain_says t b fs : expand t b (map plain_line fs) = Some fs.
Proof.
  apply preserves_order. induction fs as [|f fs IH]; [constructor|]. cbn [map]. constructor; [|exact IH]. unfold plain_line.
  destruct (static_row f) eqn:E; [|reflexivity]. now apply static_right in E.
Qed.
Lemma plain_none b fs : references b (map plain_line fs) = [].
Proof. induction fs as [|f fs IH]; [reflexivity|]. cbn [map references]. unfold plain_line at 1. destruct (static_row f); exact IH. Qed.

(** ** Encoder instructions *)
Definition put_instruction c :=
  match c with
  | SetCapacity n => prefixed 32 5 (N.of_nat n)
  | Insert (n,v) => put_text 64 5 n ++ put_text 0 7 v
  | _ => [] end.

(** ** What further octets can change *)
Definition short_number k (x : bytes) := match raw_integer k x with None => true | Some _ => false end.
Definition short_text k (x : bytes) := match raw_integer k x with None => true | Some (n,t) => negb (N.leb n (N.of_nat (length t))) end.
Definition short (x : bytes) :=
  match x with
  | [] => true
  | b :: _ =>
    if flag b 7 then match number unlimited 6 x with None => true | Some (_,t) => short_text 7 t end
    else if flag b 6 then match literal unlimited 5 x with None => short_text 5 x | Some (_,t) => short_text 7 t end
    else short_number 5 x end.
Lemma raw_number k x : number unlimited k x = option_map (fun z => (N.to_nat (fst z),snd z)) (raw_integer k x).
Proof. unfold number, integer. destruct (raw_integer k x) as [[n t]|]; reflexivity. Qed.
Lemma text_hopeless k x y : literal unlimited k x = None -> short_text k x = false -> literal unlimited k (x ++ y) = None.
Proof.
  unfold literal, short_text. destruct x as [|b x]; [cbn; discriminate|]. unfold integer. destruct (raw_integer k (b :: x)) as [[n t]|] eqn:R; [|discriminate].
  pose proof (raw_stable k _ _ _ R y) as R'. cbn [app] in *. rewrite R'. change (within unlimited n (length (b :: x) - length t)) with true. change (within unlimited n (length (b :: x ++ y) - length (t ++ y))) with true.
  cbv iota. destruct (N.leb n (N.of_nat (length t))) eqn:L; [|discriminate]. apply N.leb_le in L. rewrite (proj2 (N.leb_le _ _)) by (rewrite length_app; lia).
  rewrite firstn_app, skipn_app. replace (N.to_nat n - length t) with 0 by lia. cbn [firstn skipn]. rewrite app_nil_r.
  destruct (if flag b (N.of_nat k) then _ else _); [discriminate|reflexivity].
Qed.
Theorem hopeless x : read_instruction unlimited x = None -> short x = false -> inspect (read_instruction unlimited) x Invalid.
Proof.
  intros N S. constructor; [exact N|]. intros (y & a & r & E). revert E. destruct x as [|b x]; [discriminate|]. cbn [app read_instruction short] in *.
  destruct (flag b 7).
  - rewrite raw_number in N, S. destruct (raw_integer 6 (b :: x)) as [[n t]|] eqn:R; [|discriminate]. cbn [option_map fst snd] in N, S.
    pose proof (raw_stable 6 _ _ _ R y) as R'. cbn [app] in R'. rewrite raw_number, R'. cbn [option_map fst snd].
    destruct (literal unlimited 7 t) as [[v u]|] eqn:V; [discriminate|]. rewrite (text_hopeless _ _ y V S). discriminate.
  - destruct (flag b 6).
    + destruct (literal unlimited 5 (b :: x)) as [[v t]|] eqn:V.
      * pose proof (literal_stable unlimited 5 _ _ _ V y) as V'. cbn [app] in V'. rewrite V'. destruct (literal unlimited 7 t) as [[w u]|] eqn:W; [discriminate|].
        rewrite (text_hopeless _ _ y W S). discriminate.
      * pose proof (text_hopeless _ _ y V S) as V'. cbn [app] in V'. rewrite V'. discriminate.
    + unfold short_number in S. rewrite raw_number in N. destruct (raw_integer 5 (b :: x)) as [[n t]|]; discriminate.
Qed.

(** ** Any stream number *)
Fixpoint big_end k n := match k with 0 => [] | S k => big_end k (n / 256) ++ [oct3 (n mod 256)] end.
Lemma big_end_length k : forall n, length (big_end k n) = k.
Proof. induction k as [|k IH]; intros n; [reflexivity|]. cbn [big_end]. rewrite length_app, IH. cbn. lia. Qed.
Lemma big_end_back k : forall n a, n < 256 ^ k -> fold_left accumulate (big_end k n) a = a * 256 ^ k + n.
Proof.
  induction k as [|k IH]; intros n a L; cbn [big_end].
  - rewrite Nat.pow_0_r in *. cbn. lia.
  - rewrite Nat.pow_succ_r' in *. rewrite fold_left_app, IH by (apply Nat.Div0.div_lt_upper_bound; exact L). cbn [fold_left]. unfold accumulate at 1.
    assert (M : n mod 256 < 256) by (apply Nat.mod_upper_bound; lia). rewrite oct3_nat by exact M. pose proof (Nat.div_mod_eq n 256). nia.
Qed.
Definition top := 256 ^ 7.
Lemma top_some : top <> 0.
Proof. unfold top. apply Nat.pow_nonzero. discriminate. Qed.
Lemma top_back n a : n < top -> fold_left accumulate (big_end 7 n) a = a * top + n.
Proof. exact (big_end_back 7 n a). Qed.
#[local] Opaque top.
Definition vint62 n := if n <? vlimit then vint n else oct3 (192 + n / top) :: big_end 7 (n mod top).
Theorem vint62_read n r : n < 64 * top -> take_integer (vint62 n ++ r) = Some (n,r).
Proof.
  intros L. unfold vint62. destruct (n <? vlimit) eqn:V; [apply vint_read; now apply Nat.ltb_lt|]. clear V.
  pose proof top_some as P.
  assert (D : n / top < 64) by (apply Nat.Div0.div_lt_upper_bound; lia). assert (M : n mod top < top) by now apply Nat.mod_upper_bound.
  cbn [app take_integer]. unfold width. rewrite oct3_nat by lia. rewrite (proj2 (Nat.ltb_ge (192 + n / top) 64)), (proj2 (Nat.ltb_ge (192 + n / top) 128)), (proj2 (Nat.ltb_ge (192 + n / top) 192)) by lia.
  cbn [Nat.sub]. rewrite length_app, big_end_length. rewrite (proj2 (Nat.leb_le 7 (7 + length r))) by lia.
  rewrite firstn_app, skipn_app, big_end_length, Nat.sub_diag. rewrite firstn_all2, skipn_all2 by (rewrite big_end_length; lia). change (firstn 0 r) with (@nil byte). change (skipn 0 r) with r. rewrite app_nil_r. cbn [app].
  replace ((192 + n / top) mod 64) with (n / top).
  - f_equal. f_equal. rewrite (top_back _ _ M). pose proof (Nat.div_mod_eq n top). lia.
  - replace (192 + n / top) with (n / top + 3 * 64) by lia. rewrite Nat.Div0.mod_add. symmetry. now apply Nat.mod_small.
Qed.
Theorem goaway62_back e n r : n < 64 * top -> read_one e (put_frame 7 (vint62 n) ++ r) = Next (FGoaway n) r.
Proof.
  intros L. unfold read_one. rewrite frame_back.
  - unfold decode, singleton. cbn [payload tag]. rewrite <- (app_nil_r (vint62 n)). now rewrite (vint62_read _ _ L).
  - unfold vlimit; lia.
  - unfold vint62, vint, vlimit. destruct (_ <? _); [destruct (_ <? _); cbn [length]; lia|]. cbn [length]. rewrite big_end_length. lia.
Qed.
