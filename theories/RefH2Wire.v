(** What the HTTP/2 programs write: whole frames, and field blocks in
    which every field is a literal without indexing.  HF's readers get back
    what went in: the frame, and the fields, whatever the state of the
    header table. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFHpackWire HFHpackTable HFHpack RefH2Watch.
From FvHttp Require HFH2Envelope.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.

(** ** Octets *)
Definition oct (z : Z) : byte := match Byte.of_nat (Z.to_nat (z mod 256)) with Some b => b | None => x00 end.
Lemma oct_nat z : bnat (oct z) = Z.to_nat (z mod 256).
Proof.
  unfold oct, bnat. destruct (Byte.of_nat _) eqn:E; [now apply Byte.to_of_nat|].
  apply Byte.of_nat_None_iff in E. lia.
Qed.
Lemma oct_u8 z : u8 (oct z) = z mod 256.
Proof. unfold u8. rewrite oct_nat. lia. Qed.
Definition put32 v := [oct (v / 16777216); oct (v / 65536); oct (v / 256); oct v].
Lemma put32_read v : 0 <= v < 2147483648 -> credit_of (put32 v) = v.
Proof. intros H. cbn [credit_of put32]. unfold stream_id, u32, u24, u16. rewrite !oct_u8. lia. Qed.
Lemma put32_size v : length (put32 v) = 4%nat.
Proof. reflexivity. Qed.

(** ** Frames *)
Definition frame_octets (ty fl i : Z) (pl : bytes) :=
  let n := Z.of_nat (length pl) in
  oct (n / 65536) :: oct (n / 256) :: oct n :: oct ty :: oct fl :: put32 i ++ pl.
(** A sender leaves undefined flags and the reserved bit unset. *)
Definition tidy (x : bytes) :=
  match x with
  | _::_::_::ty::fl::i::_ => (Z.land (u8 fl) (HFH2Envelope.mask (u8 ty)) =? u8 fl)%Z && (u8 i <? 128)%Z
  | _ => false end.
Definition head_of ty fl i (pl : bytes) := HFH2Envelope.Header (Z.of_nat (length pl)) ty fl i.
Theorem frame_read ty fl i pl r : 0 <= ty < 256 -> 0 <= fl < 256 -> 0 <= i < 2147483648 -> Z.of_nat (length pl) <= 16384 ->
  Z.land fl (HFH2Envelope.mask ty) = fl -> HFH2Envelope.check 16384 (head_of ty fl i pl) = None ->
  HFH2Envelope.extract 16384 (frame_octets ty fl i pl ++ r) = HFH2Envelope.Packet (head_of ty fl i pl) pl r /\ tidy (frame_octets ty fl i pl ++ r) = true.
Proof.
  intros T F I L M C. unfold frame_octets. cbv zeta. cbn [put32 app HFH2Envelope.extract tidy].
  assert (H : HFH2Envelope.receive_header (oct (Z.of_nat (length pl) / 65536)) (oct (Z.of_nat (length pl) / 256)) (oct (Z.of_nat (length pl))) (oct ty) (oct fl)
    (oct (i / 16777216)) (oct (i / 65536)) (oct (i / 256)) (oct i) = head_of ty fl i pl).
  { unfold HFH2Envelope.receive_header, head_of. unfold stream_id, u32, u24, u16. rewrite !oct_u8.
    rewrite (Z.mod_small ty), (Z.mod_small fl), M by lia. f_equal; lia. }
  rewrite H, C. cbn [head_of HFH2Envelope.size]. rewrite Nat2Z.id, length_app.
  rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all. cbn [firstn skipn]. rewrite app_nil_r.
  split; [reflexivity|]. rewrite !oct_u8, (Z.mod_small ty), (Z.mod_small fl), M, Z.eqb_refl by lia. apply Z.ltb_lt. lia.
Qed.
Lemma frame_more ty fl i pl : frame_octets ty fl i pl <> [].
Proof. discriminate. Qed.
Lemma frame_long ty fl i pl : length (frame_octets ty fl i pl) = (9 + length pl)%nat.
Proof. unfold frame_octets. cbv zeta. cbn [length]. rewrite length_app. reflexivity. Qed.

(** ** Field blocks *)
Definition brief (f : field) := (length (fst f) <=? 126)%nat && (length (snd f) <=? 126)%nat.
Definition put_text (v : bytes) := oct (Z.of_nat (length v)) :: v.
Definition put_field (f : field) := x00 :: put_text (fst f) ++ put_text (snd f).
(** After the peer has lowered its limit, the next block starts with a
    change of the table size (RFC 7541 §4.2). *)
Definition put_fields (c : context) (fs : list field) :=
  (if (low c <? capacity (current c))%N then [x20] else []) ++ flat_map put_field fs.

Lemma text_read v r : (length v <= 126)%nat -> literal (Bound (Some 65536%N) (Some 8%nat)) 7 (put_text v ++ r) = Some (v,r).
Proof.
  intros L. unfold put_text. cbn [app literal].
  assert (O : octet (oct (Z.of_nat (length v))) = N.of_nat (length v)) by (unfold octet; rewrite oct_nat; lia).
  assert (I : integer (Bound (Some 65536%N) (Some 8%nat)) 7 (oct (Z.of_nat (length v)) :: v ++ r) = Some (N.of_nat (length v), v ++ r)).
  { unfold integer, raw_integer. change ((1 <=? 7)%nat && (7 <=? 8)%nat) with true. cbv iota zeta. rewrite O.
    change (2 ^ N.of_nat 7)%N with 128%N. rewrite N.mod_small by lia. rewrite (proj2 (N.eqb_neq _ _)) by lia.
    unfold within. cbn [value_limit byte_limit]. cbn [length].
    rewrite (proj2 (N.leb_le _ _)) by lia. rewrite (proj2 (Nat.leb_le _ _)) by lia. reflexivity. }
  rewrite I. rewrite (proj2 (N.leb_le _ _)) by (rewrite length_app; lia).
  assert (F : flag (oct (Z.of_nat (length v))) (N.of_nat 7) = false).
  { unfold flag. rewrite O. apply N.bits_above_log2. destruct (length v) as [|n]; [cbn; lia|]. apply N.log2_lt_pow2; [lia|]. change (2 ^ N.of_nat 7)%N with 128%N. lia. }
  rewrite F, Nat2N.id, firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all. cbn [firstn skipn app]. now rewrite app_nil_r.
Qed.
Lemma field_read t f r : brief f = true -> read_field lim t x00 (put_text (fst f) ++ put_text (snd f) ++ r) = Some ((f,Without),r).
Proof.
  intros B. unfold brief in B. apply andb_true_iff in B as [N V]. apply Nat.leb_le in N, V.
  unfold read_field. change (flag x00 7) with false. change (flag x00 6) with false. change (flag x00 4) with false. cbv iota zeta.
  assert (I : integer (index_bound lim) 4 (x00 :: put_text (fst f) ++ put_text (snd f) ++ r) = Some (0%N, put_text (fst f) ++ put_text (snd f) ++ r)).
  { unfold integer. change (raw_integer 4 (x00 :: put_text (fst f) ++ put_text (snd f) ++ r)) with (Some (0%N, put_text (fst f) ++ put_text (snd f) ++ r)).
    cbv iota beta. unfold within, lim. cbn [index_bound value_limit byte_limit]. change (N.leb 0 65536) with true. rewrite (proj2 (Nat.leb_le _ _)) by (cbn [length]; lia). reflexivity. }
  unfold name. rewrite I. unfold lim. cbn [name_bound value_bound]. rewrite (text_read _ _ N), (text_read _ _ V). cbn [option_map fst snd]. now destruct f.
Qed.
Lemma fields_read m fs : forall n t b, (length (flat_map put_field fs) <= n)%nat -> forallb brief fs = true ->
  parse n lim m b t (flat_map put_field fs) = Some (Done t [] (map (fun f => (f,Without)) fs)).
Proof.
  induction fs as [|f fs IH]; intros n t b L B; [now destruct n|]. cbn [forallb] in B. apply andb_true_iff in B as [B Bs].
  cbn [flat_map map] in *. change (put_field f ++ flat_map put_field fs) with (x00 :: (put_text (fst f) ++ put_text (snd f)) ++ flat_map put_field fs) in *.
  rewrite <- app_assoc in *. destruct n as [|n]; [cbn in L; lia|]. cbn [parse]. change (update x00) with false. cbv iota. rewrite (field_read _ _ _ B).
  change (apply_field (f,Without) t) with t. rewrite IH; [reflexivity| |exact Bs]. cbn [length] in L. rewrite !length_app in L. lia.
Qed.
Theorem block_read c fs : forallb brief fs = true -> exists c', decode lim c (put_fields c fs) = Some (c',fs) /\ ceiling c' = ceiling c /\ (low c' = ceiling c)%N.
Proof.
  intros B. unfold put_fields, decode, receive. pose proof (map_map (fun f : field => (f,Without)) fst fs) as M. cbn [fst] in M. rewrite map_id in M.
  destruct (N.ltb (low c) (capacity (current c))) eqn:O.
  - cbn [app length]. cbn [parse]. change (update x20) with true. cbv iota.
    assert (I : integer (size_bound lim) 5 (x20 :: flat_map put_field fs) = Some (0%N, flat_map put_field fs)).
    { unfold integer. change (raw_integer 5 (x20 :: flat_map put_field fs)) with (Some (0%N, flat_map put_field fs)).
      cbv iota beta. unfold within, lim. cbn [size_bound value_limit byte_limit]. change (N.leb 0 65536) with true. rewrite (proj2 (Nat.leb_le _ _)) by (cbn [length]; lia). reflexivity. }
    rewrite I, (proj2 (N.leb_le _ _)) by apply N.le_0_l. rewrite fields_read by (trivial; lia). cbn [option_map prepend_size].
    unfold obeys. rewrite O. unfold prepend_size. cbn [final changes fields]. rewrite (proj2 (N.leb_le 0 (low c))) by apply N.le_0_l. eexists. cbn [option_map]. unfold plain. cbn [fields]. rewrite M. auto.
  - cbn [app]. rewrite fields_read by (trivial; lia). unfold obeys. rewrite O. eexists. cbn [option_map]. unfold plain. cbn [fields]. rewrite M. auto.
Qed.
Lemma put_fields_size c fs k : forallb brief fs = true -> (length fs <= k)%nat -> (length (put_fields c fs) <= 1 + 255 * k)%nat.
Proof.
  intros B L. assert (H : (length (flat_map put_field fs) <= 255 * length fs)%nat).
  { clear L. induction fs as [|f fs IH]; [cbn; lia|]. cbn [forallb] in B. apply andb_true_iff in B as [B Bs]. specialize (IH Bs).
    unfold brief in B. apply andb_true_iff in B as [N V]. apply Nat.leb_le in N, V. cbn [flat_map]. rewrite length_app.
    unfold put_field, put_text in IH |- *. cbn [length]. rewrite length_app. cbn [length]. lia. }
  unfold put_fields. rewrite length_app. destruct (_ <? _)%N; cbn [length]; nia.
Qed.
