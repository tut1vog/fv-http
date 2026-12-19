(** Lemmas for the proof of [h1_parse_chunk_ext]: the input seen from an
    index, and C-level facts about one byte in model terms. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Require Import FvHap.Verif.Classes.
Require Import FvHap.Verif.Lib.
Require FvHap.Model.Conv.
Require FvHttp.Bytes FvHttp.HapReqLine FvHttp.HapChunked.

(** The rest of the input from index [j]. *)
Definition W (l : list byte) (j : Z) : FvHttp.Bytes.bytes := tobs (sublist j (Zlength l) l).

Lemma W_cons l j : 0 <= j < Zlength l -> W l j = tob (Znth j l) :: W l (j + 1).
Proof.
  intros Hj. unfold W, tobs. rewrite (sublist_split j (j + 1) (Zlength l)) by lia.
  rewrite sublist_len_1 by lia. reflexivity.
Qed.

Lemma W_end l : W l (Zlength l) = nil.
Proof. unfold W. rewrite sublist_nil. reflexivity. Qed.

Lemma Zlength_W l j : 0 <= j <= Zlength l -> Zlength (W l j) = Zlength l - j.
Proof. intros Hj. unfold W, tobs. rewrite Zlength_map, Zlength_sublist by lia. lia. Qed.

(** One byte compared with an ASCII constant. *)
Lemma signed_ascii (c : byte) k : 0 <= k < 128 -> (Byte.signed c = k <-> Byte.unsigned c = k).
Proof.
  intros Hk. rewrite signed_of_ub. pose proof (ub_range c) as U. unfold ub in U.
  destruct (Z.ltb_spec (Byte.unsigned c) 128); lia.
Qed.

Lemma tob_is (c : byte) (b : Corelib.Init.Byte.byte) :
  Byte.signed c = Z.of_nat (FvHttp.Bytes.bnat b) -> Z.of_nat (FvHttp.Bytes.bnat b) < 128 -> tob c = b.
Proof.
  intros H Hb. apply FvHttp.Bytes.byte_eqb_eq. rewrite tob_eqb. apply Z.eqb_eq.
  apply signed_ascii; [lia|exact H].
Qed.

Lemma tob_isnt (c : byte) (b : Corelib.Init.Byte.byte) :
  Byte.signed c <> Z.of_nat (FvHttp.Bytes.bnat b) -> Z.of_nat (FvHttp.Bytes.bnat b) < 128 ->
  FvHttp.Bytes.byte_eqb (tob c) b = false.
Proof.
  intros H Hb. rewrite tob_eqb. apply Z.eqb_neq. intro X. apply H. apply signed_ascii; [lia|exact X].
Qed.

(** Table lookups. *)
Lemma and_flag_true x b : Int.eq x Int.zero = negb b -> x <> Int.zero -> b = true.
Proof. intros E N. destruct b; auto. simpl in E. apply Int.same_if_eq in E. contradiction. Qed.
Lemma and_flag_false x b : Int.eq x Int.zero = negb b -> x = Int.zero -> b = false.
Proof. intros E N. subst. rewrite Int.eq_true in E. destruct b; auto. Qed.

Lemma cls_load (c : byte) :
  Znth (Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed c)))) (map (fun z => Vint (Int.repr z)) cls)
  = Vint (Int.repr (Znth (Byte.unsigned c) cls)).
Proof.
  rewrite zext_byte, Int.signed_repr by (pose proof (ub_range c); unfold ub in *; rep_lia).
  rewrite Znth_map; [reflexivity|]. rewrite Zlength_cls. pose proof (ub_range c). unfold ub in *. lia.
Qed.

Lemma cls_index (c : byte) :
  0 <= Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed c))) < Zlength (map (fun z => Vint (Int.repr z)) cls).
Proof.
  rewrite Zlength_map, Zlength_cls, zext_byte, Int.signed_repr; pose proof (ub_range c); unfold ub in *; rep_lia.
Qed.

Definition spht (c : byte) := FvHttp.HapReqLine.hap_spht (tob c).
Definition tok (c : byte) := FvHttp.HapReqLine.hap_tok (tob c).
Definition ctl (c : byte) := FvHttp.HapChunked.hap_ctl (tob c).

Lemma cls_spht_c c : Int.eq (Int.and (Int.repr (Znth (Byte.unsigned c) cls)) (Int.repr 8)) Int.zero = negb (spht c).
Proof. apply cls_spht. apply ub_range. Qed.
Lemma cls_tok_c c : Int.eq (Int.and (Int.repr (Znth (Byte.unsigned c) cls)) (Int.repr 32)) Int.zero = negb (tok c).
Proof. apply cls_tok. apply ub_range. Qed.
Lemma cls_ctl_c c : Int.eq (Int.and (Int.repr (Znth (Byte.unsigned c) cls)) (Int.repr 1)) Int.zero = negb (ctl c).
Proof. apply cls_ctl. apply ub_range. Qed.
