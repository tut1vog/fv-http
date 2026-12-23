(** * IV112: a buffer that may wrap, and the octets it stands for

    [struct buffer] (include/haproxy/buf.h): [size] bytes at [area], of
    which [data] are in use from offset [head], going on at offset 0 when
    they reach the end.  [at_ring size head cv l]: the octets in use, in
    order, are [l]; [cv] is what the whole area holds.  The other bytes of
    [cv] are not constrained (they may be uninitialised).

    Only what the HTTP octets need is here: the octets read at an offset
    ([at_ring_nth]), a contiguous piece ([ring_seg]), and that dropping
    consumed octets ([at_ring_skip], what [b_del] does) and moving the head
    leave the sequence as it is. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Local Open Scope logic.

(** [b_peek_ofs]: at most one turn. *)
Definition rpos (size head i : Z) : Z := if zlt (head + i) size then head + i else head + i - size.

Definition at_ring (size head : Z) (cv : list val) (l : list byte) : Prop :=
  Zlength cv = size /\ 0 <= head < size /\ Zlength l <= size /\
  forall i, 0 <= i < Zlength l -> Znth (rpos size head i) cv = Vbyte (Znth i l).

Lemma rpos_range size head i : 0 <= head < size -> 0 <= i <= size -> 0 <= rpos size head i < size.
Proof. intros. unfold rpos. if_tac; lia. Qed.

(** The octets from offset [s] on, as far as they are contiguous. *)
Definition contig (size head s len : Z) : Z := Z.min (len - s) (size - rpos size head s).

Lemma contig_range size head s len : 0 <= head < size -> 0 <= s <= len -> len <= size ->
  0 <= contig size head s len /\ rpos size head s + contig size head s len <= size /\ s + contig size head s len <= len.
Proof. intros. pose proof (rpos_range size head s). unfold contig. lia. Qed.

Lemma ring_seg size head cv l s a : at_ring size head cv l -> 0 <= s -> 0 <= a -> s + a <= Zlength l -> rpos size head s + a <= size ->
  sublist (rpos size head s) (rpos size head s + a) cv = map Vbyte (sublist s (s + a) l).
Proof.
  intros (Hc & Hh & Hl & Hn) Hs Ha Hsl Hsa. pose proof (rpos_range size head s Hh ltac:(lia)) as Hp.
  assert (L1 : Zlength (sublist (rpos size head s) (rpos size head s + a) cv) = a) by (rewrite Zlength_sublist; lia).
  assert (L2 : Zlength (sublist s (s + a) l) = a) by (rewrite Zlength_sublist; lia).
  apply Znth_eq_ext; [rewrite Zlength_map; lia|]. intros i Hi. rewrite L1 in Hi.
  rewrite Znth_map by lia. rewrite !Znth_sublist by lia. rewrite (Z.add_comm i s), <- Hn by lia. f_equal.
  unfold rpos in *. repeat if_tac; repeat if_tac in Hsa; lia.
Qed.

(** What is left after [n] octets are consumed: [b_del] moves the head. *)
Lemma at_ring_skip size head cv l n : at_ring size head cv l -> 0 <= n <= Zlength l -> 
  at_ring size (rpos size head n) cv (sublist n (Zlength l) l).
Proof.
  intros (Hc & Hh & Hl & Hn) Hs. split; [exact Hc|]. split; [apply rpos_range; lia|].
  rewrite Zlength_sublist by lia. split; [lia|]. intros i Hi. rewrite Znth_sublist by lia. rewrite (Z.add_comm i n), <- Hn by lia. f_equal.
  unfold rpos. repeat if_tac; lia.
Qed.

(** ** In memory *)
Definition t_buffer := Tstruct _buffer noattr.
Definition bufst (b : val) (size : Z) (area : val) (dat head : Z) : mpred :=
  data_at Ews t_buffer (Vlong (Int64.repr size), (area, (Vlong (Int64.repr dat), Vlong (Int64.repr head)))) b.
Definition ringat (b : val) (size : Z) (area : val) (head : Z) (cv : list val) (l : list byte) : mpred :=
  !! (at_ring size head cv l /\ 2 * size <= Int.max_signed) &&
  (bufst b size area (Zlength l) head * data_at Ews (tarray tschar size) cv area).
(** Where the area is and where it starts is not observable. *)
Definition ring (b : val) (size : Z) (l : list byte) : mpred :=
  EX area : val, EX head : Z, EX cv : list val, ringat b size area head cv l.

(** A piece of an array of characters. *)
Lemma arr_seg n p a cv base : 0 <= p -> 0 <= a -> p + a <= n -> Zlength cv = n -> field_compatible (tarray tschar n) nil base ->
  data_at Ews (tarray tschar n) cv base =
  data_at Ews (tarray tschar p) (sublist 0 p cv) base *
  data_at Ews (tarray tschar a) (sublist p (p + a) cv) (offset_val p base) *
  data_at Ews (tarray tschar (n - (p + a))) (sublist (p + a) n cv) (offset_val (p + a) base).
Proof.
  intros Hp Ha Hn Hl FC. unfold tarray.
  rewrite (split3_data_at_Tarray Ews tschar n p (p + a) cv cv (sublist 0 p cv) (sublist p (p + a) cv) (sublist (p + a) n cv));
    [|split; [intros; reflexivity|reflexivity]|lia|split; [exact Hn|exact (Z.eq_le_incl _ _ (eq_sym Hl))]|symmetry; exact (sublist_same 0 n cv eq_refl (eq_sym Hl))|reflexivity..].
  replace (p + a - p) with a by lia. fold (tarray tschar n).
  rewrite !field_address0_offset by auto with field_compatible. simpl nested_field_offset.
  replace (0 + 1 * p) with p by lia. replace (0 + 1 * (p + a)) with (p + a) by lia. reflexivity.
Qed.
