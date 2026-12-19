(** [hex2i] is unchanged by the goto-free rewrite: its Clight is the same
    in both translation units. *)
Require FvHap.Clight.hap_chunk FvHap.Clight.hap_chunk_nogoto.

Lemma same_hex2i : FvHap.Clight.hap_chunk.f_hex2i = FvHap.Clight.hap_chunk_nogoto.f_hex2i.
Proof. reflexivity. Qed.
