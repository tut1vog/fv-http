(** * What the goto-free rewrite leaves alone

    The proofs are about [hap_chunk_nogoto.c].  These functions have the
    same Clight in the translation unit of the code as extracted; only
    [h1_parse_chunk_ext], [h1_parse_chunk_size] and [h1_parse_chunk] rest on
    scripts/difftest. *)
Require FvHap.Clight.hap_chunk FvHap.Clight.hap_chunk_nogoto.
Module O := FvHap.Clight.hap_chunk.
Module N := FvHap.Clight.hap_chunk_nogoto.

Lemma same_hex2i : O.f_hex2i = N.f_hex2i.
Proof. reflexivity. Qed.

(** The buffer functions and the CRLF. *)
Lemma same_buf : O.f_b_orig = N.f_b_orig /\ O.f_b_data = N.f_b_data /\ O.f_b_wrap = N.f_b_wrap /\
  O.f___b_peek_ofs = N.f___b_peek_ofs /\ O.f___b_peek = N.f___b_peek /\ O.f_b_peek_ofs = N.f_b_peek_ofs /\
  O.f_b_peek = N.f_b_peek /\ O.f_h1_skip_chunk_crlf = N.f_h1_skip_chunk_crlf.
Proof. repeat split; reflexivity. Qed.

(** The body functions but [h1_parse_chunk]. *)
Lemma same_body : O.f_h1_parse_msg_chunks = N.f_h1_parse_msg_chunks /\ O.f_h1_parse_msg_data = N.f_h1_parse_msg_data /\
  O.composites = N.composites.
Proof. repeat split; reflexivity. Qed.
