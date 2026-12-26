(** Concrete QPACK traces. RFC 9204 Appendix B.2 values, followed by
    independent examples of references, eviction and error handling. *)
From Stdlib Require Import List Arith Bool Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFHpackWire HFQpackTable HFQpackSection
  HFQpackState HFQpackDecode HFQpackWire.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition authority : field := (B ":authority",B "www.example.com").
Definition path : field := (B ":path",B "/sample/path").
Definition base_table := Table 220 220 0 [].
Definition one := Table 220 220 0 [authority].
Definition two := Table 220 220 0 [authority;path].
Definition post_bytes := [x03;x81;x10;x11].
Definition post := SectionData 4 2 0 [Indexed (After 0);Indexed (After 1)].

Example capacity_wire :
  encoder_input unlimited (start 220) [x3f;xbd;x01] = Some (base_table,[]).
Proof. reflexivity. Qed.
Example insert_name_wire :
  encoder_input unlimited base_table ([xc0;x0f] ++ snd authority) = Some (one,[]) /\
  encoder_input unlimited one ([xc1;x0c] ++ snd path) = Some (two,[]) /\
  used (entries two) = 106.
Proof. repeat split; reflexivity. Qed.
Example blocked_prefix :
  parse_section unlimited base_table 4 post_bytes = Some post /\
  decompress unlimited base_table 4 post_bytes false = Wait /\
  decompress unlimited one 4 post_bytes false = Wait /\
  decompress unlimited two 4 post_bytes false = Decoded [authority;path].
Proof. repeat split; reflexivity. Qed.

Definition sent := Encoder two 0 [post] 1.
Definition acked := Encoder two 2 [] 1.
Example pending_sent :
  emit (Encoder two 0 [] 1) post [authority;path] sent.
Proof. repeat split; apply Nat.le_refl. Qed.
Example ack_wire :
  decoder_input unlimited sent [x84] = Some (acked,[]) /\
  feedback_error acked (Ack 4) = Some DecoderStreamError.
Proof. split; reflexivity. Qed.

Example required_name_and_value :
  required 0 [Named false (After 0) []] = 1 /\
  required 0 [Indexed (After 0)] = 1 /\
  required 2 [Named true (Before 0) []; Indexed (Before 1)] = 2.
Proof. repeat split; reflexivity. Qed.

Example wrapped :
  encode_required 100 9 = 4 /\ reconstruct 100 10 4 = Some 9 /\
  section_base 9 true 2 = Some 6 /\
  dynamic_index 6 (Before 1) = Some 4 /\
  dynamic_index 6 (After 1) = Some 7.
Proof. repeat split; reflexivity. Qed.

Example instruction_wires :
  read_instruction unlimited [x41;x61;x01;x62] = Some (Insert ([x61],[x62]),[]) /\
  read_instruction unlimited [x02] = Some (Duplicate 2,[]) /\
  read_feedback unlimited [x44] = Some (Cancel 4,[]) /\
  read_feedback unlimited [x01] = Some (Increment 1,[]).
Proof. repeat split; reflexivity. Qed.

Example field_wires :
  read_line unlimited [xc1] = Some (Indexed (Static 1),[]) /\
  read_line unlimited [x80] = Some (Indexed (Before 0),[]) /\
  read_line unlimited [x70;x00] = Some (Named true (Static 0) [],[]) /\
  read_line unlimited [x08;x00] = Some (Named true (After 0) [],[]) /\
  read_line unlimited [x31;x61;x01;x62] = Some (Literal true ([x61],[x62]),[]).
Proof. repeat split; reflexivity. Qed.

Example nonzero_ric :
  decode_section two true (SectionData 4 2 0 [Indexed (After 0)]) = Failed /\
  decode_section two false (SectionData 4 2 0 [Indexed (After 0)]) = Decoded [authority] /\
  decode_section two false (SectionData 4 1 0 [Indexed (After 1)]) = Failed.
Proof. repeat split; reflexivity. Qed.

Example same_stream_one_slot :
  blocked_count 0 [post;post] = 1 /\
  arrival_error (Decoder base_table 0 [post] 1)
    (SectionData 8 2 0 (lines post)) = Some DecompressionFailed.
Proof. split; reflexivity. Qed.

Example stream_ack_is_fifo :
  let second := SectionData 4 1 0 [Indexed (After 0)] in
  respond (Encoder two 0 [post;second] 1) (Ack 4) = Some (Encoder two 2 [second] 1) /\
  respond (Encoder two 0 [post;second] 1) (Cancel 4) = Some (Encoder two 0 [] 1).
Proof. split; reflexivity. Qed.

Example decoder_trace :
  run 220 1 (Decoder two 2 [] 1).
Proof.
  eapply evolve with (d:=Decoder two 0 [post] 1)
    (op:=Deliver post [authority;path] (Some (Ack 4))).
  - eapply evolve with (d:=Decoder one 0 [post] 1) (op:=Instruction (WithName true 1 (snd path))).
    + eapply evolve with (d:=Decoder base_table 0 [post] 1) (op:=Instruction (WithName true 0 (snd authority))).
      * eapply evolve with (d:=Decoder base_table 0 [] 1) (op:=Begin post).
        -- eapply evolve with (d:=init_decoder 220 1) (op:=Instruction (SetCapacity 220)).
           ++ constructor.
           ++ constructor. reflexivity.
        -- constructor. reflexivity.
      * constructor. reflexivity.
    + constructor. reflexivity.
  - exact (deliver (Decoder two 0 [post] 1) post [] [authority;path] false eq_refl eq_refl).
Qed.

Example decoder_dynamic_limit :
  (forall cmd e', ~ update (fresh 0 0) cmd e') /\
  early_capacity 0 (Some 220) = None /\
  early_capacity 220 None = Some DecoderStreamError.
Proof. split; [apply zero_no_instructions|split]; reflexivity. Qed.

Example pinned_until_ack :
  ~ update (Encoder two 2 [post] 1) (SetCapacity 0) (Encoder (Table 220 0 2 []) 2 [post] 1).
Proof.
  intros U. pose proof (referenced_stays _ _ _ post 0 U (Nat.le_refl 0) (or_introl eq_refl) (or_introl eq_refl)) as H.
  change (2 <= 0) in H. lia.
Qed.
Example shrink_after_ack :
  update acked (SetCapacity 0) (Encoder (Table 220 0 2 []) 2 [] 1).
Proof.
  split; [change (0 < 220); lia|].
  exists (Table 220 0 2 []). split; [reflexivity|].
  split; [|reflexivity]. intros i D L. split; [exact L|]. intros s S. inversion S.
Qed.
