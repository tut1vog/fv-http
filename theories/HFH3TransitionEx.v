(** RFC 9204 Appendix B. Continue the exact table of HFQpackEx.
    The model stores the dynamic table oldest first. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFHpackWire HFQpackTable
  HFQpackSection HFQpackState HFQpackDecode HFQpackWire HFQpackBridge HFQpackEx.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition literal_path := [x00;x00;x51;x0b] ++ B "/index.html".
Definition first_section := SectionData 0 0 0 [Named false (Static 1) (B "/index.html")].
Example b1 :
  parse_section unlimited (start 220) 0 literal_path = Some first_section /\
  decompress unlimited (start 220) 0 literal_path false =
    Decoded [(B ":path",B "/index.html")] /\
  acknowledge first_section = None /\
  emit (fresh 220 1) first_section [(B ":path",B "/index.html")] (fresh 220 1).
Proof. repeat split; try reflexivity; try (change (0 <= 1); lia). Qed.

Definition custom : field := (B "custom-key",B "custom-value").
Definition literal_insert := [x4a] ++ fst custom ++ [x0c] ++ snd custom.
Definition three := Table 220 220 0 [authority;path;custom].
Definition speculative := Encoder three 2 [] 1.
Definition informed := Encoder three 3 [] 1.
Example b3 :
  encoder_input unlimited two literal_insert = Some (three,[]) /\
  used (entries three) = 160 /\
  decoder_input unlimited speculative [x01] = Some (informed,[]).
Proof. repeat split; reflexivity. Qed.
Example b3_update : update acked (Insert custom) speculative.
Proof.
  split; [change (0 < 220); lia|]. exists three.
  split; [reflexivity|]. split; [|reflexivity]. intros i _ E. inversion E.
Qed.

Definition four := Table 220 220 0 [authority;path;custom;authority].
Definition duplicated := Encoder four 3 [] 1.
Definition section8 := SectionData 8 4 4 [Indexed (Before 0);Indexed (Static 1);Indexed (Before 1)].
Definition bytes8 := [x05;x00;x80;xc1;x81].
Definition sent8 := Encoder four 3 [section8] 1.
Definition values8 := [authority;(B ":path",B "/");custom].
Example b4 :
  encoder_input unlimited three [x02] = Some (four,[]) /\
  used (entries four) = 217 /\ refs section8 = [3;2] /\
  parse_section unlimited three 8 bytes8 = Some section8 /\
  decompress unlimited three 8 bytes8 false = Wait /\
  decompress unlimited four 8 bytes8 false = Decoded values8 /\
  decoder_input unlimited sent8 [x48] = Some (duplicated,[]).
Proof. repeat split; reflexivity. Qed.
Example b4_send :
  update informed (Duplicate 2) duplicated /\ emit duplicated section8 values8 sent8.
Proof.
  split.
  - split; [change (0 < 220); lia|]. exists four.
    split; [reflexivity|]. split; [|reflexivity]. intros i _ E. inversion E.
  - repeat split; try reflexivity; apply Nat.le_refl.
Qed.
Definition waiting := Decoder three 3 [section8] 1.
Definition cancelled := Decoder three 3 [] 1.
Example b4_receive :
  receive_block unlimited cancelled 8 bytes8 section8 waiting /\
  decoder_step waiting (Abandon 8 (Some (Cancel 8))) cancelled /\
  decoder_step cancelled (Instruction (Duplicate 2)) (Decoder four 3 [] 1).
Proof.
  split.
  - split; [reflexivity|constructor; reflexivity].
  - split.
    + exact (abandon waiting 8 (Some (Cancel 8)) (or_introl eq_refl)).
    + constructor. reflexivity.
Qed.
Example after_cancellation :
  known duplicated = 3 /\ ~ evictable sent8 2 /\ evictable duplicated 2 /\
  ~ evictable duplicated 3.
Proof.
  split; [reflexivity|]. split.
  - intros [_ P]. apply (P section8 (or_introl eq_refl)). right; left; reflexivity.
  - split.
    + split; [change (2 < 3); lia|intros s I; inversion I].
    + intros [L _]. change (3 < 3) in L. lia.
Qed.

Definition custom2 : field := (B "custom-key",B "custom-value2").
Definition five := Table 220 220 1 [path;custom;authority;custom2].
Definition final_encoder := Encoder five 3 [] 1.
Example b5 :
  encoder_input unlimited four ([x81;x0d] ++ snd custom2) = Some (five,[]) /\
  used (entries five) = 215 /\ inserted five = 5 /\
  lookup five 0 = None /\ lookup five 3 = Some authority /\ lookup five 4 = Some custom2.
Proof. repeat split; reflexivity. Qed.
Example b5_update :
  update duplicated (WithName false 1 (snd custom2)) final_encoder.
Proof.
  split; [change (0 < 220); lia|]. exists five.
  split; [reflexivity|]. split; [|reflexivity].
  intros i _ L. change (i < 1) in L. split; [change (i < 3); lia|intros s I; inversion I].
Qed.

(** The last cancellation precedes delivery of the duplicate. No
    section acknowledgment for stream 8 is synthesized. *)
Example complete_decoder :
  run 220 1 (Decoder five 3 [] 1).
Proof.
  destruct b4_receive as [[_ A] [B C]].
  eapply evolve with (d:=Decoder four 3 [] 1)
    (op:=Instruction (WithName false 1 (snd custom2))).
  - eapply evolve; [|exact C].
    eapply evolve; [|exact B].
    eapply evolve; [|exact A].
    eapply evolve with (d:=Decoder three 2 [] 1) (op:=Notify 1).
    + eapply evolve with (d:=Decoder two 2 [] 1) (op:=Instruction (Insert custom)).
      * apply decoder_trace.
      * constructor. reflexivity.
    + exact (notify (Decoder three 2 [] 1) 1 (Nat.lt_0_succ _) (Nat.le_refl _)).
  - constructor. reflexivity.
Qed.

Example complete_encoder :
  history 220 1 final_encoder.
Proof.
  destruct b4_send as [D F].
  eapply next with (e:=duplicated); [|eapply change; exact b5_update].
  eapply next with (e:=sent8); [|apply (signal _ _ (Cancel 8)); reflexivity].
  eapply next with (e:=duplicated); [|eapply fields; exact F].
  eapply next with (e:=informed); [|eapply change; exact D].
  eapply next with (e:=speculative); [|apply (signal _ _ (Increment 1)); reflexivity].
  eapply next with (e:=acked); [|eapply change; exact b3_update].
  eapply next with (e:=sent); [|apply (signal _ _ (Ack 4)); reflexivity].
  eapply next with (e:=Encoder two 0 [] 1); [|eapply fields; exact pending_sent].
  eapply next with (e:=Encoder one 0 [] 1).
  - eapply next with (e:=Encoder base_table 0 [] 1).
    + eapply next with (e:=fresh 220 1).
      * eapply next with (e:=fresh 220 1); [constructor|eapply fields; exact (proj2 (proj2 (proj2 b1)))].
      * apply (change _ _ (SetCapacity 220)). split; [change (0 < 220); lia|].
        exists base_table. split; [reflexivity|]. split; [|reflexivity].
        intros i D0 L. inversion L.
    + apply (change _ _ (WithName true 0 (snd authority))). split; [change (0 < 220); lia|].
      exists one. split; [reflexivity|]. split; [|reflexivity]. intros i D0 L. inversion L.
  - apply (change _ _ (WithName true 1 (snd path))). split; [change (0 < 220); lia|].
    exists two. split; [reflexivity|]. split; [|reflexivity]. intros i D0 L. inversion L.
Qed.

Theorem both_sides :
  encoder_ok final_encoder /\ sound (Decoder five 3 [] 1) /\
  known final_encoder = 3 /\ inserted (dynamic final_encoder) = 5.
Proof.
  split; [exact (encoder_invariant _ _ _ complete_encoder)|].
  split; [exact (decoder_invariant _ _ _ complete_decoder)|]. split; reflexivity.
Qed.

(** An explicit action list also records the first section, which
    leaves the initial decoder state unchanged. *)
Inductive trace : decoder -> list operation -> decoder -> Prop :=
| idle d : trace d [] d
| advance d op d' ops last :
    decoder_step d op d' -> trace d' ops last -> trace d (op :: ops) last.

Definition appendix_b :=
  [Begin first_section; Deliver first_section [(B ":path",B "/index.html")] None;
   Instruction (SetCapacity 220); Begin post;
   Instruction (WithName true 0 (snd authority));
   Instruction (WithName true 1 (snd path));
   Deliver post [authority;path] (Some (Ack 4));
   Instruction (Insert custom); Notify 1;
   Begin section8; Abandon 8 (Some (Cancel 8)); Instruction (Duplicate 2);
   Instruction (WithName false 1 (snd custom2))].
Example complete_order :
  trace (init_decoder 220 1) appendix_b (Decoder five 3 [] 1).
Proof.
  unfold appendix_b. destruct b4_receive as [[_ A] [C D]].
  eapply advance with (d':=Decoder (start 220) 0 [first_section] 1);
    [constructor; reflexivity|].
  eapply advance; [exact (deliver (Decoder (start 220) 0 [first_section] 1) first_section [] [(B ":path",B "/index.html")]
    false eq_refl eq_refl)|].
  eapply advance with (d':=Decoder base_table 0 [] 1); [constructor; reflexivity|].
  eapply advance with (d':=Decoder base_table 0 [post] 1); [constructor; reflexivity|].
  eapply advance with (d':=Decoder one 0 [post] 1); [constructor; reflexivity|].
  eapply advance with (d':=Decoder two 0 [post] 1); [constructor; reflexivity|].
  eapply advance; [exact (deliver (Decoder two 0 [post] 1) post [] [authority;path] false eq_refl eq_refl)|].
  eapply advance with (d':=Decoder three 2 [] 1); [constructor; reflexivity|].
  eapply advance; [exact (notify (Decoder three 2 [] 1) 1 (Nat.lt_0_succ _) (Nat.le_refl _))|].
  eapply advance; [exact A|]. eapply advance; [exact C|]. eapply advance; [exact D|].
  eapply advance with (d':=Decoder five 3 [] 1); [constructor; reflexivity|constructor].
Qed.
