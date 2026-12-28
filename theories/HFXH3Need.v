(** * HF-X-VI, HFX60 (file HFXH3Need): what the agreement of field sections
      uses, and what a table may do without it
    [HFXH3Plays.fields_agree] has two sufficient conditions beyond each end
    playing its part: the encoder and the decoder of the one direction use
    the same largest table capacity (the other direction has its own), and
    the reader's count of insertions is in the window of the count the frame
    was written with ([CountWindow]).  Here, for each, two tables built
    from the start of one list of instructions, as an encoder's and a
    decoder's are, and one field block: the encoder's table reads it as a
    section with one meaning; the decoder's table, with the premise broken,
    reads the same octets as another section and decodes it to another
    field, without any error.
    - [capacity_matters]: the decoder keeps a larger table (128 against
      64).  The Required Insert Count is sent modulo twice the number of
      entries the table can hold, so the decoder takes 5 for 9;
    - [window_matters]: the same capacity, but the decoder parses the block
      before it has the insertions that bring its count into the window,
      and takes 5 for 1.
    These are witnesses about tables and one block, not executions: an
    encoder that inserts five entries into a table that holds one must have
    had the first four acknowledged, which a decoder does only once it has
    them.  It is not proved that ends which play their parts can reach such
    a state, nor that the two conditions cannot be done without.  Whether
    they follow from the two ends' conformance is open (HFX-O1, HFX-O2 in
    docs/hf-x-vi-v1.md). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackTable HFQpackSection HFQpackWire HFXH3Table.
Import ListNotations.
Set Default Goal Selector "!".

Fixpoint build (t : table) (cs : list instruction) : option table :=
  match cs with [] => Some t | c :: r => match apply_instruction t c with Some t' => build t' r | None => None end end.
Lemma build_built cs : forall t0 cs0 t t', Built t0 cs0 t -> build t cs = Some t' -> Built t0 (cs0 ++ cs) t'.
Proof.
  induction cs as [|c cs IH]; intros t0 cs0 t t' B H; cbn in H.
  - injection H as <-. rewrite app_nil_r. exact B.
  - destruct (apply_instruction t c) as [u|] eqn:A; [|discriminate].
    replace (cs0 ++ c :: cs) with ((cs0 ++ [c]) ++ cs) by (rewrite <- app_assoc; reflexivity).
    exact (IH _ _ _ _ (Bu_one _ _ _ _ _ B A) H).
Qed.
Corollary built_of m cs t : build (start m) cs = Some t -> Built (start m) cs t.
Proof. intros H. exact (build_built cs _ [] _ _ (Bu_none _) H). Qed.

(** Entries with an empty name and a one-octet value: one fits in 64. *)
Definition v (n : byte) : field := ([], [n]).
Definition ins5 := [SetCapacity 64; Insert (v x31); Insert (v x32); Insert (v x33); Insert (v x34); Insert (v x35)].
Definition ins4 := [Insert (v x36); Insert (v x37); Insert (v x38); Insert (v x39)].
(** Count 2, base by delta 0, the entry just below the base. *)
Definition blk : bytes := [x02; x00; x80].

Theorem capacity_matters : exists E D0 D s s' fsE fsD,
  Built (start 64) ins5 E /\ Built (start 128) ins5 D0 /\ Built (start 128) (ins5 ++ ins4) D /\
  parse_section unlimited E 0 blk = Some s /\ ric s = needed s /\ expand E (base s) (lines s) = Some fsE /\
  parse_section unlimited D0 0 blk = Some s' /\ decode_section D0 false s' = Wait /\ decode_section D false s' = Decoded fsD /\
  ric s = 5 /\ ric s' = 9 /\ fsE = [v x35] /\ fsD = [v x39].
Proof.
  destruct (build (start 64) ins5) as [E|] eqn:BE; [|discriminate].
  destruct (build (start 128) ins5) as [D0|] eqn:BD0; [|discriminate].
  destruct (build (start 128) (ins5 ++ ins4)) as [D|] eqn:BD; [|discriminate].
  exists E, D0, D, (SectionData 0 5 5 [Indexed (Before 0)]), (SectionData 0 9 9 [Indexed (Before 0)]), [v x35], [v x39].
  repeat split; try apply built_of; auto; vm_compute in BE, BD0, BD; injection BE as <-; injection BD0 as <-; injection BD as <-; vm_compute; reflexivity.
Qed.

Theorem window_matters : exists E D0 D s s' fsE fsD,
  Built (start 64) ins5 E /\ Built (start 64) [] D0 /\ Built (start 64) (firstn 2 ins5) D /\
  parse_section unlimited E 0 blk = Some s /\ ric s = needed s /\ expand E (base s) (lines s) = Some fsE /\
  ~ Window 64 (inserted D0) (ric s) /\
  parse_section unlimited D0 0 blk = Some s' /\ decode_section D false s' = Decoded fsD /\
  ric s = 5 /\ ric s' = 1 /\ fsE = [v x35] /\ fsD = [v x31].
Proof.
  destruct (build (start 64) ins5) as [E|] eqn:BE; [|discriminate].
  destruct (build (start 64) (firstn 2 ins5)) as [D|] eqn:BD; [|discriminate].
  exists E, (start 64), D, (SectionData 0 5 5 [Indexed (Before 0)]), (SectionData 0 1 1 [Indexed (Before 0)]), [v x35], [v x31].
  repeat split; try apply built_of; auto; try (vm_compute in BE, BD; injection BE as <-; injection BD as <-; vm_compute; reflexivity).
  vm_compute in BE. injection BE as <-. vm_compute. intros [H|H]; [discriminate|lia].
Qed.
