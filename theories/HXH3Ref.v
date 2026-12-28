(** * HF-X-VI, HFX59 (file HXH3Ref): the sections under way in REF's joint
      QPACK model are in the window
    REF-X's [RefH3Joint.joined] is kept by everything either end of one
    QPACK direction of REF's two HTTP/3 programs does
    ([RefH3Dynamic], [RefH3Twin]).  It holds of HF's encoder and decoder
    states, the instructions under way and the sections the decoder has
    yet to read.
    - [ref_window]: of every section REF has written and the peer has yet
      to read, the decoder's count of insertions is in the window of
      [HFXH3Table.Window], at every moment, with the same largest capacity
      on both ends of the direction.  This is the local [Window] of a state
      of the joint model, not the premise [CountWindow] of
      [HFXH3Plays.fields_agree], which speaks of a whole [HFXH3Free.XRun];
    - [ref_agrees]: and what the decoder makes of such a section, by HF's
      parse and decode (with names that may not be indexed off), is the section and the fields that were meant, as
      [HFXH3Table.same_parse] and [same_fields] say in general.
    REF's runs ([RefH3Twin.deep3]) are not mapped event by event onto
    [HFXH3Free.XRun] here, so [CountWindow] of REF's whole runs is not
    established. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackBridge HFQpackDecode HFQpackTransit
  HFH3ControlWire RefH3Message RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Press RefH3Joint HFXH3Table.
Import ListNotations.

Theorem ref_window max bound e x fb d due id s fs : joined max bound e x fb d due -> In (s,fs) (due id) ->
  maximum (resident_table d) = max /\ Window max (inserted (resident_table d)) (ric s).
Proof.
  intros J I. split; [exact (joined_table _ _ _ _ _ _ _ J)|]. destruct (Nat.eq_dec (ric s) 0) as [Z|P]; [left; exact Z|right].
  destruct (jn_due _ _ _ _ _ _ _ J _ _ _ I) as [W X]. destruct (jn_max _ _ _ _ _ _ _ J) as [M L].
  assert (P' : 0 < minimum (refs s)) by (rewrite (ws_ric _ _ _ W) in P; unfold needed in P; lia). destruct (minimum_met _ P') as (i & R & Q). destruct (due_live _ _ _ _ _ _ _ J _ _ _ I _ R) as [A B].
  destruct (replay_keeps _ _ _ _ (joined_replay _ _ _ _ _ _ _ J)) as (_ & _ & In_ & _). destruct (jn_ok _ _ _ _ _ _ _ J) as (F & _). pose proof (entries_few _ F) as En. rewrite M in En.
  pose proof (jn_kept _ _ _ _ _ _ _ J) as K. pose proof (jn_lag _ _ _ _ _ _ _ J) as Lg. destruct (due_outstanding _ _ _ _ _ _ _ J _ _ _ I ltac:(lia)) as (_ & e' & Re & Kn & _). destruct (replies_least _ _ _ Re) as (K' & _).
  assert (Rn : ric s = S i) by (rewrite (ws_ric _ _ _ W); exact Q).
  assert (T : 0 < max / 32 /\ ric s <= inserted (resident_table d) + max / 32 /\ inserted (resident_table d) < ric s + max / 32) by (unfold actual, inserted in *; lia).
  destruct T as [T1 [T2 T3]]. split; [|split; [exact T3|exact T2]]. destruct (Nat.lt_ge_cases max 32) as [C|C]; [|exact C]. rewrite Nat.div_small in T1 by exact C. lia.
Qed.

Theorem ref_agrees max bound e x fb d due id s fs : joined max bound e x fb d due -> In (s,fs) (due id) ->
  parse_section lim (resident_table d) id (block_in max s) = Some s /\
  forall fs', decode_section (resident_table d) false s = Decoded fs' -> fs' = fs.
Proof.
  intros J I. split; [exact (joined_parses _ _ _ _ _ _ _ J _ _ _ I)|]. intros fs' D.
  rewrite (joined_says _ _ _ _ _ _ _ J _ _ _ I) in D. destruct (_ <? _); congruence.
Qed.
