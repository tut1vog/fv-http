(** Reading what this side has written.

    [RefH3Mind] reads the octets that this side sends as well, in the
    place of a prompt peer.  Here is what it gets of a message that was
    written by [RefH3App]: the same section and the same content, at once.
    No section refers to the dynamic table, so this does not depend on the
    limits that the peer has announced. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit RefH3Message
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App.
Import ListNotations.

Lemma ate_lighter who d l d' ys l' : chew1 who d l = Ate d' ys l' -> weight l' < weight l.
Proof.
  unfold chew1. destruct (l_quit l); [discriminate|]. destruct (l_halt l) as [s|] eqn:H.
  - destruct (decode_section _ _ _); try discriminate. destruct (step _ _ _); [|discriminate]. intros [= _ _ <-]. unfold weight. rewrite H. cbn [resumed l_rest l_halt]. lia.
  - destruct (read_one _ _) as [| | | |f rest] eqn:R; try discriminate. apply next_open in R. pose proof (exact_next _ _ _ _ R) as (_ & _ & _ & Sh). destruct (placement _ _ _); [|discriminate].
    assert (K : forall e, tell d l e rest f = Ate d' ys l' -> weight l' < weight l).
    { intros e. unfold tell. destruct (step _ _ _); [|discriminate]. intros [= _ _ <-]. unfold weight. cbn [told_event l_rest l_halt]. rewrite H. lia. }
    destruct f; try discriminate; try (now apply K). destruct (parse_section _ _ _ _); [|discriminate]. destruct (enqueue _ _); [|discriminate]. intros [= _ _ <-].
    unfold weight. rewrite H. cbn [halted l_rest l_halt]. lia.
Qed.
Inductive chews who : decoder -> log -> lane -> decoder -> log -> lane -> Prop :=
| CH_none d xs l : chews who d xs l d xs l
| CH_more d xs l d1 ys l1 d' xs' l' : chew1 who d l = Ate d1 ys l1 -> chews who d1 (xs ++ ys) l1 d' xs' l' -> chews who d xs l d' xs' l'.
Lemma chews_trans who d xs l d1 xs1 l1 d2 xs2 l2 : chews who d xs l d1 xs1 l1 -> chews who d1 xs1 l1 d2 xs2 l2 -> chews who d xs l d2 xs2 l2.
Proof. induction 1; [auto|]. intros H'. eapply CH_more; eauto. Qed.
Lemma chews_run who d xs l d' xs' l' : chews who d xs l d' xs' l' -> chew1 who d' l' = Still -> forall fuel, weight l < fuel -> chew fuel who d xs l = inl (d',xs',l').
Proof.
  induction 1 as [d xs l|d xs l d1 ys l1 d' xs' l' C _ IH]; intros S [|n] L; try lia; cbn [chew].
  - now rewrite S.
  - rewrite C. apply IH; [exact S|]. pose proof (ate_lighter _ _ _ _ _ _ C). lia.
Qed.

(** ** One message *)
Definition block_of (fs : list field) := put_section 0 0 (map plain_line fs).
Definition plain_section id (fs : list field) := SectionData id 0 0 (map plain_line fs).
Definition plain_log id fs : log := [(Block id None (block_of fs), Begin (plain_section id fs)); (Local, Deliver (plain_section id fs) fs None)].
Definition plain_item id fs := Item None (plain_section id fs) fs None.
Definition after l r fs es its p := Lane (l_id l) (l_dir l) (l_seen l) r (l_fin l) false None (l_frames l ++ fs) (l_events l ++ es) (l_items l ++ its) p.
Definition eager l := l_quit l = false /\ l_halt l = None.
Lemma read_end e x f y : read_one Open x = Next f y -> read_one e x = Next f y.
Proof. unfold read_one. destruct (envelope x) as [[r z]|]; [auto|]. destruct x; discriminate. Qed.
Lemma plain_decoded t id fs : decode_section t false (plain_section id fs) = Decoded fs.
Proof.
  unfold decode_section, plain_section. cbn [ric base lines]. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l _)). unfold needed, refs. cbn [base lines]. rewrite plain_none, plain_says. reflexivity.
Qed.
Lemma eat_headers who d xs l fs r p : eager l -> pending d = [] -> l_rest l = put_frame 1 (block_of fs) ++ r -> fits fs = true -> step (l_dir l) (l_phase l) (Headers fs) = Some p ->
  chews who d xs l d (xs ++ plain_log (l_id l) fs) (after l r [FHeaders (block_of fs)] [Headers fs] [plain_item (l_id l) fs] p).
Proof.
  intros [Q H] P R F S. unfold fits in F. apply andb_true_iff in F as [Sz Ln]. apply Nat.ltb_lt in Ln.
  assert (T : Forall tame (map plain_line fs)) by (apply Forall_map, Forall_forall; intros f I; rewrite forallb_forall in Sz; now apply plain_tame, Sz).
  set (s := plain_section (l_id l) fs). set (d1 := Decoder (resident_table d) (reported d) [s] (allowance d)).
  assert (C1 : chew1 who d l = Ate d1 [(Block (l_id l) None (block_of fs), Begin s)] (halted l (block_of fs) s r)).
  { unfold chew1. rewrite Q, H, R, (read_end _ _ _ _ (headers_back Open _ r Ln)). replace (placement who Requested (FHeaders (block_of fs))) with true by (now destruct who).
    change (parse_section lim (resident_table d) (l_id l) (block_of fs)) with (parse_section lim (resident_table d) (l_id l) (put_section (maximum (resident_table d)) 0 (map plain_line fs))).
    rewrite (plain_back _ _ _ T). unfold enqueue. rewrite P. cbn [app]. fold s. replace (blocked_count (actual d) [s]) with 0 by reflexivity. reflexivity. }
  eapply CH_more; [exact C1|]. eapply CH_more; [|rewrite <- app_assoc; unfold after; rewrite <- Q at 1; cbn [app]; apply CH_none].
  unfold chew1. cbn [halted l_quit l_halt l_dir l_phase]. rewrite Q. unfold s at 1. rewrite plain_decoded, S. f_equal.
  - unfold taken_out, d1. cbn [resident_table reported pending allowance]. change (stream s) with (l_id l). change (ric s) with 0. rewrite Nat.max_0_r. cbn [take_first]. change (stream s =? l_id l) with (l_id l =? l_id l). rewrite Nat.eqb_refl.
    destruct d; cbn in *; now subst.
  - unfold resumed, after. cbn [l_id l_dir l_seen l_rest l_fin l_quit l_frames l_events l_items halted]. now rewrite Q.
Qed.
Lemma eat_data who d xs l b r p : eager l -> l_rest l = put_frame 0 b ++ r -> length b < vlimit -> step (l_dir l) (l_phase l) (Data b) = Some p ->
  chews who d xs l d xs (after l r [FData b] [Data b] [] p).
Proof.
  intros [Q H] R L S. eapply CH_more; [|rewrite app_nil_r; apply CH_none]. unfold chew1. rewrite Q, H, R, (read_end _ _ _ _ (data_back Open _ r L)).
  replace (placement who Requested (FData b)) with true by (now destruct who). unfold tell. rewrite S. unfold told_event, after. now rewrite Q, H, app_nil_r.
Qed.
Lemma after_after l r fs es its p r' fs' es' its' p' : after (after l r fs es its p) r' fs' es' its' p' = after l r' (fs ++ fs') (es ++ es') (its ++ its') p'.
Proof. unfold after. cbn. now rewrite !app_assoc. Qed.
Lemma eat_content who d xs i h : forall ps l bs, eager l -> l_phase l = Content i h bs -> Forall (fun p => p <> [] /\ length p < vlimit) ps -> l_rest l = flat_map (put_frame 0) ps ->
  chews who d xs l d xs (after l [] (map FData ps) (map Data ps) [] (Content i h (bs ++ ps))).
Proof.
  induction ps as [|p ps IH]; intros l bs E P F R; cbn [flat_map map] in *.
  - replace (after _ _ _ _ _ _) with l; [apply CH_none|]. destruct E as [E1 E2]. destruct l; cbn in *. subst. unfold after. cbn. now rewrite !app_nil_r.
  - inversion F as [|? ? [_ L] F']; subst. eapply chews_trans; [apply eat_data with (r := flat_map (put_frame 0) ps) (p := Content i h (bs ++ [p])); [exact E|exact R|exact L|rewrite P; reflexivity]|].
    eapply chews_trans; [apply IH with (bs := bs ++ [p]); [split; reflexivity|reflexivity|exact F'|reflexivity]|]. rewrite after_after, <- app_assoc. apply CH_none.
Qed.
(** A message to its end, and an interim response. *)
Definition ending l fs b := after l [] (FHeaders (block_of fs) :: map FData (pieces b)) (says fs b) [plain_item (l_id l) fs] (Content (match l_phase l with Await i => i | _ => [] end) fs (pieces b)).
Theorem read_message who d xs l fs b i : eager l -> pending d = [] -> l_rest l = put_message fs b -> fits fs = true -> l_phase l = Await i -> next_is_interim (l_dir l) fs = false ->
  chew (S (weight l)) who d xs l = inl (d,xs ++ plain_log (l_id l) fs,ending l fs b).
Proof.
  intros E P R F Ph N. apply chews_run; [|unfold chew1; cbn [ending after l_quit l_halt l_rest l_fin]; now destruct (l_fin l)|lia].
  eapply chews_trans; [apply eat_headers with (r := put_content b) (p := Content i fs []); [exact E|exact P|exact R|exact F|rewrite Ph; cbn [step]; now rewrite N]|].
  eapply chews_trans; [apply eat_content with (i := i) (h := fs) (ps := pieces b) (bs := []); [split; reflexivity|reflexivity|unfold pieces; now apply chop_short|reflexivity]|].
  rewrite after_after. unfold ending. rewrite Ph. apply CH_none.
Qed.
Definition noted l fs := after l [] [FHeaders (block_of fs)] [Headers fs] [plain_item (l_id l) fs] (Await (match l_phase l with Await i => i ++ [fs] | _ => [] end)).
Theorem read_notice who d xs l fs i : eager l -> pending d = [] -> l_rest l = put_frame 1 (block_of fs) -> fits fs = true -> l_phase l = Await i -> next_is_interim (l_dir l) fs = true ->
  chew (S (weight l)) who d xs l = inl (d,xs ++ plain_log (l_id l) fs,noted l fs).
Proof.
  intros E P R F Ph N. apply chews_run; [|unfold chew1; cbn [noted after l_quit l_halt l_rest l_fin]; now destruct (l_fin l)|lia].
  eapply chews_trans; [apply eat_headers with (r := []) (p := Await (i ++ [fs])); [exact E|exact P|rewrite app_nil_r; exact R|exact F|rewrite Ph; cbn [step]; now rewrite N]|]. unfold noted. rewrite Ph. apply CH_none.
Qed.
