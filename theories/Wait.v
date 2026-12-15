(** * Liveness of waiting (validation V6)

    The executable layer waits ([More], or [OutOfFuel] for lack of fuel)
    only while the header section is incomplete, or inside the body of a
    request whose head every RFC check has already accepted.  So once the
    header section is in ([HeadEnded]), a waiting parser has a head that
    the most lenient request profile accepts ([HeadValid]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound Complete.
Import ListNotations.

Lemma res_map_more {A B} (f : A -> B) r : res_map f r = More -> r = More.
Proof. destruct r; simpl; congruence. Qed.

Lemma res_map_oof {A B} (f : A -> B) r : res_map f r = OutOfFuel -> r = OutOfFuel.
Proof. destruct r; simpl; congruence. Qed.

(** A line every profile reads splits where the most generous reading
    splits, and is empty exactly when that reading's line is empty. *)
Lemma line_generous blf bcr x c x1 :
  line blf bcr x = LOk c x1 -> exists c0, next_line true x = LOk c0 x1 /\ (c0 = [] <-> c = []).
Proof.
  unfold line. destruct (next_line blf x) as [c0 x0| |] eqn:E; try discriminate.
  intros H. injection H as <- <-. exists c0. split.
  - exact (next_line_mono blf true x c0 x0 (fun _ => eq_refl) E).
  - destruct bcr; [|tauto]. destruct c0; simpl; split; congruence.
Qed.

Lemma line_more blf bcr x : line blf bcr x = LMore -> next_line true x = LMore.
Proof.
  unfold line, next_line. destruct (split_lf x) as [[raw z]|]; [|reflexivity].
  destruct (strip_cr raw); [discriminate|]. destruct blf; discriminate.
Qed.

Section Wait.
  Variable p : Profile.

  Lemma fields_loop_more pos n :
    forall cur first x, fields_loop p pos n cur first x = More -> ~ FieldsEnded x.
  Proof.
    induction n as [|n IH]; intros cur first x H; cbn [fields_loop] in H; [discriminate|].
    destruct (pline p pos x) as [c x1| |] eqn:L; [|discriminate|].
    - unfold pline in L. destruct (line_generous _ _ _ _ _ L) as (c0 & E0 & Hc0).
      destruct c as [|b c]; [destruct (flush p pos cur); discriminate|].
      assert (Hn : c0 <> []) by (intros Hz; apply Hc0 in Hz; discriminate).
      assert (Hrec : exists cur' first', fields_loop p pos n cur' first' x1 = More).
      { repeat match goal with
        | H : (if ?b then _ else _) = More |- _ => destruct b
        | H : (match ?t with _ => _ end) = More |- _ => destruct t
        | H : res_map _ _ = More |- _ => apply res_map_more in H
        | H : Err _ = More |- _ => discriminate H
        | H : Ok _ _ = More |- _ => discriminate H
        end; eauto. }
      destruct Hrec as (cur' & first' & Hr). intros HF. inversion HF as [? ? E|? b' c' x1' E HF']; subst.
      + rewrite E0 in E. injection E as E _. contradiction.
      + rewrite E0 in E. injection E as _ <-. exact (IH _ _ _ Hr HF').
    - unfold pline in L. apply line_more in L. intros HF. destruct HF as [? ? E|? ? ? ? E _]; congruence.
  Qed.

  Lemma head_loop_more n : forall x, head_loop p n x = More -> ~ HeadEnded x.
  Proof.
    induction n as [|n IH]; intros x H; cbn [head_loop] in H; [discriminate|].
    destruct (pline p PStart x) as [c x1| |] eqn:L; [|discriminate|].
    - unfold pline in L. destruct (line_generous _ _ _ _ _ L) as (c0 & E0 & Hc0).
      destruct c as [|b c].
      + destruct (skip_leading_empty p); [|discriminate].
        assert (Hz : c0 = []) by (apply Hc0; reflexivity). subst c0.
        intros HE. inversion HE as [? x1' E HE'|? b' c' x1' E _]; subst.
        * rewrite E0 in E. injection E as <-. exact (IH _ H HE').
        * rewrite E0 in E. discriminate.
      + assert (Hn : c0 <> []) by (intros Hz; apply Hc0 in Hz; discriminate).
        destruct (reqline_exec p (b :: c)); [|discriminate].
        apply res_map_more in H. pose proof (fields_loop_more _ _ _ _ _ H) as HF.
        intros HE. inversion HE as [? x1' E _|? b' c' x1' E HF']; subst.
        * rewrite E0 in E. injection E as E _. contradiction.
        * rewrite E0 in E. injection E as _ <-. contradiction.
    - unfold pline in L. apply line_more in L. intros HE. destruct HE as [? ? E _|? ? ? ? E _]; congruence.
  Qed.

  Lemma fields_loop_fuel pos n :
    forall cur first x, fields_loop p pos n cur first x = OutOfFuel -> n <= length x.
  Proof.
    induction n as [|n IH]; intros cur first x H; [lia|]. cbn [fields_loop] in H.
    destruct (pline p pos x) as [c x1| |] eqn:L; try discriminate; try (match goal with H : (if ?b then _ else _) = _ |- _ => destruct b; discriminate H end).
    pose proof (line_length _ _ _ _ _ L) as Hl.
    destruct c as [|b c]; [destruct (flush p pos cur); discriminate|].
    assert (Hrec : exists cur' first', fields_loop p pos n cur' first' x1 = OutOfFuel).
    { repeat match goal with
      | H : (if ?b then _ else _) = OutOfFuel |- _ => destruct b
      | H : (match ?t with _ => _ end) = OutOfFuel |- _ => destruct t
      | H : res_map _ _ = OutOfFuel |- _ => apply res_map_oof in H
      | H : Err _ = OutOfFuel |- _ => discriminate H
      | H : Ok _ _ = OutOfFuel |- _ => discriminate H
      end; eauto. }
    destruct Hrec as (cur' & first' & Hr). pose proof (IH _ _ _ Hr). lia.
  Qed.

  Lemma head_loop_fuel n : forall x, head_loop p n x = OutOfFuel -> n <= length x.
  Proof.
    induction n as [|n IH]; intros x H; [lia|]. cbn [head_loop] in H.
    destruct (pline p PStart x) as [c x1| |] eqn:L; try discriminate; try (match goal with H : (if ?b then _ else _) = _ |- _ => destruct b; discriminate H end).
    pose proof (line_length _ _ _ _ _ L) as Hl.
    destruct c as [|b c].
    - destruct (skip_leading_empty p); [|discriminate]. pose proof (IH _ H). lia.
    - destruct (reqline_exec p (b :: c)); [|discriminate].
      apply res_map_oof in H. pose proof (fields_loop_fuel _ _ _ _ _ H). lia.
  Qed.

  (** [body_exec] waits only after every framing check has passed. *)
  Lemma body_exec_wait_framing fuel minor fs x :
    body_exec p fuel minor fs x = More \/ body_exec p fuel minor fs x = OutOfFuel ->
    exists r x', framing_exec p minor fs x = Ok r x'.
  Proof.
    unfold body_exec, framing_exec. cbv zeta.
    destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|];
      repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      intros [H|H]; try discriminate H; eauto.
  Qed.

  Lemma exec_wait_head x :
    ws_colon p = false ->
    exec_fuel p (S (length x)) x = More \/ exec_fuel p (S (length x)) x = OutOfFuel ->
    HeadEnded x -> HeadValid x.
  Proof.
    intros Hw Hx HE. unfold exec_fuel in Hx.
    destruct (early p (S (length x)) x); [destruct Hx; discriminate|]. unfold exec_core in Hx.
    destruct (head_loop p (S (length x)) x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Hh.
    - destruct (negb (maj =? 1)) eqn:Mj; [destruct Hx; discriminate|].
      destruct (negb (target_ok p m t)) eqn:Tg; [destruct Hx; discriminate|].
      destruct (negb (host_ok minor fs)) eqn:Ho; [destruct Hx; discriminate|].
      destruct (negb (conn_noctl fs)) eqn:Co; [destruct Hx; discriminate|].
      apply negb_false_iff in Mj, Tg, Ho, Co. apply Nat.eqb_eq in Mj. subst maj.
      assert (Hb : exists f, Framing p minor fs f).
      { unfold req_body_exec in Hx. destruct (bytes_eqb m s_CONNECT).
        - unfold framing_exec in Hx. cbv zeta in Hx.
          destruct Hx as [Hx|Hx];
            destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)| |
              destruct (field_values s_content_length fs)|];
            repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
            discriminate.
        - destruct (body_exec_wait_framing (S (length x)) minor fs x1) as ([[b tr] f] & x' & E).
          { destruct Hx as [Hx|Hx]; [left; exact (res_map_more _ _ Hx)|right; exact (res_map_oof _ _ Hx)]. }
          destruct (framing_exec_sound p _ _ _ _ _ _ _ E) as (_ & _ & _ & Hf). eauto. }
      destruct Hb as [f Hf].
      pose proof (profile_le_lenient_req p Hw) as Hle.
      exists m, t, minor, fs, x1, f. repeat split; auto.
      + exact (Head_mono p lenient_req Hle _ _ _ _ (head_loop_sound p _ _ _ _ _ Hh)).
      + exact (target_ok_mono p lenient_req Hle _ _ Tg).
      + exact (Framing_mono p lenient_req Hle _ _ _ Hf).
    - destruct Hx; discriminate.
    - exfalso. exact (head_loop_more _ _ Hh HE).
    - pose proof (head_loop_fuel _ _ Hh). lia.
  Qed.
End Wait.
