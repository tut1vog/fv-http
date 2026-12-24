(** * HF-II-A, percent-encoding (HF44, RFC 9110 §4.2.3, RFC 3986 §2.3, §6.2.2)

    A component is a sequence of characters, some written as an escape.
    An escaped unreserved character is the character; an escaped reserved
    one is not. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFResource.
Import ListNotations.

Inductive item := Lit (c : byte) | Esc (v : byte).
Definition PCT : byte := x25.
Definition is_unres (b : byte) : bool := matchb unreserved [b].
Definition hex_octet (h1 h2 : byte) : option byte :=
  if is_hexdig h1 && is_hexdig h2 then Byte.of_nat (hex_digit_value h1 * 16 + hex_digit_value h2) else None.
Fixpoint items (u : bytes) : list item :=
  match u with
  | [] => []
  | c :: r =>
      match r with
      | h1 :: h2 :: r' => if byte_eqb c PCT then match hex_octet h1 h2 with Some v => Esc v :: items r' | None => Lit c :: items r end else Lit c :: items r
      | _ => Lit c :: items r
      end
  end.
Definition hex_char (n : nat) : byte := nth n [x30;x31;x32;x33;x34;x35;x36;x37;x38;x39;x41;x42;x43;x44;x45;x46] x30.
Definition show (i : item) : bytes := match i with Lit c => [c] | Esc v => [PCT; hex_char (bnat v / 16); hex_char (bnat v mod 16)] end.

(** [f]: the case folding of the component, none but in a host. *)
Definition norm_item (f : byte -> byte) (i : item) : item :=
  match i with Lit c => Lit (f c) | Esc v => if is_unres v then Lit (f v) else Esc v end.
Definition pnorm (f : byte -> byte) (u : bytes) : bytes := flat_map show (map (norm_item f) (items u)).
Definition same_byte (b : byte) : byte := b.

(** Every percent sign begins an escape, as the grammar has it. *)
Definition PctOk (u : bytes) : Prop := ~ In (Lit PCT) (items u).

Lemma hex_show v : hex_octet (hex_char (bnat v / 16)) (hex_char (bnat v mod 16)) = Some v.
Proof. destruct v; vm_compute; reflexivity. Qed.
Lemma items_lit c r : c <> PCT -> items (c :: r) = Lit c :: items r.
Proof.
  intros N. cbn [items]. replace (byte_eqb c PCT) with false by (symmetry; apply not_true_iff_false; intros E; apply byte_eqb_eq in E; exact (N E)).
  destruct r as [|h1 [|h2 r]]; reflexivity.
Qed.
Lemma items_esc h1 h2 v r : hex_octet h1 h2 = Some v -> items (PCT :: h1 :: h2 :: r) = Esc v :: items r.
Proof. intros H. cbn [items]. change (byte_eqb PCT PCT) with true. cbv iota. rewrite H. reflexivity. Qed.
Lemma items_show l : ~ In (Lit PCT) l -> items (flat_map show l) = l.
Proof.
  induction l as [|[c|v] l IH]; intros N; [reflexivity|..]; cbn [flat_map show List.app].
  - rewrite items_lit by (intros ->; apply N; left; reflexivity). rewrite IH by (intros I; apply N; right; exact I). reflexivity.
  - rewrite (items_esc _ _ v _ (hex_show v)), IH by (intros I; apply N; right; exact I). reflexivity.
Qed.

(** One reading at a time. *)
Lemma items_ind (P : bytes -> Prop) : P [] -> (forall c r, items (c :: r) = Lit c :: items r -> P r -> P (c :: r)) ->
  (forall h1 h2 v r, hex_octet h1 h2 = Some v -> P r -> P (PCT :: h1 :: h2 :: r)) -> forall u, P u.
Proof.
  intros H0 H1 H2 u. remember (length u) as n eqn:E. revert u E. induction n as [n IH] using lt_wf_ind. intros u ->.
  destruct u as [|c r]; [exact H0|]. destruct (byte_eqb c PCT) eqn:B.
  - apply byte_eqb_eq in B. subst c. destruct r as [|h1 [|h2 r]].
    + apply H1; [reflexivity|exact H0].
    + apply H1; [reflexivity|]. apply (IH 1); [cbn; lia|reflexivity].
    + destruct (hex_octet h1 h2) as [v|] eqn:X; [apply (H2 _ _ v); [exact X|]; apply (IH (length r)); [cbn; lia|reflexivity]|].
      apply H1; [cbn [items]; change (byte_eqb PCT PCT) with true; cbv iota; rewrite X; reflexivity|]. apply (IH (length (h1 :: h2 :: r))); [cbn; lia|reflexivity].
  - apply H1; [apply items_lit; intros ->; discriminate B|]. apply (IH (length r)); [cbn; lia|reflexivity].
Qed.

(** A character that is no hex digit is never part of an escape. *)
Lemma hex_octet_dig h1 h2 v : hex_octet h1 h2 = Some v -> is_hexdig h1 = true /\ is_hexdig h2 = true.
Proof. unfold hex_octet. destruct (is_hexdig h1), (is_hexdig h2); try discriminate. auto. Qed.
Lemma items_app_nohex a c b : is_hexdig c = false -> c <> PCT -> items (a ++ c :: b) = items a ++ Lit c :: items b.
Proof.
  intros H N. pattern a; apply items_ind; clear a; [|intros x r E IH|intros h1 h2 v r X IH]; [cbn [List.app]; apply items_lit; exact N|..].
  - assert (G : items ((x :: r) ++ c :: b) = Lit x :: items (r ++ c :: b)).
    { destruct (byte_eqb x PCT) eqn:B; [|cbn [List.app]; apply items_lit; intros ->; discriminate B]. apply byte_eqb_eq in B. subst x.
      destruct r as [|h1 [|h2 r]]; cbn [List.app items]; change (byte_eqb PCT PCT) with true; cbv iota.
      - destruct b as [|b0 b]; [reflexivity|]. unfold hex_octet. rewrite H. reflexivity.
      - unfold hex_octet. rewrite H, andb_false_r. reflexivity.
      - cbn [items] in E. change (byte_eqb PCT PCT) with true in E. cbv iota in E. destruct (hex_octet h1 h2); [discriminate E|reflexivity]. }
    rewrite G, E, IH. reflexivity.
  - cbn [List.app]. rewrite !(items_esc _ _ v _ X), IH. reflexivity.
Qed.
Lemma items_app a b : PctOk a -> items (a ++ b) = items a ++ items b.
Proof.
  unfold PctOk. pattern a; apply items_ind; clear a; [|intros x r E IH|intros h1 h2 v r X IH]; intros N; [reflexivity|..].
  - rewrite E in *. cbn [List.app]. rewrite items_lit by (intros ->; apply N; left; reflexivity). rewrite IH by (intros I; apply N; right; exact I). reflexivity.
  - cbn [List.app]. rewrite !(items_esc _ _ v _ X) in *. rewrite IH by (intros I; apply N; right; exact I). reflexivity.
Qed.
Lemma pct_app a b : PctOk a -> PctOk b -> PctOk (a ++ b).
Proof. intros A B. unfold PctOk. rewrite (items_app a b A). intros I. apply in_app_or in I as [I|I]; auto. Qed.

(** A class of folding functions: identity and [lower_byte]. *)
Record Fold (f : byte -> byte) : Prop := {
  fo_idem : forall c, f (f c) = f c;
  fo_unres : forall c, is_unres c = true -> is_unres (f c) = true;
  fo_other : forall c, is_unres (f c) = false -> f c = c;
  fo_back : forall c, is_unres c = false -> is_unres (f c) = false
}.
Lemma fold_same : Fold same_byte.
Proof. split; auto. Qed.
Lemma fold_lower : Fold lower_byte.
Proof. split; intros c; destruct c; vm_compute; auto; discriminate. Qed.

Lemma norm_item_idem f i : Fold f -> norm_item f (norm_item f i) = norm_item f i.
Proof. intros F. destruct i as [c|v]; cbn [norm_item]; [rewrite (fo_idem f F); reflexivity|]. destruct (is_unres v) eqn:E; cbn [norm_item]; [rewrite (fo_idem f F)|rewrite E]; reflexivity. Qed.
Lemma norm_no_pct f u : Fold f -> PctOk u -> ~ In (Lit PCT) (map (norm_item f) (items u)).
Proof.
  intros F N I. apply in_map_iff in I as ([c|v] & E & I); cbn [norm_item] in E.
  - injection E as E. assert (c = PCT) as -> by (rewrite <- E; symmetry; apply (fo_other f F); rewrite E; reflexivity). exact (N I).
  - destruct (is_unres v) eqn:U; [|discriminate E]. injection E as E. apply (fo_unres f F) in U. rewrite E in U. discriminate U.
Qed.
Theorem items_pnorm f u : Fold f -> PctOk u -> items (pnorm f u) = map (norm_item f) (items u).
Proof. intros F N. apply items_show. exact (norm_no_pct f u F N). Qed.
Lemma pnorm_pct f u : Fold f -> PctOk u -> PctOk (pnorm f u).
Proof. intros F N. unfold PctOk. rewrite items_pnorm by assumption. exact (norm_no_pct f u F N). Qed.
Theorem pnorm_idem f u : Fold f -> PctOk u -> pnorm f (pnorm f u) = pnorm f u.
Proof.
  intros F N. unfold pnorm at 1. rewrite items_pnorm by assumption. unfold pnorm. f_equal. rewrite map_map. apply map_ext. intros i. apply norm_item_idem. exact F.
Qed.

(** The normal forms are equal exactly when the characters correspond one
    to one: the same up to case folding, or the same octet escaped; an
    escape matches a bare character only if that is unreserved. *)
Inductive ItemEq (f : byte -> byte) : item -> item -> Prop :=
| IQ_lit c d : f c = f d -> ItemEq f (Lit c) (Lit d)
| IQ_esc v : ItemEq f (Esc v) (Esc v)
| IQ_both v w : is_unres v = true -> is_unres w = true -> f v = f w -> ItemEq f (Esc v) (Esc w)
| IQ_left v d : is_unres v = true -> f v = f d -> ItemEq f (Esc v) (Lit d)
| IQ_right c w : is_unres w = true -> f c = f w -> ItemEq f (Lit c) (Esc w).
Definition SameText (f : byte -> byte) (u v : bytes) : Prop := Forall2 (ItemEq f) (items u) (items v).

Lemma norm_item_eq f i j : norm_item f i = norm_item f j <-> ItemEq f i j.
Proof.
  split.
  - destruct i as [c|v], j as [d|w]; cbn [norm_item]; try destruct (is_unres v) eqn:E1; try destruct (is_unres w) eqn:E2; intros H; try discriminate H; injection H as H;
      try (constructor; assumption). subst w. apply IQ_esc.
  - intros H. inversion H; subst; cbn [norm_item]; repeat match goal with X : is_unres _ = true |- _ => rewrite X; clear X end; congruence.
Qed.
Theorem pnorm_eq f u v : Fold f -> PctOk u -> PctOk v -> (pnorm f u = pnorm f v <-> SameText f u v).
Proof.
  intros F U V. unfold SameText. transitivity (map (norm_item f) (items u) = map (norm_item f) (items v)).
  - split; [intros E; rewrite <- (items_pnorm f u F U), <- (items_pnorm f v F V), E; reflexivity|intros E; unfold pnorm; rewrite E; reflexivity].
  - generalize (items u), (items v). intros l. induction l as [|i l IH]; intros [|j l'].
    + split; [constructor|reflexivity].
    + split; [discriminate|intros H; inversion H].
    + split; [discriminate|intros H; inversion H].
    + cbn [map]. split; intros H.
      * injection H as H1 H2. constructor; [apply norm_item_eq; exact H1|apply IH; exact H2].
      * inversion H; subst. f_equal; [apply norm_item_eq; assumption|apply IH; assumption].
Qed.

(** Words of the grammar have proper escapes. *)
Definition rule_dec (a b : rule) : {a = b} + {a <> b}.
Proof. decide equality; apply Byte.byte_eq_dec. Defined.
Fixpoint pct_rule (r : rule) : bool :=
  if rule_dec r pct_encoded then true else
  match r with
  | REps => true
  | RRange lo hi => negb (in_range lo hi PCT)
  | RSeq a b | RAlt a b => pct_rule a && pct_rule b
  | RStar a => pct_rule a
  end.
Lemma pct_encoded_ok w : matches pct_encoded w -> exists h1 h2 v, w = [PCT; h1; h2] /\ hex_octet h1 h2 = Some v.
Proof.
  intros M. apply seq_matches in M as (a & r & -> & A & M). apply char_matches in A as ->. apply seq_matches in M as (b & c & -> & B & C).
  assert (G : forall x, matches HEXDIG x -> exists h, x = [h] /\ is_hexdig h = true).
  { intros x X. pose proof X as Y. unfold HEXDIG in X. cbn [RAlts] in X. assert (exists h, x = [h]) as (h & ->).
    { inversion X as [| | |? ? ? D|? ? ? X'| |]; subst; [inversion D; subst; eexists; reflexivity|].
      inversion X' as [| | |? ? ? D|? ? ? D| |]; subst; inversion D; subst; eexists; reflexivity. }
    exists h. split; [reflexivity|]. apply matchb_spec. exact Y. }
  destruct (G b B) as (h1 & -> & H1), (G c C) as (h2 & -> & H2). exists h1, h2.
  assert (exists v, hex_octet h1 h2 = Some v) as (v & V); [|exists v; auto]. unfold hex_octet. rewrite H1, H2. cbn [andb].
  assert (L : forall h, is_hexdig h = true -> hex_digit_value h < 16) by (intros h; destruct h; vm_compute; intros; try discriminate; lia).
  pose proof (L h1 H1). pose proof (L h2 H2). destruct (Byte.of_nat _) eqn:O; [eauto|]. apply Byte.of_nat_None_iff in O. lia.
Qed.
Lemma pct_rule_ok r : forall w, pct_rule r = true -> matches r w -> PctOk w.
Proof.
  assert (PE : forall w, matches pct_encoded w -> PctOk w).
  { intros w M. apply pct_encoded_ok in M as (h1 & h2 & v & -> & V). unfold PctOk. rewrite (items_esc _ _ _ _ V). intros [E|[]]. discriminate E. }
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros w H M; cbn [pct_rule] in H;
    (destruct (rule_dec _ pct_encoded) as [E|_]; [rewrite E in M; exact (PE w M)|]).
  - inversion M; subst. intros [].
  - inversion M as [|? ? c B| | | | |]; subst. unfold PctOk. rewrite items_lit; [intros [E|[]]; injection E as ->|intros ->]; unfold in_range in H;
      apply negb_true_iff, andb_false_iff in H; destruct H as [H|H]; apply Nat.leb_gt in H; lia.
  - apply andb_true_iff in H as [H1 H2]. apply seq_matches in M as (u & v & -> & U & V). apply pct_app; auto.
  - apply andb_true_iff in H as [H1 H2]. inversion M; subst; auto.
  - remember (RStar a) as s eqn:S. induction M; inversion S; subst; [intros []|]. apply pct_app; auto.
Qed.
