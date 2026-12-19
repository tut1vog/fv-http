(** * The extension scanner seen from the C control flow.

    [HapChunked.escan] runs the automaton [estep] byte by byte.  The C
    function [h1_parse_chunk_ext] runs nested loops whose program points
    correspond to automaton states, with one twist: it leaves the inner
    loops with a [continue] that looks at the next byte again from the
    top of the outer loop.  The lemmas here say that doing so is the
    same as staying in the inner state, given the byte that made the
    inner loop stop. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar HapReqLine HapChunked.
Import ListNotations.

Lemma escan_nil st : escan st [] = ExMore. Proof. reflexivity. Qed.

Lemma escan_cons st b r :
  escan st (b :: r) =
  if byte_eqb b CR then (if eacc st then ExCR r else ExErr)
  else match estep st b with Some st' => escan st' r | None => ExErr end.
Proof. reflexivity. Qed.

Lemma cr_not_tok : hap_tok CR = false. Proof. reflexivity. Qed.
Lemma cr_not_spht : hap_spht CR = false. Proof. reflexivity. Qed.

(** After the name, with no blank: the next byte is neither a token byte,
    nor a blank, nor '='. *)
Lemma escan_name_top b r : hap_tok b = false -> hap_spht b = false -> byte_eqb b x3d = false ->
  escan EName (b :: r) = escan (ETop false) (b :: r).
Proof. intros H1 H2 H3. rewrite !escan_cons. simpl. rewrite H1, H2, H3. reflexivity. Qed.

(** After the name and blanks. *)
Lemma escan_nameb_top b r : hap_spht b = false -> byte_eqb b x3d = false ->
  escan ENameB (b :: r) = escan (ETop true) (b :: r).
Proof. intros H2 H3. rewrite !escan_cons. simpl. rewrite H2, H3. reflexivity. Qed.

(** After a token value. *)
Lemma escan_val_top b r : hap_tok b = false ->
  escan EVal (b :: r) = escan (ETop false) (b :: r).
Proof. intros H1. rewrite !escan_cons. simpl. rewrite H1. reflexivity. Qed.

(** A byte that stops the quoted-string loop is an error from either quote
    state, CR included. *)
Lemma escan_quo_bad bs b r : q_ok b = false -> escan (EQuo bs) (b :: r) = ExErr.
Proof.
  intros H. rewrite escan_cons. destruct (byte_eqb b CR); [destruct bs; reflexivity|].
  destruct bs; simpl; rewrite H; reflexivity.
Qed.

(** Errors that the C code reports at a byte that no branch accepts. *)
Lemma escan_semi_bad b r : hap_tok b = false -> hap_spht b = false -> escan ESemi (b :: r) = ExErr.
Proof. intros H1 H2. rewrite escan_cons. destruct (byte_eqb b CR); [reflexivity|]. simpl. rewrite H2, H1. reflexivity. Qed.

Lemma escan_eq_bad b r : hap_tok b = false -> hap_spht b = false -> byte_eqb b x22 = false ->
  escan EEq (b :: r) = ExErr.
Proof. intros H1 H2 H3. rewrite escan_cons. destruct (byte_eqb b CR); [reflexivity|]. simpl. rewrite H2, H1, H3. reflexivity. Qed.

Lemma escan_top_bad bws b r : byte_eqb b CR = false -> byte_eqb b x3b = false -> hap_spht b = false ->
  escan (ETop bws) (b :: r) = ExErr.
Proof. intros H0 H1 H2. rewrite escan_cons, H0. simpl. unfold top_step. rewrite H1, H2. reflexivity. Qed.

Lemma escan_top_cr bws r : escan (ETop bws) (CR :: r) = if bws then ExErr else ExCR r.
Proof. destruct bws; reflexivity. Qed.

(** Steps taken by the loops. *)
Lemma escan_top_semi bws r : escan (ETop bws) (x3b :: r) = escan ESemi r. Proof. reflexivity. Qed.
Lemma escan_top_sp bws b r : hap_spht b = true -> escan (ETop bws) (b :: r) = escan (ETop true) r.
Proof. intros H. rewrite escan_cons. replace (byte_eqb b CR) with false by (destruct b; simpl in H; first [discriminate | reflexivity]).
  simpl. unfold top_step. replace (byte_eqb b x3b) with false by (destruct b; simpl in H; first [discriminate | reflexivity]).
  rewrite H. reflexivity. Qed.

Ltac not_cr H := match goal with |- context [byte_eqb ?b CR] =>
  replace (byte_eqb b CR) with false by (destruct b; simpl in H; first [discriminate | reflexivity]) end.

Lemma escan_semi_sp b r : hap_spht b = true -> escan ESemi (b :: r) = escan ESemi r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_semi_tok b r : hap_tok b = true -> escan ESemi (b :: r) = escan EName r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite (tok_not_spht b H), H. reflexivity. Qed.
Lemma escan_name_tok b r : hap_tok b = true -> escan EName (b :: r) = escan EName r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_name_sp b r : hap_spht b = true -> escan EName (b :: r) = escan ENameB r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite (spht_not_tok b H), H. reflexivity. Qed.
Lemma escan_nameb_sp b r : hap_spht b = true -> escan ENameB (b :: r) = escan ENameB r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_name_eq r : escan EName (x3d :: r) = escan EEq r. Proof. reflexivity. Qed.
Lemma escan_nameb_eq r : escan ENameB (x3d :: r) = escan EEq r. Proof. reflexivity. Qed.
Lemma escan_eq_sp b r : hap_spht b = true -> escan EEq (b :: r) = escan EEq r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_eq_tok b r : hap_tok b = true -> escan EEq (b :: r) = escan EVal r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite (tok_not_spht b H), H. reflexivity. Qed.
Lemma escan_val_tok b r : hap_tok b = true -> escan EVal (b :: r) = escan EVal r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_eq_dq r : escan EEq (x22 :: r) = escan (EQuo false) r. Proof. reflexivity. Qed.
Lemma escan_quo_dq r : escan (EQuo false) (x22 :: r) = escan (ETop false) r. Proof. reflexivity. Qed.
Lemma escan_quo_bs r : escan (EQuo false) (x5c :: r) = escan (EQuo true) r. Proof. reflexivity. Qed.
Lemma escan_quo_other b r : q_ok b = true -> byte_eqb b x22 = false -> byte_eqb b x5c = false ->
  escan (EQuo false) (b :: r) = escan (EQuo false) r.
Proof.
  intros H H1 H2. rewrite escan_cons.
  destruct (byte_eqb b CR) eqn:Ec; [apply byte_eqb_eq in Ec; subst; discriminate|].
  simpl. rewrite H, H1, H2. reflexivity.
Qed.
Lemma escan_quo_esc b r : q_ok b = true -> escan (EQuo true) (b :: r) = escan (EQuo false) r.
Proof.
  intros H. rewrite escan_cons.
  destruct (byte_eqb b CR) eqn:Ec; [apply byte_eqb_eq in Ec; subst; discriminate|].
  simpl. rewrite H. reflexivity.
Qed.
