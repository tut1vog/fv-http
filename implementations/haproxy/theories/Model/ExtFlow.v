(** * The extension scanner seen from the C control flow.

    [HapChunk.xscan] runs the automaton [xsstep] byte by byte.  The C
    function [h1_parse_chunk_ext] runs nested loops whose program points
    correspond to automaton states, with one twist: it leaves the inner
    loops with a [continue] that looks at the next byte again from the
    top of the outer loop.  The lemmas here say that doing so is the
    same as staying in the inner state, given the byte that made the
    inner loop stop. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From HapFV Require Import HapOct HapChunk.
Import ListNotations.

Lemma escan_nil st : xscan st [] = XMore. Proof. reflexivity. Qed.

Lemma escan_cons st b r :
  xscan st (b :: r) =
  if oct_eqb b oCR then (if xacc st then XCR r else XErr)
  else match xsstep st b with Some st' => xscan st' r | None => XErr end.
Proof. reflexivity. Qed.

Lemma cr_not_tok : hc_tok oCR = false. Proof. reflexivity. Qed.
Lemma cr_not_spht : hc_spht oCR = false. Proof. reflexivity. Qed.

(** After the name, with no blank: the next byte is neither a token byte,
    nor a blank, nor '='. *)
Lemma escan_name_top b r : hc_tok b = false -> hc_spht b = false -> oct_eqb b x3d = false ->
  xscan XName (b :: r) = xscan (XTop false) (b :: r).
Proof. intros H1 H2 H3. rewrite !escan_cons. simpl. rewrite H1, H2, H3. reflexivity. Qed.

(** After the name and blanks. *)
Lemma escan_nameb_top b r : hc_spht b = false -> oct_eqb b x3d = false ->
  xscan XNameB (b :: r) = xscan (XTop true) (b :: r).
Proof. intros H2 H3. rewrite !escan_cons. simpl. rewrite H2, H3. reflexivity. Qed.

(** After a token value. *)
Lemma escan_val_top b r : hc_tok b = false ->
  xscan XVal (b :: r) = xscan (XTop false) (b :: r).
Proof. intros H1. rewrite !escan_cons. simpl. rewrite H1. reflexivity. Qed.

(** A byte that stops the quoted-string loop is an error from either quote
    state, CR included. *)
Lemma escan_quo_bad bs b r : xq_ok b = false -> xscan (XQuo bs) (b :: r) = XErr.
Proof.
  intros H. rewrite escan_cons. destruct (oct_eqb b oCR); [destruct bs; reflexivity|].
  destruct bs; simpl; rewrite H; reflexivity.
Qed.

(** Errors that the C code reports at a byte that no branch accepts. *)
Lemma escan_semi_bad b r : hc_tok b = false -> hc_spht b = false -> xscan XSemi (b :: r) = XErr.
Proof. intros H1 H2. rewrite escan_cons. destruct (oct_eqb b oCR); [reflexivity|]. simpl. rewrite H2, H1. reflexivity. Qed.

Lemma escan_eq_bad b r : hc_tok b = false -> hc_spht b = false -> oct_eqb b x22 = false ->
  xscan XEq (b :: r) = XErr.
Proof. intros H1 H2 H3. rewrite escan_cons. destruct (oct_eqb b oCR); [reflexivity|]. simpl. rewrite H2, H1, H3. reflexivity. Qed.

Lemma escan_top_bad bws b r : oct_eqb b oCR = false -> oct_eqb b x3b = false -> hc_spht b = false ->
  xscan (XTop bws) (b :: r) = XErr.
Proof. intros H0 H1 H2. rewrite escan_cons, H0. simpl. unfold xtop_step. rewrite H1, H2. reflexivity. Qed.

Lemma escan_top_cr bws r : xscan (XTop bws) (oCR :: r) = if bws then XErr else XCR r.
Proof. destruct bws; reflexivity. Qed.

(** Steps taken by the loops. *)
Lemma escan_top_semi bws r : xscan (XTop bws) (x3b :: r) = xscan XSemi r. Proof. reflexivity. Qed.
Lemma escan_top_sp bws b r : hc_spht b = true -> xscan (XTop bws) (b :: r) = xscan (XTop true) r.
Proof. intros H. rewrite escan_cons. replace (oct_eqb b oCR) with false by (destruct b; simpl in H; first [discriminate | reflexivity]).
  simpl. unfold xtop_step. replace (oct_eqb b x3b) with false by (destruct b; simpl in H; first [discriminate | reflexivity]).
  rewrite H. reflexivity. Qed.

Ltac not_cr H := match goal with |- context [oct_eqb ?b oCR] =>
  replace (oct_eqb b oCR) with false by (destruct b; simpl in H; first [discriminate | reflexivity]) end.

Lemma escan_semi_sp b r : hc_spht b = true -> xscan XSemi (b :: r) = xscan XSemi r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_semi_tok b r : hc_tok b = true -> xscan XSemi (b :: r) = xscan XName r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite (hc_tok_spht b H), H. reflexivity. Qed.
Lemma escan_name_tok b r : hc_tok b = true -> xscan XName (b :: r) = xscan XName r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_name_sp b r : hc_spht b = true -> xscan XName (b :: r) = xscan XNameB r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite (hc_spht_tok b H), H. reflexivity. Qed.
Lemma escan_nameb_sp b r : hc_spht b = true -> xscan XNameB (b :: r) = xscan XNameB r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_name_eq r : xscan XName (x3d :: r) = xscan XEq r. Proof. reflexivity. Qed.
Lemma escan_nameb_eq r : xscan XNameB (x3d :: r) = xscan XEq r. Proof. reflexivity. Qed.
Lemma escan_eq_sp b r : hc_spht b = true -> xscan XEq (b :: r) = xscan XEq r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_eq_tok b r : hc_tok b = true -> xscan XEq (b :: r) = xscan XVal r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite (hc_tok_spht b H), H. reflexivity. Qed.
Lemma escan_val_tok b r : hc_tok b = true -> xscan XVal (b :: r) = xscan XVal r.
Proof. intros H. rewrite escan_cons. not_cr H. simpl. rewrite H. reflexivity. Qed.
Lemma escan_eq_dq r : xscan XEq (x22 :: r) = xscan (XQuo false) r. Proof. reflexivity. Qed.
Lemma escan_quo_dq r : xscan (XQuo false) (x22 :: r) = xscan (XTop false) r. Proof. reflexivity. Qed.
Lemma escan_quo_bs r : xscan (XQuo false) (x5c :: r) = xscan (XQuo true) r. Proof. reflexivity. Qed.
Lemma escan_quo_other b r : xq_ok b = true -> oct_eqb b x22 = false -> oct_eqb b x5c = false ->
  xscan (XQuo false) (b :: r) = xscan (XQuo false) r.
Proof.
  intros H H1 H2. rewrite escan_cons.
  destruct (oct_eqb b oCR) eqn:Ec; [apply oct_eqb_eq in Ec; subst; discriminate|].
  simpl. rewrite H, H1, H2. reflexivity.
Qed.
Lemma escan_quo_esc b r : xq_ok b = true -> xscan (XQuo true) (b :: r) = xscan (XQuo false) r.
Proof.
  intros H. rewrite escan_cons.
  destruct (oct_eqb b oCR) eqn:Ec; [apply oct_eqb_eq in Ec; subst; discriminate|].
  simpl. rewrite H. reflexivity.
Qed.
