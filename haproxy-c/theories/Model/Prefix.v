(** * Prefix behaviour of the HAProxy chunk-size line model.

    [HapChunked.chunk_line] reads its input left to right and decides
    "accept" or "reject" from a prefix: more bytes after a decision do not
    change it.  [h1_parse_chunk_size] relies on this when the line crosses
    the end of the ring buffer: it parses the contiguous part first and
    realigns the buffer only when that part ends too early. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar HapChunked.
Import ListNotations.

Lemma hsize_app_ok x : forall acc n y w,
  hsize acc x = SzOk n y -> hsize acc (x ++ w) = SzOk n (y ++ w).
Proof.
  induction x as [|c x IH]; intros acc n y w H; [discriminate|].
  simpl in *. destruct (hexval c) as [d|].
  - destruct (chunk_max <=? acc * 16 + d)%N; [discriminate|]. apply IH. exact H.
  - injection H as <- <-. reflexivity.
Qed.

Lemma hsize_app_err x : forall acc w, hsize acc x = SzErr -> hsize acc (x ++ w) = SzErr.
Proof.
  induction x as [|c x IH]; intros acc w H; [discriminate|].
  simpl in *. destruct (hexval c) as [d|]; [|discriminate].
  destruct (chunk_max <=? acc * 16 + d)%N; [reflexivity|]. apply IH. exact H.
Qed.

Lemma escan_app_cr x : forall st z w, escan st x = ExCR z -> escan st (x ++ w) = ExCR (z ++ w).
Proof.
  induction x as [|b x IH]; intros st z w H; [discriminate|].
  simpl in *. destruct (byte_eqb b CR).
  - destruct (eacc st); [injection H as <-; reflexivity|discriminate].
  - destruct (estep st b) as [st'|]; [apply IH; exact H|discriminate].
Qed.

Lemma escan_app_err x : forall st w, escan st x = ExErr -> escan st (x ++ w) = ExErr.
Proof.
  induction x as [|b x IH]; intros st w H; [discriminate|].
  simpl in *. destruct (byte_eqb b CR).
  - destruct (eacc st); [discriminate|reflexivity].
  - destruct (estep st b) as [st'|]; [apply IH; exact H|reflexivity].
Qed.

Theorem chunk_line_app_ok x n z w : chunk_line x = LnOk n z -> chunk_line (x ++ w) = LnOk n (z ++ w).
Proof.
  intros H. destruct x as [|c x']; [discriminate|].
  unfold chunk_line in *. change ((c :: x') ++ w) with (c :: (x' ++ w)).
  destruct (is_hexdig c) eqn:Hc; [|discriminate].
  change (c :: x' ++ w) with ((c :: x') ++ w).
  destruct (hsize 0 (c :: x')) as [m y| |] eqn:Hs; try discriminate.
  rewrite (hsize_app_ok _ _ _ _ w Hs).
  destruct (escan (ETop false) y) as [z0| |] eqn:He; try discriminate.
  rewrite (escan_app_cr _ _ _ w He).
  destruct z0 as [|d z']; [discriminate|]. cbn [app]. rewrite ?Hc.
  destruct (byte_eqb d LF); [injection H as <- <-; reflexivity|discriminate].
Qed.

Theorem chunk_line_app_err x w : chunk_line x = LnErr -> chunk_line (x ++ w) = LnErr.
Proof.
  intros H. destruct x as [|c x']; [discriminate|].
  unfold chunk_line in *. change ((c :: x') ++ w) with (c :: (x' ++ w)).
  destruct (is_hexdig c) eqn:Hc; [|rewrite Hc; reflexivity].
  change (c :: x' ++ w) with ((c :: x') ++ w).
  destruct (hsize 0 (c :: x')) as [m y| |] eqn:Hs; try discriminate.
  - rewrite (hsize_app_ok _ _ _ _ w Hs).
    destruct (escan (ETop false) y) as [z0| |] eqn:He; try discriminate.
    + rewrite (escan_app_cr _ _ _ w He).
      destruct z0 as [|d z']; [discriminate|]. cbn [app]. rewrite ?Hc.
      destruct (byte_eqb d LF); [discriminate|reflexivity].
    + rewrite (escan_app_err _ _ w He), ?Hc. reflexivity.
  - rewrite (hsize_app_err _ _ w Hs), ?Hc. reflexivity.
Qed.
