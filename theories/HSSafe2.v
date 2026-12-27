(** * HS490 (5): the group data of a run

    [HSSafe1.safe_from_tables] asks a run for the group data: for each
    group, where its intervals start, the texts of its responses, the
    method of the request it answers, and each component's responses.
    This file reads that data off a run — the writer's from its own
    groups, the reader's from its own records — and proves the
    bookkeeping that ties it to the tables of HS485–HS486: the intervals
    of [HSProjJoin.ig_of] are the groups' intervals in order
    ([map_fst_ig_of]), and reading the data off by index is reading it off
    the lists themselves ([map_seq_map], [nth_error_map_seq]). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun HFUri Response HFOctets HFGiven HFDuplex
  HFServerConn HFClientConn HFMulti H1Joint RCore5 RField5 RResp5 HSQview HSRview HSRok HSVtab HSProjResp HSProjIg HSProjJoin HSAsm.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Lemma nth_error_seq i n j : j < n -> nth_error (seq i n) j = Some (i + j).
Proof.
  revert i j. induction n as [|n IH]; intros i [|j] L; cbn [seq nth_error]; try lia.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH (S i) j ltac:(lia)). f_equal. lia.
Qed.

Lemma nth_error_map_seq {B : Type} (f : nat -> B) n j : j < n ->
  nth_error (map f (seq 0 n)) j = Some (f j).
Proof.
  intros L. rewrite nth_error_map, (nth_error_seq 0 n j L). reflexivity.
Qed.

Lemma map_seq_map {A B : Type} (f : nat -> B) (h : A -> B) (l : list A) (i : nat) :
  (forall j x, nth_error l j = Some x -> f (i + j) = h x) ->
  map f (seq i (length l)) = map h l.
Proof.
  revert i. induction l as [|x l IH]; intros i H; cbn [seq length map]; [reflexivity|].
  pose proof (H 0 x eq_refl) as H0. rewrite Nat.add_0_r in H0.
  rewrite H0. f_equal. apply IH. intros j y N.
  pose proof (H (S j) y N) as Hj. rewrite <- Hj. f_equal. lia.
Qed.

Lemma length_map_seq {B : Type} (f : nat -> B) n : length (map f (seq 0 n)) = n.
Proof. rewrite length_map, length_seq. reflexivity. Qed.

Lemma in_map_seq {B : Type} (f : nat -> B) n y : In y (map f (seq 0 n)) -> exists j, j < n /\ y = f j.
Proof.
  intros I0. apply in_map_iff in I0 as (j & E & Ij).
  apply in_seq in Ij as (_ & Lj). exists j. split; [lia|exact (eq_sym E)].
Qed.

(** The intervals the writer recorded are the groups' intervals in
    order. *)
Lemma map_fst_tagged' i sps : map fst (tagged i sps) = sps.
Proof.
  unfold tagged. induction sps as [|sp sps IH]; cbn [map fst];
    [reflexivity|rewrite IH; reflexivity].
Qed.

Lemma map_fst_ig_of gs i :
  map fst (ig_of gs i) = concat (map (fun x => spans_of (fst x) (ilens (snd x))) gs).
Proof.
  revert i. induction gs as [|(a, us) gs IH]; intros i; cbn [ig_of map concat]; [reflexivity|].
  rewrite map_app, map_fst_tagged', (IH (S i)). reflexivity.
Qed.
