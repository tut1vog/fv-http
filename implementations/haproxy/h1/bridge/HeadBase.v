(** * Octets, places and pieces of a buffer, for the label machine and the reference *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From Stdlib Require Strings.Byte.
From FvHttp Require Import Bytes HapReqLine HapHeaders.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach MachStage.
Import ListNotations.
Local Open Scope Z_scope.

Notation oct := Init.Byte.byte (only parsing).
Definition o2bs (l : bytes) : list byte := map o2b l.

(** The class table on one octet. *)
Definition cl1 (b : byte) (k : Z) : bool := negb (Int.eq (Int.and (Int.repr (ccv b)) (Int.repr k)) Int.zero).
Lemma cl_tok c : cl1 (o2b c) 32 = hap_tok c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma cl_spht c : cl1 (o2b c) 8 = hap_spht c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma cl_crlf c : cl1 (o2b c) 16 = hap_crlf c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma cl_lws c : cl1 (o2b c) 4 = hap_lws c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma cl_ver c : cl1 (o2b c) 64 = hap_ver c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma sg_lf c : (Byte.signed (o2b c) =? 10) = byte_eqb c LF. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma sg_cr c : (Byte.signed (o2b c) =? 13) = byte_eqb c CR. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma us_low c : islower_z (Byte.unsigned (o2b c)) = hap_lower c. Proof. destruct c; vm_compute; reflexivity. Qed.

Section BUF.
Variable X : bytes.
Local Notation x := (o2bs X).

Lemma nb_x : nb x = Z.of_nat (length X).
Proof. unfold nb, o2bs. rewrite length_map. reflexivity. Qed.

Definition at_ (i : Z) : bytes := skipn (Z.to_nat i) X.
Definition Cur (i : Z) (c : oct) (y : bytes) : Prop := 0 <= i /\ at_ i = c :: y.

Lemma cur_ex i : 0 <= i < nb x -> exists c y, Cur i c y.
Proof.
  rewrite nb_x. intros H. unfold Cur, at_. destruct (skipn (Z.to_nat i) X) as [|c y] eqn:E; [|exists c, y; split; [lia|reflexivity]].
  apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia.
Qed.
Lemma cur_lt i c y : Cur i c y -> i < nb x /\ length y = (length X - S (Z.to_nat i))%nat.
Proof. intros [H E]. rewrite nb_x. unfold at_ in E. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia. Qed.
Lemma cur_next i c y : Cur i c y -> at_ (i + 1) = y.
Proof.
  intros [H E]. unfold at_ in *. replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn, E. reflexivity.
Qed.
Lemma cur_bat i c y : Cur i c y -> bat x i = o2b c.
Proof.
  intros [H E]. unfold bat, at_ in *. rewrite <- (Nat.add_0_r (Z.to_nat i)), <- nth_skipn. unfold o2bs. rewrite skipn_map, E. reflexivity.
Qed.
Lemma cur_cls i c y k : Cur i c y -> cls x i k = cl1 (o2b c) k.
Proof. intros H. unfold cls, cl1. rewrite (cur_bat _ _ _ H). reflexivity. Qed.
Lemma cur_sgn i c y : Cur i c y -> sgn x i = Byte.signed (o2b c).
Proof. intros H. unfold sgn. rewrite (cur_bat _ _ _ H). reflexivity. Qed.

(** The octets from [a] to [b]. *)
Definition seg (a b : Z) : bytes := firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) X).
Lemma seg_nil a : seg a a = [].
Proof. unfold seg. rewrite Z.sub_diag. reflexivity. Qed.
Lemma seg_snoc a i c y : 0 <= a <= i -> Cur i c y -> seg a (i + 1) = seg a i ++ [c].
Proof.
  intros Ha [H E]. unfold seg, at_ in *. replace (Z.to_nat (i + 1 - a)) with (Z.to_nat (i - a) + 1)%nat by lia.
  assert (Es : skipn (Z.to_nat (i - a)) (skipn (Z.to_nat a) X) = c :: y) by (rewrite skipn_skipn; replace (Z.to_nat (i - a) + Z.to_nat a)%nat with (Z.to_nat i) by lia; exact E).
  rewrite <- (firstn_skipn (Z.to_nat (i - a)) (skipn (Z.to_nat a) X)) at 1. rewrite Es.
  assert (L : length (firstn (Z.to_nat (i - a)) (skipn (Z.to_nat a) X)) = Z.to_nat (i - a)).
  { apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. rewrite length_firstn, length_skipn. lia. }
  rewrite firstn_app, firstn_firstn, L, Nat.min_r by lia. replace (Z.to_nat (i - a) + 1 - Z.to_nat (i - a))%nat with 1%nat by lia. reflexivity.
Qed.
Lemma seg_rev a i c y : 0 <= a <= i -> Cur i c y -> rev (seg a (i + 1)) = c :: rev (seg a i).
Proof. intros H C. rewrite (seg_snoc _ _ _ _ H C), rev_app_distr. reflexivity. Qed.
Lemma sub_seg p l : 0 <= l -> Mach.sub x p l = o2bs (seg p (p + l)).
Proof. intros H. unfold Mach.sub, seg, o2bs. rewrite skipn_map, firstn_map. do 2 f_equal. lia. Qed.
Lemma seg_len a b : 0 <= a <= b -> b <= nb x -> Z.of_nat (length (seg a b)) = b - a.
Proof. rewrite nb_x. intros H1 H2. unfold seg. rewrite length_firstn, length_skipn. lia. Qed.
End BUF.
