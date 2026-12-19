(** * The character class table and [hex2i], checked over all 256 octets. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Require FvHap.Model.Conv.
Require FvHttp.Bytes FvHttp.HapReqLine FvHttp.HapChunked.

Lemma ub_range (c : byte) : 0 <= ub c < 256.
Proof. unfold ub. pose proof (Byte.unsigned_range c). change Byte.modulus with 256 in H. lia. Qed.

Lemma Znth_cls_range u : 0 <= u < 256 -> 0 <= Znth u cls < 256.
Proof.
  intros Hu. pose proof (FvHap.Model.Conv.all_octets
    (fun z => andb (0 <=? Znth z cls) (Znth z cls <? 256)) ltac:(vm_compute; reflexivity) u Hu) as H.
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(** [HTTP_IS_SPHT], [HTTP_IS_TOKEN], [HTTP_IS_CTL] are the model's
    [hap_spht], [hap_tok], [hap_ctl]. *)
Lemma cls_spht u : 0 <= u < 256 ->
  Int.eq (Int.and (Int.repr (Znth u cls)) (Int.repr 8)) Int.zero
  = negb (FvHttp.HapReqLine.hap_spht (FvHap.Model.Conv.zb u)).
Proof.
  intros Hu. pose proof (FvHap.Model.Conv.all_octets
    (fun z => Bool.eqb (Int.eq (Int.and (Int.repr (Znth z cls)) (Int.repr 8)) Int.zero)
                       (negb (FvHttp.HapReqLine.hap_spht (FvHap.Model.Conv.zb z))))
    ltac:(vm_compute; reflexivity) u Hu) as H.
  apply Bool.eqb_prop in H. exact H.
Qed.

Lemma cls_tok u : 0 <= u < 256 ->
  Int.eq (Int.and (Int.repr (Znth u cls)) (Int.repr 32)) Int.zero
  = negb (FvHttp.HapReqLine.hap_tok (FvHap.Model.Conv.zb u)).
Proof.
  intros Hu. pose proof (FvHap.Model.Conv.all_octets
    (fun z => Bool.eqb (Int.eq (Int.and (Int.repr (Znth z cls)) (Int.repr 32)) Int.zero)
                       (negb (FvHttp.HapReqLine.hap_tok (FvHap.Model.Conv.zb z))))
    ltac:(vm_compute; reflexivity) u Hu) as H.
  apply Bool.eqb_prop in H. exact H.
Qed.

Lemma cls_ctl u : 0 <= u < 256 ->
  Int.eq (Int.and (Int.repr (Znth u cls)) (Int.repr 1)) Int.zero
  = negb (FvHttp.HapChunked.hap_ctl (FvHap.Model.Conv.zb u)).
Proof.
  intros Hu. pose proof (FvHap.Model.Conv.all_octets
    (fun z => Bool.eqb (Int.eq (Int.and (Int.repr (Znth z cls)) (Int.repr 1)) Int.zero)
                       (negb (FvHttp.HapChunked.hap_ctl (FvHap.Model.Conv.zb z))))
    ltac:(vm_compute; reflexivity) u Hu) as H.
  apply Bool.eqb_prop in H. exact H.
Qed.

(** A boolean fact about every byte, checked by computation. *)
Lemma byte_bool (B : byte -> bool) :
  forallb (fun n => B (Byte.repr (Z.of_nat n))) (seq 0 256) = true -> forall c, B c = true.
Proof.
  intros H c. rewrite forallb_forall in H. rewrite <- (Byte.repr_unsigned c).
  pose proof (Byte.unsigned_range c) as R. change Byte.modulus with 256 in R.
  specialize (H (Z.to_nat (Byte.unsigned c))). rewrite Z2Nat.id in H by lia. apply H.
  apply in_seq. lia.
Qed.

(** [hex2i_res] in plain arithmetic. *)
Definition hx (u : Z) : Z :=
  if andb (48 <=? u) (u <=? 57) then u - 48
  else if andb (65 <=? u) (u <=? 70) then u - 55
  else if andb (97 <=? u) (u <=? 102) then u - 87
  else -1.

Lemma hex2i_res_hx u : 0 <= u < 256 -> hex2i_res u = hx u.
Proof.
  intros Hu. pose proof (FvHap.Model.Conv.all_octets (fun z => hex2i_res z =? hx z)
    ltac:(vm_compute; reflexivity) u Hu) as H. apply Z.eqb_eq in H. exact H.
Qed.
