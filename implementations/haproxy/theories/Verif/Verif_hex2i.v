Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Require Import FvHap.Verif.Classes.

Definition Gprog : funspecs := ltac:(with_library prog [hex2i_spec]).

(** The values the C code computes, as functions of the byte. *)
Definition zx (z : Z) : Z := Int.signed (Int.zero_ext 8 (Int.repr z)).
Definition t2v (c : byte) : Z :=
  if 5 <? zx (Byte.signed c - 48 - (65 - 48)) then
    (if 5 <? zx (Byte.signed c - 48 - (65 - 48) - (97 - 65)) then 1 else 0) else 0.
Definition cv (c : byte) : Z :=
  if 5 <? zx (Byte.signed c - 48 - (65 - 48)) then Byte.signed c - 48 - (65 - 48) - (97 - 65)
  else Byte.signed c - 48 - (65 - 48).
Definition fin (c : byte) : Z := (if t2v c =? 1 then -11 else cv c) + 10.

(** Checked on the 256 bytes. *)
Lemma fin_ok c : 9 < zx (Byte.signed c - 48) -> fin c = hx (Byte.unsigned c).
Proof.
  pose proof (byte_bool (fun c => implb (9 <? zx (Byte.signed c - 48)) (fin c =? hx (Byte.unsigned c)))
    ltac:(vm_compute; reflexivity) c) as H. cbv beta in H.
  intros Hc. apply Z.ltb_lt in Hc. rewrite Hc in H. apply Z.eqb_eq. exact H.
Qed.
Lemma digit_ok c : ~ 9 < zx (Byte.signed c - 48) -> Byte.signed c - 48 = hx (Byte.unsigned c).
Proof.
  pose proof (byte_bool (fun c => orb (9 <? zx (Byte.signed c - 48)) (Byte.signed c - 48 =? hx (Byte.unsigned c)))
    ltac:(vm_compute; reflexivity) c) as H. cbv beta in H.
  intros Hc. apply Z.ltb_nlt in Hc. rewrite Hc in H. apply Z.eqb_eq. exact H.
Qed.
Lemma cv_range c : -200 <= (if t2v c =? 1 then -11 else cv c) <= 200.
Proof.
  pose proof (byte_bool (fun c => andb (-200 <=? (if t2v c =? 1 then -11 else cv c))
                                      ((if t2v c =? 1 then -11 else cv c) <=? 200))
    ltac:(vm_compute; reflexivity) c) as H. cbv beta in H.
  apply andb_prop in H as [H1 H2]. lia.
Qed.

Lemma lt_signed a b : Int.lt a b = (Int.signed a <? Int.signed b).
Proof. unfold Int.lt. destruct (zlt _ _); symmetry; [apply Z.ltb_lt|apply Z.ltb_nlt]; lia. Qed.

Lemma body_hex2i : semax_body Vprog Gprog f_hex2i hex2i_spec.
Proof.
  start_function.
  pose proof (Byte.signed_range c) as Hs.
  change Byte.min_signed with (-128) in Hs. change Byte.max_signed with 127 in Hs.
  forward. forward.
  forward_if (PROP () LOCAL (temp _c (Vint (Int.repr (hx (Byte.unsigned c))))) SEP ()).
  - forward. forward.
    forward_if (PROP () LOCAL (temp _t'2 (Vint (Int.repr (t2v c))); temp _c (Vint (Int.repr (cv c)))) SEP ()).
    + forward. forward. forward. entailer!.
      unfold t2v, cv, zx.
      rewrite (proj2 (Z.ltb_lt _ _) H0), lt_signed, (Int.signed_repr 5) by rep_lia.
      split; [|reflexivity]. destruct (5 <? _); reflexivity.
    + forward. entailer!.
      unfold t2v, cv, zx.
      rewrite (proj2 (Z.ltb_nlt _ _) H0). split; reflexivity.
    + pose proof (cv_range c).
      forward_if (PROP () LOCAL (temp _c (Vint (Int.repr (if t2v c =? 1 then -11 else cv c)))) SEP ()).
      * forward. entailer!.
        assert (E : t2v c = 1) by (unfold t2v in *; repeat destruct (_ <? _); auto; contradiction).
        rewrite E. reflexivity.
      * forward. entailer!.
        assert (E : t2v c <> 1) by (intro X; rewrite X in *; discriminate).
        rewrite (proj2 (Z.eqb_neq _ _) E). reflexivity.
      * forward. entailer!. fold (fin c). rewrite fin_ok; [reflexivity|]. unfold zx. exact H.
  - forward. entailer!. rewrite <- digit_ok by (unfold zx; exact H). reflexivity.
  - forward. entailer!. rewrite hex2i_res_hx by apply ub_range. reflexivity.
Qed.
