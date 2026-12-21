(** * ngx_strncasecmp: from its proved contract to ngx_http_process_request_header's form

    The contract proved in [Verif_strncasecmp] ([SpecStrn.strncasecmp_fs],
    nginx/ngx_strncasecmp-ideal-strcasestrn) implies the form that
    nginx/ngx_http_process_request_header-proof assumes
    ([PrhDefs.ngx_strncasecmp_spec], nginx/ngx_strncasecmp-ideal-process-header):
    [ngx_strncasecmp(h->value.data, (u_char * ) "chunked", 7)] on a 7-byte
    value returns 0 exactly when the value is "chunked" up to the case of
    A-Z. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn.
From NginxFV Require StrncasecmpDefs PrhDefs SpecPrhHeader PrhVsLayout.
Module D := StrncasecmpDefs.
Module PD := PrhDefs.
Module SP := SpecPrhHeader.
Local Open Scope logic.

#[local] Instance CCE : change_composite_env PrhVsLayout.CompSpecs D.CompSpecs.
Proof. make_cs_preserve PrhVsLayout.CompSpecs D.CompSpecs. Defined.

Lemma da_u sh n (v : list val) p :
  @data_at PrhVsLayout.CompSpecs sh (tarray tuchar n) v p = @data_at D.CompSpecs sh (tarray tuchar n) v p.
Proof. apply (f_equal (fun F => F p)); apply data_at_change_composite; [apply JMeq_refl | reflexivity]. Qed.

Lemma da_s sh n (v : list val) p :
  @data_at PrhVsLayout.CompSpecs sh (tarray tschar n) v p = @data_at D.CompSpecs sh (tarray tschar n) v p.
Proof. apply (f_equal (fun F => F p)); apply data_at_change_composite; [apply JMeq_refl | reflexivity]. Qed.

(** [ascii_lower] (c lor 32 on A-Z) is [lc] (c + 32 on A-Z). *)
Lemma ascii_lower_lc b : SP.ascii_lower b = lc (Byte.unsigned b).
Proof.
  unfold SP.ascii_lower, lc.
  destruct (andb (65 <=? Byte.unsigned b) (Byte.unsigned b <=? 90)) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
  assert (Hl : forall k, In k (upto 26) -> Z.lor (65 + k) 32 = 65 + k + 32)
    by (intros k Hk; simpl in Hk; repeat destruct Hk as [<-|Hk]; try reflexivity; contradiction).
  replace (Byte.unsigned b) with (65 + (Byte.unsigned b - 65)) by lia. apply Hl.
  apply In_upto. lia.
Qed.

(** Against a string with no NUL in its first [length l1] bytes, [ncase]
    is the comparison of [l1] with those bytes up to case. *)
Lemma ncase_ci l1 l2 rest :
  length l1 = length l2 -> Forall (fun b => b <> Byte.zero) l2 ->
  ncase (length l1) l1 (l2 ++ rest) = SP.bytes_ci_eq l1 l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] Hl Hz; simpl in Hl; try discriminate; auto.
  inversion Hz as [|? ? Hb Hz']; subst. simpl.
  unfold ub. rewrite !ascii_lower_lc.
  destruct (Z.eqb_spec (lc (Byte.unsigned a)) (lc (Byte.unsigned b))) as [E|E]; simpl; auto.
  destruct (Z.eqb_spec (Byte.unsigned a) 0) as [Ea|Ea].
  - exfalso. apply Hb. rewrite Ea in E. unfold lc in E. simpl in E.
    pose proof (Byte.unsigned_range_2 b).
    destruct (andb (65 <=? Byte.unsigned b) (Byte.unsigned b <=? 90)) eqn:Eb.
    + apply andb_true_iff in Eb as [Eb _]. apply Z.leb_le in Eb. lia.
    + rewrite <- (Byte.repr_unsigned b), <- E. reflexivity.
  - apply IH; auto.
Qed.

Lemma chunked_ok : Forall (fun b => b <> Byte.zero) SP.chunked_bytes.
Proof. repeat constructor; intro H; discriminate H. Qed.

Lemma chunked_len : length SP.chunked_bytes = 7%nat.
Proof. reflexivity. Qed.

Lemma chunked_zlen : Zlength (SP.chunked_bytes ++ [Byte.zero]) = 8.
Proof. reflexivity. Qed.

Local Opaque SP.chunked_bytes ncase.

Lemma strncasecmp_prh_sub :
  funspec_sub (snd D.ngx_strncasecmp_spec) (snd PD.ngx_strncasecmp_spec).
Proof.
  apply NDsubsume_subsume.
  { split; reflexivity. }
  split; [split; reflexivity|].
  intros [[[[sh1 sh2] s1] s2] bs1] gargs.
  normalize. unfold_for_go_lower. simpl. Intros.
  rename H0 into Hs1, H1 into Hs2, H2 into Hlen, H3 into Hargs.
  assert (Hkey : ncase (Z.to_nat 7) bs1 (SP.chunked_bytes ++ [Byte.zero]) = SP.bytes_ci_eq bs1 SP.chunked_bytes).
  { assert (Hn : length bs1 = 7%nat) by (rewrite Zlength_correct in Hlen; lia).
    change (Z.to_nat 7) with 7%nat. rewrite <- Hn. apply ncase_ci.
    - rewrite Hn. reflexivity.
    - apply chunked_ok. }
  Exists (sh1, s1, bs1, sh2, s2, SP.chunked_bytes ++ [Byte.zero], 7) emp.
  rewrite !da_u, !da_s. simpl.
  rewrite chunked_zlen, Hlen.
  apply andp_right.
  - entailer!.
  - apply prop_right. intro rho. simpl. Intros v. Exists (Int64.signed v).
    unfold_for_go_lower; simpl. rewrite ?da_u, ?da_s.
    rewrite Int64.repr_signed, ?chunked_zlen, ?Hlen.
    Intros. rename H1 into Hv. change (Z.to_nat 7) with 7%nat in Hkey.
    rewrite Hkey in Hv.
    entailer!.
    rewrite <- Hv. split; intro E.
    + rewrite <- (Int64.repr_signed v), E. reflexivity.
    + subst. reflexivity.
Qed.
