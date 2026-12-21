(** * ngx_strncasecmp: from its proved contract to ngx_http_proxy_create_request's form

    The contract proved in [Verif_strncasecmp] ([SpecStrn.strncasecmp_fs],
    nginx/ngx_strncasecmp-ideal-strcasestrn) implies the form that
    nginx/ngx_http_proxy_create_request-proof assumes
    ([Verif_pcr_defs.ngx_strncasecmp_spec], nginx/ngx_strncasecmp-ideal-proxy-request):
    [ngx_strncasecmp(r->method_name.data, (u_char * ) "HEAD", 4)] on 4 bytes
    returns 0 exactly when they are "HEAD" up to the case of A-Z.

    The two forms differ only in representation: the caller holds the
    bytes as a list of [Z] in [0, 256) ([bytes_at], [bytes_ok]), the
    general contract as a list of [byte]; the caller's [lower] is [lc]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn.
From NginxFV Require StrncasecmpDefs Verif_pcr_defs.
Module D := StrncasecmpDefs.
Module PD := Verif_pcr_defs.
Local Open Scope logic.

#[local] Instance CCE : change_composite_env PD.CompSpecs D.CompSpecs.
Proof. make_cs_preserve PD.CompSpecs D.CompSpecs. Defined.

Lemma da_u sh n (v : list val) p :
  @data_at PD.CompSpecs sh (tarray tuchar n) v p = @data_at D.CompSpecs sh (tarray tuchar n) v p.
Proof. apply (f_equal (fun F => F p)); apply data_at_change_composite; [apply JMeq_refl | reflexivity]. Qed.

Lemma da_s sh n (v : list val) p :
  @data_at PD.CompSpecs sh (tarray tschar n) v p = @data_at D.CompSpecs sh (tarray tschar n) v p.
Proof. apply (f_equal (fun F => F p)); apply data_at_change_composite; [apply JMeq_refl | reflexivity]. Qed.

Lemma lower_lc z : PD.lower z = lc z.
Proof. reflexivity. Qed.

Lemma lc_pos z : 0 < z -> 0 < lc z.
Proof. unfold lc. destruct (andb _ _); lia. Qed.

(** The caller's byte values, as bytes. *)
Lemma vubyte_repr l :
  PD.bytes_ok l -> map Vubyte (map Byte.repr l) = map PD.vz l.
Proof.
  induction 1 as [|z l Hz _ IH]; [reflexivity|].
  simpl. rewrite IH. unfold Vubyte, PD.vz. rewrite Byte.unsigned_repr; [reflexivity|].
  unfold Byte.max_unsigned; simpl; lia.
Qed.

(** [ncase] against a string with no NUL in its first [length l1] bytes
    compares [l1] with those bytes up to case. *)
Lemma ncase_map l1 l2 rest :
  PD.bytes_ok l1 -> Forall (fun z => 0 < z < 256) l2 -> length l1 = length l2 ->
  (ncase (length l1) (map Byte.repr l1) (map Byte.repr l2 ++ rest) = true <->
   map lc l1 = map lc l2).
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] H1 H2 Hl; simpl in Hl; try discriminate.
  - simpl. tauto.
  - inversion H1 as [|? ? Ha H1']; inversion H2 as [|? ? Hb H2']; subst.
    simpl. unfold ub.
    rewrite !Byte.unsigned_repr by (unfold Byte.max_unsigned; simpl; lia).
    destruct (Z.eqb_spec (lc a) (lc b)) as [E|E].
    + destruct (Z.eqb_spec a 0) as [Ea|Ea].
      * exfalso. subst a. pose proof (lc_pos b ltac:(lia)). unfold lc in E at 1. simpl in E. lia.
      * rewrite IH by auto. split; intro K.
        -- rewrite E, K. reflexivity.
        -- inversion K. reflexivity.
    + split; intro K; [discriminate | inversion K; contradiction].
Qed.

Definition head_bytes : list byte := map Byte.repr (PD.s_HEAD ++ [0]).

Lemma head_rep : map Vbyte head_bytes = map PD.vz (PD.s_HEAD ++ [0]).
Proof. reflexivity. Qed.

Lemma head_zlen : Zlength head_bytes = 5.
Proof. reflexivity. Qed.

Lemma head_key l1 :
  PD.bytes_ok l1 -> Zlength l1 = 4 ->
  (ncase (Z.to_nat 4) (map Byte.repr l1) head_bytes = true <->
   map PD.lower l1 = map PD.lower PD.s_HEAD).
Proof.
  intros Hok Hlen.
  assert (Hn : length l1 = 4%nat) by (rewrite Zlength_correct in Hlen; lia).
  change (Z.to_nat 4) with 4%nat. rewrite <- Hn.
  unfold head_bytes. rewrite map_app.
  rewrite (map_ext PD.lower lc) by exact lower_lc.
  apply ncase_map; auto.
  repeat constructor; lia.
Qed.

Local Opaque ncase head_bytes.

Lemma strncasecmp_pcr_sub :
  funspec_sub (snd D.ngx_strncasecmp_spec) (snd PD.ngx_strncasecmp_spec).
Proof.
  apply NDsubsume_subsume.
  { split; reflexivity. }
  split; [split; reflexivity|].
  intros [[[[s1 sh1] l1] s2] sh2] gargs.
  normalize. unfold_for_go_lower. simpl. Intros.
  rename H0 into Hs1, H1 into Hs2, H2 into Hlen, H3 into Hok.
  pose proof (head_key l1 Hok Hlen) as Hkey.
  Exists (sh1, s1, map Byte.repr l1, sh2, s2, head_bytes, 4) emp.
  unfold PD.bytes_at. rewrite !da_u, !da_s. simpl.
  rewrite head_zlen, Zlength_map, Hlen, vubyte_repr, head_rep by exact Hok.
  apply andp_right.
  - entailer!; try (left; rewrite ?Zlength_map; lia).
  - apply prop_right. intro rho. simpl. Intros v. Exists (Int64.signed v).
    unfold_for_go_lower; simpl. unfold PD.bytes_at. rewrite ?da_u, ?da_s.
    rewrite Int64.repr_signed, ?head_zlen, ?Zlength_map, ?Hlen, ?vubyte_repr, ?head_rep by exact Hok.
    Intros. rename H1 into Hv.
    change (Z.to_nat 4) with 4%nat in Hkey.
    assert (Hz : Int64.signed v = 0 <-> map PD.lower l1 = map PD.lower PD.s_HEAD).
    { rewrite <- Hkey, <- Hv. split; intro E.
      - rewrite <- (Int64.repr_signed v), E. reflexivity.
      - subst. reflexivity. }
    pose proof (Int64.signed_range v).
    unfold PD.s_HEAD in Hz; simpl map in Hz.
    entailer!.
Qed.
