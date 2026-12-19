(** * Helpers for the end of the main proof: the bytes written are [out_bytes]. *)
Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas Verif_pcr_buf Verif_pcr_clen Verif_pcr_head Verif_pcr_hcopy.

Lemma out_bytes_split gv hidden cln ich m t hv es cs0 ps p0 es0 :
  out_bytes gv hidden cln ich m t hv es (all_lines cs0 ps) =
  (head_bytes m t hv ++ flat_map (S.ent_line (gv cln ich)) es) ++
  hbytes hidden (lines_of ((p0, es0, cs0) :: ps)) ++ [13; 10].
Proof.
  unfold out_bytes, S.request, head_bytes, hbytes.
  rewrite (all_lines_of cs0 ps p0 es0). rewrite !app_assoc. reflexivity.
Qed.

Lemma obuf_full d n W :
  Zlength W = n -> isptr d -> obuf d n W |-- bytes_at Tsh W d.
Proof.
  intros H Pd. unfold obuf. rewrite H, Z.sub_diag.
  change (data_at_ Tsh (tarray tuchar 0) (offset_val n d))
    with (data_at Tsh (tarray tuchar 0) [] (offset_val n d)).
  rewrite data_at_zero_array_eq by (auto; destruct d; try contradiction; simpl; auto).
  rewrite sepcon_emp. apply derives_refl.
Qed.

Lemma bufat_hdrbuf d n fl : bufat d n n fl = hdrbuf d n fl.
Proof. reflexivity. Qed.
