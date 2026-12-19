(** * ngx_http_process_request_line, part: post-request-line and
    post-protocol (lines 1155-1167), then the rest of the NGX_OK branch *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_okdefs Verif_process_line_focus Verif_process_line_uri.

Lemma add_one_vl z :
  force_val (both_long (fun n1 n2 : int64 => Some (Vlong (Int64.add n1 n2)))
               sem_cast_pointer (sem_cast_i2l Signed) (vl z) (Vint (Int.repr 1))) = vl (z + 1).
Proof.
  unfold vl. simpl. change (Int.signed (Int.repr 1)) with 1. rewrite add64_repr. reflexivity.
Qed.

Set Printing Depth 300.
Section Line.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).
Local Notation ok_atA := (ok_at rec CONF F gv tr hp pp).

Ltac line_done :=
  match goal with Hrs : s_rs ?m = PAt _, Hme : s_me ?m = PAt _, Hre : s_re ?m = PAt _,
                  Hhp : s_hp ?m = _, Prs : p_rs (x_P ?S) = _, Pme : p_me (x_P ?S) = _,
                  Pre : p_re (x_P ?S) = _, Php : p_hp (x_P ?S) = _ |- _ =>
    unfold ok_at, LOCS, FR, GLOB; simpl app;
    rewrite (req_focus_line F (line_set S m)), REQrest_line_set;
    unfold line_set, with_L, buf_at, cts_at;
    cbn [x_L x_P x_q x_hb x_st x_cap l_line l_mname l_hplen l_len];
    rewrite Hrs, Hme, Hre, Hhp; cbn [off]; rewrite Prs, Pme, Pre, Php
  end.

Lemma line_block S m ver Eacc sb :
  (forall E fin, Ok F gv S m ver E fin -> RUN t rd_msg rd_act F S0 mi gv (Eacc ++ E) fin) ->
  line_in S m -> uri_in S m -> schema_in S m -> host_in S m -> hdr_buf S sb ->
  isptr (x_st S) -> 0 < x_cap S <= Int64.max_signed ->
  p_ver (x_P S) = vl ver -> 0 <= ver <= Int64.max_unsigned ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  isptr (f_pool F) -> p_state (x_P S) = vl 0 -> 0 <= f_lvl F <= Int64.max_unsigned ->
  semax Delta (ok_atA S Eacc) s_okb (BR FF BRKA).
Proof.
  intros K LIN UI SI HI Hbuf Hst Hcap Hver Hvr Hsrv Hpool Hst0 Hlvl.
  pose proof LIN as (a & e & re & Hrs & Hme & Hre & Prs & Pme & Pre & Hae & Her & Hrp & Hpc & HP).
  unfold s_okb, ok_at, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  rewrite (req_focus_line F S). Intros.
  unfold buf_at. Intros. rewrite Prs, Pme, Pre.
  destruct (l_line (x_L S)) as [ll ld] eqn:El. destruct (l_mname (x_L S)) as [ml md] eqn:Em.
  (* r->request_line.len = r->request_end - r->request_start *)
  forward. forward. forward. { entailer!. apply prop_right. apply sameblock_off; auto. }
  rewrite sub_pp_off by (auto; try lia; rep_lia).
  (* r->request_line.data = r->request_start *)
  forward. forward.
  (* r->request_length = r->header_in->pos - r->request_start *)
  forward. forward. forward. forward. { entailer!. apply prop_right. apply sameblock_off; auto. }
  rewrite sub_pp_off by (auto; try lia; rep_lia).
  (* r->method_name.len = r->method_end - r->request_start + 1 *)
  forward. forward. forward.
  { entailer!. rewrite sub_pp_off by (auto; try lia; rep_lia). unfold vl. cbv beta iota.
    apply andp_right; apply prop_right; [|apply sameblock_off; auto].
    rewrite Int64.signed_repr by rep_lia. rep_lia. }
  rewrite sub_pp_off by (auto; try lia; rep_lia).
  (* r->method_name.data = r->request_line.data *)
  forward. forward. rewrite add_one_vl.
  (* if (r->http_protocol.data) r->http_protocol.len = r->request_end - r->http_protocol.data *)
  apply (seq_BR _ _ _ _ (ok_atA (line_set S m) Eacc) BRKA FF);
    [|apply (uri_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp S m ver Eacc sb);
      first [assumption | apply len_ok_line; [assumption | lia]]].
  unfold BR. abbreviate_semax.
  destruct HP as [(Hhp & Php) | (h & Hhp & Php & Hh)].
  - rewrite Php. forward.
    forward_if.
    + exfalso. exact H.
    + forward. line_done.
      entailer!!.
  - rewrite Php. forward.
    forward_if.
    { cts_test S h. }
    + forward. forward. forward. { entailer!. apply prop_right. apply sameblock_off; auto. }
      rewrite sub_pp_off by (auto; try lia; rep_lia).
      line_done. entailer!!.
    + exfalso. match goal with Hx : _ = nullval |- _ => destruct (x_st S); try contradiction; discriminate Hx end.
Qed.

End Line.
