(** * The log formats of [frame_rep], one at a time

    At a log call the format it passes is taken out of [frame_rep]
    ([frame_open]) and put back after ([frame_close]). *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
From NginxFV Require Verif_header ngx_http_parse_header_line.
From NginxFV Require LogFmt.
Local Open Scope logic.

Definition fmts_wo (gv : globals) (i : ident) : mpred :=
  iter_sepcon (fun '(j, s) => cstring Ers s (gv j))
    (filter (fun p => negb (Pos.eqb (fst p) i)) FMTS).

Definition frame_hole (P : rp) (G : gl) (i : ident) : mpred :=
  data_at (g_sh G) tmod (vl (g_ci G)) (g_gv G _ngx_http_core_module) *
  data_at (g_sh G) (tarray (tptr tvoid) (Zlength (g_mconfs G))) (g_mconfs G) (g_mc G) *
  RT P * RL P * RS P * hh_rep P G *
  PH.dat (g_sh G) (tarray tuchar 256) (map vb lowcase_table)
    (g_gv G ngx_http_parse_header_line._lowcase) *
  PH.dat Ers (tarray tschar 5) (map Vbyte PH.http_lit)
    (g_gv G ngx_http_parse_header_line.___stringlit_1) *
  fmts_wo (g_gv G) i * RX P G *
  valid_pointer nullval.

Lemma fmts_split gv i s : In (i, s) FMTS -> fmts_rep gv = cstring Ers s (gv i) * fmts_wo gv i.
Proof.
  intro H. unfold fmts_rep, fmts_wo.
  simpl in H.
  repeat destruct H as [H | H]; try contradiction; inversion H; subst; clear H;
  unfold FMTS; cbn [filter fst];
  repeat match goal with |- context [Pos.eqb ?a ?b] =>
    let v := eval vm_compute in (Pos.eqb a b) in change (Pos.eqb a b) with v end;
  cbv beta iota; cbn [negb iter_sepcon]; cbv beta iota; apply pred_ext; cancel.
Qed.

Lemma frame_open P G i s : In (i, s) FMTS ->
  frame_rep P G |-- cstring Ers s (g_gv G i) * frame_hole P G i.
Proof. intro H. unfold frame_rep, frame_hole. rewrite (fmts_split _ _ _ H). cancel. Qed.

Lemma frame_close P G i s : In (i, s) FMTS ->
  cstring Ers s (g_gv G i) * frame_hole P G i |-- frame_rep P G.
Proof. intro H. unfold frame_rep, frame_hole. rewrite (fmts_split _ _ _ H). cancel. Qed.

Lemma frame_open_gv P G gv i s : g_gv G = gv -> In (i, s) FMTS ->
  frame_rep P G |-- cstring Ers s (gv i) * frame_hole P G i.
Proof. intros <- H. apply frame_open; auto. Qed.

Lemma frame_close_gv P G gv i s : g_gv G = gv -> In (i, s) FMTS ->
  cstring Ers s (gv i) * frame_hole P G i |-- frame_rep P G.
Proof. intros <- H. apply frame_close; auto. Qed.

Lemma fmt_timed_out_convs : LogFmt.fmt_convs fmt_timed_out = Some [].
Proof. reflexivity. Qed.
Lemma fmt_too_large_convs : LogFmt.fmt_convs fmt_too_large = Some [].
Proof. reflexivity. Qed.
Lemma fmt_too_many_convs : LogFmt.fmt_convs fmt_too_many = Some [].
Proof. reflexivity. Qed.

Ltac fmt_in := simpl; tauto.
