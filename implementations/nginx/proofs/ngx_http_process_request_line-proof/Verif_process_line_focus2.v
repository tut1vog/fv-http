(** * ngx_http_process_request_line: more parts of the request taken out
    (see [Verif_process_line_focus]), and two facts its memory gives *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_focus.

(** [r->header_in]. *)
Definition ixB : list nat := [2]%nat.

Lemma req_focus_hb F S :
  REQ F S = (fat Tsh t_req (DOT _header_in) (x_hb S) (f_r F) * REQrest ixB F S)%logic.
Proof. prove_focus ixB. Qed.

(** [r->header_in] and the buffer (line 1254). *)
Definition ixA : list nat := [2; 34; 35]%nat.

Lemma req_focus_buf F S :
  REQ F S = (fat Tsh t_req (DOT _header_in) (x_hb S) (f_r F) * buf_at S * cts_at S *
             REQrest ixA F S)%logic.
Proof. prove_focus ixA. Qed.

(** [*c], [*rev] and [*c->log] (lines 1124-1133). *)
Definition ixC : list nat := [31; 32; 33]%nat.

Lemma req_focus_conn F S :
  REQ F S = (conn_at F S * ev_at F S * log_at F (q_act (x_q S)) * REQrest ixC F S)%logic.
Proof. prove_focus ixC. Qed.

Lemma REQrest_ctmo F S z : REQrest ixC F (with_ctmo S z) = REQrest ixC F S.
Proof. unfold with_ctmo. rest_eq ixC. Qed.

(** What post-too-long reads and writes (lines 1264-1269). *)
Definition ixT : list nat := [2; 7; 22; 31; 33; 34; 35]%nat.

Lemma req_focus_long F S :
  REQ F S =
  (fat Tsh t_req (DOT _header_in) (x_hb S) (f_r F) *
   fat Tsh t_req (DOT _request_line) (l_line (x_L S)) (f_r F) *
   fat Tsh t_req (DOT _request_start) (p_rs (x_P S)) (f_r F) *
   conn_at F S * log_at F (q_act (x_q S)) * buf_at S * cts_at S * REQrest ixT F S)%logic.
Proof. prove_focus ixT. Qed.

Lemma REQrest_too_long F S : REQrest ixT F (too_long S) = REQrest ixT F S.
Proof. unfold too_long. rest_eq ixT. Qed.

(** The buffer's memory: its contents are [x_cap] values, and [start] is
    a pointer. *)
Lemma req_facts F S : 0 <= x_cap S ->
  REQ F S |-- !! (Zlength (q_cts (x_q S)) = x_cap S /\ isptr (x_st S)).
Proof.
  intros Hc. rewrite (req_focus_schema F S). unfold cts_at.
  sep_apply (data_array_at_local_facts' tuchar (x_cap S) noattr Tsh (q_cts (x_q S)) (x_st S));
    [lia|].
  Intros. apply prop_right. split; [assumption|].
  match goal with Hx : field_compatible _ _ _ |- _ => destruct Hx as [Hp _]; exact Hp end.
Qed.

(** Fold the request [S] back from the parts [lem] took out, after [rws]. *)
Ltac fold_focus lem F S rws :=
  let RF := fresh "RF" in
  assert (RF := derives_refl (REQ F S)); rewrite (lem F S) in RF at 1; rws RF;
  sep_apply RF; clear RF.
