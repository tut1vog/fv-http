(** * ngx_http_process_request_line: the request with a few of its parts
    taken out

    [REQ] has 36 conjuncts, and each [forward] is slower the more it sees.
    [REQrest ix] is [REQ] without the conjuncts at the indices [ix] of
    [REQL], kept folded while a part of the body works on those. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs.

Fixpoint dropix (ix : list nat) (n : nat) (l : list mpred) : list mpred :=
  match l with
  | [] => []
  | a :: l' => if existsb (Nat.eqb n) ix then dropix ix (S n) l' else a :: dropix ix (S n) l'
  end.

Definition REQrest (ix : list nat) (F : fx) (S : xs) : mpred :=
  fold_right_sepcon (dropix ix 0%nat (REQL F S)).

Ltac prove_focus ix :=
  intros; unfold REQ, REQrest, REQL, ix; cbv zeta; cbv [dropix existsb Nat.eqb orb];
  cbn [fold_right_sepcon]; apply pred_ext; cancel.

(** The line fields (lines 1155-1167). *)
Definition ixL : list nat := [2; 7; 8; 9; 11; 22; 23; 24; 34; 35]%nat.

Lemma req_focus_line F S :
  REQ F S =
  (fat Tsh t_req (DOT _header_in) (x_hb S) (f_r F) *
   fat Tsh t_req (DOT _request_line) (l_line (x_L S)) (f_r F) *
   fat Tsh t_req (DOT _method_name) (l_mname (x_L S)) (f_r F) *
   fat Tsh t_req (DOT _http_protocol) (l_hplen (x_L S), p_hp (x_P S)) (f_r F) *
   fat Tsh t_req (DOT _request_length) (l_len (x_L S)) (f_r F) *
   fat Tsh t_req (DOT _request_start) (p_rs (x_P S)) (f_r F) *
   fat Tsh t_req (DOT _request_end) (p_re (x_P S)) (f_r F) *
   fat Tsh t_req (DOT _method_end) (p_me (x_P S)) (f_r F) *
   buf_at S * cts_at S * REQrest ixL F S)%logic.
Proof. prove_focus ixL. Qed.

(** The scheme (lines 1173-1176). *)
Definition ixS : list nat := [10; 25; 26; 35]%nat.

Lemma req_focus_schema F S :
  REQ F S =
  (fat Tsh t_req (DOT _schema) (l_schema (x_L S)) (f_r F) *
   fat Tsh t_req (DOT _schema_start) (p_ss (x_P S)) (f_r F) *
   fat Tsh t_req (DOT _schema_end) (p_se (x_P S)) (f_r F) *
   cts_at S * REQrest ixS F S)%logic.
Proof. prove_focus ixS. Qed.

(** The host (lines 1178-1183). *)
Definition ixH : list nat := [1; 27; 28; 35]%nat.

Lemma req_focus_host F S :
  REQ F S =
  (fat Tsh t_req (DOT _pool) (f_pool F) (f_r F) *
   fat Tsh t_req (DOT _host_start) (p_hs (x_P S)) (f_r F) *
   fat Tsh t_req (DOT _host_end) (p_he (x_P S)) (f_r F) *
   cts_at S * REQrest ixH F S)%logic.
Proof. prove_focus ixH. Qed.

(** The rest is the same after the fields taken out have changed. *)
Ltac rest_eq ix :=
  unfold REQrest, REQL, ix; cbv zeta; cbv [dropix existsb Nat.eqb orb];
  unfold conn_at, ev_at, log_at, buf_at, cts_at, with_L, with_P, with_q;
  cbn [x_q x_hb x_st x_cap x_ctmo x_hdl x_L x_P q_err q_rdy q_ts q_act q_pos q_last q_cts
       l_list l_srv l_line l_mname l_hplen l_schema l_len l_port p_method p_ver p_hp p_cx p_qu
       p_pl p_em p_state p_us p_ue p_ux p_as p_rs p_re p_me p_ss p_se p_hs p_he p_minor p_major];
  reflexivity.

Lemma REQrest_line_set F S m : REQrest ixL F (line_set S m) = REQrest ixL F S.
Proof. unfold line_set. rest_eq ixL. Qed.

Lemma REQrest_schema_set F S m : REQrest ixS F (schema_set S m) = REQrest ixS F S.
Proof. unfold schema_set. destruct (s_se m); [reflexivity | reflexivity |]. rest_eq ixS. Qed.
