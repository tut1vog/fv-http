(** * ngx_http_process_request_line: what the parts after NGX_OK are given

    With [m] the parser's state after NGX_OK and [S] the request then:
    where the pointers the function subtracts and stores point
    ([line_in], [schema_in], [host_in]), and what
    ngx_http_process_request_uri requires ([uri_in], the PROP of its
    contract).  [Verif_process_line_oklemmas.ok_pre] proves them from the
    parser's model. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require SpecRequestLineProps.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs.

(** [request_start <= method_end < request_end < b->pos], all in the
    buffer; [http_protocol.data] is NULL or points at or before
    [request_end]. *)
Definition line_in (S : xs) (m : st) : Prop :=
  exists a e re,
    s_rs m = PAt a /\ s_me m = PAt e /\ s_re m = PAt re /\
    p_rs (x_P S) = offset_val a (x_st S) /\ p_me (x_P S) = offset_val e (x_st S) /\
    p_re (x_P S) = offset_val re (x_st S) /\
    0 <= a <= e /\ e < re /\ re < q_pos (x_q S) /\ q_pos (x_q S) <= x_cap S /\
    (s_hp m = PNull /\ p_hp (x_P S) = nullval \/
     exists h, s_hp m = PAt h /\ p_hp (x_P S) = offset_val h (x_st S) /\ 0 <= h <= re).

(** The precondition of ngx_http_process_request_uri's contract. *)
Definition uri_in (S : xs) (m : st) : Prop :=
  exists u (s : list byte) (xb : byte) (ast ext : option Z),
    0 < Zlength s < Int64.max_signed /\ 0 <= u /\ u + Zlength s + 1 <= x_cap S /\
    p_us (x_P S) = offset_val u (x_st S) /\
    p_ue (x_P S) = offset_val (u + Zlength s) (x_st S) /\
    sublist u (u + Zlength s + 1) (q_cts (x_q S)) = map Vubyte (s ++ [xb]) /\
    p_cx (x_P S) = vi (b2z (s_cx m)) /\ p_qu (x_P S) = vi (b2z (s_qu m)) /\
    p_em (x_P S) = vi (b2z (s_em m)) /\
    p_ux (x_P S) = optp ext (offset_val u (x_st S)) /\
    p_as (x_P S) = optp ast (offset_val u (x_st S)) /\
    args_pre (bytes s) ast /\
    Znth 0 (bytes s) = (if s_em m then 63 else 47) /\
    (uflags (s_cx m) (s_qu m) (s_em m) = false -> normal_pre (bytes s) ast ext).

(** [schema_end] is NULL, or [schema_start <= schema_end] in the buffer. *)
Definition schema_in (S : xs) (m : st) : Prop :=
  s_se m = PNull /\ p_se (x_P S) = nullval \/
  exists ss se, s_ss m = PAt ss /\ s_se m = PAt se /\
    p_ss (x_P S) = offset_val ss (x_st S) /\ p_se (x_P S) = offset_val se (x_st S) /\
    0 <= ss <= se /\ se <= x_cap S.

(** [host_end] is NULL, or [host_start <= host_end] in the buffer and the
    bytes between them have been read. *)
Definition host_in (S : xs) (m : st) : Prop :=
  s_he m = PNull /\ p_he (x_P S) = nullval \/
  exists hs he sh, s_hs m = PAt hs /\ s_he m = PAt he /\
    p_hs (x_P S) = offset_val hs (x_st S) /\ p_he (x_P S) = offset_val he (x_st S) /\
    0 <= hs <= he /\ he <= x_cap S /\ Zlength sh = he - hs /\
    sublist hs he (q_cts (x_q S)) = map Vubyte sh.

(** The fields set after NGX_OK change none of these. *)
Lemma host_in_keep S m qu pl ux ars :
  host_in S m -> host_in (schema_set (with_uri (line_set S m) qu pl ux ars) m) m.
Proof.
  intro H. unfold schema_set, with_uri, line_set, with_L, with_P.
  destruct (s_se m); exact H.
Qed.

Lemma hdr_buf_keep S m qu pl ux ars s :
  hdr_buf S s -> hdr_buf (schema_set (with_uri (line_set S m) qu pl ux ars) m) s.
Proof.
  intro H. unfold schema_set, with_uri, line_set, with_L, with_P.
  destruct (s_se m); exact H.
Qed.

(** [r->request_length] after the line fields are set. *)
Lemma len_ok_line S m :
  line_in S m -> x_cap S <= Int64.max_signed -> len_ok (line_set S m).
Proof.
  intros (a & e & re & Hrs & _ & _ & _ & _ & _ & Hae & Her & Hrp & Hpc & _) Hcap.
  exists (q_pos (x_q S) - a). unfold line_set, with_L. cbn [x_L x_q x_cap l_len].
  rewrite Hrs. cbn [off]. split; [reflexivity | lia].
Qed.

Lemma len_ok_keep S m qu pl ux ars :
  len_ok (line_set S m) -> len_ok (schema_set (with_uri (line_set S m) qu pl ux ars) m).
Proof.
  intro H. unfold schema_set, with_uri, with_L, with_P.
  destruct (s_se m); exact H.
Qed.

Lemma hdr_buf_srv S h port s : hdr_buf S s -> hdr_buf (srv_set S h port) s.
Proof. intro H. exact H. Qed.

Lemma hdr_buf_next S v act hdl s : hdr_buf S s -> hdr_buf (act_set (list_set S v) act hdl) s.
Proof. intro H. exact H. Qed.
