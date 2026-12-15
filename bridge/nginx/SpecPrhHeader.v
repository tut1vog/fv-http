From Stdlib Require Import ZArith List Bool Ascii String Lia.
From compcert.lib Require Import Integers.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Pure functional specification of ngx_http_process_request_header          *)
(* (nginx 1.31.10, src/http/ngx_http_request.c:2024-2122)                    *)
(* ========================================================================= *)

Definition NGX_OK : Z := 0.
Definition NGX_ERROR : Z := -1.

Definition NGX_HTTP_VERSION_10 : Z := 1000.
Definition NGX_HTTP_VERSION_11 : Z := 1001.

Definition NGX_HTTP_TRACE : Z := 32768.    (* 0x00008000 *)
Definition NGX_HTTP_CONNECT : Z := 65536.  (* 0x00010000 *)

Definition NGX_HTTP_CONNECTION_KEEP_ALIVE : Z := 2.

Definition NGX_HTTP_BAD_REQUEST : Z := 400.
Definition NGX_HTTP_NOT_ALLOWED : Z := 405.
Definition NGX_HTTP_NOT_IMPLEMENTED : Z := 501.

(* Pure decimal parser matching nginx's ngx_atoof / ngx_atotm on LP64
   (where off_t and time_t are signed 64-bit, max = Int64.max_signed). *)
Fixpoint parse_dec_aux (acc : Z) (bs : list byte) : option Z :=
  match bs with
  | [] => Some acc
  | b :: rest =>
      let c := Byte.unsigned b in
      if (48 <=? c) && (c <=? 57) then
        let acc' := acc * 10 + (c - 48) in
        if acc' <=? Int64.max_signed then
          parse_dec_aux acc' rest
        else None
      else None
  end.

Definition spec_atoof (bs : list byte) : Z :=
  match bs with
  | [] => NGX_ERROR
  | _ =>
      match parse_dec_aux 0 bs with
      | Some v => v
      | None => NGX_ERROR
      end
  end.

Definition spec_atotm (bs : list byte) : Z := spec_atoof bs.

Lemma parse_dec_aux_bounds : forall bs acc v,
  0 <= acc <= Int64.max_signed ->
  parse_dec_aux acc bs = Some v ->
  0 <= v <= Int64.max_signed.
Proof.
  induction bs as [| b rest IH]; intros acc v Hacc H; simpl in H.
  - inversion H; subst; lia.
  - destruct ((48 <=? Byte.unsigned b) && (Byte.unsigned b <=? 57)) eqn:Hd; [| discriminate].
    destruct (acc * 10 + (Byte.unsigned b - 48) <=? Int64.max_signed) eqn:Hle; [| discriminate].
    apply andb_true_iff in Hd; destruct Hd as [Hlo Hhi].
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; apply Z.leb_le in Hle.
    eapply IH; [| exact H]; lia.
Qed.

Lemma spec_atoof_range : forall bs,
  spec_atoof bs = NGX_ERROR \/ 0 <= spec_atoof bs <= Int64.max_signed.
Proof.
  intros [| b rest]; simpl.
  - left; reflexivity.
  - destruct ((48 <=? Byte.unsigned b) && (Byte.unsigned b <=? 57)) eqn:Hd.
    + destruct (Byte.unsigned b - 48 <=? Int64.max_signed) eqn:Hle.
      * destruct (parse_dec_aux (Byte.unsigned b - 48) rest) eqn:Hp.
        -- right. apply andb_true_iff in Hd; destruct Hd as [Hlo Hhi].
           apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; apply Z.leb_le in Hle.
           eapply parse_dec_aux_bounds; [| exact Hp]; lia.
        -- left; reflexivity.
      * left; reflexivity.
    + left; reflexivity.
Qed.

Lemma spec_atoof_repable : forall bs,
  Int64.min_signed <= spec_atoof bs <= Int64.max_signed.
Proof.
  intros bs.
  destruct (spec_atoof_range bs) as [H | H];
    unfold NGX_ERROR in *;
    change Int64.min_signed with (-9223372036854775808) in *;
    change Int64.max_signed with 9223372036854775807 in *;
    lia.
Qed.

Lemma spec_atotm_repable : forall bs,
  Int64.min_signed <= spec_atotm bs <= Int64.max_signed.
Proof.
  intro bs; apply spec_atoof_repable.
Qed.

(* ASCII case-insensitive comparison matching ngx_strncasecmp(..., "chunked", 7) *)
Definition ascii_lower (b : byte) : Z :=
  let c := Byte.unsigned b in
  if (65 <=? c) && (c <=? 90) then Z.lor c 32 else c.

Fixpoint bytes_ci_eq (xs ys : list byte) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => (ascii_lower x =? ascii_lower y) && bytes_ci_eq xs' ys'
  | _, _ => false
  end.

Definition byte_of_ascii (a : ascii) : byte :=
  Byte.repr (Z.of_N (N_of_ascii a)).

Fixpoint bytes_of_string (s : string) : list byte :=
  match s with
  | EmptyString => []
  | String a s' => byte_of_ascii a :: bytes_of_string s'
  end.

Definition chunked_bytes : list byte := bytes_of_string "chunked"%string.

Definition is_chunked (bs : list byte) : bool :=
  (Z.of_nat (List.length bs) =? 7) && bytes_ci_eq bs chunked_bytes.

(* Observable callee events recorded in ghost state *)
Inductive prh_event : Type :=
| EvSetVirtualServer (ok : bool)
| EvFinalize (status : Z).

Definition finalized_status (evs : list prh_event) : option Z :=
  match rev evs with
  | EvFinalize s :: _ => Some s
  | _ => None
  end.

(* Abstract input to ngx_http_process_request_header *)
Record prh_in : Type := mkPrhIn {
  in_server_len        : Z;
  in_vs_ok             : bool;
  in_has_host          : bool;
  in_http_version      : Z;
  in_content_length    : option (list byte);
  in_content_length_n  : Z;
  in_transfer_encoding : option (list byte);
  in_chunked           : Z;
  in_connection_type   : Z;
  in_keep_alive        : option (list byte);
  in_keep_alive_n      : Z;
  in_method            : Z;
  in_allow_connect     : Z
}.

(* Abstract output of ngx_http_process_request_header *)
Record prh_out : Type := mkPrhOut {
  out_ret              : Z;
  out_content_length_n : Z;
  out_chunked          : Z;
  out_keep_alive_n     : Z;
  out_events           : list prh_event
}.

(* Pure functional model of ngx_http_process_request_header *)
Definition spec_process_request_header (x : prh_in) : prh_out :=
  let vs_evs :=
    if in_server_len x =? 0 then [EvSetVirtualServer (in_vs_ok x)] else [] in
  if (in_server_len x =? 0) && negb (in_vs_ok x) then
    mkPrhOut NGX_ERROR (in_content_length_n x) (in_chunked x) (in_keep_alive_n x)
             vs_evs
  else if negb (in_has_host x) && (NGX_HTTP_VERSION_10 <? in_http_version x) then
    mkPrhOut NGX_ERROR (in_content_length_n x) (in_chunked x) (in_keep_alive_n x)
             (vs_evs ++ [EvFinalize NGX_HTTP_BAD_REQUEST])
  else
    let cl_n :=
      match in_content_length x with
      | Some bs => spec_atoof bs
      | None => in_content_length_n x
      end in
    let cl_err :=
      match in_content_length x with
      | Some _ => cl_n =? NGX_ERROR
      | None => false
      end in
    if cl_err then
      mkPrhOut NGX_ERROR cl_n (in_chunked x) (in_keep_alive_n x)
               (vs_evs ++ [EvFinalize NGX_HTTP_BAD_REQUEST])
    else
      match in_transfer_encoding x with
      | Some te_bs =>
          if in_http_version x <? NGX_HTTP_VERSION_11 then
            mkPrhOut NGX_ERROR cl_n (in_chunked x) (in_keep_alive_n x)
                     (vs_evs ++ [EvFinalize NGX_HTTP_BAD_REQUEST])
          else if is_chunked te_bs then
            match in_content_length x with
            | Some _ =>
                mkPrhOut NGX_ERROR cl_n (in_chunked x) (in_keep_alive_n x)
                         (vs_evs ++ [EvFinalize NGX_HTTP_BAD_REQUEST])
            | None =>
                let chunked1 := 1 in
                let ka_n :=
                  if in_connection_type x =? NGX_HTTP_CONNECTION_KEEP_ALIVE then
                    match in_keep_alive x with
                    | Some ka_bs => spec_atotm ka_bs
                    | None => in_keep_alive_n x
                    end
                  else in_keep_alive_n x in
                if in_method x =? NGX_HTTP_CONNECT then
                  if negb (in_http_version x =? NGX_HTTP_VERSION_11) || (in_allow_connect x =? 0) then
                    mkPrhOut NGX_ERROR cl_n chunked1 ka_n
                             (vs_evs ++ [EvFinalize NGX_HTTP_NOT_ALLOWED])
                  else if (0 <? cl_n) || negb (chunked1 =? 0) then
                    mkPrhOut NGX_ERROR cl_n chunked1 ka_n
                             (vs_evs ++ [EvFinalize NGX_HTTP_BAD_REQUEST])
                  else
                    mkPrhOut NGX_OK cl_n chunked1 ka_n vs_evs
                else if in_method x =? NGX_HTTP_TRACE then
                  mkPrhOut NGX_ERROR cl_n chunked1 ka_n
                           (vs_evs ++ [EvFinalize NGX_HTTP_NOT_ALLOWED])
                else
                  mkPrhOut NGX_OK cl_n chunked1 ka_n vs_evs
            end
          else
            mkPrhOut NGX_ERROR cl_n (in_chunked x) (in_keep_alive_n x)
                     (vs_evs ++ [EvFinalize NGX_HTTP_NOT_IMPLEMENTED])
      | None =>
          let chunked1 := in_chunked x in
          let ka_n :=
            if in_connection_type x =? NGX_HTTP_CONNECTION_KEEP_ALIVE then
              match in_keep_alive x with
              | Some ka_bs => spec_atotm ka_bs
              | None => in_keep_alive_n x
              end
            else in_keep_alive_n x in
          if in_method x =? NGX_HTTP_CONNECT then
            if negb (in_http_version x =? NGX_HTTP_VERSION_11) || (in_allow_connect x =? 0) then
              mkPrhOut NGX_ERROR cl_n chunked1 ka_n
                       (vs_evs ++ [EvFinalize NGX_HTTP_NOT_ALLOWED])
            else if (0 <? cl_n) || negb (chunked1 =? 0) then
              mkPrhOut NGX_ERROR cl_n chunked1 ka_n
                       (vs_evs ++ [EvFinalize NGX_HTTP_BAD_REQUEST])
            else
              mkPrhOut NGX_OK cl_n chunked1 ka_n vs_evs
          else if in_method x =? NGX_HTTP_TRACE then
            mkPrhOut NGX_ERROR cl_n chunked1 ka_n
                     (vs_evs ++ [EvFinalize NGX_HTTP_NOT_ALLOWED])
          else
            mkPrhOut NGX_OK cl_n chunked1 ka_n vs_evs
      end.

(* ========================================================================= *)
(* Key safety & protocol properties of spec_process_request_header           *)
(* ========================================================================= *)

Theorem spec_ok_no_finalize : forall x,
  out_ret (spec_process_request_header x) = NGX_OK ->
  finalized_status (out_events (spec_process_request_header x)) = None.
Proof.
  intros x Hok.
  unfold spec_process_request_header in *.
  destruct ((in_server_len x =? 0) && negb (in_vs_ok x)) eqn:H1; [simpl in Hok; discriminate |].
  destruct (negb (in_has_host x) && (NGX_HTTP_VERSION_10 <? in_http_version x)) eqn:H2; [simpl in Hok; discriminate |].
  destruct (match in_content_length x with Some _ => _ | None => false end) eqn:H3; [simpl in Hok; discriminate |].
  destruct (in_transfer_encoding x) as [te_bs |].
  - destruct (in_http_version x <? NGX_HTTP_VERSION_11); [simpl in Hok; discriminate |].
    destruct (is_chunked te_bs); [| simpl in Hok; discriminate].
    destruct (in_content_length x); [simpl in Hok; discriminate |].
    destruct (in_method x =? NGX_HTTP_CONNECT).
    + destruct (negb (in_http_version x =? NGX_HTTP_VERSION_11) || (in_allow_connect x =? 0)); [simpl in Hok; discriminate |].
      destruct ((0 <? in_content_length_n x) || negb (1 =? 0)); [simpl in Hok; discriminate |].
      simpl. unfold finalized_status. destruct (in_server_len x =? 0); reflexivity.
    + destruct (in_method x =? NGX_HTTP_TRACE); [simpl in Hok; discriminate |].
      simpl. unfold finalized_status. destruct (in_server_len x =? 0); reflexivity.
  - destruct (in_method x =? NGX_HTTP_CONNECT).
    + destruct (negb (in_http_version x =? NGX_HTTP_VERSION_11) || (in_allow_connect x =? 0)); [simpl in Hok; discriminate |].
      destruct ((0 <? match in_content_length x with Some bs => spec_atoof bs | None => in_content_length_n x end)
                || negb (in_chunked x =? 0)); [simpl in Hok; discriminate |].
      simpl. unfold finalized_status. destruct (in_server_len x =? 0); reflexivity.
    + destruct (in_method x =? NGX_HTTP_TRACE); [simpl in Hok; discriminate |].
      simpl. unfold finalized_status. destruct (in_server_len x =? 0); reflexivity.
Qed.

Theorem spec_ok_no_cl_and_te : forall x,
  out_ret (spec_process_request_header x) = NGX_OK ->
  in_content_length x <> None ->
  in_transfer_encoding x = None.
Proof.
  intros x Hok Hcl.
  unfold spec_process_request_header in Hok.
  destruct ((in_server_len x =? 0) && negb (in_vs_ok x)); [simpl in Hok; discriminate |].
  destruct (negb (in_has_host x) && (NGX_HTTP_VERSION_10 <? in_http_version x)); [simpl in Hok; discriminate |].
  destruct (in_content_length x) as [cl_bs |] eqn:Ecl; [| contradiction].
  destruct (spec_atoof cl_bs =? NGX_ERROR); [simpl in Hok; discriminate |].
  destruct (in_transfer_encoding x) as [te_bs |]; [| reflexivity].
  destruct (in_http_version x <? NGX_HTTP_VERSION_11); [simpl in Hok; discriminate |].
  destruct (is_chunked te_bs); simpl in Hok; discriminate.
Qed.

Theorem spec_ok_http11_has_host : forall x,
  out_ret (spec_process_request_header x) = NGX_OK ->
  in_http_version x > NGX_HTTP_VERSION_10 ->
  in_has_host x = true.
Proof.
  intros x Hok Hver.
  unfold spec_process_request_header in Hok.
  destruct ((in_server_len x =? 0) && negb (in_vs_ok x)); [simpl in Hok; discriminate |].
  destruct (in_has_host x) eqn:Hh; [reflexivity |].
  assert (Hlt : (NGX_HTTP_VERSION_10 <? in_http_version x) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt in Hok. simpl in Hok. discriminate.
Qed.

Theorem spec_ok_never_trace : forall x,
  out_ret (spec_process_request_header x) = NGX_OK ->
  in_method x <> NGX_HTTP_TRACE.
Proof.
  intros x Hok Htr.
  unfold spec_process_request_header in Hok.
  destruct ((in_server_len x =? 0) && negb (in_vs_ok x)); [simpl in Hok; discriminate |].
  destruct (negb (in_has_host x) && (NGX_HTTP_VERSION_10 <? in_http_version x)); [simpl in Hok; discriminate |].
  destruct (match in_content_length x with Some _ => _ | None => false end); [simpl in Hok; discriminate |].
  rewrite Htr in Hok.
  destruct (in_transfer_encoding x) as [te_bs |].
  - destruct (in_http_version x <? NGX_HTTP_VERSION_11); [simpl in Hok; discriminate |].
    destruct (is_chunked te_bs); [| simpl in Hok; discriminate].
    destruct (in_content_length x); [simpl in Hok; discriminate |].
    simpl in Hok; discriminate.
  - simpl in Hok; discriminate.
Qed.

(* ========================================================================= *)
(* RFC 9110 / RFC 9112 discrepancy witnesses                                 *)
(* ========================================================================= *)

(* RFC 9112 Section 6.3, rule 4:
   "If a Transfer-Encoding header field is present in a request and the
    chunked transfer coding is not the final encoding, the message body
    length cannot be determined reliably; the server MUST respond with the
    400 (Bad Request) status code and then close the connection."
   In nginx 1.31.10, `Transfer-Encoding: gzip` returns 501 (Not Implemented)
   instead of 400 (Bad Request). *)
Example rfc9112_te_gzip_returns_501 :
  let x := mkPrhIn 11 true true NGX_HTTP_VERSION_11 None (-1)
                   (Some (bytes_of_string "gzip"%string)) 0 0 None (-1) 2 0 in
  out_ret (spec_process_request_header x) = NGX_ERROR /\
  finalized_status (out_events (spec_process_request_header x)) = Some NGX_HTTP_NOT_IMPLEMENTED.
Proof.
  split; reflexivity.
Qed.

(* Compound coding `Transfer-Encoding: gzip, chunked` also returns 501. *)
Example rfc9112_te_gzip_chunked_returns_501 :
  let x := mkPrhIn 11 true true NGX_HTTP_VERSION_11 None (-1)
                   (Some (bytes_of_string "gzip, chunked"%string)) 0 0 None (-1) 2 0 in
  out_ret (spec_process_request_header x) = NGX_ERROR /\
  finalized_status (out_events (spec_process_request_header x)) = Some NGX_HTTP_NOT_IMPLEMENTED.
Proof.
  split; reflexivity.
Qed.

(* When both `Content-Length: 5` and unknown `Transfer-Encoding: gzip` are sent,
   nginx returns 501 (unknown TE) before checking the CL+TE conflict (400). *)
Example rfc9112_te_gzip_with_cl_returns_501 :
  let x := mkPrhIn 11 true true NGX_HTTP_VERSION_11
                   (Some (bytes_of_string "5"%string)) (-1)
                   (Some (bytes_of_string "gzip"%string)) 0 0 None (-1) 2 0 in
  out_ret (spec_process_request_header x) = NGX_ERROR /\
  finalized_status (out_events (spec_process_request_header x)) = Some NGX_HTTP_NOT_IMPLEMENTED.
Proof.
  split; reflexivity.
Qed.

(* RFC 9110 Section 9.3.6 / Section 8.6:
   CONNECT requests have no content; nginx checks `content_length_n > 0`,
   so `CONNECT` with `Content-Length: 0` is accepted (returns NGX_OK with
   content_length_n = 0). *)
Example rfc9110_connect_cl_zero_allowed :
  let x := mkPrhIn 11 true true NGX_HTTP_VERSION_11
                   (Some (bytes_of_string "0"%string)) (-1)
                   None 0 0 None (-1) NGX_HTTP_CONNECT 1 in
  out_ret (spec_process_request_header x) = NGX_OK /\
  out_content_length_n (spec_process_request_header x) = 0.
Proof.
  split; reflexivity.
Qed.
