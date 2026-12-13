(** * HAProxy 3.5.0 as a reverse proxy: reading the server's response.

    The model follows the backend side of the H1 mux with the server
    configured as [http-hardening untrusted] (the same set as the request
    model, [HapReqLine]), without [option accept-unsafe-violations-in-http-response]
    ([h1m->err_pos] stays -2, so every [HTTP_VIO_*] check is strict):

    - [prun]: the response states of [h1_headers_to_hdr_list] (src/h1.c,
      [H1_MSG_RPBEFORE] to [H1_MSG_RPLINE_END]).  Empty lines before the
      status line are skipped; the version is a run of [HTTP_IS_VER_TOKEN]
      bytes; any run of SP or HTAB separates it from the code; the code has
      exactly three digits when SP or HTAB follows it (a shorter code right
      before the line end gets past the line but is out of range below);
      the reason phrase is every byte up to CR or LF.
    - [h1_process_res_vsn] (src/h1_htx.c): the version is "HTTP/" DIGIT
      "." DIGIT, case-sensitive; [HapReq.ver11] gives [H1_MF_VER_11].
    - the header loop is [HapHeaders.hap_headers] with [ix_resp] set:
      the same field machine, Transfer-Encoding and Content-Length parsers,
      and Connection cleaning as for requests, but no Host checks.
    - [h1_postparse_res_hdrs]: a code outside 100..599 is refused
      (REJ_OOR_STATUS); a 1xx or 204 with Transfer-Encoding or a non-zero
      Content-Length is refused (REJ_FORB_PAYLOAD); a 101, or a 2xx to
      CONNECT, has no body and switches to a tunnel; a 1xx, 204, 304 or a
      response to HEAD has no body.
    - [h1_handle_headers] (src/mux_h1.c): a transfer-coding other than
      chunked is refused ([H1_MF_TE_OTHER], 502); a 101 with
      "Connection: upgrade" and "Upgrade: websocket" needs a
      Sec-WebSocket-Accept field.
    - [http_wait_for_response] (src/http_ana.c): a 1xx when the request or
      the response is not HTTP/1.1 is refused; a 100 or 102..199 is
      forwarded and the next response read.
    - [h1_set_srv_conn_mode]: the connection closes when the body runs to
      the end of the connection, on "Connection: close", or on HTTP/1.0
      without "Connection: keep-alive".

    The parameters: [eof] says whether the input is everything the server
    will send, [q11] whether the request was HTTP/1.1, [m] the request
    method.

    Results:
    - [hap_resp_smoke]: framing by Content-Length, chunked and close, and
      the refusals above;
    - deviations from every RFC response profile, each with a minimal
      witness: [hap_resp_dev_lead_crlf] (an empty line before the status
      line), [hap_resp_dev_reason_ctl] (a control byte in the reason
      phrase), [hap_resp_dev_v2] ("HTTP/2.0" read as HTTP/1.1);
    - restrictions, accepted by every RFC client and refused here:
      [hap_resp_lim_oor] (status 600), [hap_resp_lim_204_cl] (a 204 with
      Content-Length 1). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete Response
  HapReqLine HapHeaders HapChunked.
From FvHttp Require HapReq NgxResp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Status line *)

Inductive pst :=
| PBefore | PBeforeCR
| PVer (v : bytes) | PVerSp (v : bytes)
| PCode (v : bytes) (code cnt : nat)
| PCodeSp (v : bytes) (code : nat)
| PReason (v : bytes) (code : nat) (r : bytes)
| PEnd (v : bytes) (code : nat) (r : bytes).

(** [v] and [r] are kept reversed. *)
Inductive pstep_res := PNext (st : pst) | PLine (v : bytes) (code : nat) (r : bytes) | PInv.

Definition hap_digit (b : byte) : bool := rng 48 57 b.

(** [http_msg_rpline_eol]: [c] is CR or LF. *)
Definition eol (v : bytes) (code : nat) (r : bytes) (c : byte) : pstep_res :=
  if byte_eqb c CR then PNext (PEnd v code r) else PLine v code r.

Definition code_step (v : bytes) (code cnt : nat) (c : byte) : pstep_res :=
  if hap_digit c then
    if 3 <=? cnt then PInv                                (* HTTP_VIO_STATUS_LONG *)
    else PNext (PCode v (code * 10 + (bnat c - 48)) (S cnt))
  else if negb (hap_lws c) then PInv
  else if hap_spht c then
    if cnt <? 3 then PInv else PNext (PCodeSp v code)   (* HTTP_VIO_STATUS_SHORT *)
  else eol v code [] c.

Definition pstep (st : pst) (c : byte) : pstep_res :=
  match st with
  | PBefore =>
      if hap_tok c then (if hap_ver c then PNext (PVer [c]) else PInv)
      else if byte_eqb c CR then PNext PBeforeCR
      else if byte_eqb c LF then PNext PBefore
      else PInv
  | PBeforeCR => if byte_eqb c LF then PNext PBefore else PInv
  | PVer v =>
      if hap_ver c then PNext (PVer (c :: v))
      else if hap_spht c then PNext (PVerSp v)
      else PInv
  | PVerSp v =>
      if negb (hap_lws c) then code_step v 0 0 c
      else if hap_spht c then PNext (PVerSp v)
      else PInv
  | PCode v code cnt => code_step v code cnt c
  | PCodeSp v code =>
      if negb (hap_lws c) then PNext (PReason v code [c])
      else if hap_spht c then PNext (PCodeSp v code)
      else eol v code [] c
  | PReason v code r =>
      if negb (hap_crlf c) then PNext (PReason v code (c :: r))
      else eol v code r c
  | PEnd v code r => if byte_eqb c LF then PLine v code r else PInv
  end.

Inductive pres := PDone (v : bytes) (code : nat) (reason rest : bytes) | PErr | PMore.

Fixpoint prun (st : pst) (x : bytes) : pres :=
  match x with
  | [] => PMore
  | c :: x' =>
      match pstep st c with
      | PNext st' => prun st' x'
      | PLine v code r => PDone (rev v) code (rev r) x'
      | PInv => PErr
      end
  end.

(** [h1_process_res_vsn], strict branch. *)
Definition res_vsn_ok (v : bytes) : bool :=
  match v with
  | [h; t1; t2; p; sl; d1; dot; d2] =>
      bytes_eqb [h; t1; t2; p; sl] (s2b "HTTP/") && hap_digit d1 && byte_eqb dot x2e && hap_digit d2
  | _ => false
  end.

(** ** The checks after the head *)

Definition s_ws_accept : bytes := s2b "sec-websocket-accept".

(** [H1_MF_CONN_UPG|H1_MF_UPG_WEBSOCKET] survive only on a 101. *)
Definition ws_accept_missing (code : nat) (s : ix) (fs : list field) : bool :=
  (code =? 101) && ix_upg s && ix_ws s && negb (existsb (fun f => ieq (fst f) s_ws_accept) fs).

(** REJ_FORB_PAYLOAD. *)
Definition forb_payload (code : nat) (s : ix) : bool :=
  ((code <? 200) || (code =? 204)) &&
  (ix_te s || match ix_clen s with Some n => negb (n =? 0)%N | None => false end).

Definition head_ok (code : nat) (v : bytes) (s : ix) (fs : list field) : bool :=
  res_vsn_ok v && (100 <=? code) && (code <=? 599)
  && negb (ix_te s && match ix_clen s with Some _ => true | None => false end)   (* REJ_CL_TE *)
  && negb (forb_payload code s)
  && negb (ix_teo s) && negb (ix_te s && negb (ix_chnk s))
  && negb (ws_accept_missing code s fs).

(** ** The whole response *)

(** [HRAccept v code fs body tr rest close]: [fs] are the fields HAProxy
    keeps (Connection cleaned, names with "_" dropped); [close] says the
    connection will not be reused.  Interim responses are skipped. *)
Inductive hresp :=
| HRAccept (v : bytes) (code : nat) (fs : list field) (body : bytes) (tr : list field) (rest : bytes) (close : bool)
| HRTunnel (code : nat) (fs : list field) (rest : bytes)
| HRErr
| HRMore.

Definition more (eof : bool) : hresp := if eof then HRErr else HRMore.

Fixpoint hap_resp_go (fuel : nat) (eof q11 : bool) (m x : bytes) : hresp :=
  match fuel with
  | 0 => HRMore
  | S f =>
      match prun PBefore x with
      | PErr => HRErr
      | PMore => more eof
      | PDone v code _ x1 =>
          match hap_headers false ix0r x1 with
          | HErr => HRErr
          | HMore => more eof
          | HDone s fs x2 =>
              let v11 := HapReq.ver11 v in
              let mt := HapReq.find_meth m in
              if negb (head_ok code v s fs) then HRErr
              else if (code <? 200) && negb (q11 && v11) then HRErr       (* HTTP_VIO_1XX_HTTP_1_0 *)
              else if (code =? 101) || (HapReq.is_connect mt && (code <? 300) && (200 <=? code)) then
                HRTunnel code fs x2
              else if code <? 200 then hap_resp_go f eof q11 m x2
              else
                let close0 := ix_clo s || negb (v11 || ix_kal s) || (ix_te s && negb v11) in
                if (code =? 204) || (code =? 304) || match mt with HapReq.MHead => true | _ => false end then
                  HRAccept v code fs [] [] x2 close0
                else if ix_te s then
                  match hap_chunked x2 with
                  | CDone b tr r => HRAccept v code fs b tr r close0
                  | CErr => HRErr
                  | CMore => more eof
                  end
                else match ix_clen s with
                     | Some n =>
                         let k := N.to_nat n in
                         if length x2 <? k then more eof
                         else HRAccept v code fs (firstn k x2) [] (skipn k x2) close0
                     | None => if eof then HRAccept v code fs x2 [] [] true else HRMore
                     end
          end
      end
  end.

Definition hap_resp (eof q11 : bool) (m x : bytes) : hresp := hap_resp_go (S (length x)) eof q11 m x.

(** ** Smoke tests *)

Definition crlf : bytes := [CR; LF].
Definition resp_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.

Definition get : bytes := s2b "GET".

Definition view (o : hresp) : option (nat * list field * bytes * bytes * bool) :=
  match o with HRAccept _ st fs b _ r c => Some (st, fs, b, r, c) | _ => None end.

Example hap_resp_smoke :
  view (hap_resp false true get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 2"] (s2b "hiX"))) =
    Some (200, [(s2b "Content-Length", s2b "2")], s2b "hi", s2b "X", false) /\
  view (hap_resp true true get (resp_of ["HTTP/1.0 200 OK"] (s2b "hi"))) =
    Some (200, [], s2b "hi", [], true) /\
  view (hap_resp false true get (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"]
          (s2b "1" ++ crlf ++ s2b "a" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "X"))) =
    Some (200, [(s2b "Transfer-Encoding", s2b "chunked")], s2b "a", s2b "X", false) /\
  view (hap_resp false true get (resp_of ["HTTP/1.1 100 Continue"; ""; "HTTP/1.1 204 No Content"] (s2b "X"))) =
    Some (204, [], [], s2b "X", false) /\
  hap_resp false true get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1"; "Transfer-Encoding: chunked"] []) = HRErr /\
  hap_resp false true get (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: gzip, chunked"] []) = HRErr /\
  hap_resp false true get (resp_of ["HTTP/1.1 20 OK"; "Content-Length: 0"] []) = HRErr /\
  hap_resp false true get (resp_of ["HTTP/1.0 100 Continue"; ""; "HTTP/1.0 200 OK"] []) = HRErr /\
  hap_resp false true get (resp_of ["http/1.1 200 OK"; "Content-Length: 0"] []) = HRErr /\
  view (hap_resp false true get (resp_of ["HTTP/1.1 200 OK"; "Host: a"; "Host: b"; "Content-Length: 0"] [])) =
    Some (200, [(s2b "Host", s2b "a"); (s2b "Host", s2b "b"); (s2b "Content-Length", s2b "0")], [], [], false).
Proof. vm_compute. repeat split. Qed.

(** ** Deviations and restrictions *)

Definition accepts_r (o : hresp) : Prop := match o with HRAccept _ _ _ _ _ _ _ => True | _ => False end.

(** An empty line before the status line is skipped ([H1_MSG_RPBEFORE]);
    RFC 9112 §2.2 allows that only before a request line. *)
Definition w_lead_crlf : bytes := crlf ++ resp_of ["HTTP/1.1 200 OK"; "Content-Length: 0"] [].
Theorem hap_resp_dev_lead_crlf : accepts_r (hap_resp false true get w_lead_crlf) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_lead_crlf r rest c.
Proof.
  split; [vm_compute; exact I|intros rp eof; apply NgxResp.no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate].
Qed.

(** A control byte in the reason phrase ([H1_MSG_RPREASON] stops only at
    CR or LF); reason-phrase admits HTAB, SP, VCHAR and obs-text only. *)
Definition w_reason_ctl : bytes := resp_of [String.append "HTTP/1.1 200 O" (String.String (Ascii.ascii_of_nat 1) "K"); "Content-Length: 0"] [].
Theorem hap_resp_dev_reason_ctl : accepts_r (hap_resp false true get w_reason_ctl) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_reason_ctl r rest c.
Proof.
  split; [vm_compute; exact I|intros rp eof; apply NgxResp.no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate].
Qed.

(** A major version other than 1: [h1_process_res_vsn] checks the shape
    only, and sets [H1_MF_VER_11] for "HTTP/2.0"; an RFC client reading
    HTTP/1.1 framing rejects it. *)
Definition w_v2 : bytes := resp_of ["HTTP/2.0 200 OK"; "Content-Length: 0"] [].
Theorem hap_resp_dev_v2 : accepts_r (hap_resp false true get w_v2) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_v2 r rest c.
Proof.
  split; [vm_compute; exact I|intros rp eof; apply NgxResp.no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate].
Qed.

(** A restriction: the strict client profile accepts the response and
    HAProxy refuses it. *)
Definition rfc_accepts (eof : bool) (m w : bytes) : Prop :=
  match spec_resp rstrict eof m w with RAccept _ _ _ => True | _ => False end.

Definition w_oor : bytes := resp_of ["HTTP/1.1 600 X"; "Content-Length: 0"] [].
Theorem hap_resp_lim_oor : hap_resp false true get w_oor = HRErr /\ rfc_accepts false get w_oor.
Proof. vm_compute. split; [reflexivity|exact I]. Qed.

Definition w_204_cl : bytes := resp_of ["HTTP/1.1 204 No Content"; "Content-Length: 1"] [].
Theorem hap_resp_lim_204_cl : hap_resp false true get w_204_cl = HRErr /\ rfc_accepts false get w_204_cl.
Proof. vm_compute. split; [reflexivity|exact I]. Qed.
