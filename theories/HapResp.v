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
    - [hap_resp_agree]: when HAProxy accepts a response and a client with
      any response profile reads a final response from the same bytes,
      both read the same status and content and stop at the same byte.
      On the way: [before_back] reads the status line back, [sl_exec]
      matches it with the RFC's, and [no_te_close] shows that a
      Transfer-Encoding HAProxy reads as chunked always ends in chunked
      in the RFC's list reading, so the client cannot read to the end of
      the connection instead;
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

(** ** The status line, read back

    What [prun] accepts: empty lines, then a version of [HTTP_IS_VER_TOKEN]
    bytes, SP/HTAB, digits, and a tail with no CR or LF that is empty or
    starts with SP/HTAB, then CRLF or LF. *)

Definition pk (k : pstep_res) (y : bytes) : pres :=
  match k with
  | PNext st' => prun st' y
  | PLine v c r => PDone (rev v) c (rev r) y
  | PInv => PErr
  end.

Lemma prun_cons st c y : prun st (c :: y) = pk (pstep st c) y.
Proof. reflexivity. Qed.

Definition dec (acc : nat) (u : bytes) : nat := fold_left (fun a b => a * 10 + (bnat b - 48)) u acc.

Definition sp_head (t : bytes) : Prop := match t with [] => True | b :: _ => hap_spht b = true end.

Lemma nlws_nocrlf b : hap_lws b = false -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma lws_crlf b : hap_lws b = true -> hap_spht b = false -> hap_crlf b = true.
Proof. destruct b; vm_compute; intros H1 H2; first [discriminate H1 | discriminate H2 | reflexivity]. Qed.
Lemma digit_nocrlf b : hap_digit b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma digit_nlws b : hap_digit b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma end_back v code r y v' code' r' x1 :
  prun (PEnd v code r) y = PDone v' code' r' x1 -> y = LF :: x1 /\ v' = rev v /\ code' = code.
Proof.
  destruct y as [|c y]; [discriminate|]. rewrite prun_cons. cbn [pstep].
  destruct (byte_eqb c LF) eqn:E; [|discriminate]. apply byte_eqb_eq in E. subst c.
  cbn [pk]. intros H. injection H as <- <- _ <-. auto.
Qed.

Lemma eol_back v code r c y v' code' r' x1 : hap_crlf c = true ->
  pk (eol v code r c) y = PDone v' code' r' x1 ->
  exists e, c :: y = e ++ x1 /\ eol_ok e /\ v' = rev v /\ code' = code.
Proof.
  intros Hc. unfold eol. destruct (byte_eqb c CR) eqn:E.
  - apply byte_eqb_eq in E. subst c. cbn [pk]. intros H. apply end_back in H as (-> & -> & ->).
    exists [CR; LF]. split; [reflexivity|split; [left; reflexivity|auto]].
  - cbn [pk]. intros H. injection H as <- <- _ <-.
    unfold hap_crlf in Hc. rewrite E in Hc. cbn [orb] in Hc. apply byte_eqb_eq in Hc. subst c.
    exists [LF]. split; [reflexivity|split; [right; reflexivity|auto]].
Qed.

Lemma reason_back v code y : forall r v' code' r' x1, prun (PReason v code r) y = PDone v' code' r' x1 ->
  exists t e, y = t ++ e ++ x1 /\ all nocrlf t /\ eol_ok e /\ v' = rev v /\ code' = code.
Proof.
  induction y as [|c y IH]; intros r v' code' r' x1 H; [discriminate|].
  rewrite prun_cons in H. cbn [pstep] in H.
  destruct (negb (hap_crlf c)) eqn:Ec.
  - cbn [pk] in H. destruct (IH _ _ _ _ _ H) as (t & e & -> & Ht & He & -> & ->).
    exists (c :: t), e. split; [reflexivity|split; [constructor; [exact Ec|exact Ht]|auto]].
  - apply negb_false_iff in Ec. destruct (eol_back _ _ _ _ _ _ _ _ _ Ec H) as (e & E & He & -> & ->).
    exists [], e. rewrite E. split; [reflexivity|split; [constructor|auto]].
Qed.

Lemma codesp_back v code y : forall v' code' r' x1, prun (PCodeSp v code) y = PDone v' code' r' x1 ->
  exists t e, y = t ++ e ++ x1 /\ all nocrlf t /\ eol_ok e /\ v' = rev v /\ code' = code.
Proof.
  induction y as [|c y IH]; intros v' code' r' x1 H; [discriminate|].
  rewrite prun_cons in H. cbn [pstep] in H.
  destruct (negb (hap_lws c)) eqn:El.
  - cbn [pk] in H. destruct (reason_back _ _ _ _ _ _ _ _ H) as (t & e & -> & Ht & He & -> & ->).
    apply negb_true_iff in El. exists (c :: t), e.
    split; [reflexivity|split; [constructor; [exact (nlws_nocrlf c El)|exact Ht]|auto]].
  - apply negb_false_iff in El. destruct (hap_spht c) eqn:Es.
    + cbn [pk] in H. destruct (IH _ _ _ _ H) as (t & e & -> & Ht & He & -> & ->).
      exists (c :: t), e. split; [reflexivity|split; [constructor; [exact (spht_nocrlf c Es)|exact Ht]|auto]].
    + destruct (eol_back _ _ _ _ _ _ _ _ _ (lws_crlf c El Es) H) as (e & E & He & -> & ->).
      exists [], e. rewrite E. split; [reflexivity|split; [constructor|auto]].
Qed.

Lemma code_nd v code cnt c y v' code' r' x1 : hap_digit c = false ->
  pk (code_step v code cnt c) y = PDone v' code' r' x1 ->
  exists t e, c :: y = t ++ e ++ x1 /\ all nocrlf t /\ sp_head t /\ eol_ok e /\ hap_lws c = true /\
    v' = rev v /\ code' = code.
Proof.
  intros Hd H. unfold code_step in H. rewrite Hd in H.
  destruct (negb (hap_lws c)) eqn:El; [discriminate|]. apply negb_false_iff in El.
  destruct (hap_spht c) eqn:Es.
  - destruct (cnt <? 3); [discriminate|]. cbn [pk] in H.
    destruct (codesp_back _ _ _ _ _ _ _ H) as (t & e & -> & Ht & He & -> & ->).
    exists (c :: t), e. split; [reflexivity|].
    split; [constructor; [exact (spht_nocrlf c Es)|exact Ht]|]. split; [exact Es|auto].
  - destruct (eol_back _ _ _ _ _ _ _ _ _ (lws_crlf c El Es) H) as (e & E & He & -> & ->).
    exists [], e. rewrite E. split; [reflexivity|split; [constructor|split; [exact I|auto]]].
Qed.

Lemma code_back v y : forall c code cnt v' code' r' x1,
  pk (code_step v code cnt c) y = PDone v' code' r' x1 ->
  exists ds t e, c :: y = ds ++ t ++ e ++ x1 /\ all hap_digit ds /\ all nocrlf t /\ sp_head t /\
    eol_ok e /\ (hap_lws c = false -> ds <> []) /\ v' = rev v /\ code' = dec code ds.
Proof.
  induction y as [|c' y IH]; intros c code cnt v' code' r' x1 H;
    (destruct (hap_digit c) eqn:Ed;
     [|destruct (code_nd _ _ _ _ _ _ _ _ _ Ed H) as (t & e & E & Ht & Hs & He & Hl & -> & ->);
       exists [], t, e; split; [exact E|split; [constructor|]];
       split; [exact Ht|split; [exact Hs|split; [exact He|split; [rewrite Hl; discriminate|auto]]]]]).
  - unfold code_step in H. rewrite Ed in H. destruct (3 <=? cnt); discriminate.
  - unfold code_step in H. rewrite Ed in H. destruct (3 <=? cnt); [discriminate|].
    cbn [pk] in H. rewrite prun_cons in H. cbn [pstep] in H.
    destruct (IH _ _ _ _ _ _ _ H) as (ds & t & e & E & Hd & Ht & Hs & He & _ & -> & ->).
    exists (c :: ds), t, e. split; [rewrite E; reflexivity|].
    split; [constructor; [exact Ed|exact Hd]|]. split; [exact Ht|split; [exact Hs|split; [exact He|]]].
    split; [discriminate|auto].
Qed.

Lemma versp_back v y : forall v' code' r' x1, prun (PVerSp v) y = PDone v' code' r' x1 ->
  exists w ds t e, y = w ++ ds ++ t ++ e ++ x1 /\ all hap_spht w /\ ds <> [] /\ all hap_digit ds /\
    all nocrlf t /\ sp_head t /\ eol_ok e /\ v' = rev v /\ code' = dec 0 ds.
Proof.
  induction y as [|c y IH]; intros v' code' r' x1 H; [discriminate|].
  rewrite prun_cons in H. cbn [pstep] in H.
  destruct (negb (hap_lws c)) eqn:El.
  - apply negb_true_iff in El.
    destruct (code_back _ _ _ _ _ _ _ _ _ H) as (ds & t & e & E & Hd & Ht & Hs & He & Hne & -> & ->).
    exists [], ds, t, e. rewrite E. split; [reflexivity|split; [constructor|]].
    split; [exact (Hne El)|auto 6].
  - destruct (hap_spht c) eqn:Es; [|discriminate]. cbn [pk] in H.
    destruct (IH _ _ _ _ H) as (w & ds & t & e & -> & Hw & Hne & Hd & Ht & Hs & He & -> & ->).
    exists (c :: w), ds, t, e. split; [reflexivity|split; [constructor; [exact Es|exact Hw]|auto 7]].
Qed.

Lemma ver_back y : forall v v' code' r' x1, prun (PVer v) y = PDone v' code' r' x1 ->
  exists vs w ds t e, y = vs ++ w ++ ds ++ t ++ e ++ x1 /\ all hap_ver vs /\ w <> [] /\ all hap_spht w /\
    ds <> [] /\ all hap_digit ds /\ all nocrlf t /\ sp_head t /\ eol_ok e /\
    v' = rev v ++ vs /\ code' = dec 0 ds.
Proof.
  induction y as [|c y IH]; intros v v' code' r' x1 H; [discriminate|].
  rewrite prun_cons in H. cbn [pstep] in H.
  destruct (hap_ver c) eqn:Ev.
  - cbn [pk] in H. destruct (IH _ _ _ _ _ H) as (vs & w & ds & t & e & -> & Hv & Hw & Hw' & Hne & Hd & Ht & Hs & He & -> & ->).
    exists (c :: vs), w, ds, t, e. split; [reflexivity|split; [constructor; [exact Ev|exact Hv]|]].
    do 7 (split; [assumption|]). split; [cbn [rev]; rewrite <- app_assoc; reflexivity|reflexivity].
  - destruct (hap_spht c) eqn:Es; [|discriminate]. cbn [pk] in H.
    destruct (versp_back _ _ _ _ _ _ H) as (w & ds & t & e & -> & Hw & Hne & Hd & Ht & Hs & He & -> & ->).
    exists [], (c :: w), ds, t, e. split; [reflexivity|split; [constructor|]].
    split; [discriminate|split; [constructor; [exact Es|exact Hw]|]].
    do 5 (split; [assumption|]). rewrite app_nil_r. auto.
Qed.

Lemma before_back n : forall y, length y < n -> forall v' code' r' x1, prun PBefore y = PDone v' code' r' x1 ->
  exists lead vs w ds t e, y = lead ++ vs ++ w ++ ds ++ t ++ e ++ x1 /\ Lead lead /\ vs <> [] /\
    all hap_ver vs /\ w <> [] /\ all hap_spht w /\ ds <> [] /\ all hap_digit ds /\ all nocrlf t /\
    sp_head t /\ eol_ok e /\ v' = vs /\ code' = dec 0 ds.
Proof.
  induction n as [|n IH]; intros y Hy v' code' r' x1 H; [lia|].
  destruct y as [|c y]; [discriminate|]. rewrite prun_cons in H. cbn [pstep] in H.
  destruct (hap_tok c) eqn:Et.
  - destruct (hap_ver c) eqn:Ev; [|discriminate]. cbn [pk] in H.
    destruct (ver_back _ _ _ _ _ _ H) as (vs & w & ds & t & e & -> & Hv & Hw & Hw' & Hne & Hd & Ht & Hs & He & -> & ->).
    exists [], (c :: vs), w, ds, t, e. split; [reflexivity|split; [constructor|]].
    split; [discriminate|split; [constructor; [exact Ev|exact Hv]|]]. auto 10.
  - destruct (byte_eqb c CR) eqn:Ec.
    + apply byte_eqb_eq in Ec. subst c. cbn [pk] in H.
      destruct y as [|c2 y]; [discriminate|]. rewrite prun_cons in H. cbn [pstep] in H.
      destruct (byte_eqb c2 LF) eqn:El; [|discriminate]. apply byte_eqb_eq in El. subst c2. cbn [pk] in H.
      destruct (IH y ltac:(simpl in Hy; lia) _ _ _ _ H) as (lead & vs & w & ds & t & e & -> & Hl & Hrest).
      exists ([CR; LF] ++ lead), vs, w, ds, t, e. split; [reflexivity|split; [constructor; [left; reflexivity|exact Hl]|exact Hrest]].
    + destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply byte_eqb_eq in El. subst c. cbn [pk] in H.
      destruct (IH y ltac:(simpl in Hy; lia) _ _ _ _ H) as (lead & vs & w & ds & t & e & -> & Hl & Hrest).
      exists ([LF] ++ lead), vs, w, ds, t, e. split; [reflexivity|split; [constructor; [right; reflexivity|exact Hl]|exact Hrest]].
Qed.

(** [statusline_exec] on a HAProxy line: the same version and code. *)
Lemma sl_exec rp vs w ds t ver st rs :
  vs <> [] -> all hap_ver vs -> w <> [] -> all hap_spht w -> ds <> [] -> all hap_digit ds -> sp_head t ->
  statusline_exec rp (vs ++ w ++ ds ++ t) = Some (ver, st, rs) ->
  ver = version_of vs /\ st = decimal_value ds /\ matches HTTP_version vs /\ matches status_code ds.
Proof.
  intros Hv0 Hv Hw0 Hw Hd0 Hd Ht H. unfold statusline_exec in H.
  destruct vs as [|bv vs']; [congruence|]. destruct w as [|bw w']; [congruence|].
  destruct ds as [|bd ds']; [congruence|].
  inversion Hv as [|? ? Hbv _]; inversion Hw as [|? ? Hbw _]; inversion Hd as [|? ? Hbd _]; subst.
  rewrite (span_stop is_lenient_ws) in H by (simpl; apply nlws_not, ver_nlws, Hbv).
  rewrite (span_app not_lws (bv :: vs')) in H by
    ((eapply all_impl; [exact ver_nlws|exact Hv]) || (simpl; apply lws_not, spht_lws, Hbw)).
  rewrite (span_app is_lenient_ws (bw :: w')) in H by
    ((eapply all_impl; [exact spht_lws|exact Hw]) || (simpl; apply nlws_not, digit_nlws, Hbd)).
  rewrite (span_app not_lws (bd :: ds')) in H by
    ((eapply all_impl; [exact digit_nlws|exact Hd]) ||
     (destruct t as [|bt t']; [exact I|simpl in Ht |- *; apply lws_not, spht_lws, Ht])).
  cbv beta iota zeta in H.
  destruct (matchb HTTP_version (bv :: vs')) eqn:M1; [|discriminate].
  destruct (matchb status_code (bd :: ds')) eqn:M2; [|discriminate].
  apply matchb_spec in M1, M2.
  match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
  injection H as <- <- _. auto.
Qed.

(** ** Transfer-Encoding: what HAProxy's flags say about the list

    When no field set [H1_MF_TE_OTHER], every element of the
    Transfer-Encoding list, as RFC 9110 §5.6.1 splits it, is "chunked" in
    some case: HAProxy's word splitter [fve] and the RFC's [split_list]
    agree on where the commas are. *)

Definition E (u : bytes) : list bytes := filter (fun w => negb (is_nil w)) (map trim (split_list u)).

Lemma list_elems_cons v vs : list_elems (v :: vs) = E v ++ list_elems vs.
Proof. unfold list_elems, E. simpl. rewrite map_app, filter_app. reflexivity. Qed.

Lemma cons_hd_ne b l : cons_hd b l <> [].
Proof. destruct l; discriminate. Qed.

Lemma split_ne q e x : split_list_aux q e x <> [].
Proof.
  destruct x as [|b x]; [discriminate|]. cbn [split_list_aux].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; try discriminate; apply cons_hd_ne.
Qed.

Lemma fve_split x : forall q e, (q = false -> e = false) ->
  split_list_aux q e x =
  let (w, r) := fve q e x in match r with [] => [w] | _ :: r' => w :: split_list_aux false false r' end.
Proof.
  induction x as [|b x IH]; intros q e Hqe; [destruct q, e; reflexivity|].
  destruct q, e; [| |specialize (Hqe eq_refl); discriminate|]; cbn [split_list_aux fve];
  repeat match goal with |- context [if byte_eqb b ?c then _ else _] => destruct (byte_eqb b c) eqn:? end;
  try (match goal with H1 : byte_eqb b ?c1 = true, H2 : byte_eqb b ?c2 = true |- _ =>
         apply byte_eqb_eq in H1; apply byte_eqb_eq in H2; subst; discriminate end);
  try reflexivity;
  rewrite IH by (intros H0; first [discriminate H0 | reflexivity]);
  destruct (fve _ _ x) as [w r]; destruct r; reflexivity.
Qed.

Lemma fve_app x : forall q e, fst (fve q e x) ++ snd (fve q e x) = x.
Proof.
  induction x as [|b x IH]; intros q e; [reflexivity|]. cbn [fve].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  cbn [cons1 fst snd app]; try rewrite IH; reflexivity.
Qed.

Lemma te_word_teo s u s1 : te_word s u = Some s1 -> ix_teo s = true -> ix_teo s1 = true.
Proof.
  unfold te_word. intros H Ht. destruct (is_nil u); [discriminate|].
  destruct (ieq u s_chunked); [destruct (ix_tec _)|destruct (ix_tec _)]; try discriminate;
    injection H as <-; first [exact Ht | reflexivity].
Qed.

Lemma te_word_chunked s u s1 : te_word s u = Some s1 -> ix_teo s1 = false -> lower u = s_chunked.
Proof.
  unfold te_word. intros H Ht. destruct (is_nil u); [discriminate|].
  destruct (ieq u s_chunked) eqn:Ei; [apply bytes_eqb_eq in Ei; exact Ei|].
  destruct (ix_tec _); [discriminate|]. injection H as <-. discriminate Ht.
Qed.

Lemma te_loop_teo f : forall s x s', te_loop f s x = Some s' -> ix_teo s = true -> ix_teo s' = true.
Proof.
  induction f as [|f IH]; intros s x s' H Ht; cbn [te_loop] in H; [injection H as <-; exact Ht|].
  destruct x as [|c x]; [injection H as <-; exact Ht|].
  destruct (hap_lws c); [exact (IH _ _ _ H Ht)|].
  destruct (fve false false (c :: x)) as [w r].
  destruct r as [|b [|b2 r]]; [| discriminate |];
    (destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; [|discriminate]);
    exact (IH _ _ _ H (te_word_teo _ _ _ Ew Ht)).
Qed.

Lemma lower_nil u : lower u = s_chunked -> u <> [].
Proof. intros H ->. discriminate H. Qed.

Lemma all_app_l (P : byte -> bool) u v : all P (u ++ v) -> all P u.
Proof. intros H. apply all_app in H. tauto. Qed.
Lemma all_app_r (P : byte -> bool) u v : all P (u ++ v) -> all P v.
Proof. intros H. apply all_app in H. tauto. Qed.

Lemma nocrlf_spht b : nocrlf b = true -> hap_lws b = true -> is_sp_htab b = true.
Proof. destruct b; vm_compute; intros H1 H2; first [discriminate H1 | discriminate H2 | reflexivity]. Qed.

(** HAProxy's trimmed word is the RFC's trimmed element. *)
Lemma trim_rtrim_lws c w : nocrlf c = true -> hap_lws c = false -> all nocrlf w ->
  trim (c :: w) = rtrim_lws (c :: w).
Proof.
  intros Hc Hl Hw. unfold trim, rtrim_lws, rtrim.
  replace (ltrim (c :: w)) with (c :: w) by
    (cbn [ltrim]; replace (is_sp_htab c) with false by (rewrite <- lws_spht by exact Hc; symmetry; exact Hl); reflexivity).
  rewrite lskip_ltrim; [reflexivity|]. unfold all. apply Forall_rev. constructor; [exact Hc|exact Hw].
Qed.

Lemma te_loop_elems f : forall s x s', te_loop f s x = Some s' -> ix_teo s' = false -> all nocrlf x ->
  length x < f -> Forall (fun u => lower u = s_chunked) (E x).
Proof.
  induction f as [|f IH]; intros s x s' H Ho Hx Hlen; [lia|].
  destruct x as [|c x]; [constructor|]. cbn [te_loop] in H.
  pose proof (Forall_inv Hx) as Hc. pose proof (Forall_inv_tail Hx) as Hx'. cbv beta in Hc.
  destruct (hap_lws c) eqn:El.
  - assert (Ee : E (c :: x) = E x).
    { unfold E, split_list. cbn [split_list_aux].
      replace (byte_eqb c COMMA) with false by (destruct c; vm_compute in Hc, El |- *; congruence).
      replace (byte_eqb c x22) with false by (destruct c; vm_compute in Hc, El |- *; congruence).
      destruct (split_list_aux false false x) as [|w0 l] eqn:Es; [exfalso; exact (split_ne _ _ _ Es)|].
      cbn [cons_hd map]. replace (trim (c :: w0)) with (trim w0); [reflexivity|].
      symmetry. exact (trim_lead [c] w0 (Forall_cons _ (nocrlf_spht c Hc El) (Forall_nil _))). }
    rewrite Ee. exact (IH _ _ _ H Ho Hx' ltac:(simpl in Hlen; lia)).
  - pose proof (fve_app (c :: x) false false) as Ea. pose proof (fve_split (c :: x) false false (fun _ => eq_refl)) as Es.
    destruct (fve false false (c :: x)) as [w r]. cbn [fst snd] in Ea.
    assert (Hw : all nocrlf w) by (rewrite <- Ea in Hx; exact (all_app_l _ _ _ Hx)).
    assert (Hr : all nocrlf r) by (rewrite <- Ea in Hx; exact (all_app_r _ _ _ Hx)).
    destruct r as [|b [|b2 r]]; [| discriminate |];
      (destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; [|discriminate]);
      (assert (Ho1 : ix_teo s1 = false) by (destruct (ix_teo s1) eqn:E1; [rewrite (te_loop_teo _ _ _ _ H E1) in Ho; discriminate|reflexivity]));
      pose proof (te_word_chunked _ _ _ Ew Ho1) as Hch;
      (destruct w as [|c0 w']; [exfalso; exact (lower_nil _ Hch eq_refl)|]);
      injection Ea as Ec0 Ea; subst c0;
      rewrite <- (trim_rtrim_lws c w' Hc El (all_app_l _ _ _ (eq_ind_r (fun z => all nocrlf z) Hx' Ea))) in Hch;
      assert (Hne : negb (is_nil (trim (c :: w'))) = true) by
        (destruct (trim (c :: w')); [discriminate Hch|reflexivity]);
      unfold E, split_list; rewrite Es; cbn [map filter]; rewrite Hne; constructor; [exact Hch| |exact Hch|].
    + constructor.
    + cbn [tl] in H. pose proof (Forall_inv_tail Hr) as Hr'.
      refine (IH _ _ _ H Ho Hr' _). rewrite <- Ea in Hlen. cbn [length] in Hlen. rewrite length_app in Hlen. cbn [length] in Hlen. cbn [length]; lia.
Qed.

Lemma te_parse_elems s v s' : te_parse s v = Some s' -> ix_teo s' = false -> all nocrlf v ->
  Forall (fun u => lower u = s_chunked) (E v).
Proof.
  unfold te_parse. destruct (is_nil v); [discriminate|]. intros H Ho Hv.
  exact (te_loop_elems _ _ _ _ H Ho Hv ltac:(lia)).
Qed.

Lemma index_teo tlr s f s1 o : index tlr s f = Some (s1, o) -> ix_teo s = true -> ix_teo s1 = true.
Proof.
  destruct f as [n v]. unfold index. intros H Ht.
  destruct (has_us n); [injection H as <- _; exact Ht|].
  destruct (ieq n s_transfer_encoding).
  { destruct (te_parse s v) as [s2|] eqn:E2; [|discriminate]. injection H as <- _.
    unfold te_parse in E2. destruct (is_nil v); [discriminate|]. exact (te_loop_teo _ _ _ _ E2 Ht). }
  destruct (ieq n s_content_length).
  { destruct (cl_parse (ix_clen s) v) as [[[cl w] []]|]; [injection H as <- _ | injection H as <- _ | discriminate]; exact Ht. }
  destruct (ieq n s_connection).
  { destruct (conn_parse (negb tlr) s v) as [s2 v2] eqn:Ec. unfold conn_parse in Ec. injection Ec as <- _.
    destruct (is_nil v2); injection H as <- _; exact Ht. }
  destruct (ieq n s_upgrade).
  { destruct (upg_parse (negb tlr) s v) as [s2 v2] eqn:Ec. unfold upg_parse in Ec. injection Ec as <- _.
    destruct (is_nil v2); injection H as <- _; exact Ht. }
  destruct (negb (ix_resp s) && ieq n s_host).
  { destruct (ix_host s); [destruct (ieq2 v b)|destruct (auth_forbidden v)]; try discriminate; injection H as <- _; exact Ht. }
  injection H as <- _. exact Ht.
Qed.

Lemma index_all_teo tlr fs : forall s s' out, index_all tlr s fs = Some (s', out) -> ix_teo s = true -> ix_teo s' = true.
Proof.
  induction fs as [|f fs IH]; intros s s' out H Ht; cbn [index_all] in H; [injection H as <- _; exact Ht|].
  destruct (index tlr s f) as [[s1 o]|] eqn:Ei; [|discriminate].
  destruct (index_all tlr s1 fs) as [[s2 o2]|] eqn:Ea; [|discriminate]. injection H as <- _.
  exact (IH _ _ _ Ea (index_teo _ _ _ _ _ Ei Ht)).
Qed.

Lemma field_values_cons nm n v fs :
  field_values nm ((n, v) :: fs) = if bytes_eqb (lower n) nm then v :: field_values nm fs else field_values nm fs.
Proof. unfold field_values. simpl. destruct (bytes_eqb (lower n) nm); reflexivity. Qed.

Lemma index_all_elems tlr fs : forall s s' out, index_all tlr s fs = Some (s', out) -> ix_teo s' = false ->
  Forall (fun f => all nocrlf (snd f)) fs ->
  Forall (fun u => lower u = s_chunked) (list_elems (field_values s_transfer_encoding fs)).
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out H Ho Hv; [constructor|].
  cbn [index_all] in H.
  destruct (index tlr s (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate].
  destruct (index_all tlr s1 fs) as [[s2 o2]|] eqn:Ea; [|discriminate]. injection H as <- _.
  assert (Ho1 : ix_teo s1 = false) by
    (destruct (ix_teo s1) eqn:E1; [rewrite (index_all_teo _ _ _ _ _ Ea E1) in Ho; discriminate|reflexivity]).
  pose proof (Forall_inv Hv) as Hv0. pose proof (Forall_inv_tail Hv) as Hvs. cbn [snd] in Hv0.
  rewrite field_values_cons. destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Eq.
  - rewrite list_elems_cons. apply Forall_app. split; [|exact (IH _ _ _ Ea Ho Hvs)].
    assert (Eq' : ieq n s_transfer_encoding = true) by exact Eq.
    unfold index in Ei. destruct (has_us n) eqn:Hu.
    { rewrite (HapReq.us_not_ieq n s_transfer_encoding Hu eq_refl) in Eq'. discriminate. }
    rewrite Eq' in Ei. destruct (te_parse s v) as [s3|] eqn:Et; [|discriminate]. injection Ei as <- _.
    exact (te_parse_elems _ _ _ Et Ho1 Hv0).
  - exact (IH _ _ _ Ea Ho Hvs).
Qed.

Lemma tchar_lower b : is_tchar (lower_byte b) = is_tchar b.
Proof. destruct b; reflexivity. Qed.

Lemma coding_chunked u : lower u = s_chunked -> coding_name u = s_chunked.
Proof.
  intros H. unfold coding_name.
  assert (Ht : Forall (fun b => is_tchar b = true) u).
  { assert (Hl : Forall (fun b => is_tchar b = true) (lower u)) by (rewrite H; repeat constructor).
    unfold lower in Hl. apply Forall_map in Hl. eapply Forall_impl; [|exact Hl].
    intros b Hb. rewrite <- tchar_lower. exact Hb. }
  rewrite <- (app_nil_r u). rewrite (span_app is_tchar u [] Ht I). exact H.
Qed.

Lemma last_chunked els : Forall (fun u => lower u = s_chunked) els -> els <> [] ->
  last (map coding_name els) [] = s_chunked.
Proof.
  induction els as [|a l IH]; intros H Hne; [congruence|].
  pose proof (Forall_inv H) as Ha. pose proof (Forall_inv_tail H) as Hl. cbv beta in Ha.
  destruct l as [|b l']; [exact (coding_chunked a Ha)|].
  change (last (map coding_name (b :: l')) [] = s_chunked). apply IH; [exact Hl|discriminate].
Qed.

(** No [TeClose] reading of a field section HAProxy accepted with chunked. *)
Lemma no_te_close p minor fs s s' out : index_all false s fs = Some (s', out) -> ix_teo s' = false ->
  Forall (fun f => all nocrlf (snd f)) fs -> ~ TeClose p minor fs.
Proof.
  intros Hi Ho Hv (_ & Hne & _ & Hlast & _). apply Hlast.
  exact (last_chunked _ (index_all_elems _ _ _ _ _ Hi Ho Hv) Hne).
Qed.

(** ** Framing agreement

    When HAProxy accepts a response and a client with any response profile
    reads a final response (status 200 or more) from the same bytes, both
    read the same status, the same content, and stop at the same byte. *)

Lemma is_head_find m : match HapReq.find_meth m with HapReq.MHead => true | _ => false end = bytes_eqb m s_HEAD.
Proof.
  unfold HapReq.find_meth.
  repeat match goal with |- context [if bytes_eqb m ?c then _ else _] =>
    let E := fresh in destruct (bytes_eqb m c) eqn:E; [apply bytes_eqb_eq in E; subst m; reflexivity|] end.
  destruct (bytes_eqb m s_HEAD) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst m. vm_compute in *. congruence.
Qed.

Lemma head_ok_teo code v s fs : head_ok code v s fs = true -> ix_teo s = false.
Proof.
  unfold head_ok. intros H. destruct (ix_teo s); [|reflexivity].
  cbn [negb] in H. rewrite andb_false_r in H. simpl in H. discriminate.
Qed.

Lemma dec_value ds : dec 0 ds = decimal_value ds.
Proof. reflexivity. Qed.

Theorem hap_resp_agree rp eof q11 m x v code fs b tr r c resp r' c' :
  hap_resp eof q11 m x = HRAccept v code fs b tr r c ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  rsp_status resp = code /\ rsp_body resp = b /\ r' = r.
Proof.
  intros H HR Hst.
  inversion HR as [x0 maj minor st rs fsR x1R body trR x' c0 c1 Hh Hmaj Hb Hc]; subst. cbn [rsp_status rsp_body] in *.
  inversion Hh as [x0 cl x1' ver st0 rs0 fs0' x0' Epl Hsl HF]; subst.
  unfold hap_resp in H. cbn [hap_resp_go] in H.
  destruct (prun PBefore x) as [v0 code0 rsn x1| |] eqn:Ep; [| discriminate | unfold more in H; destruct eof; discriminate].
  destruct (hap_headers false ix0r x1) as [s fs0 x2| |] eqn:Eh; [| discriminate | unfold more in H; destruct eof; discriminate].
  destruct (before_back (S (length x)) x (Nat.lt_succ_diag_r _) _ _ _ _ Ep)
    as (lead & vs & w & ds & t & e & Ex & Hl & Hvs0 & Hvs & Hw0 & Hw & Hds0 & Hds & Ht & Hts & He & -> & ->).
  (* the status line *)
  assert (Hline : all nocrlf (vs ++ w ++ ds ++ t)).
  { repeat (apply all_app; split); try exact Ht; (eapply all_impl; [|eassumption]);
      auto using ver_nocrlf, spht_nocrlf, digit_nocrlf. }
  destruct Hl as [|e0 l He0 Hl'].
  2:{ exfalso. subst x. rewrite <- app_assoc in Epl.
      destruct (pline_eol (rp_base rp) e0 (l ++ vs ++ w ++ ds ++ t ++ e ++ x1) He0) as [E1|E1]; rewrite E1 in Epl; [|discriminate].
      injection Epl as <- _. apply statusline_exec_complete in Hsl. compute in Hsl. discriminate. }
  subst x. cbn [app] in Epl.
  replace (vs ++ w ++ ds ++ t ++ e ++ x1) with ((vs ++ w ++ ds ++ t) ++ e ++ x1) in Epl by (rewrite <- !app_assoc; reflexivity).
  destruct (HapReq.pline_any _ _ _ _ _ Hline He _ _ Epl) as [-> ->].
  apply statusline_exec_complete in Hsl.
  destruct (sl_exec _ _ _ _ _ _ _ _ Hvs0 Hvs Hw0 Hw Hds0 Hds Hts Hsl) as (_ & Est & _ & _).
  rewrite <- dec_value in Est. subst st.
  (* the field section *)
  destruct (hap_fields_back false _ x1 ix0r [] s fs0 x2 Eh) as (fsH & out & HX & Hi & _).
  destruct (HapReq.hap_det (rp_base rp) false x1 fsH x2 HX None true _ _ HF) as (o & Ho & -> & ->).
  injection Ho as <-. cbn [app] in *.
  pose proof (HapReq.index_all_te false fsH ix0r s out Hi) as Ete. cbn [ix_te ix0r orb] in Ete.
  pose proof (HapReq.index_all_cl false fsH ix0r s out Hi) as Ecl. cbn [ix_clen ix0r] in Ecl.
  pose proof (HapReq.xfields_vals false _ _ _ HX) as Hvals.
  (* HAProxy's checks *)
  cbv zeta in H.
  destruct (head_ok (dec 0 ds) vs s fs0) eqn:Hok; [|discriminate]. cbn [negb] in H.
  pose proof (head_ok_teo _ _ _ _ Hok) as Hteo.
  destruct ((dec 0 ds <? 200) && negb (q11 && HapReq.ver11 vs)); [discriminate|].
  destruct ((dec 0 ds =? 101) || (HapReq.is_connect (HapReq.find_meth m) && (dec 0 ds <? 300) && (200 <=? dec 0 ds))) eqn:Etun;
    [discriminate|].
  replace (dec 0 ds <? 200) with false in H by (symmetry; apply Nat.ltb_ge; exact Hst).
  assert (Htun : tunnel m (dec 0 ds) = false).
  { unfold tunnel. rewrite <- HapReq.is_connect_find. revert Etun.
    destruct (HapReq.is_connect _), (dec 0 ds =? 101), (200 <=? dec 0 ds), (dec 0 ds <? 300); simpl; congruence. }
  assert (Hnb : no_body m (dec 0 ds) =
                (dec 0 ds =? 204) || (dec 0 ds =? 304) || match HapReq.find_meth m with HapReq.MHead => true | _ => false end).
  { unfold no_body. rewrite is_head_find.
    replace ((100 <=? dec 0 ds) && (dec 0 ds <? 200)) with false by
      (replace (dec 0 ds <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hst); rewrite andb_false_r; reflexivity).
    destruct (bytes_eqb m s_HEAD), (dec 0 ds =? 204), (dec 0 ds =? 304); reflexivity. }
  inversion Hb as [? Ht1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 Htc Heof | ? Ht1 Hnb1 Hte1 Hcl1 Heof | ? body1 tr1 x1' f1 Ht1 Hnb1 Hor Hbody]; subst.
  - congruence.
  - (* no content *)
    rewrite Hnb in Hnb1. rewrite Hnb1 in H. injection H as <- <- <- <- <- <- _. auto.
  - (* read to the end on the RFC side: HAProxy cannot have accepted *)
    exfalso. rewrite Hnb in Hnb1. rewrite Hnb1 in H. destruct (ix_te s) eqn:Ets.
    + exact (no_te_close _ _ _ _ _ _ Hi Hteo Hvals Htc).
    + destruct Htc as (Hte & _). destruct (field_values s_transfer_encoding fsH); [congruence|discriminate].
  - (* neither field *)
    rewrite Hnb in Hnb1. rewrite Hnb1 in H.
    assert (Ets : ix_te s = false) by (rewrite Ete, Hte1; reflexivity). rewrite Ets in H.
    destruct (ix_clen s) as [n|] eqn:En.
    + destruct Ecl as [[_ E]|(v1 & cl & w1 & Hcv & _ & _)]; [discriminate|]. rewrite Hcv in Hcl1. discriminate.
    + injection H as <- <- <- <- <- <- _. auto.
  - (* framed by the fields *)
    rewrite Hnb in Hnb1. rewrite Hnb1 in H. destruct (ix_te s) eqn:Ets.
    + destruct (hap_chunked x2) as [b1 tr2 r1| |] eqn:Ech; [|discriminate|unfold more in H; destruct eof; discriminate].
      injection H as <- <- <- <- <- <- _. apply hap_chunked_refines in Ech.
      inversion Hbody as [? ? ? ? Hte2 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte2 | ? Hte2 _]; subst.
      * destruct (hap_chunked_agree _ _ _ _ _ _ _ _ Ech Hch) as [-> ->]. auto.
      * rewrite Hte2 in Ete. discriminate.
      * rewrite Hte2 in Ete. discriminate.
    + assert (Hte : field_values s_transfer_encoding fsH = []) by
        (destruct (field_values s_transfer_encoding fsH); [reflexivity|discriminate]).
      destruct (ix_clen s) as [n|] eqn:En.
      * destruct Ecl as [[_ E]|(v1 & cl & w1 & Hcv & Hp & E)]; [discriminate|]. injection E as <-.
        destruct (length x2 <? N.to_nat n) eqn:Elen; [unfold more in H; destruct eof; discriminate|].
        injection H as <- <- <- <- <- <- _.
        assert (Hv1 : all nocrlf v1).
        { destruct (HapReq.field_values_in s_content_length fsH v1) as (f & Hf & <-); [rewrite Hcv; left; reflexivity|].
          rewrite Forall_forall in Hvals. apply Hvals, Hf. }
        destruct (HapReq.cl_value v1 n w1 Hp Hv1) as [Hne Hall].
        inversion Hbody as [? ? ? ? Hte2 | ? n' ? ? Hte2 Hcl2 _ Hdec _ Ex Hlen | ? Hte2 Hcl2]; subst.
        -- congruence.
        -- rewrite Hcv in Hdec. destruct (cl_elems [v1]) as [|e1 es] eqn:Ee; [congruence|].
           inversion Hdec as [|? ? He1 _]; inversion Hall as [|? ? He2 _]; subst.
           rewrite He2 in He1. rewrite He1. try rewrite <- Hlen. rewrite firstn_app_len, skipn_app_len. auto.
        -- rewrite Hcv in Hcl2. discriminate.
      * destruct Ecl as [[Hcv _]|(v1 & cl & w1 & _ & _ & E)]; [|discriminate].
        exfalso. destruct Hor as [Hor|Hor]; contradiction.
Qed.
