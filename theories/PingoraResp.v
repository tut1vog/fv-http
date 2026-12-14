(** * Pingora 0.9.1 as a reverse proxy: reading the upstream response

    [HttpSession::read_response] in pingora-core/src/protocols/http/v1/client.rs,
    on top of httparse 1.10.1 [Response::parse] with the configuration of
    [parse_resp_buffer]:

    - status line: [skip_empty_lines], "HTTP/1.0" or "HTTP/1.1", one SP,
      three digits, then SP and a reason phrase (HTAB, SP, VCHAR,
      obs-text up to CR LF or LF), or the line end directly;
      [ResponseHeader::build] refuses a code below 100;
    - fields: the request-side machine [hp_headers].  Pingora also turns on
      [allow_spaces_after_header_name_in_responses] and
      [allow_obsolete_multiline_headers_in_responses]; the model leaves
      them out, so it accepts a subset of what Pingora accepts (every
      witness below is accepted by the model, so by Pingora too);
    - [validate_response]: with Transfer-Encoding present, Content-Length
      is removed and not checked; otherwise it must parse
      ([content_length_parse_all], as for requests);
    - [init_body_reader]: 101 to an upgrade request is a tunnel, any other
      1xx is skipped, a 101 to a request that was not an upgrade gets no
      special treatment; 204, 304 and HEAD have no body; then chunked if
      the last Transfer-Encoding line ends in "chunked"
      ([is_chunked_encoding_from_headers]); then Content-Length; else to
      the end of the connection;
    - [respect_keepalive]: no reuse after a 101, a close-delimited body,
      bytes past the end of the body, or Transfer-Encoding in HTTP/1.0;
      otherwise the first Connection line ([is_buf_keepalive]), then the
      version.

    Results: smoke tests that match runs of the real client session
    (docs/pingora-profile.md), and deviations from every RFC client
    profile, each with a witness: [pg_resp_dev_te_comma] and
    [pg_resp_dev_te_param] (a chunked response read to the end of the
    connection), [pg_resp_dev_101] (a 101 to a plain request framed by
    Content-Length), [pg_resp_dev_connect] (a 2xx to CONNECT framed by
    Content-Length), [pg_resp_dev_lead_crlf] (an empty line before the
    status line), [pg_resp_dev_conn] (reuse despite "close" in a second
    Connection line).  A framing agreement theorem for responses, like
    [pg_req_agree] for requests, is not proved here. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete Response Client
  HapReqLine HapHeaders PingoraChunked PingoraReq.
From FvHttp Require NgxResp HapResp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Status line *)

Definition is_dig_b (b : byte) : bool := rngb 48 57 b.

Definition hp_code (x : bytes) : hres nat :=
  match x with
  | a :: b :: c :: y =>
      if is_dig_b a && is_dig_b b && is_dig_b c
      then HOk ((bnat a - 48) * 100 + (bnat b - 48) * 10 + (bnat c - 48)) y
      else HFail EOther
  | _ => if forallb is_dig_b x then HPart else HFail EOther
  end.

Definition reason_b (b : byte) : bool :=
  byte_eqb b HTAB || byte_eqb b SP || rngb 33 126 b || (128 <=? bnat b).

Fixpoint hp_reason (x : bytes) : hres unit :=
  match x with
  | [] => HPart
  | b :: x' =>
      if byte_eqb b CR then
        match x' with [] => HPart | c :: y => if byte_eqb c LF then HOk tt y else HFail EOther end
      else if byte_eqb b LF then HOk tt x'
      else if reason_b b then hp_reason x'
      else HFail EOther
  end.

Definition hp_after_code (x : bytes) : hres unit :=
  match x with
  | [] => HPart
  | b :: x' =>
      if byte_eqb b SP then hp_reason x'
      else if byte_eqb b CR then
        match x' with [] => HPart | c :: y => if byte_eqb c LF then HOk tt y else HFail EOther end
      else if byte_eqb b LF then HOk tt x'
      else HFail EOther
  end.

Definition hp_sp (x : bytes) : hres unit :=
  match x with [] => HPart | b :: x' => if byte_eqb b SP then HOk tt x' else HFail EVer end.

Definition hp_resp (x : bytes) : hres (bytes * nat * list field) :=
  hbind (hp_skip x) (fun _ x0 =>
  hbind (hp_version x0) (fun v x1 =>
  hbind (hp_sp x1) (fun _ x2 =>
  hbind (hp_code x2) (fun code x3 =>
  hbind (hp_after_code x3) (fun _ x4 =>
  hbind (hp_headers x4) (fun fs x5 => HOk (v, code, fs) x5)))))).

(** ** The whole response *)

(** [PRAccept code fs body rest reuse]: a final response; [PRTunnel]: a
    101 to an upgrade request, after which the bytes pass through. *)
Inductive presp :=
| PRAccept (code : nat) (fs : list field) (body rest : bytes) (reuse : bool)
| PRTunnel (code : nat) (fs : list field) (rest : bytes)
| PRReject
| PRMore.

Definition s_HEAD_ : bytes := s_HEAD.

(** [is_buf_keepalive] on the first Connection line: [conn_keepalive]. *)
Definition resp_reuse (v : bytes) (fs : list field) (rest : bytes) : bool :=
  is_nil rest &&
  negb (bytes_eqb v http10 && negb (is_nil_list (field_values s_transfer_encoding fs))) &&
  match match field_values s_connection fs with c :: _ => conn_keepalive c | [] => None end with
  | Some k => k
  | None => bytes_eqb v http11
  end.

(** [upg]: the request was an upgrade request (HTTP/1.1 with Upgrade). *)
Fixpoint pg_resp_go (fuel : nat) (eof upg : bool) (m x : bytes) : presp :=
  match fuel with
  | 0 => PRMore
  | S f =>
      match hp_resp x with
      | HPart => if eof then PRReject else PRMore
      | HFail _ => PRReject
      | HOk (v, code, fs) x2 =>
          let tes := field_values s_transfer_encoding fs in
          let cls := field_values s_content_length fs in
          let te := negb (is_nil_list tes) in
          let clr := if te then CLNone else cl_parse cls in
          if code <? 100 then PRReject
          else match clr with CLBad => PRReject | _ =>
          if (code =? 101) && upg then PRTunnel code fs x2
          else if (100 <=? code) && (code <? 200) && negb (code =? 101) then pg_resp_go f eof upg m x2
          else if (code =? 204) || (code =? 304) || bytes_eqb m s_HEAD_ then
            PRAccept code fs [] x2 (negb (code =? 101) && resp_reuse v fs x2)
          else if te_chunked tes then
            match pg_chunked x2 with
            | PDone b r => PRAccept code fs b r (negb (code =? 101) && resp_reuse v fs r)
            | PErr => PRReject
            | PMore => if eof then PRReject else PRMore
            end
          else match clr with
               | CLOk n =>
                   let k := N.to_nat n in
                   if length x2 <? k then (if eof then PRReject else PRMore)
                   else PRAccept code fs (firstn k x2) (skipn k x2)
                          (negb (code =? 101) && resp_reuse v fs (skipn k x2))
               | _ => if eof then PRAccept code fs x2 [] false else PRMore
               end
          end
      end
  end.

Definition pg_resp (eof upg : bool) (m x : bytes) : presp := pg_resp_go (S (length x)) eof upg m x.

(** ** Smoke tests: each line was also run through Pingora's client
    session (examples/fvresp.rs), with the same outcome. *)

Definition resp_of := HapResp.resp_of.
Definition get := HapResp.get.
Definition head : bytes := s2b "HEAD".

Definition rview (o : presp) : option (nat * bytes * bytes * bool) :=
  match o with PRAccept c _ b r k => Some (c, b, r, k) | _ => None end.

Example pg_resp_smoke :
  rview (pg_resp true false get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 2"] (s2b "hiX"))) =
    Some (200, s2b "hi", s2b "X", false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"]
          (s2b "1" ++ crlf ++ s2b "a" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "X"))) =
    Some (200, s2b "a", s2b "X", false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked, gzip"]
          (s2b "0" ++ crlf ++ crlf ++ s2b "X"))) =
    Some (200, s2b "0" ++ crlf ++ crlf ++ s2b "X", [], false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1"; "Transfer-Encoding: chunked"]
          (s2b "0" ++ crlf ++ crlf ++ s2b "X"))) =
    Some (200, [], s2b "X", false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 100 Continue"; ""; "HTTP/1.1 200 OK"; "Content-Length: 1"] (s2b "XY"))) =
    Some (200, s2b "X", s2b "Y", false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 204 No Content"; "Content-Length: 1"] (s2b "X"))) =
    Some (204, [], s2b "X", false) /\
  rview (pg_resp true false head (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 5"] (s2b "X"))) =
    Some (200, [], s2b "X", false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 200"; "Content-Length: 1"] (s2b "XY"))) =
    Some (200, s2b "X", s2b "Y", false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 200 OK"] (s2b "XY"))) =
    Some (200, s2b "XY", [], false) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.1 600 X"; "Content-Length: 0"] [])) =
    Some (600, [], [], true) /\
  rview (pg_resp true false get (resp_of ["HTTP/1.0 200 OK"; "Content-Length: 1"] (s2b "X"))) =
    Some (200, s2b "X", [], false) /\
  pg_resp true false get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1, 2"] (s2b "XY")) = PRReject /\
  pg_resp true false get (resp_of ["HTTP/1.1 000 X"; "Content-Length: 0"] []) = PRReject /\
  match pg_resp true true get (resp_of ["HTTP/1.1 101 Switching Protocols"; "Connection: upgrade"; "Upgrade: websocket"] (s2b "XY"))
  with PRTunnel 101 _ r => r = s2b "XY" | _ => False end.
Proof. vm_compute. repeat split. Qed.

(** ** Deviations *)

Lemma spec_resp_accept rp eof m x r rest c :
  spec_resp rp eof m x = RAccept r rest c -> Resp rp eof m x r rest c.
Proof.
  unfold spec_resp. destruct (resp_exec rp eof (S (length x)) m x) as [[r0 c0] rest0| | |] eqn:E; try discriminate; [|destruct eof; discriminate..].
  intros H. injection H as <- <- <-. exact (resp_exec_sound rp _ _ _ _ _ _ _ E).
Qed.

Definition accepts_p (o : presp) : Prop := match o with PRAccept _ _ _ _ _ => True | _ => False end.

(** Every RFC client reading [w] stops at the same byte as the strict
    one. *)
Lemma rest_of_strict eof m w r0 rest0 c0 :
  spec_resp rstrict eof m w = RAccept r0 rest0 c0 ->
  forall rp r rest c, Resp rp eof m w r rest c -> rest = rest0.
Proof.
  intros E rp r rest c H. apply spec_resp_accept in E.
  exact (proj2 (resp_unique _ _ _ _ _ _ _ _ _ _ _ H E)).
Qed.

Lemma rest_of_lenient eof m w r0 rest0 c0 :
  spec_resp rlenient eof m w = RAccept r0 rest0 c0 ->
  forall rp r rest c, Resp rp eof m w r rest c -> rest = rest0.
Proof.
  intros E rp r rest c H. apply spec_resp_accept in E.
  exact (proj2 (resp_unique _ _ _ _ _ _ _ _ _ _ _ H E)).
Qed.

(** An empty element after "chunked" ("chunked,"): recipients MUST ignore
    empty list elements (RFC 9110 §5.6.1), so chunked is the final coding
    and the response is chunked; Pingora takes the text after the last
    comma, which is empty, and reads to the end of the connection. *)
Definition w_te_comma : bytes :=
  resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked,"] (s2b "0" ++ crlf ++ crlf ++ s2b "X").
Theorem pg_resp_dev_te_comma :
  rview (pg_resp true false get w_te_comma) = Some (200, s2b "0" ++ crlf ++ crlf ++ s2b "X", [], false) /\
  (exists r c, Resp rstrict true get w_te_comma r (s2b "X") c) /\
  (forall rp r rest c, Resp rp true get w_te_comma r rest c -> rest = s2b "X").
Proof.
  assert (E : exists r c, spec_resp rstrict true get w_te_comma = RAccept r (s2b "X") c)
    by (do 2 eexists; vm_compute; reflexivity).
  destruct E as (r & c & E).
  split; [vm_compute; reflexivity|split; [exists r, c; exact (spec_resp_accept _ _ _ _ _ _ _ E)|]].
  exact (rest_of_strict _ _ _ _ _ _ E).
Qed.

(** A parameter on chunked ("chunked;a=b"): a client that allows it reads
    chunked, a strict one refuses the response; Pingora reads to the end
    of the connection. *)
Definition w_te_param : bytes :=
  resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked;a=b"] (s2b "0" ++ crlf ++ crlf ++ s2b "X").
Theorem pg_resp_dev_te_param :
  rview (pg_resp true false get w_te_param) = Some (200, s2b "0" ++ crlf ++ crlf ++ s2b "X", [], false) /\
  (exists r c, Resp rlenient true get w_te_param r (s2b "X") c) /\
  (forall rp r rest c, Resp rp true get w_te_param r rest c -> rest = s2b "X").
Proof.
  assert (E : exists r c, spec_resp rlenient true get w_te_param = RAccept r (s2b "X") c)
    by (do 2 eexists; vm_compute; reflexivity).
  destruct E as (r & c & E).
  split; [vm_compute; reflexivity|split; [exists r, c; exact (spec_resp_accept _ _ _ _ _ _ _ E)|]].
  exact (rest_of_lenient _ _ _ _ _ _ E).
Qed.

(** A 101 to a request that was not an upgrade: RFC 9112 §6.3 item 2 ends
    the HTTP/1.1 message at the header section, whatever it says;
    Pingora frames it by its Content-Length. *)
Definition w_101 : bytes :=
  resp_of ["HTTP/1.1 101 Switching Protocols"; "Content-Length: 1"] (s2b "XY").
Theorem pg_resp_dev_101 :
  rview (pg_resp true false get w_101) = Some (101, s2b "X", s2b "Y", false) /\
  (exists r c, Resp rstrict true get w_101 r (s2b "XY") c) /\
  (forall rp r rest c, Resp rp true get w_101 r rest c -> rest = s2b "XY").
Proof.
  assert (E : exists r c, spec_resp rstrict true get w_101 = RAccept r (s2b "XY") c)
    by (do 2 eexists; vm_compute; reflexivity).
  destruct E as (r & c & E).
  split; [vm_compute; reflexivity|split; [exists r, c; exact (spec_resp_accept _ _ _ _ _ _ _ E)|]].
  exact (rest_of_strict _ _ _ _ _ _ E).
Qed.

(** A 2xx to CONNECT (RFC 9110 §9.3.6: the tunnel starts after the
    header section): the client session frames it by Content-Length.
    Reached only with [allow_connect_method_proxying]. *)
Definition w_connect_200 : bytes := resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1"] (s2b "XY").
Theorem pg_resp_dev_connect :
  rview (pg_resp true false s_CONNECT w_connect_200) = Some (200, s2b "X", s2b "Y", false) /\
  (exists r c, Resp rstrict true s_CONNECT w_connect_200 r (s2b "XY") c) /\
  (forall rp r rest c, Resp rp true s_CONNECT w_connect_200 r rest c -> rest = s2b "XY").
Proof.
  assert (E : exists r c, spec_resp rstrict true s_CONNECT w_connect_200 = RAccept r (s2b "XY") c)
    by (do 2 eexists; vm_compute; reflexivity).
  destruct E as (r & c & E).
  split; [vm_compute; reflexivity|split; [exists r, c; exact (spec_resp_accept _ _ _ _ _ _ _ E)|]].
  exact (rest_of_strict _ _ _ _ _ _ E).
Qed.

(** An empty line before the status line ([skip_empty_lines]); RFC 9112
    §2.2 allows that only before a request line. *)
Definition w_lead_crlf : bytes := crlf ++ resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1"] (s2b "X").
Theorem pg_resp_dev_lead_crlf : accepts_p (pg_resp true false get w_lead_crlf) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_lead_crlf r rest c.
Proof.
  split; [vm_compute; exact I|intros rp eof; apply NgxResp.no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate].
Qed.

(** Reuse: only the first Connection line is read, so "Connection: foo"
    then "Connection: close" leaves the upstream connection in the pool;
    every RFC client must close it (RFC 9112 §9.3, §9.6). *)
Definition w_conn2 : bytes :=
  resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1"; "Connection: foo"; "Connection: close"] (s2b "X").
Theorem pg_resp_dev_conn :
  rview (pg_resp true false get w_conn2) = Some (200, s2b "X", [], true) /\
  (exists r rest c, Resp rstrict true get w_conn2 r rest c) /\
  (forall rp eof r rest c, Resp rp eof get w_conn2 r rest c -> c = CClose).
Proof.
  split; [vm_compute; reflexivity|split].
  - assert (E : exists r rest c, spec_resp rstrict true get w_conn2 = RAccept r rest c)
      by (do 3 eexists; vm_compute; reflexivity).
    destruct E as (r & rest & c & E). exists r, rest, c. exact (spec_resp_accept _ _ _ _ _ _ _ E).
  - intros rp eof r rest c H.
    pose proof (Resp_mono rp rlenient (rprofile_le_lenient rp) _ _ _ _ _ _ H) as H'.
    destruct (spec_resp_complete _ _ _ _ _ _ _ H') as (r' & c' & E & Hs).
    inversion H as [x0 maj minor st rs fs x1 body tr x' c0 c1 _ _ Hb Hc]; subst.
    destruct Hs as (_ & Hst & _ & Hf & _). cbn [rsp_status rsp_fields] in Hst, Hf.
    assert (Hp : persistent minor fs = false /\ st = 200).
    { rewrite (persistent_sim _ _ _ Hf).
      destruct eof; vm_compute in E; injection E as <- _ _; vm_compute in Hst; split; auto; vm_compute; reflexivity. }
    destruct Hp as (Hp & ->).
    inversion Hb; subst;
      try (match goal with Ht : tunnel _ _ = true |- _ => vm_compute in Ht; discriminate Ht end);
      lazymatch type of Hc with conn_ok (if ?f then _ else _) _ _ _ => destruct f | _ => idtac end;
      cbn [conn_ok] in Hc;
      first [exact Hc | destruct Hc as [->|(_ & Hk)]; [reflexivity|congruence]].
Qed.
