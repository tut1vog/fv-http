(** * llhttp 9.5.0 as the HTTP client of Node.js 26.15.0: the response direction

    [http.request] reads responses with the same llhttp, initialized as
    [HTTP_RESPONSE] ([lib/_http_client.js], [tickOnSocket]:
    [parser.initialize(HTTPParser.RESPONSE, ...)]) and, as for the server,
    without lenient flags unless [insecureHTTPParser] is given.  The field
    machine, the per-field flags and the chunked decoder are those of
    [Llhttp.v] with [lx_resp] set; the two places where http.ts reads the
    parser type inside them are modelled there ([forbidAfterChunkedInRequest]
    at T:733 and T:760).  This file adds:
    - the status line (T:276-292, T:336-432);
    - the framing decisions after the header section: [llhttp__before_headers_complete]
      (N:11), the value the JavaScript callback returns
      ([parserOnIncomingClient], lib/internal/http/client.js:908-1011: 2 for
      an upgrade or a CONNECT request, 1 for 1xx, HEAD and 304, else 0;
      llhttp sets [F_SKIPBODY] for 1 and 2, and [upgrade] for 2, T:1185),
      [llhttp__after_headers_complete] (N:36) and [llhttp_message_needs_eof]
      (N:127);
    - an exchange: 1xx responses other than 101 restart the parser
      (client.js:940 returns 1 and clears [req.res]), the next response
      follows.

    Paths: T = src/llhttp/http.ts, N = src/native/http.c at llhttp v9.5.0;
    client.js = lib/internal/http/client.js at node v26.15.0.

    Results:
    - [node_resp_agree]: when llhttp accepts a response and any RFC
      response profile accepts the same bytes, both read the same version,
      status code, reason phrase (up to surrounding whitespace), field
      section, content and trailers, and the next byte is the same, given
      two conditions: the request was not CONNECT unless the status is 2xx,
      and every Transfer-Encoding value is a plain list of tokens
      ([TePlain]).  Each condition is needed: [node_dev_connect_407],
      [node_dev_te_param], [node_dev_te_trailing_comma] are accepted by both
      sides with different content;
    - [node_exchange_agree]: the same for a run of interim responses and
      the final one, when the request offered Upgrade or no response is 101
      ([node_dev_unexpected_101]);
    - accept-versus-reject witnesses: RTSP/ICE versions
      ([node_dev_rtsp]), a 100 with [Connection: close] before the final
      response ([node_dev_interim_close]). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete Main Deviation Response
  HapReqLine HapHeaders Llhttp LlhttpHeaders LlhttpReq.
From FvHttp Require HapReq CurlRespFull.
Import ListNotations.

(** ** The status line (T:276-292, T:336-432) *)

Inductive sres := SDone (proto : bytes) (maj mn st : nat) (reason rest : bytes) | SErr | SMore.

(** [start] skips CR and LF before a message (T:276). *)
Fixpoint skip_crlf (x : bytes) : bytes :=
  match x with
  | c :: x' => if crlfb c then skip_crlf x' else x
  | [] => []
  end.

Inductive m3 := M3Ok (p rest : bytes) | M3More | M3Err.

(** [res_after_start] (T:343): "HTTP", "RTSP" or "ICE"; a prefix of one
    waits, anything else is [HPE_INVALID_CONSTANT]. *)
Definition proto3 (x : bytes) : m3 :=
  if is_prefix s_HTTP x then M3Ok s_HTTP (skipn 4 x)
  else if is_prefix s_RTSP x then M3Ok s_RTSP (skipn 4 x)
  else if is_prefix s_ICE x then M3Ok s_ICE (skipn 3 x)
  else if is_prefix x s_HTTP || is_prefix x s_RTSP || is_prefix x s_ICE then M3More
  else M3Err.

Definition sl_byte (P : byte -> bool) (x : bytes) (k : byte -> bytes -> sres) : sres :=
  match x with [] => SMore | c :: x' => if P c then k c x' else SErr end.

(** [res_line_almost_done] (T:426): LF after CR, without [OPTIONAL_LF_AFTER_CR]. *)
Definition sl_lf (k : bytes -> sres) (x : bytes) : sres :=
  match x with [] => SMore | c :: x' => if byte_eqb c LF then k x' else SErr end.

(** [res_status] (T:413): any byte up to CR; LF alone is
    [HPE_CR_EXPECTED] without [OPTIONAL_CR_BEFORE_LF]. *)
Fixpoint sl_reason (p : bytes) (maj mn st : nat) (r : bytes) (x : bytes) : sres :=
  match x with
  | [] => SMore
  | c :: x' =>
      if byte_eqb c CR then sl_lf (SDone p maj mn st (rev r)) x'
      else if byte_eqb c LF then SErr
      else sl_reason p maj mn st (c :: r) x'
  end.

Definition ll_status (x : bytes) : sres :=
  match proto3 (skip_crlf x) with
  | M3More => SMore
  | M3Err => SErr
  | M3Ok p x1 =>
      sl_byte (fun c => byte_eqb c x2f) x1 (fun _ x2 =>                     (* res_after_protocol *)
      sl_byte is_digit x2 (fun d1 x3 =>                                     (* res_http_major *)
      sl_byte (fun c => byte_eqb c x2e) x3 (fun _ x4 =>                     (* res_http_dot *)
      sl_byte (fun c => is_digit c && version_ok (dval d1) (dval c)) x4 (fun d2 x5 =>  (* res_http_minor, checkVersion *)
      sl_byte (fun c => byte_eqb c SP) x5 (fun _ x6 =>                      (* res_after_version *)
      sl_byte is_digit x6 (fun a x7 =>                                      (* res_status_code_digit_1..3 *)
      sl_byte is_digit x7 (fun b x8 =>
      sl_byte is_digit x8 (fun c x9 =>
      let st := 100 * dval a + 10 * dval b + dval c in
      sl_byte (fun e => byte_eqb e SP || byte_eqb e CR) x9 (fun e x10 =>   (* res_status_code_otherwise *)
        if byte_eqb e SP then sl_reason p (dval d1) (dval d2) st [] x10
        else sl_lf (SDone p (dval d1) (dval d2) st []) x10)))))))))
  end.

(** ** One response *)

Inductive rres :=
| RAcc (p : bytes) (maj mn st : nat) (reason : bytes) (fs : list field) (s : lx)
       (body : bytes) (tr : list field) (rest : bytes) (e : mend)
| RErr
| RMore.

Definition lx0r : lx := mkLx None false false false false false false true.

Definition is_1xx (st : nat) : bool := (100 <=? st) && (st <? 200).

(** [llhttp_should_keep_alive] (N:153); [llhttp_message_needs_eof] is 0
    on every path that uses it here (no content, a 1xx/204/304 status,
    [F_SKIPBODY], chunked or Content-Length). *)
Definition rfin (s : lx) (maj mn : nat) : mend :=
  if (if (0 <? maj) && (0 <? mn) then negb (lx_clo s) else lx_kal s) then MKeep else MClose.

(** [m] is the method of the request.  Content read until the server
    closes the connection is all of the rest of [x]. *)
Definition ll_resp (m x : bytes) : rres :=
  match ll_status x with
  | SErr => RErr
  | SMore => RMore
  | SDone p maj mn st rs x1 =>
      match ll_headers lx0r x1 with
      | HErr => RErr
      | HMore => RMore
      | HDone s fs x2 =>
          let connect := bytes_eqb m s_CONNECT in
          (* N:14: an upgrade needs Upgrade, Connection: upgrade and 101;
             the method of a response parser is never CONNECT *)
          let upg := lx_upg s && lx_cupg s && (st =? 101) in
          (* client.js:930-1011 *)
          let cb := if upg || connect then 2
                    else if is_1xx st || bytes_eqb m s_HEAD || (st =? 304) then 1 else 0 in
          (* N:42-47: [upgrade] with [F_SKIPBODY], or 101 *)
          if (cb =? 2) || (st =? 101) then RAcc p maj mn st rs fs s [] [] x2 MUpgrade
          (* N:50-66 *)
          else if (0 <? cb) || existsb (Nat.eqb st) [100; 102; 103; 204; 304] then
            RAcc p maj mn st rs fs s [] [] x2 (rfin s maj mn)
          else if lx_chunked s then
            match ll_chunked s x2 with
            | CDone s' b tr r => RAcc p maj mn st rs fs s' b tr r (rfin s' maj mn)
            | CErr => RErr
            | CMore => RMore
            end
          (* N:73-91: Transfer-Encoding without final chunked: until EOF *)
          else if lx_te s then RAcc p maj mn st rs fs s x2 [] [] MClose
          else match lx_cl s with
               | None => RAcc p maj mn st rs fs s x2 [] [] MClose     (* N:95: needs_eof *)
               | Some k =>
                   if (k =? 0)%N then RAcc p maj mn st rs fs s [] [] x2 (rfin s maj mn)
                   else if length x2 <? N.to_nat k then RMore
                   else RAcc p maj mn st rs fs s (firstn (N.to_nat k) x2) [] (skipn (N.to_nat k) x2) (rfin s maj mn)
               end
      end
  end.

(** ** An exchange: interim responses, then the final one *)

Definition rmsg := (nat * nat * nat * bytes * list field * bytes * list field)%type.

Inductive xres := XAcc (ms : list rmsg) (rest : bytes) (e : mend) | XErr | XMore.

(** After a 1xx other than 101 llhttp completes the message and either
    restarts or, when [llhttp_should_keep_alive] is 0, goes to [closed],
    where any byte but CR and LF is [HPE_CLOSED_CONNECTION] (T:1158) and
    no final response can come. *)
Fixpoint ll_exchange (fuel : nat) (m x : bytes) : xres :=
  match fuel with
  | 0 => XMore
  | S f =>
      match ll_resp m x with
      | RErr => XErr
      | RMore => XMore
      | RAcc _ maj mn st rs fs _ b tr r e =>
          let msg := (maj, mn, st, rs, fs, b, tr) in
          if is_1xx st then
            match e with
            | MKeep => match ll_exchange f m r with
                       | XAcc ms r' e' => XAcc (msg :: ms) r' e'
                       | o => o
                       end
            | MClose => XErr
            | MUpgrade => XAcc [msg] r MUpgrade
            end
          else XAcc [msg] r e
      end
  end.

Definition ll_resps (m x : bytes) : xres := ll_exchange (S (length x)) m x.

(** ** Smoke tests *)

Import String.StringSyntax.
Local Open Scope string_scope.

Definition resp_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.

Definition s_GET : bytes := s2b "GET".

Example llr_smoke_cl :
  match ll_resp s_GET (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 3"] (s2b "abcX")) with
  | RAcc p maj mn st rs _ _ b _ r e => p = s_HTTP /\ (maj, mn, st) = (1, 1, 200) /\ rs = s2b "OK" /\
                                      b = s2b "abc" /\ r = s2b "X" /\ e = MKeep
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Example llr_smoke_chunked :
  match ll_resp s_GET (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"]
                         (s2b "3" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "X")) with
  | RAcc _ _ _ _ _ _ _ b _ r _ => b = s2b "abc" /\ r = s2b "X"
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example llr_smoke_eof :
  match ll_resp s_GET (resp_of ["HTTP/1.0 200 OK"] (s2b "abc")) with
  | RAcc _ _ _ _ _ _ _ b _ r e => b = s2b "abc" /\ r = [] /\ e = MClose
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example llr_smoke_head :
  match ll_resp s_HEAD (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 3"] (s2b "X")) with
  | RAcc _ _ _ _ _ _ _ b _ r _ => b = [] /\ r = s2b "X"
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example llr_smoke_te_after_chunked :
  (* "chunked, gzip" is an error in a request, read until EOF in a response *)
  match ll_resp s_GET (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked, gzip"] (s2b "abc")) with
  | RAcc _ _ _ _ _ _ _ b _ r e => b = s2b "abc" /\ r = [] /\ e = MClose
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example llr_smoke_reason_empty :
  match ll_resp s_GET (s2b "HTTP/1.1 204" ++ crlf ++ crlf) with
  | RAcc _ _ _ st rs _ _ _ _ r _ => st = 204 /\ rs = [] /\ r = []
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example llr_smoke_exchange :
  match ll_resps s_GET (resp_of ["HTTP/1.1 100 Continue"] [] ++ resp_of ["HTTP/1.1 103 Early Hints"; "Link: </a>"] [] ++
                        resp_of ["HTTP/1.1 200 OK"; "Content-Length: 2"] (s2b "hi")) with
  | XAcc ms r _ => map (fun '(_, _, st, _, _, b, _) => (st, b)) ms = [(100, []); (103, []); (200, s2b "hi")] /\ r = []
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

(** ** The response profile

    The decision points of [node_profile] read the field section and the
    framing of a response as they read a request's ([ll_headers] and
    [ll_chunked] are shared); the status line is read strictly (one SP
    after the version, three digits, then SP or CR).  What llhttp does
    beyond this profile is in the witnesses below. *)
Definition node_rprofile : RProfile := mkRProfile node_profile false.

(** ** Witnesses *)

Definition s_CONNECT_r : bytes := s2b "CONNECT".

(** Transfer-Encoding "chunked;q=1": after "chunked" llhttp sees ';' and
    goes to the token state (T:761), so the content runs to EOF; a profile
    that takes parameters on chunked ([chunked_params]) reads it chunked. *)
Definition x_te_param : bytes := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked;q=1"] (s2b "0" ++ crlf ++ crlf).

Example node_dev_te_param :
  match resp_exec rlenient true (S (length x_te_param)) s_GET x_te_param with
  | Ok (r, _) x' => rsp_body r = [] /\ x' = []
  | _ => False
  end /\
  match ll_resp s_GET x_te_param with
  | RAcc _ _ _ _ _ _ _ b _ r _ => b = s2b "0" ++ crlf ++ crlf /\ r = []
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

(** "chunked,": in a response the comma after "chunked" sends llhttp back
    to [header_value_te_chunked] (T:760), which ends in the token state;
    the RFC list drops the empty element and ends in "chunked". *)
Definition x_te_comma : bytes := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked,"] (s2b "0" ++ crlf ++ crlf).

Example node_dev_te_trailing_comma :
  match resp_exec node_rprofile true (S (length x_te_comma)) s_GET x_te_comma with
  | Ok (r, _) x' => rsp_body r = [] /\ x' = []
  | _ => False
  end /\
  match ll_resp s_GET x_te_comma with
  | RAcc _ _ _ _ _ _ _ b _ r _ => b = s2b "0" ++ crlf ++ crlf /\ r = []
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

(** A 407 to CONNECT: Node.js returns 2 for every response to CONNECT
    (client.js:934), so llhttp stops after the header section and hands the
    content to the [connect] event as tunnel bytes; RFC 9110 §9.3.6 makes
    only a 2xx a tunnel. *)
Definition x_connect_407 : bytes := resp_of ["HTTP/1.1 407 Proxy Authentication Required"; "Content-Length: 2"] (s2b "hiX").

Example node_dev_connect_407 :
  match resp_exec node_rprofile false (S (length x_connect_407)) s_CONNECT_r x_connect_407 with
  | Ok (r, c) x' => rsp_body r = s2b "hi" /\ x' = s2b "X" /\ c = CKeep
  | _ => False
  end /\
  match ll_resp s_CONNECT_r x_connect_407 with
  | RAcc _ _ _ _ _ _ _ b _ r e => b = [] /\ r = s2b "hiX" /\ e = MUpgrade
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

(** A 101 to a request without Upgrade: the RFC reading ignores it as an
    unexpected 1xx and reads the final response; llhttp stops at any 101
    (N:45). *)
Definition x_101 : bytes := resp_of ["HTTP/1.1 101 Switching Protocols"] [] ++ resp_of ["HTTP/1.1 200 OK"; "Content-Length: 0"] [].

Example node_dev_unexpected_101 :
  match spec_exchange node_rprofile false false s_GET x_101 with
  | Ok (rs, _) x' => map rsp_status rs = [101; 200] /\ x' = []
  | _ => False
  end /\
  match ll_resps s_GET x_101 with
  | XAcc ms r e => length ms = 1 /\ r = resp_of ["HTTP/1.1 200 OK"; "Content-Length: 0"] [] /\ e = MUpgrade
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

(** An RTSP or ICE status line (T:343): no RFC profile reads it. *)
Definition x_rtsp : bytes := resp_of ["RTSP/1.0 200 OK"; "Content-Length: 0"] [].

Example node_dev_rtsp :
  spec_resp rlenient true s_GET x_rtsp = RReject /\
  match ll_resp s_GET x_rtsp with RAcc p _ _ st _ _ _ _ _ _ _ => p = s_RTSP /\ st = 200 | _ => False end.
Proof. vm_compute. auto. Qed.

(** A 100 with [Connection: close]: llhttp completes it, finds that it
    should not keep the connection ([llhttp_should_keep_alive], N:153) and
    goes to [closed], so the final response is [HPE_CLOSED_CONNECTION];
    the RFC reading takes the final response. *)
Definition x_interim_close : bytes :=
  resp_of ["HTTP/1.1 100 Continue"; "Connection: close"] [] ++ resp_of ["HTTP/1.1 200 OK"; "Content-Length: 0"] [].

Example node_dev_interim_close :
  match spec_exchange node_rprofile false true s_GET x_interim_close with
  | Ok (rs, _) x' => map rsp_status rs = [100; 200] /\ x' = []
  | _ => False
  end /\
  ll_resps s_GET x_interim_close = XErr.
Proof. vm_compute. auto. Qed.

(** ** The status line, backwards *)

Lemma is_prefix_app u : forall v, is_prefix u v = true -> v = u ++ skipn (length u) v.
Proof.
  induction u as [|a u IH]; intros v H; [reflexivity|]. destruct v as [|b v]; [discriminate|].
  cbn in H. apply andb_true_iff in H as [E H]. apply byte_eqb_eq in E. subst b.
  cbn [app length skipn]. f_equal. apply IH, H.
Qed.

Lemma proto3_ok x p y : proto3 x = M3Ok p y -> x = p ++ y /\ proto_ok p = true.
Proof.
  unfold proto3. intros H.
  destruct (is_prefix s_HTTP x) eqn:E1; [injection H as <- <-; split; [exact (is_prefix_app _ _ E1)|reflexivity]|].
  destruct (is_prefix s_RTSP x) eqn:E2; [injection H as <- <-; split; [exact (is_prefix_app _ _ E2)|reflexivity]|].
  destruct (is_prefix s_ICE x) eqn:E3; [injection H as <- <-; split; [exact (is_prefix_app _ _ E3)|reflexivity]|].
  destruct (_ || _ || _); discriminate.
Qed.

Lemma skip_crlf_spec x : exists lead, x = lead ++ skip_crlf x /\ all crlfb lead.
Proof.
  induction x as [|c x IH]; [exists []; split; [reflexivity|constructor]|]. cbn [skip_crlf].
  destruct (crlfb c) eqn:E.
  - destruct IH as (lead & E1 & H). exists (c :: lead). split; [cbn [app]; f_equal; exact E1|constructor; assumption].
  - exists []. split; [reflexivity|constructor].
Qed.

Lemma sl_reason_back p maj mn st x : forall r p' maj' mn' st' rs y,
  sl_reason p maj mn st r x = SDone p' maj' mn' st' rs y ->
  exists u, x = u ++ CR :: LF :: y /\ all nocrlf u /\ rs = rev r ++ u /\ p' = p /\ maj' = maj /\ mn' = mn /\ st' = st.
Proof.
  induction x as [|c x IH]; intros r p' maj' mn' st' rs y H; cbn [sl_reason] in H; [discriminate|].
  destruct (byte_eqb c CR) eqn:Ecr.
  - apply byte_eqb_eq in Ecr. subst c. destruct x as [|d x]; [discriminate|]. cbn [sl_lf] in H.
    destruct (byte_eqb d LF) eqn:El; [|discriminate]. apply byte_eqb_eq in El. subst d.
    injection H as <- <- <- <- <- <-. exists []. rewrite app_nil_r.
    split; [reflexivity|split; [constructor|auto]].
  - destruct (byte_eqb c LF) eqn:Elf; [discriminate|].
    destruct (IH _ _ _ _ _ _ _ H) as (u & -> & Hu & Ers & Hrest). exists (c :: u). split; [reflexivity|split].
    + constructor; [unfold nocrlf, hap_crlf; rewrite Ecr, Elf; reflexivity|exact Hu].
    + split; [rewrite Ers; cbn [rev]; rewrite <- app_assoc; reflexivity|exact Hrest].
Qed.

Ltac slb H x c y :=
  destruct x as [|c y]; [cbn [sl_byte] in H; discriminate H|];
  cbn [sl_byte] in H; cbv beta in H;
  match type of H with
  | (if ?b then _ else _) = _ => let E := fresh "E" in destruct b eqn:E; [|discriminate H]
  end.

Definition SLine (x p : bytes) (maj mn st : nat) (rs y : bytes) : Prop :=
  exists lead d1 d2 a b c t,
    x = lead ++ ((p ++ [x2f; d1; x2e; d2]) ++ SP :: [a; b; c] ++ t) ++ CR :: LF :: y /\
    all crlfb lead /\ proto_ok p = true /\ is_digit d1 = true /\ is_digit d2 = true /\
    is_digit a = true /\ is_digit b = true /\ is_digit c = true /\
    maj = dval d1 /\ mn = dval d2 /\ st = 100 * dval a + 10 * dval b + dval c /\
    ((t = [] /\ rs = []) \/ t = SP :: rs) /\ all nocrlf rs.

Theorem ll_status_back x p maj mn st rs y : ll_status x = SDone p maj mn st rs y -> SLine x p maj mn st rs y.
Proof.
  unfold ll_status. intros H. destruct (skip_crlf_spec x) as (lead & Ex & Hl).
  destruct (proto3 (skip_crlf x)) as [p0 x1| |] eqn:Ep; try discriminate.
  apply proto3_ok in Ep as [Es Hp].
  slb H x1 c1 y1. slb H y1 d1 y2. slb H y2 c3 y3. slb H y3 d2 y4. slb H y4 c5 y5. slb H y5 a y6. slb H y6 b y7. slb H y7 c y8. slb H y8 e y9.
  apply byte_eqb_eq in E, E1, E3. subst c1 c3 c5.
  apply andb_true_iff in E2 as [E2 _].
  destruct (byte_eqb e SP) eqn:Esp.
  - apply byte_eqb_eq in Esp. subst e.
    apply sl_reason_back in H as (u & -> & Hu & Ers & -> & -> & -> & ->). cbn [rev app] in Ers. subst rs.
    exists lead, d1, d2, a, b, c, (SP :: u). rewrite Ex, Es.
    split; [rewrite <- !app_assoc; reflexivity|]. repeat (split; [assumption|]).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [right; reflexivity|exact Hu]]]].
  - cbn [orb] in E7. apply byte_eqb_eq in E7. subst e.
    destruct y9 as [|f y9]; [discriminate|]. cbn [sl_lf] in H.
    destruct (byte_eqb f LF) eqn:El; [|discriminate]. apply byte_eqb_eq in El. subst f.
    injection H as <- <- <- <- <- <-.
    exists lead, d1, d2, a, b, c, []. rewrite Ex, Es.
    split; [rewrite <- !app_assoc; reflexivity|]. repeat (split; [assumption|]).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [left; auto|constructor]]]].
Qed.

(** ** The response head, across profiles *)

Lemma trim_lws_sp r : trim_lws (SP :: r) = trim_lws r.
Proof.
  assert (H : is_lenient_ws SP = true) by reflexivity.
  unfold trim_lws, ltrim_lws. cbn [span]. rewrite H. destruct (span is_lenient_ws r); reflexivity.
Qed.

Lemma sl_ws rp c ver st rs : all is_lenient_ws c -> ~ StatusLine rp c ver st rs.
Proof.
  intros Hc Hs. apply statusline_exec_complete in Hs. unfold statusline_exec in Hs.
  rewrite (span_all _ c Hc) in Hs. vm_compute in Hs. discriminate.
Qed.

Lemma digit_not_lws d : is_digit d = true -> not_lws d = true.
Proof. intros H. unfold not_lws. rewrite (url_nlws _ (digit_url _ H)). reflexivity. Qed.

Lemma sl_node rp w0 v a b c t ver st rs :
  all is_lenient_ws w0 -> ne_all urlb v -> is_digit a = true -> is_digit b = true -> is_digit c = true ->
  (t = [] \/ exists r, t = SP :: r) ->
  statusline_exec rp (w0 ++ v ++ SP :: [a; b; c] ++ t) = Some (ver, st, rs) ->
  ver = version_of v /\ st = decimal_value [a; b; c] /\ rs = trim_lws t /\ matchb HTTP_version v = true.
Proof.
  intros H0 Hv Ha Hb Hc Ht H. unfold statusline_exec in H.
  rewrite (span_app is_lenient_ws w0 _ H0 (hd_cond _ _ _ _ Hv url_nlws)) in H.
  rewrite (span_app not_lws v (SP :: [a; b; c] ++ t) (all_neg _ _ _ (proj2 Hv) url_nlws) ltac:(reflexivity)) in H.
  change (SP :: [a; b; c] ++ t) with ([SP] ++ [a; b; c] ++ t) in H.
  rewrite (span_app is_lenient_ws [SP] ([a; b; c] ++ t) ltac:(repeat constructor)
             ltac:(cbn; apply url_nlws, digit_url, Ha)) in H.
  rewrite (span_app not_lws [a; b; c] t
             ltac:(repeat constructor; apply digit_not_lws; assumption)
             ltac:(destruct Ht as [->|(r & ->)]; [exact I|reflexivity])) in H.
  cbv beta iota zeta in H.
  destruct (matchb HTTP_version v) eqn:M1; [|discriminate]. cbn [andb] in H.
  match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
  injection H as <- <- <-. auto.
Qed.

Lemma decimal3 a b c : is_digit a = true -> is_digit b = true -> is_digit c = true ->
  decimal_value [a; b; c] = 100 * dval a + 10 * dval b + dval c.
Proof. intros. unfold decimal_value, dval. cbn [fold_left]. lia. Qed.

Ltac nocrlf_bytes :=
  repeat (constructor; [first [reflexivity | apply url_nocrlf, digit_url; assumption] |]).

Theorem node_rhead rp x p maj mn st rs y ver st0 rs0 fs x1 :
  ll_status x = SDone p maj mn st rs y -> RHead rp x ver st0 rs0 fs x1 ->
  p = s_HTTP /\ ver = (maj, mn) /\ st0 = st /\ rs0 = trim_lws rs /\ Fields (rp_base rp) PFields None true y fs x1.
Proof.
  intros H HR.
  apply ll_status_back in H as (lead & d1 & d2 & a & b & c & t & -> & Hl & Hp & H1 & H2 & Ha & Hb & Hc & -> & -> & -> & Ht & Hrs).
  inversion HR as [x0 cl xa ver0 st1 rs1 fs0 xb Epl Hsl HF]; subst.
  set (L := (p ++ [x2f; d1; x2e; d2]) ++ SP :: [a; b; c] ++ t) in *.
  assert (HL : all nocrlf L).
  { unfold L. apply Forall_app. split; [apply Forall_app; split|].
    - eapply all_impl; [exact url_nocrlf|exact (proj2 (proto_url p Hp))].
    - nocrlf_bytes. constructor.
    - constructor; [reflexivity|]. apply Forall_app. split; [nocrlf_bytes; constructor|].
      destruct Ht as [[-> _]| ->]; [constructor|constructor; [reflexivity|exact Hrs]]. }
  destruct (crlf_split lead Hl) as [E|(k & l' & -> & Hl')].
  - rewrite E in Epl. destruct (pline_lead_line _ _ L y _ _ HL Epl) as (-> & w0 & -> & Hw).
    apply statusline_exec_complete in Hsl. unfold L in Hsl.
    destruct (sl_node _ _ _ _ _ _ _ _ _ _ Hw ltac:(exact (ver_url p d1 d2 Hp H1 H2)) Ha Hb Hc
                ltac:(destruct Ht as [[-> _]| ->]; [left; reflexivity|right; eexists; reflexivity]) Hsl)
      as (-> & -> & -> & Hm).
    destruct (version_node p d1 d2 Hp H1 H2 Hm) as [-> Ev]. rewrite Ev.
    split; [reflexivity|split; [reflexivity|split; [apply decimal3; assumption|split; [|exact HF]]]].
    destruct Ht as [[-> ->]| ->]; [reflexivity|apply trim_lws_sp].
  - rewrite <- app_assoc in Epl. cbn [app] in Epl.
    destruct (pline_lead_empty _ k _ _ _ Epl) as (_ & Hc'). exfalso. exact (sl_ws _ _ _ _ _ Hc' Hsl).
Qed.

(** ** Transfer-Encoding: what llhttp's scan says about the RFC list

    [TeList v ts]: [v] is a comma-separated list of tokens [ts], with
    optional SP/HTAB around each comma and nothing else (no parameters,
    no empty elements).  On such a value the response scan of llhttp ends
    in [header_value_te_chunked_last] exactly when the last token is
    "chunked" in some case, and the RFC list is [ts]. *)

Inductive TeList : bytes -> list bytes -> Prop :=
| TL_one t : ne_all tcharb t -> TeList t [t]
| TL_cons t w1 w u ts : ne_all tcharb t -> all hap_spht w1 -> all hap_spht w -> TeList u ts ->
    TeList (t ++ w1 ++ COMMA :: w ++ u) (t :: ts).

Definition TePlain (v : bytes) : Prop := exists ts, TeList v ts.

Lemma tch_conn b : tcharb b = true -> conn_char b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma spht_conn b : hap_spht b = true -> conn_char b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tch_nspht b : tcharb b = true -> hap_spht b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tch_ncomma b : tcharb b = true -> byte_eqb b COMMA = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tch_nquote b : tcharb b = true -> b <> x22.
Proof. intros H E. subst b. discriminate H. Qed.
Lemma spht_ncomma b : hap_spht b = true -> byte_eqb b COMMA = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma spht_ntch b : hap_spht b = true -> tcharb b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma conn_ncomma b : conn_char b = true -> byte_eqb b COMMA = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma lower_tch b : tcharb (lower_byte b) = tcharb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma chunked_tch : Forall (fun b => tcharb b = true) s_chunked_l.
Proof. vm_compute. repeat constructor. Qed.

Lemma te_chunk_step r f u : te_run r (S f) TChunk u =
  if bytes_eqb (lower (firstn 7 u)) s_chunked_l then te_run r f TLast (skipn 7 u) else te_run r f TToken u.
Proof. reflexivity. Qed.

Lemma te_last_cons r f c u : te_run r (S f) TLast (c :: u) =
  if hap_spht c then te_run r f TLast u
  else if byte_eqb c COMMA then (if r then te_run r f TChunk (c :: u) else None)
  else te_run r f TToken (c :: u).
Proof. reflexivity. Qed.

Lemma token_run r g x rest : Forall (fun b => conn_char b = true) x ->
  te_run r (length x + g) TToken (x ++ rest) = te_run r g TToken rest.
Proof.
  induction 1 as [|c x Hc _ IH]; [reflexivity|].
  cbn [length app Nat.add te_run]. rewrite (conn_ncomma _ Hc), Hc. exact IH.
Qed.

Lemma last_run r g w rest : Forall (fun b => hap_spht b = true) w ->
  te_run r (length w + g) TLast (w ++ rest) = te_run r g TLast rest.
Proof. induction 1 as [|c w Hc _ IH]; [reflexivity|]. cbn [length app Nat.add te_run]. rewrite Hc. exact IH. Qed.

Lemma ows_run r g w c u : Forall (fun b => hap_spht b = true) w -> hap_spht c = false ->
  te_run r (length w + S g) TOws (w ++ c :: u) = te_run r g TChunk (c :: u).
Proof.
  intros Hw Hc. induction Hw as [|b w Hb _ IH]; [cbn [length app Nat.add te_run]; rewrite Hc; reflexivity|].
  cbn [length app Nat.add te_run]. rewrite Hb. exact IH.
Qed.

Lemma lower_len u : length (lower u) = length u.
Proof. apply length_map. Qed.

Lemma chunk7 t rest : ne_all tcharb t -> (forall b z, rest = b :: z -> tcharb b = false) ->
  bytes_eqb (lower (firstn 7 (t ++ rest))) s_chunked_l = true -> 7 <= length t.
Proof.
  intros [_ Ht] Hr E. apply bytes_eqb_eq in E. destruct (Nat.le_gt_cases 7 (length t)) as [H|H]; [exact H|exfalso].
  rewrite firstn_app, firstn_all2 in E by lia.
  destruct rest as [|b z].
  - rewrite firstn_nil, app_nil_r in E. apply (f_equal (@length byte)) in E. rewrite lower_len in E.
    cbn in E. lia.
  - replace (7 - length t) with (S (6 - length t)) in E by lia. cbn [firstn] in E.
    pose proof chunked_tch as Hc. rewrite <- E in Hc. unfold lower in Hc. rewrite map_app in Hc.
    apply Forall_app in Hc as [_ Hc]. cbn [map] in Hc. inversion Hc as [|? ? Hb _]; subst.
    rewrite lower_tch, (Hr b z eq_refl) in Hb. discriminate.
Qed.

Lemma chunked_len u : bytes_eqb (lower u) s_chunked_l = true -> length u = 7.
Proof. intros E. apply bytes_eqb_eq in E. apply (f_equal (@length byte)) in E. rewrite lower_len in E. exact E. Qed.

Lemma te_elem t w1 rest : ne_all tcharb t -> all hap_spht w1 -> (rest = [] \/ exists z, rest = COMMA :: z) ->
  exists k, k <= length t + length w1 + 4 /\ forall g,
    te_run true (k + g) TChunk (t ++ w1 ++ rest) =
    match rest with [] => Some (bytes_eqb (lower t) s_chunked_l) | _ :: z => te_run true g TOws z end.
Proof.
  intros Ht Hw Hr.
  assert (Hcw : Forall (fun b => conn_char b = true) (t ++ w1)).
  { apply Forall_app. split; [eapply Forall_impl; [exact tch_conn|exact (proj2 Ht)]|eapply Forall_impl; [exact spht_conn|exact Hw]]. }
  destruct (bytes_eqb (lower (firstn 7 (t ++ w1 ++ rest))) s_chunked_l) eqn:Ech.
  - pose proof Ech as Ech0. assert (H7 : 7 <= length t).
    { apply (chunk7 t (w1 ++ rest) Ht); [|exact Ech]. intros b z Ez.
      destruct w1 as [|b' w1].
      - destruct Hr as [->|(z' & ->)]; [discriminate|]. injection Ez as <- _. reflexivity.
      - injection Ez as <- _. inversion Hw; subst. apply spht_ntch. assumption. }
    rewrite firstn_app in Ech. replace (7 - length t) with 0 in Ech by lia. rewrite firstn_O, app_nil_r in Ech.
    assert (Es : skipn 7 (t ++ w1 ++ rest) = skipn 7 t ++ w1 ++ rest).
    { rewrite skipn_app. replace (7 - length t) with 0 by lia. reflexivity. }
    assert (Et : t = firstn 7 t ++ skipn 7 t) by (symmetry; apply firstn_skipn).
    destruct (skipn 7 t) as [|c t3] eqn:E3.
    + rewrite app_nil_r in Et. rewrite <- Et in Ech.
      destruct Hr as [->|(z & ->)].
      * exists (S (length w1 + 1)). split; [lia|]. intros g.
        replace (S (length w1 + 1) + g) with (S (length w1 + S g)) by lia.
        rewrite te_chunk_step, Ech0, Es. cbn [app]. rewrite last_run by exact Hw. rewrite Ech. reflexivity.
      * exists (S (length w1 + 3)). split; [lia|]. intros g.
        replace (S (length w1 + 3) + g) with (S (length w1 + S (S (S g)))) by lia.
        rewrite te_chunk_step, Ech0, Es. cbn [app]. rewrite last_run by exact Hw. reflexivity.
    + assert (Hc : tcharb c = true).
      { pose proof (proj2 Ht) as Ha. rewrite Et in Ha. apply Forall_app in Ha as [_ Ha]. inversion Ha; assumption. }
      assert (Hc3 : Forall (fun b => conn_char b = true) (c :: t3 ++ w1)).
      { pose proof Hcw as Ha. rewrite Et in Ha. rewrite <- app_assoc in Ha. apply Forall_app in Ha as [_ Ha]. exact Ha. }
      assert (Hlen : length t = 7 + S (length t3)) by (rewrite Et, length_app, firstn_length_le by lia; reflexivity).
      assert (Hne : bytes_eqb (lower t) s_chunked_l = false).
      { destruct (bytes_eqb (lower t) s_chunked_l) eqn:E; [apply chunked_len in E; lia|reflexivity]. }
      destruct Hr as [->|(z & ->)].
      * exists (S (S (length (c :: t3 ++ w1) + 1))). split; [rewrite Hlen; cbn [length]; rewrite length_app; lia|]. intros g.
        replace (S (S (length (c :: t3 ++ w1) + 1)) + g) with (S (S (length (c :: t3 ++ w1) + S g))) by lia.
        rewrite te_chunk_step, Ech0, Es. cbn [app]. rewrite te_last_cons, (tch_nspht _ Hc), (tch_ncomma _ Hc).
        replace (c :: t3 ++ w1 ++ []) with ((c :: t3 ++ w1) ++ []) by (rewrite !app_nil_r; reflexivity).
        rewrite token_run by exact Hc3. rewrite Hne. reflexivity.
      * exists (S (S (length (c :: t3 ++ w1) + 1))). split; [rewrite Hlen; cbn [length]; rewrite length_app; lia|]. intros g.
        replace (S (S (length (c :: t3 ++ w1) + 1)) + g) with (S (S (length (c :: t3 ++ w1) + S g))) by lia.
        rewrite te_chunk_step, Ech0, Es. cbn [app]. rewrite te_last_cons, (tch_nspht _ Hc), (tch_ncomma _ Hc).
        replace (c :: t3 ++ w1 ++ COMMA :: z) with ((c :: t3 ++ w1) ++ COMMA :: z) by (cbn [app]; rewrite <- app_assoc; reflexivity).
        rewrite token_run by exact Hc3. reflexivity.
  - assert (Hne : bytes_eqb (lower t) s_chunked_l = false).
    { destruct (bytes_eqb (lower t) s_chunked_l) eqn:E; [|reflexivity].
      pose proof (chunked_len _ E) as Hl. rewrite firstn_app, firstn_all2, Hl, Nat.sub_diag, firstn_O, app_nil_r in Ech by lia.
      congruence. }
    exists (S (length (t ++ w1) + 1)). split; [rewrite length_app; lia|]. intros g.
    replace (S (length (t ++ w1) + 1) + g) with (S (length (t ++ w1) + S g)) by lia.
    rewrite te_chunk_step, Ech, app_assoc, token_run by exact Hcw.
    destruct Hr as [->|(z & ->)]; cbn [te_run]; [rewrite Hne|]; reflexivity.
Qed.

Lemma te_list_head v ts : TeList v ts -> exists c u, v = c :: u /\ tcharb c = true.
Proof.
  destruct 1 as [t [Hn Ht] | t w1 w u ts [Hn Ht] _ _ _]; (destruct t as [|c t]; [congruence|]);
    inversion Ht; subst; [exists c, t|exists c, (t ++ w1 ++ COMMA :: w ++ u)]; auto.
Qed.

Lemma te_list_nonnil v ts : TeList v ts -> ts <> [].
Proof. destruct 1; discriminate. Qed.

Theorem te_list_scan v ts : TeList v ts -> forall f, 3 * length v + 3 < f ->
  te_run true f TChunk v = Some (bytes_eqb (lower (last ts [])) s_chunked_l).
Proof.
  induction 1 as [t Ht | t w1 w u ts Ht Hw1 Hw HL IH]; intros f Hf.
  - destruct (te_elem t [] [] Ht (Forall_nil _) (or_introl eq_refl)) as (k & Hk & E).
    rewrite !app_nil_r in E. replace f with (k + (f - k)) by (cbn in Hk; lia). rewrite E. reflexivity.
  - destruct (te_elem t w1 (COMMA :: w ++ u) Ht Hw1 (or_intror (ex_intro _ _ eq_refl))) as (k & Hk & E).
    destruct (te_list_head _ _ HL) as (c & u' & -> & Hc).
    assert (Hlt : 1 <= length t) by (destruct Ht as [Hn _]; destruct t; [congruence|cbn; lia]).
    rewrite !length_app in Hf. cbn [length] in Hf. rewrite length_app in Hf. cbn [length] in Hf.
    replace f with (k + (length w + S (f - k - length w - 1))) by lia. rewrite E, ows_run by (exact Hw || exact (tch_nspht _ Hc)).
    rewrite (IH (f - k - length w - 1)) by (cbn [length] in *; lia).
    destruct ts as [|t' ts']; [exfalso; exact (te_list_nonnil _ _ HL eq_refl)|reflexivity].
Qed.

Lemma is_sp_htab_spht w : all hap_spht w -> Forall (fun b => is_sp_htab b = true) w.
Proof. intros H. exact H. Qed.

Lemma te_list_split v ts : TeList v ts -> forall pre, all hap_spht pre ->
  map trim (split_on COMMA (pre ++ v)) = ts.
Proof.
  induction 1 as [t [Hn Ht] | t w1 w u ts [Hn Ht] Hw1 Hw HL IH]; intros pre Hp.
  - rewrite HapReq.split_on_none.
    + cbn [map]. f_equal. rewrite <- (app_nil_r t) at 1. rewrite <- app_nil_r.
      replace ((pre ++ t) ++ []) with (pre ++ t ++ []) by (rewrite app_assoc; reflexivity).
      rewrite app_nil_r. rewrite <- (app_nil_r (pre ++ t)), <- app_assoc.
      apply HapReq.trim_mid; [exact Hp|constructor|exact Hn|eapply Forall_impl; [exact tch_nspht|exact Ht]].
    + apply Forall_app. split; [eapply Forall_impl; [exact spht_ncomma|exact Hp]|eapply Forall_impl; [exact tch_ncomma|exact Ht]].
  - replace (pre ++ t ++ w1 ++ COMMA :: w ++ u) with ((pre ++ t ++ w1) ++ COMMA :: (w ++ u)) by (rewrite <- !app_assoc; reflexivity).
    rewrite CurlRespFull.split_on_piece.
    + cbn [map]. rewrite (IH w Hw). f_equal.
      apply HapReq.trim_mid; [exact Hp|exact Hw1|exact Hn|eapply Forall_impl; [exact tch_nspht|exact Ht]].
    + apply Forall_app. split; [eapply Forall_impl; [exact spht_ncomma|exact Hp]|].
      apply Forall_app. split; [eapply Forall_impl; [exact tch_ncomma|exact Ht]|eapply Forall_impl; [exact spht_ncomma|exact Hw1]].
Qed.

Lemma tch_nq b : tcharb b = true -> byte_eqb b x22 = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma spht_nq b : hap_spht b = true -> byte_eqb b x22 = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma te_list_nq v ts : TeList v ts -> Forall (fun b => byte_eqb b x22 = false) v.
Proof.
  induction 1 as [t [Hn Ht] | t w1 w u ts [Hn Ht] Hw1 Hw HL IH].
  - eapply Forall_impl; [exact tch_nq|exact Ht].
  - apply Forall_app. split; [eapply Forall_impl; [exact tch_nq|exact Ht]|].
    apply Forall_app. split; [eapply Forall_impl; [exact spht_nq|exact Hw1]|].
    constructor; [reflexivity|]. apply Forall_app. split; [eapply Forall_impl; [exact spht_nq|exact Hw]|exact IH].
Qed.

Lemma te_list_noquote v ts : TeList v ts -> ~ In x22 v.
Proof.
  intros HL Hi. pose proof (proj1 (Forall_forall _ _) (te_list_nq _ _ HL) _ Hi) as E. discriminate E.
Qed.

Lemma te_list_ne v ts : TeList v ts -> Forall (fun t => ne_all tcharb t) ts.
Proof. induction 1; constructor; auto. Qed.

Lemma filter_keep (l : list bytes) : Forall (fun u => u <> []) l -> filter (fun u => negb (is_nil u)) l = l.
Proof. induction 1 as [|u l Hu _ IH]; [reflexivity|]. cbn [filter]. destruct u; [congruence|]. cbn. f_equal. exact IH. Qed.

Lemma te_list_elems v ts : TeList v ts -> map coding_name (list_elems [v]) = map lower ts.
Proof.
  intros HL. unfold list_elems. cbn [flat_map]. rewrite app_nil_r. unfold split_list.
  rewrite (CurlRespFull.split_list_noquote _ (te_list_noquote _ _ HL)).
  rewrite <- (app_nil_l v) at 1. rewrite (te_list_split _ _ HL [] (Forall_nil _)).
  pose proof (te_list_ne _ _ HL) as Hne.
  rewrite filter_keep by (eapply Forall_impl; [|exact Hne]; intros t [H _]; exact H).
  apply map_ext_in. intros t Hi. eapply Forall_forall in Hne; [|exact Hi]. destruct Hne as [_ Ht].
  unfold coding_name. rewrite (span_all is_tchar t Ht). reflexivity.
Qed.

(** *** The flags across a field section *)

Lemma lindex_resp_te s n v s1 : lindex s (n, v) = Some s1 ->
  lx_resp s1 = lx_resp s /\
  (if bytes_eqb (lower n) s_transfer_encoding then te_scan (lx_resp s) v = Some (lx_chunked s1)
   else lx_chunked s1 = lx_chunked s).
Proof.
  intros H. rewrite <- te_name. unfold lindex in H.
  destruct (bytes_eqb (lower n) s_transfer_encoding_l) eqn:Et; destruct (bytes_eqb (lower n) s_content_length_l) eqn:Ec.
  - exfalso. exact (te_cl_names n Et Ec).
  - lcases H; cbn [lx_resp lx_chunked set_cl set_te set_conn set_upg] in *; split; first [reflexivity | assumption].
  - lcases H; cbn [lx_resp lx_chunked set_cl set_te set_conn set_upg] in *; split; reflexivity.
  - lcases H; cbn [lx_resp lx_chunked set_cl set_te set_conn set_upg] in *; split; reflexivity.
Qed.

Lemma lindex_all_resp fs : forall s s', lindex_all s fs = Some s' -> lx_resp s = true ->
  match rev (field_values s_transfer_encoding fs) with
  | [] => lx_chunked s' = lx_chunked s
  | v :: _ => te_scan true v = Some (lx_chunked s')
  end.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H Hr; cbn [lindex_all] in H.
  - injection H as <-. reflexivity.
  - destruct (lindex s (n, v)) as [s1|] eqn:Ei; [|discriminate].
    destruct (lindex_resp_te _ _ _ _ Ei) as [Er Ht]. rewrite Hr in Ht.
    specialize (IH _ _ H (eq_trans Er Hr)). unfold field_values in *. cbn [filter fst].
    destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Et; cbv iota in Ht.
    + cbn [map snd rev]. destruct (rev (map snd (filter (fun f => bytes_eqb (lower (fst f)) s_transfer_encoding) fs))) as [|w ws];
        cbn [app]; [rewrite IH; exact Ht|exact IH].
    + destruct (rev (map snd (filter (fun f => bytes_eqb (lower (fst f)) s_transfer_encoding) fs))) as [|w ws];
        [congruence|exact IH].
Qed.

Lemma list_elems_app' a b : list_elems (a ++ b) = list_elems a ++ list_elems b.
Proof. unfold list_elems. rewrite flat_map_app, map_app, filter_app. reflexivity. Qed.

Lemma last_app_ne {A} (l1 l2 : list A) d : l2 <> [] -> last (l1 ++ l2) d = last l2 d.
Proof.
  intros Hn. induction l1 as [|a l1 IH]; [reflexivity|]. cbn [app].
  rewrite <- IH. destruct (l1 ++ l2) eqn:E; [apply app_eq_nil in E as [_ E]; congruence|reflexivity].
Qed.

Lemma last_map_lower (l : list bytes) : last (map lower l) [] = lower (last l []).
Proof. induction l as [|a l IH]; [reflexivity|]. destruct l as [|b l]; [reflexivity|]. exact IH. Qed.

Theorem te_decide fs s' : lindex_all lx0r fs = Some s' ->
  Forall TePlain (field_values s_transfer_encoding fs) -> field_values s_transfer_encoding fs <> [] ->
  lx_chunked s' = bytes_eqb (last (map coding_name (list_elems (field_values s_transfer_encoding fs))) []) s_chunked.
Proof.
  intros Hi Hp Hne. pose proof (lindex_all_resp _ _ _ Hi eq_refl) as H.
  remember (field_values s_transfer_encoding fs) as vals eqn:Ev. clear Ev.
  destruct (rev vals) as [|v r] eqn:Er.
  { exfalso. apply Hne. rewrite <- (rev_involutive vals), Er. reflexivity. }
  assert (Ev' : vals = rev r ++ [v]) by (rewrite <- (rev_involutive vals), Er; reflexivity).
  rewrite Ev' in Hp. apply Forall_app in Hp as [_ Hp]. apply Forall_inv in Hp as [ts HL].
  unfold te_scan in H. rewrite (te_list_scan _ _ HL) in H by lia. injection H as <-.
  rewrite Ev', list_elems_app', map_app, (te_list_elems _ _ HL), last_app_ne, last_map_lower; [reflexivity|].
  destruct ts; [destruct (te_list_nonnil _ _ HL eq_refl)|discriminate].
Qed.

(** ** Framing agreement *)

Lemma none_eq m st : (0 <? (if is_1xx st || bytes_eqb m s_HEAD || (st =? 304) then 1 else 0)) ||
  existsb (Nat.eqb st) [100; 102; 103; 204; 304] = no_body m st.
Proof.
  unfold no_body, is_1xx. cbn [existsb].
  destruct (bytes_eqb m s_HEAD), (Nat.eqb_spec st 100), (Nat.eqb_spec st 102), (Nat.eqb_spec st 103),
    (Nat.eqb_spec st 204), (Nat.eqb_spec st 304), (Nat.leb_spec 100 st), (Nat.ltb_spec st 200);
    cbn; first [reflexivity | lia].
Qed.

Lemma cb_not2 (X : bool) : ((if X then 1 else 0) =? 2) = false.
Proof. destruct X; reflexivity. Qed.

Lemma fv_nil_iff (l : list bytes) : negb (is_nil_list l) = false -> l = [].
Proof. destruct l; [reflexivity|discriminate]. Qed.

(** When llhttp, as the client of Node.js, accepts a response and any RFC
    response profile accepts the same bytes, both read the same version,
    status, reason (up to surrounding whitespace), fields, content and
    trailers, and stop at the same byte, provided the request was not
    CONNECT unless the status is 2xx, and Transfer-Encoding is a plain
    list of tokens. *)
Theorem node_resp_agree rp eof m x p maj mn st rs fs s b tr r e resp r' c' :
  ll_resp m x = RAcc p maj mn st rs fs s b tr r e ->
  Resp rp eof m x resp r' c' ->
  (bytes_eqb m s_CONNECT = true -> 200 <= rsp_status resp < 300) ->
  Forall TePlain (field_values s_transfer_encoding (rsp_fields resp)) ->
  p = s_HTTP /\ rsp_version resp = (maj, mn) /\ rsp_status resp = st /\ rsp_reason resp = trim_lws rs /\
  rsp_fields resp = fs /\ rsp_body resp = b /\ rsp_trailers resp = tr /\ r' = r.
Proof.
  intros H HR Hcn Htp. unfold ll_resp in H.
  destruct (ll_status x) as [p0 maj0 mn0 st0 rs0 x1| |] eqn:Es; try discriminate.
  destruct (ll_headers lx0r x1) as [s0 fs0 x2| |] eqn:Eh; try discriminate.
  inversion HR as [x0 maj' minor st' rs' fs' x1' body tr' x' c0 c1 Hh Hmaj Hb Hcon]; subst.
  destruct (node_rhead _ _ _ _ _ _ _ _ _ _ _ _ _ Es Hh) as (-> & Ev & -> & -> & HF).
  injection Ev as E1 E2. subst maj0 mn0.
  unfold ll_headers in Eh. destruct (ll_fields_back false _ _ _ _ _ _ _ Eh) as (fs1 & HX & Hi & Efs).
  cbn [rev app] in Efs. subst fs0.
  rewrite <- lpos_fields in HF.
  destruct (node_det (rp_base rp) false _ _ _ HX _ _ _ _ HF) as (o & Ho & -> & ->). cbn in Ho. injection Ho as <-.
  change ([] ++ fs1) with fs1 in *.
  cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers] in *.
  pose proof (lindex_all_te _ _ _ Hi) as Ete. cbn [lx_te lx0r orb] in Ete.
  pose proof (lindex_all_cl _ _ _ Hi) as Ecl. cbn [lx_cl lx0r] in Ecl.
  pose proof (lindex_all_chunked _ _ _ Hi (fun E => E)) as Ech.
  cbv zeta in H.
  destruct (tunnel m st0) eqn:Etun.
  - (* a tunnel: both stop after the header section *)
    assert (Hx : (((if lx_upg s0 && lx_cupg s0 && (st0 =? 101) || bytes_eqb m s_CONNECT then 2
                    else if is_1xx st0 || bytes_eqb m s_HEAD || (st0 =? 304) then 1 else 0) =? 2) || (st0 =? 101)) = true).
    { unfold tunnel in Etun. apply orb_true_iff in Etun as [Et|Et].
      - apply andb_true_iff in Et as [Et _]. apply andb_true_iff in Et as [Et _]. rewrite Et, orb_true_r. reflexivity.
      - rewrite Et, orb_true_r. reflexivity. }
    rewrite Hx in H. injection H as <- <- <- <- <- <- <- <- <- <- <-.
    inversion Hb; subst; try congruence. repeat split; reflexivity.
  - assert (Hc : bytes_eqb m s_CONNECT = false).
    { destruct (bytes_eqb m s_CONNECT) eqn:E; [|reflexivity]. destruct (Hcn eq_refl) as [Hl Hu]. cbn [rsp_status] in Hl, Hu.
      unfold tunnel in Etun. rewrite E in Etun. apply orb_false_iff in Etun as [Et _].
      apply (proj2 (Nat.leb_le _ _)) in Hl. apply (proj2 (Nat.ltb_lt _ _)) in Hu. rewrite Hl, Hu in Et. discriminate. }
    assert (H101 : (st0 =? 101) = false).
    { unfold tunnel in Etun. apply orb_false_iff in Etun as [_ Et]. exact Et. }
    rewrite Hc, H101, andb_false_r in H. cbn [orb] in H. rewrite cb_not2 in H. cbn [orb] in H. rewrite none_eq in H.
    destruct (no_body m st0) eqn:Enb.
    + injection H as <- <- <- <- <- <- <- <- <- <- <-.
      inversion Hb; subst; try congruence. repeat split; reflexivity.
    + destruct (lx_chunked s0) eqn:Ec.
      * (* chunked *)
        unfold ll_chunked in H.
        destruct (crun (S (length x2)) s0 x2) as [s1 b1 tr1 r1| |] eqn:Ec2; try discriminate.
        injection H as <- <- <- <- <- <- <- <- <- <- <-.
        assert (Hte : field_values s_transfer_encoding fs1 <> []).
        { intros E. rewrite E, (Ech eq_refl) in Ete. discriminate. }
        pose proof (te_decide _ _ Hi Htp Hte) as Hd. rewrite Ec in Hd. symmetry in Hd. apply bytes_eqb_eq in Hd.
        inversion Hb as [? Ht1 | ? Ht1 Hn1 | ? Ht1 Hn1 Htc _ | ? Ht1 Hn1 Hte1 Hcl1 _ | ? ? ? ? ? Ht1 Hn1 Hor Hbody]; subst;
          try congruence.
        -- destruct Htc as (_ & _ & _ & Hl & _). contradiction.
        -- inversion Hbody as [? ? ? ? _ _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst; try congruence.
           destruct (ll_chunked_agree _ _ _ _ _ _ _ _ _ _ _ Ec2 Hch) as (-> & -> & ->). repeat split; reflexivity.
      * destruct (lx_te s0) eqn:Et.
        -- (* Transfer-Encoding without final chunked: until EOF *)
           injection H as <- <- <- <- <- <- <- <- <- <- <-.
           assert (Hte : field_values s_transfer_encoding fs1 <> []).
           { intros E. rewrite E in Ete. discriminate. }
           pose proof (te_decide _ _ Hi Htp Hte) as Hd. rewrite Ec in Hd.
           inversion Hb as [? Ht1 | ? Ht1 Hn1 | ? Ht1 Hn1 Htc _ | ? Ht1 Hn1 Hte1 Hcl1 _ | ? ? ? ? ? Ht1 Hn1 Hor Hbody]; subst;
             try congruence.
           ++ repeat split; reflexivity.
           ++ inversion Hbody as [? ? ? ? _ _ _ Hl _ _ _ _ _ _ | ? ? ? ? Hte1 | ? Hte1 _]; subst; try congruence.
              rewrite Hl in Hd. discriminate.
        -- assert (Hte : field_values s_transfer_encoding fs1 = []) by (apply fv_nil_iff; congruence).
           destruct (lx_cl s0) as [k|] eqn:Ek.
           ++ destruct Ecl as [[_ E]|(v1 & k' & Hcv & Hne & Hk & E)]; [discriminate|]. injection E as <-.
              destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
              destruct ((k =? 0)%N) eqn:Ek0.
              { apply N.eqb_eq in Ek0. subst k. injection H as <- <- <- <- <- <- <- <- <- <- <-.
                inversion Hb as [? Ht1 | ? Ht1 Hn1 | ? Ht1 Hn1 Htc _ | ? Ht1 Hn1 Hte1 Hcl1 _ | ? ? ? ? ? Ht1 Hn1 Hor Hbody]; subst;
                  try congruence.
                - destruct Htc as (Hn & _). contradiction.
                - inversion Hbody as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst; try congruence.
                  rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
                  unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
                  destruct body; [repeat split; reflexivity|discriminate]. }
              destruct (length x2 <? N.to_nat k) eqn:Elen; [discriminate|].
              injection H as <- <- <- <- <- <- <- <- <- <- <-.
              inversion Hb as [? Ht1 | ? Ht1 Hn1 | ? Ht1 Hn1 Htc _ | ? Ht1 Hn1 Hte1 Hcl1 _ | ? ? ? ? ? Ht1 Hn1 Hor Hbody]; subst;
                try congruence.
              ** destruct Htc as (Hn & _). contradiction.
              ** inversion Hbody as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst; try congruence.
                 rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
                 unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
                 rewrite He1, firstn_app_len, skipn_app_len. repeat split; reflexivity.
           ++ destruct Ecl as [[Hcv _]|(v1 & k' & _ & _ & _ & E)]; [|discriminate].
              injection H as <- <- <- <- <- <- <- <- <- <- <-.
              inversion Hb as [? Ht1 | ? Ht1 Hn1 | ? Ht1 Hn1 Htc _ | ? Ht1 Hn1 Hte1 Hcl1 _ | ? ? ? ? ? Ht1 Hn1 Hor Hbody]; subst;
                try congruence.
              ** destruct Htc as (Hn & _). contradiction.
              ** repeat split; reflexivity.
              ** destruct Hor as [Hor|Hor]; contradiction.
Qed.

(** ** Exchanges *)

Lemma rfin_nu s maj mn : rfin s maj mn <> MUpgrade.
Proof. unfold rfin. destruct (if (0 <? maj) && (0 <? mn) then negb (lx_clo s) else lx_kal s); discriminate. Qed.

(** llhttp stops for another protocol exactly after a response to CONNECT
    and after a 101. *)
Lemma ll_resp_end m x p maj mn st rs fs s b tr r e : ll_resp m x = RAcc p maj mn st rs fs s b tr r e ->
  (e = MUpgrade <-> (bytes_eqb m s_CONNECT || (st =? 101)) = true).
Proof.
  unfold ll_resp. intros H.
  destruct (ll_status x) as [p0 maj0 mn0 st0 rs0 x1| |]; try discriminate.
  destruct (ll_headers lx0r x1) as [s0 fs0 x2| |]; try discriminate. cbv zeta in H.
  destruct (bytes_eqb m s_CONNECT) eqn:Ec.
  - rewrite orb_true_r in H. cbn [Nat.eqb orb] in H. injection H as <- <- <- <- <- <- <- <- <- <- <-.
    split; reflexivity.
  - destruct (st0 =? 101) eqn:E101.
    + rewrite (orb_true_r (_ =? 2)) in H. injection H as <- <- <- <- <- <- <- <- <- <- <-.
      rewrite E101. split; reflexivity.
    + rewrite andb_false_r in H. cbn [orb] in H. rewrite cb_not2 in H. cbn [orb] in H.
      repeat match type of H with
             | context [match ?c with _ => _ end] => let E := fresh "E" in destruct c eqn:E
             end; try discriminate H;
        inversion H; subst; cbn [orb];
        (split; [intros Hx; first [exact (False_ind _ (rfin_nu _ _ _ Hx)) | discriminate Hx]
                |intros Hx; try (apply orb_true_iff in Hx as [Hx|Hx]); congruence]).
Qed.

Definition as_rsp (q : rmsg) : response :=
  let '(maj, mn, st, rs, fs, b, tr) := q in mkResponse (maj, mn) st (trim_lws rs) fs b tr.

(** The same for a whole exchange: the interim responses and the final
    one, read alike, and the same next byte.  A 101 is final for llhttp,
    so either the request offered Upgrade (the RFC reading then makes it
    final too) or no response is 101 ([node_dev_unexpected_101]). *)
Theorem node_exchange_agree rp eof up m x ms r e rs x' c :
  ll_resps m x = XAcc ms r e -> Exchange rp eof up m x rs x' c ->
  bytes_eqb m s_CONNECT = false ->
  (up = true \/ Forall (fun q => rsp_status q <> 101) rs) ->
  Forall (fun q => Forall TePlain (field_values s_transfer_encoding (rsp_fields q))) rs ->
  map as_rsp ms = rs /\ x' = r.
Proof.
  unfold ll_resps. generalize (S (length x)) as f. intros f H HX. revert f ms r e H.
  induction HX as [x r0 x' c HR Hi | x r0 x1 c1 rs x' c HR Hi HX IH]; intros f ms r e H Hc Hup Htp.
  - destruct f as [|f]; [discriminate|]. cbn [ll_exchange] in H.
    destruct (ll_resp m x) as [p maj mn st rs0 fs s b tr r1 e1| |] eqn:E; try discriminate.
    inversion Htp as [|? ? Htp0 _]; subst.
    assert (Hcn : bytes_eqb m s_CONNECT = true -> 200 <= rsp_status r0 < 300) by (rewrite Hc; discriminate).
    destruct (node_resp_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E HR Hcn Htp0)
      as (_ & Ev & Est & Ers & Efs & Eb & Etr & ->).
    assert (Hr0 : as_rsp (maj, mn, st, rs0, fs, b, tr) = r0).
    { destruct r0; cbn in *; subst; reflexivity. }
    destruct (is_1xx st) eqn:E1.
    + assert (E101 : (st =? 101) = true).
      { rewrite Est in Hi. unfold interim_up, interim in Hi. unfold is_1xx in E1. rewrite E1 in Hi.
        destruct (st =? 101); [reflexivity|discriminate]. }
      assert (Eu : e1 = MUpgrade) by (apply (ll_resp_end _ _ _ _ _ _ _ _ _ _ _ _ _ E); rewrite E101, orb_true_r; reflexivity).
      subst e1. injection H as <- <- <-. split; [cbn [map]; rewrite Hr0; reflexivity|reflexivity].
    + injection H as <- <- <-. split; [cbn [map]; rewrite Hr0; reflexivity|reflexivity].
  - destruct f as [|f]; [discriminate|]. cbn [ll_exchange] in H.
    destruct (ll_resp m x) as [p maj mn st rs0 fs s b tr r1 e1| |] eqn:E; try discriminate.
    inversion Htp as [|? ? Htp0 Htp1]; subst.
    assert (Hcn : bytes_eqb m s_CONNECT = true -> 200 <= rsp_status r0 < 300) by (rewrite Hc; discriminate).
    destruct (node_resp_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E HR Hcn Htp0)
      as (_ & Ev & Est & Ers & Efs & Eb & Etr & ->).
    assert (Hr0 : as_rsp (maj, mn, st, rs0, fs, b, tr) = r0).
    { destruct r0; cbn in *; subst; reflexivity. }
    assert (Hint : interim st = true).
    { rewrite Est in Hi. destruct Hup as [-> | Hf].
      - rewrite interim_up_true in Hi. exact Hi.
      - apply Forall_inv in Hf as H101. rewrite Est in H101. unfold interim_up in Hi.
        apply orb_true_iff in Hi as [Hi|Hi]; [exact Hi|].
        apply andb_true_iff in Hi as [_ Hi]. apply Nat.eqb_eq in Hi. contradiction. }
    unfold interim in Hint. apply andb_true_iff in Hint as [E1 E101]. apply negb_true_iff in E101.
    change ((100 <=? st) && (st <? 200)) with (is_1xx st) in E1. rewrite E1 in H.
    assert (Eu : e1 <> MUpgrade).
    { intros Eu. apply (ll_resp_end _ _ _ _ _ _ _ _ _ _ _ _ _ E) in Eu. rewrite Hc, E101 in Eu. discriminate. }
    destruct e1; [|discriminate|contradiction].
    destruct (ll_exchange f m r1) as [ms' r' e'| |] eqn:E2; try discriminate. injection H as <- <- <-.
    assert (Hup' : up = true \/ Forall (fun q => rsp_status q <> 101) rs).
    { destruct Hup as [Hu|Hf]; [left; exact Hu|right; inversion Hf; assumption]. }
    destruct (IH f _ _ _ E2 Hc Hup' Htp1) as [<- ->]. split; [cbn [map]; rewrite Hr0; reflexivity|reflexivity].
Qed.
