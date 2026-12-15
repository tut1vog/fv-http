(** * nginx 1.31.10: a request, from the first byte to the end of its body.

    [ngx_req] composes the request line ([NgxReqLine]), the header lines
    ([NgxHeaders]) and the chunked parser ([NgxChunked]) with the checks
    nginx makes around them, transcribed from src/http/ngx_http_request.c
    (release-1.31.10, default configuration: allow_connect off,
    underscores_in_headers off, ignore_invalid_headers on):
    - [ngx_http_process_request_line]: the host of an absolute-form or
      CONNECT target goes through [ngx_http_validate_host]; an HTTP/0.9
      request has no header section;
    - the header handlers of [ngx_http_headers_in]: Host is validated and
      may occur once ([ngx_http_process_host]); the headers handled by
      [ngx_http_process_unique_header_line] may occur once; Connection
      sets the connection type by a case-insensitive substring search for
      "close", then "keep-alive" ([ngx_http_process_connection]);
    - [ngx_http_process_request_header]: Host required from HTTP/1.1 on;
      Content-Length through [ngx_atoof] (digits only, below 2^63);
      Transfer-Encoding only from HTTP/1.1 on, and only the exact value
      "chunked" (case-insensitive), never with Content-Length (any other
      value: 501); CONNECT refused (405, allow_connect off); TRACE refused
      (405);
    - [ngx_http_handler]: the keepalive decision from the connection type
      and the version;
    - the body ([ngx_http_read_client_request_body] and
      [ngx_http_discard_request_body] frame it the same way):
      Content-Length bytes, or [ngx_chunked].

    Left out, each only makes nginx reject more: the URI normalization of
    [ngx_http_process_request_uri] (e.g. "/../" above the root), buffer
    sizes and header counts, and per-location limits.  So [ngx_req] accepts
    a superset of what nginx accepts, with the same results on what both
    accept, and every agreement theorem below holds for nginx itself.

    Main results:
    - [ngx_req_agree]: framing agreement with every RFC receiver whose
      profile reads lines the way the component theorems need
      ([ngx_agree_profile]).
    - [ngx_dev_*]: deviations that only show at the level of the whole
      request, each with a witness that nginx accepts and no profile does,
      or (persistence) that nginx keeps open where every profile closes. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Exec Main Mono Complete Ambiguity
  NgxChunked NgxHeaders NgxReqLine.
From FvHttp Require HapChunked Client.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Definition ieq (u s : bytes) : bool := bytes_eqb (lower u) s.

(** ** [ngx_http_validate_host] *)

Inductive vh := VStart | VHost | VIp | VEnd | VPort (port : nat).

Definition host_char (b : byte) : bool :=
  NgxReqLine.is_digit b || in_rng 65 90 b || in_rng 97 122 b ||
  existsb (byte_eqb b) [x2d; x2e; x5f; x7e; x21; x24; x26; x27; x28; x29; x2a; x2b; x2c; x3b; x3d; x25].
Definition ip_lit_char (b : byte) : bool :=
  NgxReqLine.is_digit b || in_rng 65 90 b || in_rng 97 122 b ||
  existsb (byte_eqb b) [x3a; x2d; x2e; x5f; x7e; x21; x24; x26; x27; x28; x29; x2a; x2b; x2c; x3b; x3d].

(** State, position, position of the last dot (None: none yet), length of
    the host part. *)
Fixpoint vh_run (st : vh) (i : nat) (dot : option nat) (hl : option nat) (u : bytes) : option (vh * option nat * option nat) :=
  match u with
  | [] => Some (st, dot, hl)
  | ch :: u' =>
      let dot_ok := match dot with Some d => negb (S d =? i) | None => true end in
      match st with
      | VStart | VHost =>
          if (match st with VStart => byte_eqb ch x5b | _ => false end) then vh_run VIp (S i) dot hl u'
          else if byte_eqb ch x3a then vh_run (VPort 0) (S i) dot (Some i) u'
          else if byte_eqb ch x2e then (if dot_ok then vh_run VHost (S i) (Some i) hl u' else None)
          else if host_char ch then vh_run VHost (S i) dot hl u'
          else None
      | VIp =>
          if byte_eqb ch x5d then vh_run VEnd (S i) dot (Some (S i)) u'
          else if byte_eqb ch x2e then (if dot_ok then vh_run VIp (S i) (Some i) hl u' else None)
          else if ip_lit_char ch then vh_run VIp (S i) dot hl u'
          else None
      | VEnd => if byte_eqb ch x3a then vh_run (VPort 0) (S i) dot hl u' else None
      | VPort port =>
          if NgxReqLine.is_digit ch then
            let d := bnat ch - 48 in
            if (6553 <=? port) && ((6553 <? port) || (5 <? d)) then None
            else vh_run (VPort (port * 10 + d)) (S i) dot hl u'
          else None
      end
  end.

Definition validate_host (u : bytes) : bool :=
  match vh_run VStart 0 None None u with
  | None => false
  | Some (VIp, _, _) => false
  | Some (_, dot, hl) =>
      let len := match hl with Some k => k | None => length u end in
      let len' := match dot with Some d => if S d =? len then len - 1 else len | None => len end in
      negb (len' =? 0)
  end.

Example validate_host_smoke :
  map validate_host [s2b "a"; s2b "a.b:80"; s2b "a..b"; s2b "."; s2b ""; s2b "[::1]:8080";
                     s2b "a:65536"; s2b "a b"; s2b "a%zz"; s2b "a_b."; s2b "[::1"] =
  [true; true; false; false; false; true; false; false; true; true; false].
Proof. vm_compute. reflexivity. Qed.

(** The bytes the request-line parser delimits as the host
    ([r->host_start] .. [r->host_end]) and [ngx_http_process_request_line]
    hands to [ngx_http_validate_host]: in an absolute-form target, from
    after "scheme://" up to the "/" or "?" that starts the path, or to the
    end of the target; for CONNECT, the whole target.  In both cases this
    includes the port: [sw_host_end] does not set [host_end] at ":", only
    [sw_port] does, after the digits (src/http/ngx_http_parse.c), so
    [ngx_http_validate_host] also checks the port ("h:99999" is a 400).
    [None]: no host (origin-form).  That this is what the C code passes is
    [BridgeReqLine.reqline_bridge] (bridge/). *)
Fixpoint upto_path (u : bytes) : bytes :=
  match u with
  | b :: u' => if byte_eqb b x2f || byte_eqb b x3f then [] else b :: upto_path u'
  | [] => []
  end.
Fixpoint after_scheme (u : bytes) : option bytes :=
  match u with
  | x3a :: x2f :: x2f :: r => Some r
  | _ :: u' => after_scheme u'
  | [] => None
  end.
Definition rl_host (m t : bytes) : option bytes :=
  if bytes_eqb m (s2b "CONNECT") then Some t
  else match t with x2f :: _ => None | _ => option_map upto_path (after_scheme t) end.

Example rl_host_port :
  map (fun t => option_map validate_host (rl_host (s2b "GET") (s2b t)))
      ["http://h:80/"; "http://h:99999/"; "http://h:99999"; "http://[::1]:65536?a"; "/a:99999"]
  = [Some true; Some false; Some false; Some false; None].
Proof. vm_compute. reflexivity. Qed.

(** ** [ngx_atoof] *)

Definition max_off : N := 9223372036854775807%N.

(** The overflow test [value >= cutoff && (value > cutoff || digit > cutlim)]
    is [value * 10 + digit > NGX_MAX_OFF_T_VALUE]. *)
Fixpoint atoof_go (acc : N) (u : bytes) : option N :=
  match u with
  | [] => Some acc
  | b :: u' =>
      if negb (NgxReqLine.is_digit b) then None
      else let v := (acc * 10 + N.of_nat (bnat b - 48))%N in
           if (max_off <? v)%N then None else atoof_go v u'
  end.
Definition atoof (u : bytes) : option N := match u with [] => None | _ => atoof_go 0%N u end.

(** ** The header handlers *)

Definition unique_names : list bytes :=
  map s2b ["if-modified-since"; "if-unmodified-since"; "if-match"; "if-none-match"; "content-length";
           "content-range"; "if-range"; "transfer-encoding"; "expect"; "authorization"; "proxy-authorization"].

Definition ctype_none := 0.
Definition ctype_close := 1.
Definition ctype_keep := 2.

(** [ngx_strcasestrn]: a case-insensitive substring search. *)
Fixpoint has_sub (s : bytes) (u : bytes) : bool :=
  match u with
  | [] => is_nil s
  | _ :: u' => (bytes_eqb (firstn (length s) (lower u)) s && (length s <=? length u)) || has_sub s u'
  end.

Record nix := mkNix { n_host : option bytes; n_cl : option bytes; n_te : option bytes; n_ctype : nat;
                      n_seen : list bytes }.
Definition nix0 : nix := mkNix None None None ctype_none [].

Definition seen (n : bytes) (s : nix) : bool := existsb (bytes_eqb n) (n_seen s).

(** One header line through its handler; [None] is a 400. *)
Definition handle (s : nix) (f : field) : option nix :=
  let n := lower (fst f) in
  let v := snd f in
  let s1 := mkNix (n_host s) (n_cl s) (n_te s) (n_ctype s) (n :: n_seen s) in
  if bytes_eqb n (s2b "host") then
    if seen n s || negb (validate_host v) then None
    else Some (mkNix (Some v) (n_cl s) (n_te s) (n_ctype s) (n_seen s1))
  else if existsb (bytes_eqb n) unique_names then
    if seen n s then None
    else Some (mkNix (n_host s)
                     (if bytes_eqb n (s2b "content-length") then Some v else n_cl s)
                     (if bytes_eqb n (s2b "transfer-encoding") then Some v else n_te s)
                     (n_ctype s) (n_seen s1))
  else if bytes_eqb n (s2b "connection") then
    Some (mkNix (n_host s) (n_cl s) (n_te s)
                (if has_sub (s2b "close") v then ctype_close
                 else if has_sub (s2b "keep-alive") v then ctype_keep else n_ctype s)
                (n_seen s))
  else Some s.

Fixpoint handle_all (s : nix) (fs : list field) : option nix :=
  match fs with
  | [] => Some s
  | f :: fs' => match handle s f with Some s' => handle_all s' fs' | None => None end
  end.

(** ** The request *)

Inductive nreq :=
| NAccept (m t : bytes) (v : nat * nat) (fs : list field) (body : bytes) (rest : bytes) (close : bool)
| NErr
| NMore.

Definition ver11 (v : nat * nat) : bool := (1 <=? fst v) && (1 <=? snd v).

Definition ngx_req (lim : nat) (x : bytes) : nreq :=
  match ngx_reqline x with
  | LErr => NErr
  | LMore => NMore
  | LDone (m, t, v) x1 =>
      if match rl_host m t with Some h => negb (validate_host h) | None => false end then NErr
      else if (fst v =? 0) then NAccept m t v [] [] x1 true                (* HTTP/0.9 *)
      else
      match ngx_headers x1 with
      | HErr => NErr
      | HMore => NMore
      | HDone fs x2 =>
          match handle_all nix0 fs with
          | None => NErr
          | Some s =>
              if (match n_host s with None => true | Some _ => false end) && ver11 v then NErr
              else
              let cl := match n_cl s with Some u => Some (atoof u) | None => None end in
              if (match cl with Some None => true | _ => false end) then NErr
              else if (match n_te s with Some _ => true | None => false end) && negb (ver11 v) then NErr
              else if (match n_te s with Some u => negb (ieq u (s2b "chunked")) | None => false end) then NErr
              else if (match n_te s, n_cl s with Some _, Some _ => true | _, _ => false end) then NErr
              else if bytes_eqb m (s2b "CONNECT") || bytes_eqb m (s2b "TRACE") then NErr
              else
                let keep := if n_ctype s =? ctype_close then false
                            else if n_ctype s =? ctype_keep then true
                            else ver11 v in
                match n_te s, cl with
                | Some _, _ =>
                    match ngx_chunked lim x2 with
                    | NDone b r => NAccept m t v fs b r (negb keep)
                    | NError => NErr
                    | NAgain => NMore
                    end
                | None, Some (Some kn) =>
                    let k := N.to_nat kn in
                    if length x2 <? k then NMore else NAccept m t v fs (firstn k x2) (skipn k x2) (negb keep)
                | None, _ => NAccept m t v fs [] x2 (negb keep)
                end
          end
      end
  end.

(** *** Smoke tests *)

Definition crlf : bytes := [CR; LF].
Definition req_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.
Definition lim0 : nat := 4096.

Definition acc_view (o : nreq) : option (bytes * bytes * bool) :=
  match o with NAccept _ _ _ _ b r c => Some (b, r, c) | _ => None end.

Example ngx_req_smoke :
  map (fun x => acc_view (ngx_req lim0 x))
    [req_of ["POST /p HTTP/1.1"; "Host: a"; "Content-Length: 3"] (s2b "abcX");
     req_of ["POST /p HTTP/1.1"; "Host: a"; "Transfer-Encoding: Chunked"] (s2b "1" ++ crlf ++ s2b "z" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "Y");
     req_of ["POST /p HTTP/1.1"; "Host: a"; "Content-Length: 3"; "Transfer-Encoding: chunked"] [];
     req_of ["GET / HTTP/1.1"] [];
     req_of ["GET / HTTP/1.0"] [];
     req_of ["GET / HTTP/1.0"; "Connection: Keep-Alive"] [];
     req_of ["GET / HTTP/1.1"; "Host: a"; "Host: a"] [];
     req_of ["GET / HTTP/1.1"; "Host: a"; "Content-Length: 1"; "Content-Length: 1"] (s2b "x");
     req_of ["GET / HTTP/1.1"; "Host: a"; "Content-Length: +1"] (s2b "x");
     req_of ["GET / HTTP/1.1"; "Host: a"; "Transfer-Encoding: gzip, chunked"] [];
     req_of ["GET / HTTP/1.0"; "Transfer-Encoding: chunked"] [];
     req_of ["GET http://a..b/ HTTP/1.1"; "Host: a"] [];
     req_of ["TRACE / HTTP/1.1"; "Host: a"] []] =
  [Some (s2b "abc", s2b "X", false); Some (s2b "z", s2b "Y", false); None; None;
   Some ([], [], true); Some ([], [], false); None; None; None; None; None; None; None].
Proof. vm_compute. reflexivity. Qed.

(** ** The request line: nginx's and any receiver's agree *)

Definition ncrlf (b : byte) : bool := negb (byte_eqb b CR || byte_eqb b LF).

Lemma all_app' P u v : NgxReqLine.all P (u ++ v) <-> NgxReqLine.all P u /\ NgxReqLine.all P v.
Proof. unfold NgxReqLine.all. apply Forall_app. Qed.

Lemma all_imp (P Q : byte -> bool) u : (forall b, P b = true -> Q b = true) -> NgxReqLine.all P u -> NgxReqLine.all Q u.
Proof. intros H. unfold NgxReqLine.all. apply Forall_impl. exact H. Qed.

Ltac bytes_fact := intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity].

Lemma mc_ncrlf : forall b, method_char b = true -> ncrlf b = true. Proof. bytes_fact. Qed.
Lemma mc_nlws : forall b, method_char b = true -> not_lws b = true. Proof. bytes_fact. Qed.
Lemma sp_ncrlf : forall b, b_is SP b = true -> ncrlf b = true. Proof. bytes_fact. Qed.
Lemma sp_lws : forall b, b_is SP b = true -> is_lenient_ws b = true. Proof. bytes_fact. Qed.
Lemma sp_nlws_false : forall b, b_is SP b = true -> not_lws b = false. Proof. bytes_fact. Qed.
Lemma ub_ncrlf : forall b, uri_byte b = true -> ncrlf b = true. Proof. bytes_fact. Qed.
Lemma ub_nlws : forall b, uri_byte b = true -> not_lws b = true. Proof. bytes_fact. Qed.
Lemma dg_ncrlf : forall b, NgxReqLine.is_digit b = true -> ncrlf b = true. Proof. bytes_fact. Qed.
Lemma dg_nlws : forall b, NgxReqLine.is_digit b = true -> not_lws b = true. Proof. bytes_fact. Qed.
Lemma rc_ub : forall b, reg_char b = true -> uri_byte b = true. Proof. bytes_fact. Qed.
Lemma ic_ub : forall b, ip_char b = true -> uri_byte b = true. Proof. bytes_fact. Qed.
Lemma sc_ub : forall b, scheme_char b = true -> uri_byte b = true. Proof. bytes_fact. Qed.
Lemma al_ub : forall b, NgxReqLine.is_alpha b = true -> uri_byte b = true. Proof. bytes_fact. Qed.
Lemma dg_ub : forall b, NgxReqLine.is_digit b = true -> uri_byte b = true. Proof. bytes_fact. Qed.

Lemma nhost_ub h : NHost h -> NgxReqLine.all uri_byte h.
Proof.
  destruct 1 as [h Hh|ipc Hi].
  - exact (all_imp _ _ _ rc_ub Hh).
  - constructor; [reflexivity|]. apply all_app'. split; [exact (all_imp _ _ _ ic_ub Hi)|]. constructor; [reflexivity|constructor].
Qed.

Lemma ntarget_ub t ue : NTarget t ue -> t <> [] /\ NgxReqLine.all uri_byte t.
Proof.
  destruct 1 as [u Hu|a s h po r Ha Hs Hh Hpo Hr].
  - split; [discriminate|]. constructor; [reflexivity|exact Hu].
  - split; [discriminate|]. constructor; [exact (al_ub _ Ha)|].
    repeat (apply all_app'; split).
    + exact (all_imp _ _ _ sc_ub Hs).
    + repeat constructor.
    + exact (nhost_ub _ Hh).
    + destruct Hpo as [->|(ds & -> & Hd)]; [constructor|]. constructor; [reflexivity|exact (all_imp _ _ _ dg_ub Hd)].
    + destruct Hr as [->|(b & u & -> & Hb & Hu)]; [constructor|].
      constructor; [destruct Hb as [->| ->]; reflexivity|exact Hu].
Qed.

Lemma ctarget_ub t : CTarget t -> t <> [] /\ NgxReqLine.all uri_byte t.
Proof.
  destruct 1 as [h ds Hh Hne Hd]. split; [destruct h; discriminate|].
  apply all_app'. split; [exact (nhost_ub _ Hh)|]. constructor; [reflexivity|exact (all_imp _ _ _ dg_ub Hd)].
Qed.

Lemma target_ub m t ue : (if is_connect (rev m) then CTarget t else NTarget t ue) -> t <> [] /\ NgxReqLine.all uri_byte t.
Proof. destruct (is_connect (rev m)); [apply ctarget_ub|apply ntarget_ub]. Qed.

Lemma span_all' P u : NgxReqLine.all P u -> span P u = (u, []).
Proof. induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite Hb, IH. reflexivity. Qed.

Lemma ne_head P u : u <> [] -> NgxReqLine.all P u -> exists b u', u = b :: u' /\ P b = true.
Proof. intros Hn Ha. destruct u as [|b u']; [congruence|]. inversion Ha; subst. eauto. Qed.

Lemma nlws_false b : not_lws b = true -> is_lenient_ws b = false.
Proof. unfold not_lws. destruct (is_lenient_ws b); [discriminate|reflexivity]. Qed.
Lemma lws_not b : is_lenient_ws b = true -> not_lws b = false.
Proof. unfold not_lws. intros ->. reflexivity. Qed.

(** [reqline_exec] on leading whitespace and an nginx line: the method and
    the target are nginx's. *)
Lemma ngx_rl_exec w c m t v rl :
  NgxReqLine.all is_lenient_ws w -> NgxLine c (m, t, v) -> reqline_exec lenient (w ++ c) = Some rl ->
  fst (fst rl) = m /\ snd (fst rl) = t /\ fst v = 1.
Proof.
  intros Hw Hc. unfold reqline_exec.
  inversion Hc as [m0 w1 t0 ue w2 mi w3 Hm0 Hm Hw10 Hw1 Ht Hw20 Hw2 Hmi0 Hmi Hmi9 Hw3
                  |w1 t0 ue w3 Hw10 Hw1 Ht Hw3 Hor]; subst.
  - destruct (target_ub _ _ _ Ht) as [Ht0 Htu].
    destruct (ne_head _ _ Hm0 Hm) as (bm & m' & Em & Hbm).
    destruct (ne_head _ _ Hw10 Hw1) as (b1 & w1' & Ew1 & Hb1).
    destruct (ne_head _ _ Ht0 Htu) as (bt & t' & Et & Hbt).
    destruct (ne_head _ _ Hw20 Hw2) as (b2 & w2' & Ew2 & Hb2).
    rewrite (span_app is_lenient_ws w) by (exact Hw || (rewrite Em; simpl; apply nlws_false, mc_nlws, Hbm)).
    rewrite (span_app not_lws m) by ((eapply all_imp; [exact mc_nlws|exact Hm]) || (rewrite Ew1; simpl; apply sp_nlws_false, Hb1)).
    rewrite (span_app is_lenient_ws w1) by ((eapply all_imp; [exact sp_lws|exact Hw1]) || (rewrite Et; simpl; apply nlws_false, ub_nlws, Hbt)).
    rewrite (span_app not_lws t) by ((eapply all_imp; [exact ub_nlws|exact Htu]) || (rewrite Ew2; simpl; apply sp_nlws_false, Hb2)).
    rewrite (span_app is_lenient_ws w2) by ((eapply all_imp; [exact sp_lws|exact Hw2]) || reflexivity).
    rewrite (app_assoc http_1_dot mi w3).
    rewrite (span_app not_lws (http_1_dot ++ mi)).
    2:{ apply all_app'. split; [repeat constructor|exact (all_imp _ _ _ dg_nlws Hmi)]. }
    2:{ destruct w3 as [|b3 w3']; [exact I|]. inversion Hw3; subst. apply sp_nlws_false. assumption. }
    rewrite (span_all' is_lenient_ws w3) by (eapply all_imp; [exact sp_lws|exact Hw3]).
    cbn [is_nil andb]. destruct (_ && _ && _ && _ && _ && _); [|discriminate].
    intros H. injection H as <-. cbn. auto.
  - destruct (ntarget_ub _ _ Ht) as [Ht0 Htu].
    destruct (ne_head _ _ Hw10 Hw1) as (b1 & w1' & Ew1 & Hb1).
    destruct (ne_head _ _ Ht0 Htu) as (bt & t' & Et & Hbt).
    rewrite (span_app is_lenient_ws w) by (exact Hw || reflexivity).
    rewrite (span_app not_lws get_bytes) by (repeat constructor || (rewrite Ew1; simpl; apply sp_nlws_false, Hb1)).
    rewrite (span_app is_lenient_ws w1) by ((eapply all_imp; [exact sp_lws|exact Hw1]) || (rewrite Et; simpl; apply nlws_false, ub_nlws, Hbt)).
    rewrite (span_app not_lws t) by ((eapply all_imp; [exact ub_nlws|exact Htu]) ||
      (destruct w3 as [|b3 w3']; [exact I|]; inversion Hw3; subst; apply sp_nlws_false; assumption)).
    rewrite (span_all' is_lenient_ws w3) by (eapply all_imp; [exact sp_lws|exact Hw3]).
    cbn [span]. replace (matchb HTTP_version []) with false by (vm_compute; reflexivity).
    rewrite andb_false_r. cbn [andb]. discriminate.
Qed.

Lemma ngxline_ncrlf c rl : NgxLine c rl -> c <> [] /\ NgxReqLine.all ncrlf c.
Proof.
  intros Hc. inversion Hc as [m0 w1 t0 ue w2 mi w3 Hm0 Hm Hw10 Hw1 Ht Hw20 Hw2 Hmi0 Hmi Hmi9 Hw3
                             |w1 t0 ue w3 Hw10 Hw1 Ht Hw3 Hor]; subst.
  - destruct (target_ub _ _ _ Ht) as [_ Htu]. split; [destruct m0; [congruence|discriminate]|].
    repeat (apply all_app'; split).
    + exact (all_imp _ _ _ mc_ncrlf Hm).
    + exact (all_imp _ _ _ sp_ncrlf Hw1).
    + exact (all_imp _ _ _ ub_ncrlf Htu).
    + exact (all_imp _ _ _ sp_ncrlf Hw2).
    + repeat constructor.
    + exact (all_imp _ _ _ dg_ncrlf Hmi).
    + exact (all_imp _ _ _ sp_ncrlf Hw3).
  - destruct (ntarget_ub _ _ Ht) as [_ Htu]. split; [discriminate|].
    repeat (apply all_app'; split).
    + repeat constructor.
    + exact (all_imp _ _ _ sp_ncrlf Hw1).
    + exact (all_imp _ _ _ ub_ncrlf Htu).
    + exact (all_imp _ _ _ sp_ncrlf Hw3).
Qed.

Lemma split_lf_ncrlf u y : NgxReqLine.all ncrlf u -> split_lf (u ++ LF :: y) = Some (u, y).
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl.
  replace (byte_eqb b LF) with false by (destruct b; vm_compute in Hb |- *; first [reflexivity|discriminate Hb]).
  rewrite IH. reflexivity.
Qed.

Lemma split_lf_crs k v : split_lf (repeat CR k ++ v) =
  match split_lf v with Some (r, z) => Some (repeat CR k ++ r, z) | None => None end.
Proof.
  induction k as [|k IH]; simpl; [destruct (split_lf v) as [[]|]; reflexivity|].
  rewrite IH. destruct (split_lf v) as [[]|]; reflexivity.
Qed.

Lemma strip_cr_tail u c : c <> [] -> NgxReqLine.all ncrlf c -> strip_cr (u ++ c) = None.
Proof.
  intros Hn Hc. unfold strip_cr. rewrite rev_app_distr.
  destruct (rev c) as [|b r] eqn:E; [apply (f_equal (@rev byte)) in E; rewrite rev_involutive in E; simpl in E; congruence|].
  assert (Hb : In b c) by (apply in_rev; rewrite E; left; reflexivity).
  unfold NgxReqLine.all in Hc. rewrite Forall_forall in Hc. specialize (Hc b Hb). simpl.
  replace (byte_eqb b CR) with false by (destruct b; vm_compute in Hc |- *; first [reflexivity|discriminate Hc]).
  reflexivity.
Qed.

Lemma strip_cr_snoc u : strip_cr (u ++ [CR]) = Some u.
Proof.
  unfold strip_cr. rewrite rev_app_distr. cbn [rev app]. rewrite (proj2 (byte_eqb_eq CR CR) eq_refl), rev_involutive. reflexivity.
Qed.

Lemma map_sub_ncrlf c : NgxReqLine.all ncrlf c -> map (sub_byte CR SP) c = c.
Proof.
  induction 1 as [|b c Hb _ IH]; [reflexivity|]. simpl. rewrite IH. unfold sub_byte.
  replace (byte_eqb b CR) with false by (destruct b; vm_compute in Hb |- *; first [reflexivity|discriminate Hb]). reflexivity.
Qed.

Lemma map_sub_crs k : map (sub_byte CR SP) (repeat CR k) = repeat SP k.
Proof. induction k as [|k IH]; [reflexivity|]. simpl. rewrite IH. reflexivity. Qed.

Definition wsv (p : Profile) (k : nat) : bytes := if bare_cr_start p then repeat SP k else repeat CR k.

Lemma wsv_lws p k : NgxReqLine.all is_lenient_ws (wsv p k).
Proof. unfold wsv. destruct (bare_cr_start p); induction k; constructor; auto. Qed.

Lemma split_lf_nolf u y : Forall (fun b => byte_eqb b LF = false) u -> split_lf (u ++ LF :: y) = Some (u, y).
Proof. induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite Hb, IH. reflexivity. Qed.

Lemma ncrlf_nolf u : NgxReqLine.all ncrlf u -> Forall (fun b => byte_eqb b LF = false) u.
Proof.
  apply Forall_impl. intros b Hb. destruct b; vm_compute in Hb |- *; first [reflexivity|discriminate Hb].
Qed.

(** The line that holds the request line: [k] CR bytes, then the nginx line. *)
Lemma pline_straddle p k c eol x1 c' y :
  c <> [] -> NgxReqLine.all ncrlf c -> NgxReqLine.eol_ok eol ->
  pline p PStart (repeat CR k ++ c ++ eol ++ x1) = LOk c' y -> c' = wsv p k ++ c /\ y = x1.
Proof.
  intros Hn Hc He. unfold pline, line, next_line. cbn [bare_lf bare_cr].
  rewrite split_lf_crs. pose proof (ncrlf_nolf _ Hc) as Hl.
  destruct He as [-> | ->].
  - replace (c ++ [CR; LF] ++ x1) with ((c ++ [CR]) ++ LF :: x1) by (rewrite <- app_assoc; reflexivity).
    rewrite split_lf_nolf by (apply Forall_app; split; [exact Hl|repeat constructor]).
    rewrite app_assoc, strip_cr_snoc. unfold wsv.
    destruct (bare_cr_start p); intros H; injection H as <- <-; split; try reflexivity.
    rewrite map_app, map_sub_crs, map_sub_ncrlf by exact Hc. reflexivity.
  - cbn [app]. rewrite split_lf_nolf by exact Hl. rewrite strip_cr_tail by assumption.
    destruct (bare_lf_start p); [|discriminate]. unfold wsv.
    destruct (bare_cr_start p); intros H; injection H as <- <-; split; try reflexivity.
    rewrite map_app, map_sub_crs, map_sub_ncrlf by exact Hc. reflexivity.
Qed.

(** A line inside the leading CR/LF bytes: only CRs, or nothing. *)
Lemma pline_lead p k y c' y' :
  pline p PStart (repeat CR k ++ LF :: y) = LOk c' y' -> y' = y /\ NgxReqLine.all is_lenient_ws c'.
Proof.
  unfold pline, line, next_line. cbn [bare_lf bare_cr].
  rewrite split_lf_nolf by (induction k; constructor; auto).
  assert (Hw : forall j, NgxReqLine.all is_lenient_ws (repeat CR j)) by (induction j; constructor; auto).
  assert (Hs : forall j, NgxReqLine.all is_lenient_ws (repeat SP j)) by (induction j; constructor; auto).
  destruct k as [|k].
  - cbn. destruct (bare_lf_start p); [|discriminate]. intros H; injection H as <- <-. split; [reflexivity|].
    destruct (bare_cr_start p); constructor.
  - replace (repeat CR (S k)) with (repeat CR k ++ [CR]) by (simpl; symmetry; apply repeat_cons).
    rewrite strip_cr_snoc. intros H; injection H as <- <-. split; [reflexivity|].
    destruct (bare_cr_start p); [rewrite map_sub_crs|]; auto.
Qed.

Lemma reqline_ws u : NgxReqLine.all is_lenient_ws u -> reqline_exec lenient u = None.
Proof.
  intros H. unfold reqline_exec. rewrite (span_all' _ _ H). cbn [span is_nil andb].
  replace (matchb method_r []) with false by (vm_compute; reflexivity). reflexivity.
Qed.

Lemma ReqLine_ws p u rl : NgxReqLine.all is_lenient_ws u -> ~ ReqLine p u rl.
Proof.
  intros Hu H. apply (ReqLine_mono p lenient (profile_le_lenient p)) in H.
  apply reqline_exec_complete in H. rewrite reqline_ws in H by exact Hu. discriminate.
Qed.

Lemma crlf_split lead : NgxReqLine.all is_crlf lead ->
  (exists k l, lead = repeat CR k ++ LF :: l /\ NgxReqLine.all is_crlf l /\ length l < length lead) \/
  (exists k, lead = repeat CR k).
Proof.
  induction 1 as [|b l Hb Hl IH].
  - right. exists 0. reflexivity.
  - unfold is_crlf, b_is in Hb. apply orb_true_iff in Hb as [Hb|Hb]; apply byte_eqb_eq in Hb; subst b.
    + destruct IH as [(k & l' & -> & Hl' & Hlen)|(k & ->)].
      * left. exists (S k), l'. split; [reflexivity|split; [exact Hl'|]]. simpl. rewrite length_app. simpl. lia.
      * right. exists (S k). reflexivity.
    + left. exists 0, l. split; [reflexivity|split; [exact Hl|simpl; lia]].
Qed.

(** Whenever some profile's [Head] accepts an input that nginx reads as a
    request line, both read the same method and target, the version is
    HTTP/1.x (not HTTP/0.9), and the field section starts at the same
    byte. *)
Theorem ngx_rl_agree p x m t v x1 m' t' v' fs x2 :
  NgxRL x (m, t, v) x1 -> Head p x (m', t', v') fs x2 ->
  m' = m /\ t' = t /\ fst v = 1 /\ Fields p PFields None true x1 fs x2.
Proof.
  intros (lead & c & eol & -> & Hld & Hc & He).
  destruct (ngxline_ncrlf _ _ Hc) as [Hcn Hca].
  remember (length lead) as n eqn:En. revert lead En Hld fs x2.
  induction n as [n IH] using lt_wf_ind. intros lead En Hld fs x2 H.
  destruct (crlf_split lead Hld) as [(k & l & -> & Hl & Hlen)|(k & ->)].
  - rewrite <- app_assoc in H. cbn [app] in H.
    inversion H as [x0 x1' rl0 fs0 x0' _ E0 Hh | x0 c0 x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + apply pline_lead in E0 as [-> _]. exact (IH (length l) Hlen l eq_refl Hl _ _ Hh).
    + apply pline_lead in E0 as [-> Hw]. exfalso. exact (ReqLine_ws _ _ _ Hw Hr).
  - inversion H as [x0 x1' rl0 fs0 x0' _ E0 Hh | x0 c0 x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + apply pline_straddle in E0 as [E0 _]; [|exact Hcn|exact Hca|exact He].
      apply (f_equal (@length byte)) in E0. rewrite length_app in E0. destruct c; [congruence|simpl in E0; lia].
    + apply pline_straddle in E0 as [-> ->]; [|exact Hcn|exact Hca|exact He].
      apply (ReqLine_mono p lenient (profile_le_lenient p)) in Hr. apply reqline_exec_complete in Hr.
      destruct (ngx_rl_exec _ _ _ _ _ _ (wsv_lws p k) Hc Hr) as (Hm & Ht & Hv). cbn in Hm, Ht. auto.
Qed.

(** ** Field values: nginx's and the RFC receiver's *)

Lemma alnum_dash_lower : forall b, alnum_dash (lower_byte b) = alnum_dash b.
Proof. intros b; destruct b; reflexivity. Qed.

Lemma forallb_alnum_lower u : forallb alnum_dash (lower u) = forallb alnum_dash u.
Proof. induction u as [|b u IH]; [reflexivity|]. simpl. rewrite alnum_dash_lower, IH. reflexivity. Qed.

Lemma fv_nview n fs : forallb alnum_dash n = true -> field_values n (nview fs) = field_values n fs.
Proof.
  intros Hn. induction fs as [|f fs IH]; [reflexivity|]. unfold nview, field_values in *.
  change (filter (fun f0 => forallb alnum_dash (fst f0)) (f :: fs)) with
    (if forallb alnum_dash (fst f) then f :: filter (fun f0 => forallb alnum_dash (fst f0)) fs
     else filter (fun f0 => forallb alnum_dash (fst f0)) fs).
  change (filter (fun f0 => bytes_eqb (lower (fst f0)) n) (f :: fs)) with
    (if bytes_eqb (lower (fst f)) n then f :: filter (fun f0 => bytes_eqb (lower (fst f0)) n) fs
     else filter (fun f0 => bytes_eqb (lower (fst f0)) n) fs).
  destruct (forallb alnum_dash (fst f)) eqn:A; destruct (bytes_eqb (lower (fst f)) n) eqn:E.
  - cbn [filter map]. rewrite E. cbn [map]. rewrite IH. reflexivity.
  - cbn [filter]. rewrite E. exact IH.
  - apply bytes_eqb_eq in E. rewrite <- forallb_alnum_lower, E, Hn in A. discriminate.
  - exact IH.
Qed.

Definition tp (f : field) : field := (fst f, trim (snd f)).

Lemma fv_map_tp n fsn : field_values n (map tp fsn) = map trim (field_values n fsn).
Proof.
  induction fsn as [|f fs IH]; [reflexivity|]. unfold field_values in *. simpl.
  destruct (bytes_eqb (lower (fst f)) n); simpl; rewrite ?IH; reflexivity.
Qed.

Lemma fv_agree n fs fsn : forallb alnum_dash n = true -> map tp fsn = nview fs ->
  field_values n fs = map trim (field_values n fsn).
Proof. intros Hn E. rewrite <- (fv_nview n fs Hn), <- E. apply fv_map_tp. Qed.

(** ** The handlers keep at most one value of a unique header *)

Definition s_cl : bytes := s2b "content-length".
Definition s_te : bytes := s2b "transfer-encoding".

Definition n_val (nm : bytes) (s : nix) : option bytes := if bytes_eqb nm s_cl then n_cl s else n_te s.

Lemma handle_same nm s f s' : (nm = s_cl \/ nm = s_te) -> bytes_eqb (lower (fst f)) nm = false ->
  handle s f = Some s' -> n_val nm s' = n_val nm s /\ seen nm s' = seen nm s.
Proof.
  intros Hnm Hf. unfold handle, n_val, seen. cbv zeta.
  set (n := lower (fst f)) in *.
  assert (Hne : n <> nm) by (intros E; rewrite E, (proj2 (bytes_eqb_eq nm nm) eq_refl) in Hf; discriminate).
  assert (Hs : existsb (bytes_eqb nm) (n :: n_seen s) = existsb (bytes_eqb nm) (n_seen s)).
  { simpl. replace (bytes_eqb nm n) with false; [reflexivity|].
    symmetry. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. congruence. }
  destruct (bytes_eqb n (s2b "host")).
  - destruct (_ || _); [discriminate|]. intros H; injection H as <-. cbn [n_seen n_cl n_te]. rewrite Hs. auto.
  - destruct (existsb (bytes_eqb n) unique_names).
    + destruct (existsb (bytes_eqb n) (n_seen s)); [discriminate|]. intros H; injection H as <-. cbn [n_seen n_cl n_te]. rewrite Hs.
      split; [|reflexivity].
      assert (Hq : forall c, c = nm -> bytes_eqb n c = false).
      { intros c ->. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. congruence. }
      destruct Hnm as [-> | ->].
      * rewrite (proj2 (bytes_eqb_eq s_cl s_cl) eq_refl). rewrite (Hq (s2b "content-length") eq_refl). reflexivity.
      * replace (bytes_eqb s_te s_cl) with false by (vm_compute; reflexivity). rewrite (Hq (s2b "transfer-encoding") eq_refl). reflexivity.
    + destruct (bytes_eqb n (s2b "connection")); intros H; injection H as <-; cbn [n_seen n_cl n_te]; auto.
Qed.

Lemma handle_hit nm s f s' : (nm = s_cl \/ nm = s_te) -> bytes_eqb (lower (fst f)) nm = true ->
  handle s f = Some s' -> seen nm s = false /\ n_val nm s' = Some (snd f) /\ seen nm s' = true.
Proof.
  intros Hnm Hf. apply bytes_eqb_eq in Hf. unfold handle, n_val, seen. cbv zeta. rewrite Hf.
  destruct Hnm as [-> | ->].
  - replace (bytes_eqb s_cl (s2b "host")) with false by (vm_compute; reflexivity).
    replace (existsb (bytes_eqb s_cl) unique_names) with true by (vm_compute; reflexivity).
    destruct (existsb (bytes_eqb s_cl) (n_seen s)); [discriminate|]. intros H; injection H as <-.
    cbn [n_seen n_cl n_te]. rewrite (proj2 (bytes_eqb_eq s_cl s_cl) eq_refl).
    split; [reflexivity|split; [reflexivity|]]. cbn [existsb]. rewrite (proj2 (bytes_eqb_eq s_cl s_cl) eq_refl). reflexivity.
  - replace (bytes_eqb s_te (s2b "host")) with false by (vm_compute; reflexivity).
    replace (existsb (bytes_eqb s_te) unique_names) with true by (vm_compute; reflexivity).
    destruct (existsb (bytes_eqb s_te) (n_seen s)); [discriminate|]. intros H; injection H as <-.
    cbn [n_seen n_cl n_te]. replace (bytes_eqb s_te s_cl) with false by (vm_compute; reflexivity).
    replace (bytes_eqb s_te (s2b "content-length")) with false by (vm_compute; reflexivity).
    replace (bytes_eqb s_te (s2b "transfer-encoding")) with true by (vm_compute; reflexivity).
    split; [reflexivity|split; [reflexivity|]]. cbn [existsb]. rewrite (proj2 (bytes_eqb_eq s_te s_te) eq_refl). reflexivity.
Qed.

Lemma handle_all_val nm fs : forall s s', (nm = s_cl \/ nm = s_te) -> (n_val nm s <> None -> seen nm s = true) ->
  handle_all s fs = Some s' ->
  (n_val nm s' = n_val nm s /\ field_values nm fs = []) \/
  (n_val nm s = None /\ exists u, n_val nm s' = Some u /\ field_values nm fs = [u]).
Proof.
  induction fs as [|f fs IH]; intros s s' Hnm Hinv H.
  - injection H as <-. left. auto.
  - cbn [handle_all] in H. destruct (handle s f) as [s1|] eqn:E1; [|discriminate].
    unfold field_values. cbn [filter].
    destruct (bytes_eqb (lower (fst f)) nm) eqn:Ef.
    + destruct (handle_hit nm s f s1 Hnm Ef E1) as (Hs & Hv & Hs1).
      assert (Hn : n_val nm s = None) by (destruct (n_val nm s); [rewrite Hinv in Hs by discriminate; discriminate|reflexivity]).
      destruct (IH s1 s' Hnm (fun _ => Hs1) H) as [[Hv' Hf]|[Hc _]]; [|congruence].
      right. split; [exact Hn|]. exists (snd f). split; [congruence|]. cbn [map]. unfold field_values in Hf. rewrite Hf. reflexivity.
    + destruct (handle_same nm s f s1 Hnm Ef E1) as [Hv Hs].
      assert (Hinv1 : n_val nm s1 <> None -> seen nm s1 = true) by (rewrite Hv, Hs; exact Hinv).
      destruct (IH s1 s' Hnm Hinv1 H) as [[Hv' Hf]|[Hc Hr]].
      * left. split; [congruence|exact Hf].
      * right. split; [congruence|exact Hr].
Qed.

Corollary handle_all_val0 nm fs s : (nm = s_cl \/ nm = s_te) -> handle_all nix0 fs = Some s ->
  (n_val nm s = None /\ field_values nm fs = []) \/ (exists u, n_val nm s = Some u /\ field_values nm fs = [u]).
Proof.
  intros Hnm H. assert (H0 : n_val nm nix0 = None) by (destruct Hnm as [-> | ->]; reflexivity).
  destruct (handle_all_val nm fs nix0 s Hnm (fun Hc => False_ind _ (Hc H0)) H) as [[A B]|[_ C]]; [left|right].
  - rewrite A. auto.
  - exact C.
Qed.

(** ** Content-Length values *)

Lemma atoof_go_spec u : forall acc k, atoof_go acc u = Some k ->
  NgxReqLine.all NgxReqLine.is_digit u /\ N.to_nat k = fold_left (fun a b => a * 10 + (bnat b - 48)) u (N.to_nat acc).
Proof.
  induction u as [|b u IH]; intros acc k H.
  - injection H as <-. split; [constructor|reflexivity].
  - cbn [atoof_go] in H. destruct (NgxReqLine.is_digit b) eqn:D; [|discriminate]. cbn [negb] in H.
    destruct (max_off <? _)%N; [discriminate|].
    destruct (IH _ _ H) as [Ha Hk]. split; [constructor; assumption|]. rewrite Hk. cbn [fold_left]. f_equal. lia.
Qed.

Lemma atoof_spec u k : atoof u = Some k ->
  u <> [] /\ NgxReqLine.all NgxReqLine.is_digit u /\ N.to_nat k = decimal_value u.
Proof.
  unfold atoof. destruct u as [|b u']; [discriminate|]. intros H. apply atoof_go_spec in H as [Ha Hk].
  split; [discriminate|split; [exact Ha|]]. rewrite Hk. reflexivity.
Qed.

Lemma digit_nows : forall b, NgxReqLine.is_digit b = true -> not_sp_htab b = true. Proof. bytes_fact. Qed.
Lemma digit_ncomma : forall b, NgxReqLine.is_digit b = true -> byte_eqb b COMMA = false. Proof. bytes_fact. Qed.

Lemma trim_digits u : NgxReqLine.all NgxReqLine.is_digit u -> trim u = u.
Proof.
  intros H. pose proof (all_imp _ _ _ digit_nows H) as Hn. unfold trim, rtrim.
  rewrite (ltrim_nows u Hn). rewrite (ltrim_nows (rev u)) by (apply Forall_rev; exact Hn). apply rev_involutive.
Qed.

Lemma split_digits u : u <> [] -> NgxReqLine.all NgxReqLine.is_digit u -> split_on COMMA u = [u].
Proof.
  intros Hn H. induction H as [|b u Hb Hu IH]; [congruence|]. cbn [split_on]. rewrite (digit_ncomma _ Hb).
  destruct u as [|c u']; [reflexivity|]. rewrite IH by discriminate. reflexivity.
Qed.

Lemma cl_elems_digits u : u <> [] -> NgxReqLine.all NgxReqLine.is_digit u -> cl_elems [trim u] = [u].
Proof.
  intros Hn H. rewrite (trim_digits u H). unfold cl_elems, cl_pieces. cbn [flat_map]. rewrite (split_digits u Hn H).
  cbn [app map]. rewrite (trim_digits u H). destruct u; [congruence|reflexivity].
Qed.

(** ** Framing agreement *)

(** The RFC receivers the agreement covers: they read field lines and
    chunk lines as nginx does where the RFC leaves a choice that moves a
    boundary (no obs-fold unfolding, no whitespace-line consumption, a
    bare CR invalid in fields and chunk lines, NUL not replaced, no
    whitespace before a colon, trailer lines end in CRLF). *)
Definition ngx_agree_profile (p : Profile) : Prop :=
  unfold_obs_fold p PFields = false /\ consume_ws_lines p = false /\ bare_cr p PFields = false /\
  nul_sp p PFields = false /\ ws_colon p = false /\ bare_lf p PTrailer = false /\
  bare_cr_chunk p = false /\ bare_cr_trailer p = false.

Lemma n_val_te s : n_val s_te s = n_te s. Proof. reflexivity. Qed.
Lemma n_val_cl s : n_val s_cl s = n_cl s. Proof. reflexivity. Qed.
Lemma s_te_eq : s_transfer_encoding = s_te. Proof. vm_compute. reflexivity. Qed.
Lemma s_cl_eq : s_content_length = s_cl. Proof. vm_compute. reflexivity. Qed.
Lemma s_connect_eq : s_CONNECT = s2b "CONNECT". Proof. vm_compute. reflexivity. Qed.

(** When nginx accepts a request and an RFC receiver accepts the same
    input, both read the same method, target and body and stop at the
    same byte. *)
Theorem ngx_req_agree lim p x m t v fs b r c rq r' c' :
  ngx_agree_profile p -> ngx_req lim x = NAccept m t v fs b r c -> Req p x rq r' c' ->
  req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ r' = r.
Proof.
  intros (Hu & Hcw & Hcr & Hnu & Hw & Hlt & Hcc & Hct) H HR. unfold ngx_req in H.
  destruct (ngx_reqline x) as [[[m0 t0] v0] x1| |] eqn:Erl; try discriminate.
  apply ngx_reqline_refines in Erl.
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (ngx_rl_agree p x m0 t0 v0 x1 mq tq _ fsq x1q Erl Hhead) as (-> & -> & Hv1 & HF).
  destruct (match rl_host m0 t0 with Some h => negb (validate_host h) | None => false end); [discriminate|].
  rewrite Hv1 in H. cbn [Nat.eqb] in H.
  destruct (ngx_headers x1) as [fsn x2| |] eqn:Eh; try discriminate.
  destruct (nginx_fields_agree p x1 fsq x1q fsn x2 Hu Hcw Hcr Hnu Hw HF Eh) as [-> Hview].
  change (map (fun f => (fst f, trim (snd f))) fsn) with (map tp fsn) in Hview.
  destruct (handle_all nix0 fsn) as [s|] eqn:Ehs; [|discriminate].
  destruct (_ && ver11 v0); [discriminate|]. cbv zeta in H.
  destruct (match match n_cl s with Some u => Some (atoof u) | None => None end with Some None => true | _ => false end) eqn:Ecl0;
    [discriminate|].
  destruct (_ && negb (ver11 v0)); [discriminate|].
  destruct (match n_te s with Some u => negb (ieq u (s2b "chunked")) | None => false end); [discriminate|].
  destruct (match n_te s, n_cl s with Some _, Some _ => true | _, _ => false end) eqn:Etc; [discriminate|].
  destruct (bytes_eqb m0 (s2b "CONNECT") || bytes_eqb m0 (s2b "TRACE")) eqn:Ect; [discriminate|].
  apply orb_false_iff in Ect as [Ecn _].
  unfold ReqBody in Hb0. rewrite s_connect_eq, Ecn in Hb0. cbn [req_method req_target req_body].
  pose proof (fv_agree s_te fsq fsn eq_refl Hview) as Vte. rewrite <- s_te_eq in Vte.
  pose proof (fv_agree s_cl fsq fsn eq_refl Hview) as Vcl. rewrite <- s_cl_eq in Vcl.
  destruct (handle_all_val0 s_te fsn s (or_intror eq_refl) Ehs) as [[Nte Fte]|(u & Nte & Fte)];
    rewrite n_val_te in Nte; rewrite <- s_te_eq in Fte; rewrite Fte in Vte; cbn [map] in Vte.
  - (* no Transfer-Encoding *)
    rewrite Nte in H.
    destruct (handle_all_val0 s_cl fsn s (or_introl eq_refl) Ehs) as [[Ncl Fcl]|(u & Ncl & Fcl)];
      rewrite n_val_cl in Ncl; rewrite <- s_cl_eq in Fcl; rewrite Fcl in Vcl; cbn [map] in Vcl; rewrite Ncl in H.
    + injection H as <- <- <- <- <- <- _.
      inversion Hb0 as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
      * congruence.
      * exfalso. apply Hcl1. rewrite Vcl. reflexivity.
      * auto.
    + rewrite Ncl in Ecl0. destruct (atoof u) as [kn|] eqn:Ea; [|discriminate].
      destruct (length x1q <? N.to_nat kn) eqn:Elen; [discriminate|].
      injection H as <- <- <- <- <- <- _.
      destruct (atoof_spec u kn Ea) as (Hne & Hdg & Hk).
      inversion Hb0 as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 Hall Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
      * congruence.
      * rewrite Vcl, (cl_elems_digits u Hne Hdg) in Hdec. inversion Hdec as [|? ? He _]; subst.
        rewrite Hk, He. rewrite HapChunked.firstn_app_len, HapChunked.skipn_app_len. auto.
      * rewrite Vcl in Hcl1. discriminate.
  - (* Transfer-Encoding: chunked *)
    rewrite Nte in H, Etc.
    destruct (n_cl s); [discriminate|].
    destruct (ngx_chunked lim x1q) as [b1 r1| |] eqn:Ech; try discriminate.
    injection H as <- <- <- <- <- <- _.
    inversion Hb0 as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
    + destruct (nginx_rfc_agree lim p x1q b1 r1 body trq r' Ech Hch Hlt Hcc Hct) as [-> ->]. auto.
    + rewrite Vte in Hte1. discriminate.
    + rewrite Vte in Hte1. discriminate.
Qed.

(** ** Deviations at the level of the whole request *)

Lemma no_profile w : (forall r rest c, spec lenient w <> OAccept r rest c) ->
  forall p, ~ exists r rest c, Req p w r rest c.
Proof.
  intros H p (r & rest & c & HR). apply (Req_mono p lenient (profile_le_lenient p)) in HR.
  destruct (spec_complete lenient _ _ _ _ HR) as (r' & c' & E & _). exact (H _ _ _ E).
Qed.

(** Every profile closes the connection after [w] when the request it
    reads is not persistent (RFC 9112 §9.3), whatever it reads. *)
Lemma must_close w :
  match spec lenient w with OAccept rl _ _ => persistent (snd (req_version rl)) (req_fields rl) = false | _ => False end ->
  forall p rq rest c, Req p w rq rest c -> c = true.
Proof.
  intros Hm p rq rest c H. destruct (spec lenient w) as [rl rest0 c0| |] eqn:E; try contradiction. rename Hm into Hp.
  destruct c; [reflexivity|exfalso].
  pose proof (spec_accept lenient w _ _ _ E) as Hl.
  destruct (req_unique p lenient _ _ _ _ _ _ _ H Hl) as [(_ & _ & Hv & Hf & _) _].
  inversion H as [x0 m t maj minor fs x1 body tr x' forced close _ _ _ _ _ _ Hcl]; subst.
  destruct (Hcl eq_refl) as [_ Hper]. cbn [req_version req_fields] in Hv, Hf.
  rewrite (Client.persistent_sim minor fs (req_fields rl) Hf) in Hper. rewrite <- Hv in Hp.
  change (snd (maj, minor)) with minor in Hp. rewrite Hper in Hp. discriminate.
Qed.

(** nginx keeps the connection open after "Connection: close" followed by
    "Connection: keep-alive": each Connection line overwrites the
    connection type ([ngx_http_process_connection]).  RFC 9112 §9.3: with
    the close option present the connection is not persistent, so every
    profile closes. *)
Definition w_close_keep : bytes :=
  req_of ["GET / HTTP/1.1"; "Host: a"; "Connection: close"; "Connection: keep-alive"] [].

Theorem ngx_dev_close_keep :
  acc_view (ngx_req lim0 w_close_keep) = Some ([], [], false) /\
  forall p rq rest c, Req p w_close_keep rq rest c -> c = true.
Proof.
  split; [vm_compute; reflexivity|].
  apply must_close. vm_compute. reflexivity.
Qed.

(** The keep-alive test is a substring search: in HTTP/1.0,
    "Connection: x-keep-alive" makes nginx keep the connection, while
    RFC 9112 §9.3 needs the keep-alive connection option itself. *)
Definition w_keep_sub : bytes := req_of ["GET / HTTP/1.0"; "Connection: x-keep-alive"] [].

Theorem ngx_dev_keep_substring :
  acc_view (ngx_req lim0 w_keep_sub) = Some ([], [], false) /\
  forall p rq rest c, Req p w_keep_sub rq rest c -> c = true.
Proof.
  split; [vm_compute; reflexivity|].
  apply must_close. vm_compute. reflexivity.
Qed.

Definition accepts (o : nreq) : Prop := match o with NAccept _ _ _ _ _ _ _ => True | _ => False end.

Ltac witness := split; [vm_compute; exact I|apply no_profile; intros r rest c; vm_compute; discriminate].

(** A Host value outside RFC 3986's host: [ngx_http_validate_host] lets
    '%' through without checking the two hex digits. *)
Definition w_host_pct : bytes := req_of ["GET / HTTP/1.1"; "Host: a%zz"] [].
Theorem ngx_dev_host_pct : accepts (ngx_req lim0 w_host_pct) /\ forall p, ~ exists r rest c, Req p w_host_pct r rest c.
Proof. witness. Qed.

(** Not deviations: nginx refuses more than the RFC requires, each a
    policy rejection of a well-formed request.  A second line of a header
    in [unique_names] (e.g. two If-Match lines, a valid list), TRACE and
    CONNECT (405, allow_connect off). *)
Example ngx_dup_unique_rejected :
  ngx_req lim0 (req_of ["GET / HTTP/1.1"; "Host: a"; "If-Match: ""a"""; "If-Match: ""b"""] []) = NErr.
Proof. vm_compute. reflexivity. Qed.
