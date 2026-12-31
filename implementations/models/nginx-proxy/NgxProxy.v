(** * DELTA06: nginx 1.31.10 as a proxy

    [NgxSide] toward the client, and what ngx_http_upstream.c,
    ngx_http_proxy_module.c and ngx_http_upstream_keepalive_module.c do
    toward one server group with one server.  Both HTTP/1.1.

    The life of a request, with what gives each step its meaning:
    - received, read, body read whole: [NgxSide] ([PSide]);
    - the request to the server is made ([PStart]): the writer
      [SpecProxyRequest.request], proved of ngx_http_proxy_create_request;
    - a new connection, or one from the cache ([PConnect], [PReuse]);
    - the request is written, in any pieces ([PWrite]);
    - octets come ([PRecv]); the head is read ([read_head]) by the parsers
      of [SpecStatusLine] and [SpecHeader], proved of the C functions, and
      by the field handlers, read by hand;
    - the head goes to the client at once ([PHead]), then the body in pieces
      ([PData]), with [SpecChunked] for the chunked coding;
    - the end: by length, by the last chunk, or by the server's close
      ([PEof]); or the response is cut ([PCut]);
    - the connection is kept or closed ([PKeep], [PClose]); an idle one may
      be closed at any time ([PIdle]).  Behind a response without a body
      nginx does not look at what is left in its buffer: it is dropped, and
      the connection is kept all the same ([PLeave], DELTA45);
    - an attempt that failed on a cached connection is made again
      ([PRetry]); otherwise nginx answers by itself ([PFail]).

    Nothing here is about which server it is: the port says which octets came
    and which were written.  An interim response other than 103 has no case of
    its own in nginx: it is taken for the final one, and so it is here.

    Outside, on purpose (docs/delta-i.md): a request body with chunked
    coding; an answer without a status line, which nginx takes for HTTP/0.9;
    101 and tunnels; caches, subrequests, X-Accel-Redirect; more than one
    server.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From compcert Require Import lib.Integers.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecProxyRequest SpecStatusLine SpecHeader SpecHash SpecHeadersIn SpecPrhHeader SpecChunked.
From FvNgxBridge Require IVNgxReqState.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Module PR := NginxFV.SpecProxyRequest.
Module SL := NginxFV.SpecStatusLine.
Module HL := NginxFV.SpecHeader.
Module HI := NginxFV.SpecHeadersIn.
Module HH := NginxFV.SpecHash.
Module HP := NginxFV.SpecPrhHeader.
Module CK := NginxFV.SpecChunked.

(** ** The request to the server *)
(** The body that was read.  With a length: out of the octets of the
    connection.  With chunked coding: what the reader took, which is the
    content without the framing ([DMNginx.NgxBodies.content_whole]). *)
Definition body_chunked (o : obj) : bool := (Q.rq_ch (c_rq (o_c o)) =? 1)%Z.
Definition body_octs (o : obj) : list Z := if body_chunked o then match c_ph (o_c o) with PEnd (EAcc _ _ x) => x | _ => [] end else match o_at o with
  | Some at0 => firstn (Z.to_nat (stands (o_c o) - stands at0)) (skipn (Z.to_nat (stands at0)) (got (c_ph (o_c o)))) | None => [] end.
(** ngx_http_proxy_create_request: [internal_body_length] is
    [content_length_n], and the chunked reader has counted the content in it. *)
Definition up_len (o : obj) : Z := if body_chunked o then Z.of_nat (length (body_octs o)) else Q.rq_cl (c_rq (o_c o)).
(** The target that it writes, from [r->unparsed_uri].  If the client's target
    was a URI with a query and no path (http://a?x),
    [r->empty_path_in_uri] is set and so [r->valid_unparsed_uri] is 0
    (ngx_http_request.c, 1320).  Then the module writes [r->uri], which is "/"
    here, and behind "?" the arguments, which end before "#"
    (ngx_http_proxy_module.c, 1263 to 1281 and 1395 to 1417;
    ngx_http_parse.c, 1633 to 1645).  Read by hand. *)
Fixpoint before_hash (w : list Z) : list Z := match w with [] => [] | c :: w => if (c =? 35)%Z then [] else c :: before_hash w end.
Definition up_uri (u : list Z) : list Z := match u with
  | c :: w => if (c =? 63)%Z then match before_hash w with [] => [47%Z] | a => 47%Z :: 63%Z :: a end else u
  | [] => [] end.
Definition up_head (host : list Z) (o : obj) (l : lobs) : list Z :=
  PR.request (PR.proxy_vf 0 1 (up_len o) false) PR.default_hidden (lo_method l) (up_uri (lo_uri l)) host (PR.default_entries 0 1)
    (map (fun f => PR.Hdr (fst f) (snd f) (HI.key f)) (c_ls (o_c o))).
Definition up_text (host : list Z) (o : obj) (t : bytes) : Prop := exists l, LineShown (c_rq (o_c o)) l /\ t = zoct (up_head host o l ++ body_octs o).

(** ** The head of a response *)
Local Open Scope Z_scope.
Definition zline : Type := (list Z * list Z)%type.
Inductive lines := LMore | LBad | LAll (fs : list zline) (n : Z).
(** ngx_http_proxy_process_header: also a line with a bad name is kept. *)
Fixpoint read_lines (fuel : nat) (w : list Z) (pos : Z) (fs : list zline) : lines := match fuel with O => LMore | S fuel =>
  match HL.parse true true w pos HL.fresh with
  | HL.OAgain _ => LMore | HL.OInval _ => LBad | HL.OHDone k _ => LAll fs (k + 1)
  | HL.ODone k m => match HL.hns m, HL.hne m, HL.hvs m, HL.hve m with
      | Some a, Some e, Some v, Some t => read_lines fuel w (k + 1) (fs ++ [(HL.slice w a (e - a), HL.slice w v (t - v))]) | _, _, _, _ => LBad end end end.
Record uhead := Uh { uh_code : Z; uh_line : list Z; uh_ver : Z; uh_fs : list zline; uh_len : nat }.
Definition read_head (w : list Z) : option uhead :=
  let r := SL.parse w 0 (SL.St SL.SStart 1 1 0 0 None None None) in
  if SL.r_rc r =? 0 then match SL.r_pos r, SL.r_version r, SL.r_start r, SL.r_end r with
    | Some p, Some v, Some a, Some e => match read_lines (S (length w)) w p [] with
        | LAll fs n => Some (Uh (SL.r_code r) (HL.slice w a (e - a)) v fs (Z.to_nat n)) | _ => None end
    | _, _, _, _ => None end else None.

(** The fields that decide: Content-Length, Transfer-Encoding, Connection. *)
Record deci := Deci { de_len : option Z; de_chunked : bool; de_close : bool }.
Definition zs (x : bytes) : list Z := octz x.
Definition n_te : bytes := [x74; x72; x61; x6e; x73; x66; x65; x72; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67].
Definition n_cl : bytes := [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x65; x6e; x67; x74; x68].
Definition n_co : bytes := [x63; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].
(** ngx_strlcasestrn *)
Fixpoint within (n l : list Z) : bool := PR.zl_eqb (firstn (length n) l) n || match l with [] => false | _ :: l => within n l end.
Definition decide_one (d : deci) (f : zline) : option deci :=
  let v := map Byte.repr (snd f) in
  if PR.zl_eqb (HI.key f) (zs n_cl) then
    if match de_len d with Some _ => true | None => false end || de_chunked d || (HP.spec_atoof v =? HP.NGX_ERROR) then None else Some (Deci (Some (HP.spec_atoof v)) false (de_close d))
  else if PR.zl_eqb (HI.key f) (zs n_te) then
    if match de_len d with Some _ => true | None => false end || de_chunked d || negb (HP.is_chunked v) then None else Some (Deci None true (de_close d))
  else if PR.zl_eqb (HI.key f) (zs n_co) then Some (Deci (de_len d) (de_chunked d) (de_close d || within (zs v_close) (HH.lower (snd f))))
  else Some d.
Fixpoint decide_all (d : deci) (fs : list zline) : option deci := match fs with [] => Some d | f :: fs => match decide_one d f with Some d => decide_all d fs | None => None end end.
Definition decide_head (h : uhead) : option deci := decide_all (Deci None false (uh_ver h <? 1001)) (uh_fs h).

(** ngx_http_proxy_input_filter_init.  [FLen 0]: nothing more is to come. *)
Inductive frame := FLen (n : Z) | FEnd | FChunk (q : CK.cst) (sz : Z).
Definition bare (hd : bool) (code : Z) : bool := hd || (code =? 204) || (code =? 304).
Definition up_frame (hd : bool) (code : Z) (d : deci) : frame :=
  if bare hd code then FLen 0 else if de_chunked d then FChunk CK.CStart 0 else match de_len d with Some n => FLen n | None => FEnd end.
Definition over (f : frame) : bool := match f with FLen n => n <=? 0 | _ => false end.

(** ** The head to the client *)
(** ngx_http_chunked_header_filter and ngx_http_header_filter: the coding, the
    fields that say it, and whether the connection must be closed for it. *)
Inductive coding := Plain | Chunks.
Definition down_code (hd : bool) (code ver : Z) (d : deci) : coding * list field * bool :=
  match de_len d with
  | Some n => (Plain, [(n_length, zoct (PR.dec n))], false)
  | None => if bare hd code || (code <? 200) then (Plain, [], false)
            else if 1001 <=? ver then (Chunks, [(zoct PR.s_Transfer_Encoding, zoct PR.s_chunked)], false) else (Plain, [], true) end.
(** The other fields: those of the server that are not hidden, and those that
    nginx writes or rewrites by itself.  Which, and where, is left open. *)
Definition hidden_names : list bytes := [n_cl; n_co; n_te; [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65]; [x75; x70; x67; x72; x61; x64; x65]; [x78; x2d; x70; x61; x64]].
Definition own_names : list bytes := [[x73; x65; x72; x76; x65; x72]; [x64; x61; x74; x65]; [x6c; x6f; x63; x61; x74; x69; x6f; x6e]; [x72; x65; x66; x72; x65; x73; x68];
  [x6c; x61; x73; x74; x2d; x6d; x6f; x64; x69; x66; x69; x65; x64]].
Definition relayed (fs : list zline) (f : field) : Prop :=
  (exists u, In u fs /\ f = (zoct (fst u), zoct (snd u)) /\ ~ In (lower (fst f)) hidden_names) \/ (In (lower (fst f)) own_names /\ field_ok f = true).
Definition down_head (h : uhead) (pre fr mid post : list field) (keep : bool) : bytes :=
  [x48; x54; x54; x50; x2f; x31; x2e; x31; x20] ++ zoct (uh_line h) ++ [x0d; x0a] ++ flat_map field_line (pre ++ fr ++ mid ++ [(n_connection, if keep then v_keep else v_close)] ++ post) ++ [x0d; x0a].

(** ** The body *)
(** Of the octets [a] that are there, [m] are used, [x] is the content. *)
Inductive eat : frame -> list Z -> nat -> bytes -> frame -> Prop :=
| EatLen n x y : x <> [] -> Z.of_nat (length x) <= n -> eat (FLen n) (x ++ y) (length x) (zoct x) (FLen (n - Z.of_nat (length x)))
| EatEnd x y : x <> [] -> eat FEnd (x ++ y) (length x) (zoct x) FEnd
| EatChunk q sz a k q' sz' : CK.run false 0 a (CK.adjust q sz) sz = CK.OEnd CK.NGX_OK k q' sz' -> sz' <= CK.MAXOFF - 9 ->
    let m := Nat.min (Z.to_nat sz') (length a - Z.to_nat k) in eat (FChunk q sz) a (Z.to_nat k + m) (zoct (firstn m (skipn (Z.to_nat k) a))) (FChunk q' (sz' - Z.of_nat m))
| EatMore q sz a k q' sz' : a <> [] -> CK.run false 0 a (CK.adjust q sz) sz = CK.OEnd CK.NGX_AGAIN k q' sz' -> sz' <= CK.MAXOFF - 9 -> eat (FChunk q sz) a (Z.to_nat k) [] (FChunk q' sz')
| EatDone q sz a k sz' : CK.run false 0 a (CK.adjust q sz) sz = CK.ODone k sz' -> eat (FChunk q sz) a (Z.to_nat (k + 1)) [] (FLen 0).
(** ngx_http_chunked_body_filter: "%xO" CRLF, the data, CRLF; at the end the last chunk. *)
Fixpoint hex_aux (fuel : nat) (n : Z) (acc : list Z) : list Z := match fuel with O => acc | S f =>
  let c := n mod 16 in let acc := (if c <? 10 then 48 + c else 87 + c) :: acc in if n <? 16 then acc else hex_aux f (n / 16) acc end.
Definition dress (c : coding) (x : bytes) : bytes := match c, x with Plain, _ => x | Chunks, [] => [] | Chunks, _ => zoct (hex_aux 16 (Z.of_nat (length x)) []) ++ [x0d; x0a] ++ x ++ [x0d; x0a] end.
Definition closing (c : coding) : bytes := match c with Plain => [] | Chunks => [x30; x0d; x0a; x0d; x0a] end.
Local Open Scope nat_scope.

(** An open response of the client side gets more text, and perhaps its end. *)
Inductive piece (x : bytes) (u : upto) : st -> st -> Prop :=
| NPiece s lf b kp bg at0 tb nx out g w t k ls E F n y : x <> [] \/ u <> Open ->
    piece x u (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k ls (E ++ [OutEv n true y Open]) F)
      (N (Some (Obj s true lf true (b ++ x) (match u with Open => true | _ => false end) (match u with Cut => false | _ => kp end) bg at0 tb)) nx out false g w t k ls (E ++ [OutEv n true (y ++ x) u]) F).

(** ** The connections to the server *)
(** A request on a connection: for which of the client, from where, its text.
    A response on it: from where, to where, for which of these. *)
Record att := Att { a_no : nat; a_beg : nat; a_text : bytes }.
Record rd := Rd { r_beg : nat; r_end : option nat; r_fin : bool; r_for : nat }.
Record uconn := Uc { u_got : list Z; u_used : nat; u_wire : bytes; u_open : bool; u_att : list att; u_rd : list rd }.
Definition uc0 : uconn := Uc [] 0 [] true [] [].
Fixpoint setn {T : Type} (k : nat) (x : T) (l : list T) : list T := match l, k with [], _ => [] | _ :: l, O => x :: l | y :: l, S k => y :: setn k x l end.
Definition closed (u : uconn) : uconn := Uc (u_got u) (u_used u) (u_wire u) false (u_att u) (u_rd u).
Definition asks (u : uconn) (no : nat) (t : bytes) : uconn := Uc (u_got u) (u_used u) (u_wire u) (u_open u) (u_att u ++ [Att no (length (u_wire u)) t]) (u_rd u).
Definition there (u : uconn) : list Z := skipn (u_used u) (u_got u).
Definition reads (u : uconn) (m : nat) (rs : list rd) : uconn := Uc (u_got u) (u_used u + m) (u_wire u) (u_open u) (u_att u) rs.
(** A response for which nginx takes no body, from the octets alone: the
    last request on the connection was a HEAD ([ctx->head]), or the code is
    204 or 304.  Then [u->keepalive] is set by the head only. *)
Definition asks_head (x : bytes) : bool := bytes_eqb (firstn 5 x) (s_HEAD ++ [SP]).
Definition bare_last (u : uconn) : Prop := exists l a rs r h, u_att u = l ++ [a] /\ u_rd u = rs ++ [r] /\ read_head (skipn (r_beg r) (u_got u)) = Some h /\ bare (asks_head (a_text a)) (uh_code h) = true.
(** What came behind it is forgotten with the buffer. *)
Definition emptied (u : uconn) : uconn := reads u (length (there u)) (u_rd u).
Definition fin_at (rs : list rd) (e : nat) : list rd := removelast rs ++ match rev rs with r :: _ => [Rd (r_beg r) (match r_end r with None => Some e | b => b end) (r_fin r) (r_for r)] | [] => [] end.

(** ** The transaction *)
Inductive phase := TWait | THead (k : nat) (cached : bool) | TBody (k : nat) (f : frame) (c : coding) (close : bool) | TDone (k : nat) (close : bool).
Record tx := Tx { t_no : nat; t_text : bytes; t_put : nat; t_ph : phase }.
Definition tx_on (t : option tx) : option nat := match t with Some x => match t_ph x with TWait => None | THead k _ | TBody k _ _ _ | TDone k _ => Some k end | None => None end.
(** [p_src]: which responses to the client were made from which of a server. *)
Record pst := P { p_n : st; p_cs : list uconn; p_tx : option tx; p_src : list (nat * option (nat * nat)) }.

Section PROXY.
Variable cd : code.
Variable host : list Z.                                       (* $proxy_host *)
(** ngx_http_upstream_next: POST, LOCK and PATCH are not sent twice.  If
    nothing was sent ([u->request_sent] is 0), they are tried again too. *)
Definition once (m : bytes) : Prop := In m [[x50; x4f; x53; x54]; [x4c; x4f; x43; x4b]; [x50; x41; x54; x43; x48]].
Definition method_of (n : st) (m : bytes) : Prop := holds n (fun o => Meth (o_c o) m).
Definition is_head (m : bytes) : bool := bytes_eqb m s_HEAD.
(** nginx's own answer: an error page. *)
Definition own (n n' : st) : Prop := exists h b m r, answer h b false n n' /\ resp_ok r /\ 400 <= r_code r /\ h ++ b = resp_text m r /\ holds n (fun o => Meth (o_c o) m /\ r_keep r = o_keep o).

Inductive pstep : pst -> pst -> Prop :=
| PSide n n' cs t sr : side cd n n' -> pstep (P n cs t sr) (P n' cs t sr)
| POwn n n' cs sr : own n n' -> pstep (P n cs None sr) (P n' cs None (sr ++ [(length (s_resp n), None)]))
| PStart n cs sr o x : s_shut n = false -> s_cur n = Some o -> o_hand o = true -> o_left o = false -> o_sent o = false -> k_call (s_ctl n) = Back Processed -> up_text host o x ->
    pstep (P n cs None sr) (P n cs (Some (Tx (now n) x 0 TWait)) sr)
| PConnect n cs sr no x : pstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (cs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length cs) false))) sr)
| PReuse n cs sr no x k u : nth_error cs k = Some u -> u_open u = true -> there u = [] ->
    pstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (setn k (asks u no x) cs) (Some (Tx no x 0 (THead k true))) sr)
| PWrite n cs sr no x p ph k u y : tx_on (Some (Tx no x p ph)) = Some k -> nth_error cs k = Some u -> u_open u = true -> y <> [] -> starts y (skipn p x) ->
    pstep (P n cs (Some (Tx no x p ph)) sr) (P n (setn k (Uc (u_got u) (u_used u) (u_wire u ++ y) true (u_att u) (u_rd u)) cs) (Some (Tx no x (p + length y) ph)) sr)
| PRecv n cs sr t k u y : tx_on t = Some k -> nth_error cs k = Some u -> u_open u = true -> y <> [] ->
    pstep (P n cs t sr) (P n (setn k (Uc (u_got u ++ y) (u_used u) (u_wire u) true (u_att u) (u_rd u)) cs) t sr)
(* 103: read and, with no early_hints, not passed on *)
| PHint n cs sr no x p k ca u h : nth_error cs k = Some u -> read_head (there u) = Some h -> uh_code h = 103%Z -> (1001 <= uh_ver h)%Z ->
    pstep (P n cs (Some (Tx no x p (THead k ca))) sr)
      (P n (setn k (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (Some (u_used u + uh_len h)) false (pred (length (u_att u)))])) cs) (Some (Tx no x p (THead k ca))) sr)
| PHead n n' cs sr no x p k ca u h d m o l c fr mk pre mid post : nth_error cs k = Some u -> read_head (there u) = Some h -> uh_code h <> 103%Z -> uh_code h <> 101%Z -> decide_head h = Some d ->
    s_cur n = Some o -> Meth (o_c o) m -> LineShown (c_rq (o_c o)) l -> down_code (is_head m) (uh_code h) (lo_version l) d = (c, fr, mk) -> (mk = true -> o_keep o = false) ->
    Forall (relayed (uh_fs h)) (pre ++ mid ++ post) -> let f := up_frame (is_head m) (uh_code h) d in answer (down_head h pre fr mid post (o_keep o)) [] (negb (over f)) n n' ->
    pstep (P n cs (Some (Tx no x p (THead k ca))) sr)
      (P n' (setn k (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))])) cs)
        (Some (Tx no x p (if over f then TDone k (de_close d) else TBody k f c (de_close d)))) (sr ++ [(length (s_resp n), Some (k, length (u_rd u)))]))
| PData n n' cs sr no x p k f c cl u m y f' : nth_error cs k = Some u -> eat f (there u) m y f' ->
    (let z := dress c y ++ (if over f' then closing c else []) in if over f' then piece z Whole n n' else (z = [] /\ n' = n) \/ (z <> [] /\ piece z Open n n')) ->
    pstep (P n cs (Some (Tx no x p (TBody k f c cl))) sr)
      (P n' (setn k (reads u m (if over f' then fin_at (u_rd u) (u_used u + m) else u_rd u)) cs) (Some (Tx no x p (if over f' then TDone k cl else TBody k f' c cl))) sr)
| PEof n n' cs sr no x p k c cl u : nth_error cs k = Some u -> there u = [] -> piece (closing c) Whole n n' ->
    pstep (P n cs (Some (Tx no x p (TBody k FEnd c cl))) sr) (P n' (setn k (closed (reads u 0 (fin_at (u_rd u) (u_used u)))) cs) None sr)
| PCut n n' cs sr no x p k f c cl u : nth_error cs k = Some u -> piece [] Cut n n' ->
    pstep (P n cs (Some (Tx no x p (TBody k f c cl))) sr) (P n' (setn k (closed u) cs) None sr)
| PKeep n cs sr no x k u : nth_error cs k = Some u -> there u = [] -> pstep (P n cs (Some (Tx no x (length x) (TDone k false))) sr) (P n cs None sr)
(* ngx_http_upstream_finalize_request behind a head with [r->header_only]: no
   filter sees the octets behind the head, and nothing clears [u->keepalive] *)
| PLeave n cs sr no x k u : nth_error cs k = Some u -> bare_last u -> pstep (P n cs (Some (Tx no x (length x) (TDone k false))) sr) (P n (setn k (emptied u) cs) None sr)
| PClose n cs sr no x p k u cl : nth_error cs k = Some u -> pstep (P n cs (Some (Tx no x p (TDone k cl))) sr) (P n (setn k (closed u) cs) None sr)
| PIdle n cs sr t k u : tx_on t <> Some k -> nth_error cs k = Some u -> pstep (P n cs t sr) (P n (setn k (closed u) cs) t sr)
(* a kept connection failed before a head was read *)
| PRetry n cs sr no x p k u m : nth_error cs k = Some u -> method_of n m -> (p = 0 \/ ~ once m) -> pstep (P n cs (Some (Tx no x p (THead k true))) sr) (P n (setn k (closed u) cs) (Some (Tx no x 0 TWait)) sr)
| PFail n n' cs sr no x p k ca u : nth_error cs k = Some u -> own n n' ->
    pstep (P n cs (Some (Tx no x p (THead k ca))) sr) (P n' (setn k (closed u) cs) None (sr ++ [(length (s_resp n), None)]))
| PNone n n' cs sr no x p : own n n' -> pstep (P n cs (Some (Tx no x p TWait)) sr) (P n' cs None (sr ++ [(length (s_resp n), None)]))
(* the client's connection is closed *)
| PAbort n cs sr t : s_shut n = true -> (forall k, tx_on (Some t) = Some k -> exists u, nth_error cs k = Some u /\ u_open u = false) -> pstep (P n cs (Some t) sr) (P n cs None sr)
| PDrop n cs sr t k u : s_shut n = true -> tx_on (Some t) = Some k -> nth_error cs k = Some u -> pstep (P n cs (Some t) sr) (P n (setn k (closed u) cs) (Some t) sr).

Definition p0 : pst := P s0 [] None [].
Inductive prun : pst -> Prop := PR0 : prun p0 | PRS s s' : prun s -> pstep s s' -> prun s'.

(** ** The ports *)
(** The port of [Compose] has one connection to a server.  Here it is the
    first one; to the others nothing comes.  This is a condition of the
    composition with one server connection, not of nginx. *)
Definition up_covers (s : pst) (c : bytes) : Prop := match p_cs s with [] => True | u :: cs => (exists z, octz c = u_got u ++ z) /\ Forall (fun v => u_got v = []) cs end.
Definition up_gives (s : pst) : bytes := match p_cs s with [] => [] | u :: _ => u_wire u end.
Definition nginx_proxy : proxy := Proxy pst (fun s => s = p0) pstep (Port (fun s c => covers_down (p_n s) c) (fun s => s_wire (p_n s))) (Port up_covers up_gives).
End PROXY.
