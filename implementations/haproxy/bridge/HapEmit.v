(** * What HAProxy writes to the server: W

    The output side of the HTTP/1 multiplexer on a back connection
    (HAProxy 3.5.0, src/mux_h1.c: [h1_process_mux], [h1_make_reqline],
    [h1_make_headers], [h1_make_eoh], [h1_make_data], with
    [h1_set_srv_conn_mode] and [h1_update_req_conn_value]), written as
    functions by reading the code; that the C code computes them is
    IV-O382 and is not proved.

    - [wstep]: one piece of output.  The code writes a request line or a
      header line whole or not at all, and leaves the block when there is
      no room; it may stop after any piece, also in the middle of
      [h1_make_eoh], and starts there again.  Of a DATA block it writes as
      much as fits.  How much room there is, and when, is left open.
    - [W]: all that is written for a message, [None] where the code raises
      an error or leaves the domain.

    Nothing here says that the octets are a request, that a length is
    right, or that a field is allowed: those are theorems about [W]
    ([lifecycle/HapOutput.v]).  When the start line announces a length and
    no Content-Length field is there, for instance, the code writes
    "content-length: 0" and drops the body, and so does [W]. *)
From Stdlib Require Import List Bool NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From HapFV Require Import HapOct HapState.
From FvHapBridge Require Import HapHtx.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The configuration *)

(** What the connection mode depends on: "option http-server-close" of the
    frontend and of the backend, "option httpclose" of the backend, the
    backend being stopped, and "option http-pretend-keepalive".  The rest
    of phi is off: no name is mapped to another case, no server name
    header. *)
Record phi := Phi { p_fe_scl : bool; p_be_scl : bool; p_be_clo : bool; p_stopped : bool; p_fake_ka : bool }.
Definition phi0 : phi := Phi false false false false false.

(** ** The state *)

Inductive wph := PReq | PHdr | PData | PDone | PErr.

Record wst := WSt {
  w_ph : wph;           (* h1m->state *)
  w_ver11 : bool;       (* H1_MF_VER_11 *)
  w_clo : bool;         (* H1_MF_CONN_CLO *)
  w_kal : bool;         (* H1_MF_CONN_KAL *)
  w_upg : bool;         (* H1_MF_CONN_UPG *)
  w_ws : bool;          (* H1_MF_UPG_WEBSOCKET *)
  w_len : N;            (* h1m->body_len *)
  w_curr : N;           (* h1m->curr_len *)
  w_hclen : bool;       (* H1S_F_HAVE_CLEN *)
  w_hconn : bool;       (* H1S_F_HAVE_O_CONN *)
  w_hws : bool;         (* H1S_F_HAVE_WS_KEY *)
  w_less : bool;        (* H1S_F_BODYLESS_REQ *)
  w_want_clo : bool     (* H1S_F_WANT_CLO, otherwise H1S_F_WANT_KAL *)
}.

(** [h1c_bck_stream_new], [h1s_new].  H1_MF_CLEN is not here: past the
    request line it is always set in this domain. *)
Definition w0 : wst := WSt PReq false false false false false 0 0 false false false false false.

(** ** Lines *)

Definition crlf2 : bytes := [CR; LF].
(** [h1_format_htx_hdr] *)
Definition fmt_hdr (n v : bytes) : bytes := n ++ COLON :: SP :: v ++ crlf2.
(** [h1_format_htx_reqline] *)
Definition fmt_reqline (m u v : bytes) (f : slf) : bytes :=
  m ++ SP :: u ++ SP :: (if sl_ver11 f then s2b "HTTP/1.1" else v) ++ crlf2.

(** ** [h1_make_reqline] *)

(** [None]: chunked, or no length known, which the code would then write
    with the chunked coding.  A message announced without body needs no
    Content-Length field. *)
Definition make_reqline (s : wst) (v : bytes) (f : slf) : option wst :=
  if sl_chnk f || sl_xenc f || negb (sl_clen f || sl_bodyless f) then None
  else Some (WSt PHdr (ver11 v) (w_clo s) (w_kal s) (w_upg s) (w_ws s) (w_len s) (w_curr s)
               (w_hclen s || negb (sl_clen f)) (w_hconn s) (w_hws s) (w_less s) (w_want_clo s)).

(** ** [h1_make_headers] *)

Definition s_te : bytes := s2b "te".
Definition s_trailers : bytes := s2b "trailers".

(** [istist]: from the first place where [p] occurs. *)
Fixpoint starts (p v : bytes) : bool :=
  match p, v with [], _ => true | a :: p', b :: v' => byte_eqb a b && starts p' v' | _, [] => false end.
Fixpoint find_sub (p v : bytes) : option bytes :=
  if starts p v then Some v else match v with [] => None | _ :: v' => find_sub p v' end.
Definition te_trailers (v : bytes) : bool :=
  match find_sub s_trailers v with
  | None => false
  | Some r => match skipn 8 r with [] => true | c :: _ => byte_eqb c COMMA end
  end.

Inductive hwr := HWrite (v : bytes) (s : wst) | HSkip (s : wst) | HFail.

Definition set_conn_st (s : wst) (i : ix) : wst :=
  WSt (w_ph s) (w_ver11 s) (w_clo s || ix_clo i) (w_kal s || ix_kal i) (w_upg s || ix_upg i) (w_ws s) (w_len s) (w_curr s) (w_hclen s) (w_hconn s) (w_hws s) (w_less s) (w_want_clo s).
Definition set_ws_st (s : wst) (i : ix) : wst :=
  WSt (w_ph s) (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s || ix_ws i) (w_len s) (w_curr s) (w_hclen s) (w_hconn s) (w_hws s) (w_less s) (w_want_clo s).
Definition set_len_st (s : wst) (n : N) (less : bool) : wst :=
  WSt (w_ph s) (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s) n n true (w_hconn s) (w_hws s) less (w_want_clo s).
Definition set_wskey_st (s : wst) : wst :=
  WSt (w_ph s) (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s) (w_len s) (w_curr s) (w_hclen s) (w_hconn s) true (w_less s) (w_want_clo s).

(** One HTX header block.  The names are compared as they are
    ([isteq]). *)
Definition make_hdr (s : wst) (n v : bytes) : hwr :=
  if match n with c :: _ => byte_eqb c COLON | [] => false end then HSkip s
  else if bytes_eqb n s_transfer_encoding then HSkip s
  else if bytes_eqb n s_content_length then
    match cl_parse (if w_hclen s then Some (w_len s) else None) v with
    | None => HFail
    | Some (cl, w, _) => if w_hclen s then HSkip s else HWrite w (set_len_st s cl (w_less s))
    end
  else if bytes_eqb n s_connection then
    let (i, v') := conn_parse true ix0 v in
    if is_nil v' then HSkip (set_conn_st s i) else HWrite v' (set_conn_st s i)
  else if bytes_eqb n s_upgrade then
    let (i, v') := upg_parse true ix0 v in
    if is_nil v' then HSkip (set_ws_st s i) else HWrite v' (set_ws_st s i)
  else if bytes_eqb n s_ws_key then HWrite v (set_wskey_st s)
  else if bytes_eqb n s_te then (if te_trailers v then HWrite s_trailers s else HSkip s)
  else HWrite v s.

(** ** [h1_make_eoh] *)

(** Its first part: a length was announced and no field gives it. *)
Definition eoh_len (s : wst) : bytes * wst :=
  if w_hclen s then ([], s) else (fmt_hdr s_content_length (s2b "0"), set_len_st s 0 true).

(** [last]: the EOH block carries HTX_BLK_FL_EOM.  The mode only ever goes
    from keep-alive to close. *)
Definition set_mode (p : phi) (last : bool) (s : wst) : wst :=
  WSt (w_ph s) (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s) (w_len s) (w_curr s) (w_hclen s) (w_hconn s) (w_hws s) (w_less s)
    (w_want_clo s || (negb (w_len s =? 0)%N && last) || w_clo s ||
     (negb (w_kal s) && (p_fe_scl p || p_be_scl p || p_be_clo p)) || p_stopped p).
Definition set_hconn (s : wst) : wst :=
  WSt (w_ph s) (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s) (w_len s) (w_curr s) (w_hclen s) true (w_hws s) (w_less s) (w_want_clo s).

(** [h1_update_req_conn_value] *)
Definition conn_value (p : phi) (s : wst) : bytes :=
  if w_upg s then []
  else if negb (w_want_clo s) || p_fake_ka p then (if w_ver11 s then [] else s_keep_alive)
  else if w_ver11 s then s_close else [].
Definition conn_line (p : phi) (s : wst) : bytes := if is_nil (conn_value p s) then [] else fmt_hdr s_connection (conn_value p s).

Definition eoh_conn (p : phi) (last : bool) (s : wst) : bytes * wst :=
  if w_hconn s then ([], s) else let s1 := set_mode p last s in (conn_line p s1, set_hconn s1).

(** A key would be made up for a websocket handshake that has none:
    outside the domain. *)
Definition needs_ws (s : wst) : bool := w_upg s && w_ws s && negb (w_hws s).

Definition set_ph (s : wst) (q : wph) : wst :=
  WSt q (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s) (w_len s) (w_curr s) (w_hclen s) (w_hconn s) (w_hws s) (w_less s) (w_want_clo s).
Definition after (last : bool) : wph := if last then PDone else PData.

Definition make_eoh (p : phi) (last : bool) (s : wst) : option (bytes * wst) :=
  let (o1, s1) := eoh_len s in
  let (o2, s2) := eoh_conn p last s1 in
  if needs_ws s2 then None else Some (o1 ++ o2 ++ crlf2, set_ph s2 (after last)).

(** ** [h1_make_data] *)

(** [None]: "more payload than announced".  That less was sent than
    announced is not noticed here. *)
Definition take_len (s : wst) (k : nat) (q : wph) : wst :=
  WSt q (w_ver11 s) (w_clo s) (w_kal s) (w_upg s) (w_ws s) (w_len s) (w_curr s - N.of_nat k) (w_hclen s) (w_hconn s) (w_hws s) (w_less s) (w_want_clo s).
Definition make_data (last : bool) (s : wst) (x : bytes) : option (bytes * wst) :=
  if w_less s then Some ([], set_ph s (after last))
  else if (N.of_nat (length x) <=? w_curr s)%N then Some (x, take_len s (length x) (after last)) else None.

(** ** All of it: W (IV376) *)

Definition no_more (bs : list hblk) : bool := match bs with [] => true | _ => false end.
Definition pre (o : bytes) (r : option bytes) : option bytes := option_map (app o) r.

(** What is written for the blocks [bs] from the state [s] on; [e]: they
    end the message. *)
Fixpoint wrest (p : phi) (e : bool) (s : wst) (bs : list hblk) : option bytes :=
  match bs with
  | [] => Some []
  | b :: bs' =>
      let last := no_more bs' && e in
      match w_ph s, b with
      | PReq, BSl m u v f => match make_reqline s v f with Some s' => pre (fmt_reqline m u v f) (wrest p e s' bs') | None => None end
      | PHdr, BHdr n v =>
          match make_hdr s n v with
          | HWrite v' s' => pre (fmt_hdr n v') (wrest p e s' bs')
          | HSkip s' => wrest p e s' bs'
          | HFail => None
          end
      | PHdr, BEoh => match make_eoh p last s with Some (o, s') => pre o (wrest p e s' bs') | None => None end
      | PData, BData x => match make_data last s x with Some (o, s') => pre o (wrest p e s' bs') | None => None end
      | _, _ => None
      end
  end.

Definition W (p : phi) (h : htx) : option bytes := wrest p (hx_eom h) w0 (hx_blks h).

(** ** One piece at a time (IV371 to IV375) *)

Definition wcfg := (wst * list hblk)%type.

Inductive wstep (p : phi) (e : bool) : wcfg -> bytes -> wcfg -> Prop :=
| SReq s m u v f bs s' : w_ph s = PReq -> make_reqline s v f = Some s' ->
    wstep p e (s, BSl m u v f :: bs) (fmt_reqline m u v f) (s', bs)
| SHdr s n v bs v' s' : w_ph s = PHdr -> make_hdr s n v = HWrite v' s' ->
    wstep p e (s, BHdr n v :: bs) (fmt_hdr n v') (s', bs)
| SSkip s n v bs s' : w_ph s = PHdr -> make_hdr s n v = HSkip s' ->
    wstep p e (s, BHdr n v :: bs) [] (s', bs)
(** The parts of [h1_make_eoh]; the block stays until the last one.  The
    mode is set again when there was no room for the Connection line. *)
| SLen s bs : w_ph s = PHdr -> w_hclen s = false ->
    wstep p e (s, BEoh :: bs) (fst (eoh_len s)) (snd (eoh_len s), BEoh :: bs)
| SMode s bs : w_ph s = PHdr -> w_hclen s = true -> w_hconn s = false ->
    wstep p e (s, BEoh :: bs) [] (set_mode p (no_more bs && e) s, BEoh :: bs)
| SConn s bs : w_ph s = PHdr -> w_hclen s = true -> w_hconn s = false ->
    wstep p e (s, BEoh :: bs) (fst (eoh_conn p (no_more bs && e) s)) (snd (eoh_conn p (no_more bs && e) s), BEoh :: bs)
| SEnd s bs : w_ph s = PHdr -> w_hclen s = true -> w_hconn s = true -> needs_ws s = false ->
    wstep p e (s, BEoh :: bs) crlf2 (set_ph s (after (no_more bs && e)), bs)
(** A front part of a DATA block, or all of it. *)
| SData s x1 x2 bs : w_ph s = PData -> w_less s = false -> x1 <> [] -> x2 <> [] -> (N.of_nat (length x1) <= w_curr s)%N ->
    wstep p e (s, BData (x1 ++ x2) :: bs) x1 (take_len s (length x1) PData, BData x2 :: bs)
| SDataAll s x bs o s' : w_ph s = PData -> make_data (no_more bs && e) s x = Some (o, s') ->
    wstep p e (s, BData x :: bs) o (s', bs)
(** An error writes nothing and nothing follows it. *)
| SErr s b bs : w_ph s <> PErr -> (exists n v, b = BHdr n v /\ make_hdr s n v = HFail) \/ (exists x, b = BData x /\ w_less s = false /\ (w_curr s < N.of_nat (length x))%N) ->
    wstep p e (s, b :: bs) [] (set_ph s PErr, b :: bs).

Inductive wrun (p : phi) (e : bool) (c : wcfg) : bytes -> wcfg -> Prop :=
| WR0 : wrun p e c [] c
| WRS o c1 o1 c2 : wrun p e c o c1 -> wstep p e c1 o1 c2 -> wrun p e c (o ++ o1) c2.

(** The octets that some run has written so far. *)
Definition Written (p : phi) (h : htx) (o : bytes) (c : wcfg) : Prop := wrun p (hx_eom h) (w0, hx_blks h) o c.
