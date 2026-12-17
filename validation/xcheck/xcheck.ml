(* Line driver for validation/xcheck/: one command per line on stdin, one
   answer per line on stdout.  Everything that decides an outcome is an
   extracted model function (Xcheck_dump); what this file adds is the
   glue that feeds a connection to them frame by frame, listed in
   README.md ("harness code").

   H2 <profile> <hex>          a client-to-server HTTP/2 connection, from
                               the preface on; prints the server's events
   GREQ <profile> <hex>        frames of one gRPC request (no preface),
                               through Grpc.grpc_server
   GRESP <hex>                 frames of one gRPC response on stream 1,
                               through Locality.front, decode_all and
                               Grpc.grpc_read_resp
   GSTATUS <http-status>       Grpc.http_to_grpc
   QP <profile> <script>       a QPACK decoder run; see run_qpack
   H3Q <qprofile> <profile> <script>
                               request streams read through
                               H3Msg.h3_outcome_q over a QPACK decoder
                               connection (QpackH3.qc_step); see run_h3q *)

open Xcheck_dump
type string = Stdlib.String.t

let z = Zt.of_int
let zi = Zt.to_int

let explode s = List.init (String.length s) (String.get s)
let implode l = String.init (List.length l) (List.nth l)

let of_hex h =
  let n = String.length h / 2 in
  String.init n (fun i -> Char.chr (int_of_string ("0x" ^ String.sub h (2 * i) 2)))

let to_hex s =
  String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (explode s))

let err_name = function
  | NO_ERROR -> "NO_ERROR" | PROTOCOL_ERROR -> "PROTOCOL_ERROR"
  | INTERNAL_ERROR -> "INTERNAL_ERROR" | FLOW_CONTROL_ERROR -> "FLOW_CONTROL_ERROR"
  | SETTINGS_TIMEOUT -> "SETTINGS_TIMEOUT" | STREAM_CLOSED -> "STREAM_CLOSED"
  | FRAME_SIZE_ERROR -> "FRAME_SIZE_ERROR" | REFUSED_STREAM -> "REFUSED_STREAM"
  | CANCEL -> "CANCEL" | COMPRESSION_ERROR -> "COMPRESSION_ERROR"
  | CONNECT_ERROR -> "CONNECT_ERROR" | ENHANCE_YOUR_CALM -> "ENHANCE_YOUR_CALM"
  | INADEQUATE_SECURITY -> "INADEQUATE_SECURITY"
  | HTTP_1_1_REQUIRED -> "HTTP_1_1_REQUIRED"
  | Unregistered n -> "ERR_" ^ Zt.to_string n

(* ---------------------------------------------------------------- H2 *)

(* A profile is one value for each decision point the server side meets.
   "strict" takes every MAY/SHOULD the rejecting way, "lenient" every one
   the accepting way; RFC MUSTs have to come out the same under both. *)
type prof = {
  sp : sprofile;            (* H2State: closed-strict, refused, escalate *)
  fp : fprofile;            (* H2Flow *)
  hp : hprofile;            (* Hpack *)
  mp : mprofile;            (* H2Msg *)
  verify_pad : bool;        (* H2Wire.strip_pad *)
}

let strict = { sp = p_strict; fp = fp_tight; hp = p_std; mp = mp_strictest; verify_pad = true }
let lenient = {
  sp = p_lenient; fp = fp_default;
  hp = p_std;
  mp = { mp_name = VMinimal; mp_value = VMinimal; mp_pseudo = PlFieldValue; mp_host_check = false };
  verify_pad = false }

(* "+close": the server answers each accepted request at once, which is
   what the h2spec cases that call VerifyStreamClose wait for. *)
let close_on_resp = ref false

let prof_of p =
  let base, cl = match String.split_on_char '+' p with
    | [b; "close"] -> (b, true) | [b] -> (b, false) | _ -> failwith ("profile " ^ p) in
  close_on_resp := cl;
  match base with "strict" -> strict | "lenient" -> lenient | _ -> failwith ("profile " ^ p)

(* The server's own SETTINGS: what the harness says it advertised. *)
let our_max_frame = z 16384
let our_max_streams = z 100

type msg = {
  m_fields : field list option;      (* header section, once decoded *)
  m_data : bytes list;
  m_tr : field list;
  m_reset : bool;                    (* a stream error was sent *)
  m_own : bool;                      (* this server sent RST_STREAM on it *)
}

type st = {
  cont : cont_state;
  c : conn;
  w : flow;                          (* H2Flow's receive and send windows *)
  peer : settings;                   (* what the client told us *)
  tbl : (bytes * bytes) list;        (* HPACK dynamic table *)
  sz : Zt.t;
  blk : (Zt.t * bytes * bool) option;  (* sid, fragment so far, END_STREAM *)
  msgs : (Zt.t * msg) list;
}

let new_msg = { m_fields = None; m_data = []; m_tr = []; m_reset = false; m_own = false }
let get_msg s sid = try List.assoc sid s.msgs with Not_found -> new_msg
let set_msg s sid m = { s with msgs = (sid, m) :: List.remove_assoc sid s.msgs }

let has_flag fl f = (Zt.to_int fl) land f <> 0

exception Stop of string list

let run_h2 (p : prof) (x : string) : string list * st option =
  let ev = ref [] in
  let emit e = ev := e :: !ev in
  let conn_err e = emit ("GOAWAY:" ^ err_name e); raise (Stop (List.rev !ev)) in
  let bytes_x = explode x in
  let pre = preface in
  let n = List.length pre in
  let last = ref None in
  try
    if String.length x < n then (emit "INCOMPLETE"; raise (Stop (List.rev !ev)));
    if explode (String.sub x 0 n) <> pre then conn_err PROTOCOL_ERROR;
    let rest = List.filteri (fun i _ -> i >= n) bytes_x in
    let fs = match frames (fun _ -> true) rest with
      | WOk fs -> fs
      | WIncomplete -> emit "INCOMPLETE"; raise (Stop (List.rev !ev))
      | WErrSize -> conn_err FRAME_SIZE_ERROR in
    (match fs with
     | f0 :: _ when Zt.equal f0.f_type fT_SETTINGS -> ()
     | [] -> emit "INCOMPLETE"; raise (Stop (List.rev !ev))
     | _ -> conn_err PROTOCOL_ERROR);
    let s0 = { cont = CNone; c = conn0; w = flow0 p.fp; peer = s_default;
               tbl = []; sz = p.hp.hp_max; blk = None; msgs = [] } in
    let stream_err s sid e =
      emit (Printf.sprintf "RST:%d:%s" (zi sid) (err_name e));
      set_msg s sid { (get_msg s sid) with m_reset = true; m_own = true } in
    (* END_STREAM reached for [sid]: the message layer decides. *)
    let finish s sid =
      let m = get_msg s sid in
      if m.m_reset then s else
      match m.m_fields with
      | None -> s
      | Some fs ->
          (match accept p.mp fs (List.rev m.m_data) m.m_tr with
           | Some _ ->
               emit (Printf.sprintf "RESP:%d" (zi sid));
               (* h2spec's VerifyHeadersFrame / VerifyStreamClose wait for
                  the server's response; the server closes its side with a
                  HEADERS frame carrying END_STREAM (H2State.send_step). *)
               if not !close_on_resp then set_msg s sid { m with m_reset = true } else
               let st = lookup_state s.c.c_streams sid in
               let resp = { f_type = z 1; f_flags = z 5; f_sid = sid; f_payload = [] } in
               (match send_step RServer st resp with
                | StepTo st' ->
                    set_msg { s with c = { s.c with c_streams = set_state s.c.c_streams sid st' } }
                      sid { m with m_reset = true }
                | _ -> s)
           | None -> stream_err s sid PROTOCOL_ERROR) in
    (* A field block is complete. *)
    let block_done s sid frag es =
      match hdecode_block p.hp s.sz s.tbl frag with
      | None -> conn_err COMPRESSION_ERROR
      | Some ((fl, sz'), t') ->
          let s = { s with tbl = t'; sz = sz' } in
          let m = get_msg s sid in
          if m.m_reset then s else
          let opened = m.m_fields <> None in
          (match req_headers opened es with
           | None -> stream_err s sid PROTOCOL_ERROR
           | Some _ ->
               let m = if opened then { m with m_tr = fl } else { m with m_fields = Some fl } in
               let s = set_msg s sid m in
               if es then finish s sid else s) in
    let step s f =
      let s = match cont_step s.cont f with
        | None -> conn_err PROTOCOL_ERROR
        | Some c' -> { s with cont = c' } in
      match frame_check our_max_frame f with
      | VConnErr e -> conn_err e
      | VIgnore -> s
      | VStreamErr (sid, e) -> stream_err s sid e
      | VAccept ->
          let t = zi f.f_type and sid = f.f_sid in
          if t = 4 then begin                                   (* SETTINGS *)
            match recv_settings s.peer f with
            | (SErr e, _) -> conn_err e
            | (SOk peer', ack) ->
                let s = match set_initial peer'.s_window s.w.fl_send with
                  | (VConnErr e, _) -> conn_err e
                  | (_, w') -> { s with w = { s.w with fl_send = w' } } in
                (match ack with Some _ -> emit "SETTINGSACK" | None -> ());
                { s with peer = peer' }
          end else if t = 6 then begin                          (* PING *)
            (match ping_reaction f with
             | Some a -> emit ("PINGACK:" ^ to_hex (implode a.f_payload))
             | None -> ());
            s
          end else begin
            (* every other known type goes through the stream states *)
            let st0 = lookup_state s.c.c_streams sid in
            let s =
              match conn_recv p.sp RServer our_max_streams s.c f with
              | CStepConn e -> conn_err e
              | CStepStream (sid', e, c') -> stream_err { s with c = c' } sid' e
              | CStepOk c' ->
                  (* H2ClosedSignal.recv_step_closed_by: on a closed stream,
                     whether this server's own RST_STREAM closed it *)
                  (match st0, recv_step_closed_by p.sp (get_msg s sid).m_own RServer st0 f with
                   | StClosed, StepStream e -> stream_err { s with c = c' } sid e
                   | _ -> { s with c = c' }) in
            let s = if t = 3 then set_msg s sid { (get_msg s sid) with m_reset = true } else s in
            if t = 8 then begin                                 (* WINDOW_UPDATE *)
              match credit s.w.fl_send sid (be32 f.f_payload) with
              | (VConnErr e, _) -> conn_err e
              | (VStreamErr (sid', e), w') -> stream_err { s with w = { s.w with fl_send = w' } } sid' e
              | (_, w') -> { s with w = { s.w with fl_send = w' } }
            end else if t = 0 then begin                        (* DATA *)
              let s = match flow_step p.fp s.w.fl_recv f with
                | (VConnErr e, _) -> conn_err e
                | (VStreamErr (sid', e), w') -> stream_err { s with w = { s.w with fl_recv = w' } } sid' e
                | (_, w') -> { s with w = { s.w with fl_recv = w' } } in
              let m = get_msg s sid in
              if m.m_reset then s else
              match strip_pad p.verify_pad (has_flag f.f_flags 8) f.f_payload with
              | None -> conn_err PROTOCOL_ERROR
              | Some d ->
                  let s = set_msg s sid { m with m_data = d :: m.m_data } in
                  if has_flag f.f_flags 1 then finish s sid else s
            end else if t = 1 then begin                        (* HEADERS *)
              match strip_headers p.verify_pad f.f_flags f.f_payload with
              | None -> conn_err PROTOCOL_ERROR
              | Some frag ->
                  let es = has_flag f.f_flags 1 in
                  if has_flag f.f_flags 4 then block_done s sid frag es
                  else { s with blk = Some (sid, frag, es) }
            end else if t = 9 then begin                        (* CONTINUATION *)
              match s.blk with
              | Some (bsid, acc, es) when Zt.equal bsid sid ->
                  let acc = acc @ f.f_payload in
                  if has_flag f.f_flags 4 then block_done { s with blk = None } sid acc es
                  else { s with blk = Some (bsid, acc, es) }
              | _ -> s
            end else s
          end in
    let s = List.fold_left (fun s f -> let s' = step s f in last := Some s'; s') s0 fs in
    last := Some s;
    (List.rev !ev, Some s)
  with Stop evs -> (evs, !last)

let show_h2 p x =
  let (evs, s) = run_h2 p x in
  let p_ = p in
  let win = match s with
    | Some s ->
        [Printf.sprintf "WIN:conn=%s" (Zt.to_string s.w.fl_send.w_conn)]
        @ List.map (fun k -> Printf.sprintf "WIN:%d=%s" k
                      (Zt.to_string (win_of s.w.fl_send (z k)))) [1; 3]
        @ [Printf.sprintf "PEERINIT=%s" (Zt.to_string s.peer.s_window)]
    | None -> [] in
  String.concat " " (evs @ win)

(* -------------------------------------------------------------- gRPC *)

let no_lim = fun _ -> true

let show_bytes b = to_hex (implode b)

let show_msgs ms =
  String.concat "," (List.map (fun m ->
    (if m.gm_compressed then "c" else "u") ^ string_of_int (List.length m.gm_payload)) ms)

let greq p x =
  match grpc_server p.hp (fun _ -> true) p.verify_pad p.mp no_lim (z 1) (explode x) with
  | None -> "NOCALL"
  | Some c ->
      Printf.sprintf "CALL path=%s ctype=%s meta=%d msgs=[%s]"
        (implode c.g_path) (implode c.g_ctype) (List.length c.g_meta) (show_msgs c.g_msgs)

let gresp x =
  (* Frames, then H2Wire.glue (field blocks reassembled, padding and
     PRIORITY removed), then Hpack.hdecode_block with the connection's
     dynamic table, then the events of Grpc.grpc_client: header sections,
     DATA and RST_STREAM in order.  Interim responses, resets and the
     HTTP/2 validity of the response (Grpc.h2_resp_stream, through
     H2Resp.accept_resp under Grpc.grpc_h2_profile) are the model's, not
     the driver's. *)
  match frames (fun _ -> true) (explode x) with
  | WIncomplete -> "OPEN"
  | WErrSize -> "CONNERR"
  | WOk fs ->
      (match glue false fs with
       | GOk us ->
           let rsts = ref (List.filter (fun f -> zi f.f_type = 3) fs) in
           let tbl = ref [] and sz = ref p_std.hp_max in
           (try
              let evs = List.filter_map (function
                | UBlock b ->
                    (match hdecode_block p_std !sz !tbl b.b_raw with
                     | None -> raise Exit
                     | Some ((fl, sz'), t') ->
                         sz := sz'; tbl := t'; Some (GHeaders (fl, b.b_end_stream)))
                | UData (_, d, es) -> Some (GData (d, es))
                | UOther (_, t) when zi t = 3 ->
                    (match !rsts with
                     | f :: rest ->
                         rsts := rest;
                         let code = List.fold_left (fun a c -> a * 256 + Char.code c) 0 f.f_payload in
                         Some (GRst (err_of_nat (z code)))
                     | [] -> None)
                | _ -> None) us in
              (match grpc_client grpc_h2_profile no_lim evs with
               | GMalformed -> "PROTOCOL_ERROR"
               | GNoStatus -> "NOSTATUS"
               | GPending -> "PENDING"
               | GStatus r -> Printf.sprintf "STATUS %d msg=%s msgs=[%s]" (zi r.r_code)
                             (show_bytes (grpc_message_text r)) (show_msgs r.r_msgs))
            with Exit -> "DECODE_FAIL")
       | _ -> "CONNERR")

(* ------------------------------------------------------------- QPACK *)

(* A QPACK decoder script, ';'-separated steps:
     MAX <n>            SETTINGS_QPACK_MAX_TABLE_CAPACITY we advertised
     BLOCKED <n>        SETTINGS_QPACK_BLOCKED_STREAMS we advertised
     ENC <hex>          bytes on the encoder stream
     SEC <sid> <hex>    an encoded field section on request stream sid
     ACKED <n>          the encoder has learnt Known Received Count = n
   The wire format (RFC 9204 §4.1, §4.3, §4.5) is parsed here; every
   verdict -- capacity, insertion, eviction, Required Insert Count, Base,
   dynamic and static references -- is the model's. *)

let qerr_name = function
  | QPACK_DECOMPRESSION_FAILED -> "QPACK_DECOMPRESSION_FAILED"
  | QPACK_ENCODER_STREAM_ERROR -> "QPACK_ENCODER_STREAM_ERROR"
  | QPACK_DECODER_STREAM_ERROR -> "QPACK_DECODER_STREAM_ERROR"
  | QH3 _ -> "H3_ERROR"

exception QErr of string

(* RFC 9204 Appendix A, entries 0-98, supplied by qpack_cases.py *)
let qstatic : (string * string) array ref = ref [||]

let qint prefix (x : bytes) =
  match hint (z 8) (z prefix) x with
  | None -> raise (QErr "TRUNCATED")
  | Some (n, r) -> (n, r)

(* A string literal whose H bit sits just above an [prefix]-bit length. *)
let qstr prefix (x : bytes) =
  match x with
  | [] -> raise (QErr "TRUNCATED")
  | b :: _ ->
      let h = (Char.code b) land (1 lsl prefix) <> 0 in
      let (n, r) = qint prefix x in
      let n = zi n in
      if List.length r < n then raise (QErr "TRUNCATED");
      let s = List.filteri (fun i _ -> i < n) r and r' = List.filteri (fun i _ -> i >= n) r in
      if h then (match huff true s with None -> raise (QErr "HUFFMAN") | Some d -> (d, r'))
      else (s, r')

let entry_get (t : dqtable) abs =
  (* dq_entries is newest first; absolute index of the head is inserted-1 *)
  let pos = zi t.dq_inserted - 1 - abs in
  if pos < 0 then None else List.nth_opt t.dq_entries pos

let ok_or e = function None -> () | Some q -> raise (QErr (qerr_name q))

let run_qpack (qp : qprofile) script =
  let t = ref (dq0 (z 0)) in
  let blocked = ref 0 in
  let out = ref [] in
  let steps = List.filter (fun s -> String.trim s <> "") (String.split_on_char ';' script) in
  let exception Blk of Zt.t in
  let sec sid h =
    let x = explode (of_hex h) in
    let max_entries = zi !t.dq_max_capacity / 32 in
    let (enc, r) = qint 8 x in
    let ric = match decode_insert_count (z max_entries) enc !t.dq_inserted with
      | None -> raise (QErr "QPACK_DECOMPRESSION_FAILED")
      | Some n -> n in
    let sign = (match r with b :: _ -> Char.code b land 0x80 <> 0 | [] -> false) in
    let (delta, r) = qint 7 r in
    let base = match base_of sign ric delta with
      | None -> raise (QErr "QPACK_DECOMPRESSION_FAILED")
      | Some b -> b in
    (* The driver only parses the representations (§4.5) into
       Qpack.qline values; every verdict on the section -- blocked
       (§2.1.2), static and dynamic references (§3.1, §2.2.3), and
       the Required Insert Count against the one the section needs
       (§2.2.1, computed from the lines) -- is Qpack.qsection_verdict's. *)
    let lines = ref [] in
    let x = ref r in
    let add l k = lines := (l, k) :: !lines in
    (* k: how to produce the field once the model has accepted *)
    let dyn_entry post i =
      match field_ref_abs post base i with
      | None -> raise (QErr "NOENTRY")
      | Some a -> (match entry_get !t (zi a) with
                   | None -> raise (QErr "NOENTRY") | Some e -> e) in
    while !x <> [] do
      let b = Char.code (List.hd !x) in
      if b land 0x80 <> 0 then begin
        (* Indexed Field Line, §4.5.2: 1 T index(6) *)
        let (i, r) = qint 6 !x in
        (if b land 0x40 <> 0 then
           add (LStatic i) (fun () -> (!qstatic).(zi i))
         else
           add (LDynamic (false, i)) (fun () ->
             let (n, v) = dyn_entry false i in (implode n, implode v)));
        x := r
      end else if b land 0x40 <> 0 then begin
        (* Literal Field Line with Name Reference, §4.5.4: 01 N T index(4) *)
        let (i, r) = qint 4 !x in
        let (v, r) = qstr 7 r in
        (if b land 0x10 <> 0 then
           add (LStatic i) (fun () -> (fst (!qstatic).(zi i), implode v))
         else
           add (LDynamic (false, i)) (fun () ->
             (implode (fst (dyn_entry false i)), implode v)));
        x := r
      end else if b land 0x20 <> 0 then begin
        (* Literal Field Line with Literal Name, §4.5.6: 001 N H len(3) *)
        let (n, r) = qstr 3 !x in
        let (v, r) = qstr 7 r in
        add LLiteral (fun () -> (implode n, implode v)); x := r
      end else if b land 0x10 <> 0 then begin
        (* Indexed Field Line with Post-Base Index, §4.5.3: 0001 index(4) *)
        let (i, r) = qint 4 !x in
        add (LDynamic (true, i)) (fun () ->
          let (n, v) = dyn_entry true i in (implode n, implode v));
        x := r
      end else begin
        (* Literal with Post-Base Name Reference, §4.5.5: 0000 N index(3) *)
        let (i, r) = qint 3 !x in
        let (v, r) = qstr 7 r in
        add (LDynamic (true, i)) (fun () ->
          (implode (fst (dyn_entry true i)), implode v));
        x := r
      end
    done;
    let lines = List.rev !lines in
    (match qsection_verdict qp !t ric base (List.map fst lines) with
     | SecBlocked ->
         (* the section waits; whether the connection may hold one
            more blocked stream is Qpack.block_section's (try_sec) *)
         raise (Blk ric)
     | SecErr q -> raise (QErr (qerr_name q))
     | SecOk -> ());
    let fields = List.map (fun (_, k) -> k ()) lines in
    (* §4.4.1: having decoded a section with a non-zero Required
       Insert Count, the decoder sends a Section Acknowledgment, which
       acknowledges every entry below it.  The decoder knows what it
       has acknowledged, so Qpack.insert_verdict's §2.1.1 check reads
       that count. *)
    if Zt.lt !t.dq_acked ric then t := { !t with dq_acked = ric };
    out := Printf.sprintf "SEC:%s:ric=%d,base=%d:%s" sid (zi ric) (zi base)
             (String.concat "," (List.map (fun (n, v) -> n ^ "=" ^ v) fields)) :: !out
  in
  (* Scheduling, connection-wide (RFC 9204 §2.1.2; fourth external review
     U02): whether an arriving section is decoded now or waits, the
     waiting list, the blocked-stream count and the release order are all
     Qpack.qsch_step's.  The driver keeps each section's bytes under the
     model's tag and decodes a section when the model delivers it. *)
  let sched = ref (qsc0 (z 0)) and stash = ref [] and ntag = ref 0 in
  let ric_of h =
    let (enc, _) = qint 8 (explode (of_hex h)) in
    match decode_insert_count (z (zi !t.dq_max_capacity / 32)) enc !t.dq_inserted with
    | None -> raise (QErr "QPACK_DECOMPRESSION_FAILED")
    | Some n -> n in
  let step ev =
    let n = List.length !sched.qs_done in
    (match qsch_step (z !blocked) !sched ev with
     | None -> raise (QErr "QPACK_DECOMPRESSION_FAILED")
     | Some st -> sched := st);
    let fresh = List.filteri (fun i _ -> i >= n) !sched.qs_done in
    List.iter (fun s ->
      let (sid, h, ric) = List.assoc (zi s.qp_tag) !stash in
      (* the Required Insert Count read on arrival is the one the model
         scheduled with; decoding again later must give the same *)
      if not (Zt.equal (ric_of h) ric) then failwith "Required Insert Count changed";
      try sec sid h with Blk _ -> failwith "model delivered a blocked section") fresh;
    fresh <> [] in
  let arrive sid h =
    let ric = ric_of h in
    let tag = !ntag in incr ntag;
    stash := (tag, (sid, h, ric)) :: !stash;
    if not (step (QSection { qp_sid = z (int_of_string sid); qp_ric = ric; qp_tag = z tag })) then
      out := ("BLK:" ^ sid) :: !out in
  let on_insert () = ignore (step QInsert) in
  (try
    List.iter (fun step ->
      match String.split_on_char ' ' (String.trim step) with
      | ["MAX"; n] -> t := dq0 (z (int_of_string n)); sched := qsc0 (z 0)
      | ["BLOCKED"; n] -> blocked := int_of_string n
      | ["ACKED"; n] -> t := { !t with dq_acked = z (int_of_string n) }
      | ["ENC"; h] ->
          let x = ref (explode (of_hex h)) in
          while !x <> [] do
            let b = Char.code (List.hd !x) in
            if b land 0x80 <> 0 then begin
              (* Insert with Name Reference, §4.3.2: 1 T index(6) *)
              let static = b land 0x40 <> 0 in
              let (i, r) = qint 6 !x in
              let name =
                if static then begin
                  ok_or () (static_ref_verdict true i);
                  explode (fst (!qstatic).(zi i))
                end else begin
                  let abs = zi !t.dq_inserted - 1 - zi i in
                  (* relative to the insert count on the encoder stream *)
                  ok_or () (encoder_ref_verdict !t i);
                  match (if abs < 0 then None else entry_get !t abs) with
                  | Some (n, _) -> n
                  | None -> raise (QErr "NOENTRY")
                end in
              let (v, r) = qstr 7 r in
              ok_or () (insert_verdict !t (name, v));
              t := do_insert !t (name, v);
              out := Printf.sprintf "INS:%s=%s" (implode name) (implode v) :: !out; on_insert ();
              x := r
            end else if b land 0x40 <> 0 then begin
              (* Insert with Literal Name, §4.3.3: 01 H len(5) *)
              let (n, r) = qstr 5 !x in
              let (v, r) = qstr 7 r in
              ok_or () (insert_verdict !t (n, v));
              t := do_insert !t (n, v);
              out := Printf.sprintf "INS:%s=%s" (implode n) (implode v) :: !out; on_insert ();
              x := r
            end else if b land 0x20 <> 0 then begin
              (* Set Dynamic Table Capacity, §4.3.1: 001 cap(5) *)
              let (c, r) = qint 5 !x in
              ok_or () (set_capacity_verdict !t c);
              t := do_set_capacity !t c;
              out := Printf.sprintf "CAP:%d" (zi c) :: !out;
              x := r
            end else begin
              (* Duplicate, §4.3.4: 000 index(5) *)
              let (i, r) = qint 5 !x in
              let abs = zi !t.dq_inserted - 1 - zi i in
              ok_or () (encoder_ref_verdict !t i);
              (match (if abs < 0 then None else entry_get !t abs) with
               | None -> raise (QErr "NOENTRY")
               | Some e ->
                   ok_or () (insert_verdict !t e);
                   t := do_insert !t e;
                   out := Printf.sprintf "DUP:%d" abs :: !out; on_insert ());
              x := r
            end
          done
      | ["SEC"; sid; h] -> arrive sid h
      | _ -> failwith ("qpack step " ^ step))
      steps
  with QErr e -> out := ("ERR:" ^ e) :: !out);
  String.concat " " (List.rev !out)

(* ------------------------------------------------- HTTP/3 over QPACK *)

(* A script for H3Q, ';'-separated steps:
     MAX <n>                       SETTINGS_QPACK_MAX_TABLE_CAPACITY (first)
     BLOCKED <n>                   SETTINGS_QPACK_BLOCKED_STREAMS
     ENC <hex>                     encoder-stream bytes
     REQ <sid> <ended 0|1> <hex>   the whole request stream <sid> ('-': empty); every
                                   HEADERS frame's field section arrives on
                                   the QPACK connection now, in order
     OUT <sid>                     print H3Msg.h3_outcome_q for stream <sid>
                                   against the connection as it is now
   The driver parses the wire formats (RFC 9204 §4.3, §4.5; RFC 9114 §7.1
   through H3Wire.h3_frames) into QpackH3 events.  What a section decodes
   to, when it is decoded, whether it blocks, and the outcome of the
   request stream are QpackH3.qc_step's and H3Msg.h3_outcome_q's.  A field
   section is bound to the tag it arrived under on its own stream. *)

let h3_reject ty = List.mem (zi ty) [2; 3; 4; 5; 6; 7; 8; 9; 13]

let out_name = function
  | OWait -> "WAIT" | OBlocked -> "BLOCKED" | OIncomplete -> "INCOMPLETE"
  | ODecodeErr -> "DECODE_ERR" | OMalformed -> "MALFORMED" | OAccept _ -> "ACCEPT"
  | OFrameErr H3_FRAME_UNEXPECTED -> "H3_FRAME_UNEXPECTED"
  | OFrameErr H3_FRAME_ERROR -> "H3_FRAME_ERROR"
  | OFrameErr _ -> "H3_ERROR"

(* §4.5: a field section into a QpackH3.qsec; the Required Insert Count is
   decoded once, against the Insert Count on arrival (§4.5.1.1). *)
let parse_qsec (t : dqtable) (x : bytes) : qsec =
  let max_entries = zi t.dq_max_capacity / 32 in
  let (enc, r) = qint 8 x in
  let ric = match decode_insert_count (z max_entries) enc t.dq_inserted with
    | None -> raise (QErr "QPACK_DECOMPRESSION_FAILED") | Some n -> n in
  let sign = (match r with b :: _ -> Char.code b land 0x80 <> 0 | [] -> false) in
  let (delta, r) = qint 7 r in
  let base = match base_of sign ric delta with
    | None -> raise (QErr "QPACK_DECOMPRESSION_FAILED") | Some b -> b in
  let lines = ref [] and x = ref r in
  while !x <> [] do
    let b = Char.code (List.hd !x) in
    if b land 0x80 <> 0 then begin
      let (i, r) = qint 6 !x in
      lines := (if b land 0x40 <> 0 then FStatic (i, None) else FDynamic (false, i, None)) :: !lines;
      x := r
    end else if b land 0x40 <> 0 then begin
      let (i, r) = qint 4 !x in
      let (v, r) = qstr 7 r in
      lines := (if b land 0x10 <> 0 then FStatic (i, Some v) else FDynamic (false, i, Some v)) :: !lines;
      x := r
    end else if b land 0x20 <> 0 then begin
      let (n, r) = qstr 3 !x in
      let (v, r) = qstr 7 r in
      lines := FLiteral (n, v) :: !lines; x := r
    end else if b land 0x10 <> 0 then begin
      let (i, r) = qint 4 !x in
      lines := FDynamic (true, i, None) :: !lines; x := r
    end else begin
      let (i, r) = qint 3 !x in
      let (v, r) = qstr 7 r in
      lines := FDynamic (true, i, Some v) :: !lines; x := r
    end
  done;
  { sc_ric = ric; sc_base = base; sc_lines = List.rev !lines }

let run_h3q (qp : qprofile) (mp : mprofile) script =
  let sget i =
    let i = zi i in
    if i < Array.length !qstatic then
      let (n, v) = (!qstatic).(i) in Some (explode n, explode v)
    else None in
  let promised = ref 0 in
  let c = ref (qc0 (dq0 (z 0))) in
  let out = ref [] in
  let ntag = ref 0 in
  let streams = Hashtbl.create 8 in   (* sid -> (ended, bytes, [(section, tag)]) *)
  let step ev =
    match qc_step qp sget (z !promised) !c ev with
    | None -> raise (QErr "CONNECTION_ERROR")
    | Some c' -> c := c' in
  let enc h =
    let x = ref (explode (of_hex h)) in
    while !x <> [] do
      let t = !c.qc_tbl in
      let b = Char.code (List.hd !x) in
      if b land 0x80 <> 0 then begin
        let (i, r) = qint 6 !x in
        let name =
          if b land 0x40 <> 0 then begin
            ok_or () (static_ref_verdict true i); explode (fst (!qstatic).(zi i))
          end else begin
            ok_or () (encoder_ref_verdict t i);
            match dq_get t (z (zi t.dq_inserted - 1 - zi i)) with
            | Some (n, _) -> n | None -> raise (QErr "NOENTRY")
          end in
        let (v, r) = qstr 7 r in
        step (CInsert (name, v)); x := r
      end else if b land 0x40 <> 0 then begin
        let (n, r) = qstr 5 !x in
        let (v, r) = qstr 7 r in
        step (CInsert (n, v)); x := r
      end else if b land 0x20 <> 0 then begin
        let (cap, r) = qint 5 !x in
        step (CCapacity cap); x := r
      end else begin
        let (i, r) = qint 5 !x in
        ok_or () (encoder_ref_verdict t i);
        (match dq_get t (z (zi t.dq_inserted - 1 - zi i)) with
         | None -> raise (QErr "NOENTRY")
         | Some e -> step (CInsert e));
        x := r
      end
    done in
  let req sid ended h =
    let x = if h = "-" then [] else explode (of_hex h) in
    let secs = ref [] in
    (match h3_frames h3_reject x with
     | HOk fs ->
         List.iter (fun f ->
           if zi f.h3_type = 1 then begin
             let y = f.h3_payload in
             let tag = !ntag in incr ntag;
             let s = parse_qsec !c.qc_tbl y in
             secs := !secs @ [(y, tag)];
             step (CSection (z (int_of_string sid), z tag, s))
           end) fs
     | _ -> ());
    Hashtbl.replace streams sid (ended = "1", x, !secs) in
  let outcome sid =
    let (ended, x, secs) = Hashtbl.find streams sid in
    let bind y = match List.assoc_opt y secs with Some g -> z g | None -> z (-1) in
    out := Printf.sprintf "OUT:%s:%s" sid
             (out_name (h3_outcome_q h3_reject (dq_conn bind !c) mp ended x)) :: !out in
  (try
    List.iter (fun st ->
      match String.split_on_char ' ' (String.trim st) with
      | ["MAX"; n] -> c := qc0 (dq0 (z (int_of_string n)))
      | ["BLOCKED"; n] -> promised := int_of_string n
      | ["ENC"; h] -> enc h
      | ["REQ"; sid; e; h] -> req sid e h
      | ["OUT"; sid] -> outcome sid
      | _ -> failwith ("h3q step " ^ st))
      (List.filter (fun s -> String.trim s <> "") (String.split_on_char ';' script))
  with QErr e -> out := ("ERR:" ^ e) :: !out);
  String.concat " " (List.rev !out)

(* -------------------------------------------------------------- main *)

let () =
  try
    while true do
      let line = input_line stdin in
      let ans =
        match String.index_opt line ' ' with
        | None -> "?"
        | Some i ->
            let cmd = String.sub line 0 i and rest = String.sub line (i + 1) (String.length line - i - 1) in
            let arg2 () = match String.index_opt rest ' ' with
              | Some j -> (String.sub rest 0 j, String.sub rest (j + 1) (String.length rest - j - 1))
              | None -> (rest, "") in
            match cmd with
            | "H2" -> let (p, h) = arg2 () in show_h2 (prof_of p) (of_hex h)
            | "GREQ" -> let (p, h) = arg2 () in greq (prof_of p) (of_hex h)
            | "GRESP" -> gresp (of_hex rest)
            | "H3MSG" ->
                (* H3MSG <profile> <fields> <data> <trailers>: name=value hex
                   pairs joined by ',' ('-' for none); Qpack/frames aside,
                   this is RFC 9114 §4.2-§4.3 alone (H3Msg.h3_accept). *)
                let parts = String.split_on_char ' ' rest in
                let fl x = if x = "-" then [] else List.map (fun e ->
                  match String.split_on_char '=' e with
                  | [n; v] -> (explode (of_hex n), explode (of_hex v))
                  | _ -> failwith "field") (String.split_on_char ',' x) in
                (match parts with
                 | [p; f; d; t] ->
                     let d = if d = "-" then [] else [explode (of_hex d)] in
                     (match h3_accept (prof_of p).mp (fl f) d (fl t) with
                      | Some _ -> "ACCEPT" | None -> "H3_MESSAGE_ERROR")
                 | _ -> "?")
            | "GSTATUS" -> Zt.to_string (http_to_grpc (explode rest))
            | "QSTATIC" ->
                qstatic := Array.of_list (List.map (fun e ->
                  match String.split_on_char '=' e with
                  | n :: v -> (of_hex n, of_hex (String.concat "=" v))
                  | [] -> ("", "")) (String.split_on_char ',' rest));
                Printf.sprintf "OK %d" (Array.length !qstatic)
            | "H3Q" ->
                (match String.split_on_char ' ' rest with
                 | qpn :: mpn :: sc ->
                     run_h3q (if qpn = "impatient" then q_impatient else q_tolerant)
                       (prof_of mpn).mp (String.concat " " sc)
                 | _ -> "?")
            | "QP" -> let (p, sc) = arg2 () in
                run_qpack (if p = "impatient" then q_impatient else q_tolerant) sc
            | _ -> "?" in
      print_endline ans
    done
  with End_of_file -> ()
