(* TCP adapter. All wire parsing and encoding lives in the extracted core. *)
module Big = Z
open Ref_http
open Unix

let octets s = List.init (String.length s) (String.get s)
let string xs = String.of_seq (List.to_seq xs)
let with_socket f =
  let fd = socket PF_INET SOCK_STREAM 0 in
  Fun.protect ~finally:(fun () -> close fd) (fun () ->
    setsockopt_float fd SO_RCVTIMEO 10.;
    setsockopt_float fd SO_SNDTIMEO 10.;
    f fd)

let read_piece fd =
  let b = Bytes.create 4096 in
  match read fd b 0 (Bytes.length b) with
  | 0 -> EFin, []
  | n -> EOpen, octets (Bytes.sub_string b 0 n)
  | exception Unix_error ((ECONNRESET | ETIMEDOUT | EAGAIN | EWOULDBLOCK),_,_) -> ELost, []

let write_piece fd s off len =
  let n = write_substring fd s off (min len 4096) in
  if n = 0 then failwith "zero byte write";
  n

let send fd xs =
  let s = string xs in
  let rec loop off =
    if off < String.length s then loop (off + write_piece fd s off (String.length s - off))
  in loop 0

(* Both configured post-HTTP services use a local byte echo. Neither
   service opens an outbound connection or invokes the HTTP parser. *)
let rec handoff fd rest =
  send fd rest;
  match read_piece fd with
  | EOpen, y -> handoff fd y
  | _ -> ()

let timestamp () =
  let t = gmtime (time ()) in
  Some { c_year = Big.of_int (t.tm_year + 1900); c_month = Big.of_int (t.tm_mon + 1);
         c_day = Big.of_int t.tm_mday; c_hour = Big.of_int t.tm_hour;
         c_min = Big.of_int t.tm_min; c_sec = Big.of_int t.tm_sec }

let serve fd =
  let rec loop e x pending delivered =
    match run_server (timestamp ()) e x pending with
    | Disconnect -> ()
    | Push (wire,n) ->
        send fd wire;
        (match n with
         | Again (rest,p) -> loop e rest p (if p = None then 0 else delivered)
         | Last -> ()
         | Handoff rest -> send fd (opening e x); handoff fd rest)
    | Pull ->
        if e <> EOpen then failwith "wait after end";
        let delivered = match partial_q x with
          | Some prefix when List.length prefix > delivered ->
              let total = List.length prefix in
              Printf.eprintf "request body prefix=%d\n%!" total; total
          | _ -> delivered in
        let e',y = read_piece fd in loop e' (x @ y) pending delivered
  in loop EOpen [] None 0

let listen_local serve port = with_socket (fun sock ->
  setsockopt sock SO_REUSEADDR true;
  bind sock (ADDR_INET (inet_addr_loopback,port));
  listen sock 16;
  (match getsockname sock with ADDR_INET (_,p) -> Printf.printf "READY %d\n%!" p | _ -> ());
  while true do
    let fd,_ = accept sock in
    Fun.protect ~finally:(fun () -> close fd) (fun () ->
      try serve fd with Unix_error _ | Failure _ | Stack_overflow as exn ->
        Printf.eprintf "connection ended: %s\n%!" (Printexc.to_string exn))
  done)

let run host port method_ target body chunk expect up count sequential =
  let authority = host ^ ":" ^ string_of_int port in
  let u,header = match build_safe (octets method_) (octets target) (octets authority)
                          (octets body) chunk expect up with
    | Some pair -> pair | None -> failwith "unsupported request"
  in
  let sequential = sequential || not (can_pipeline (octets method_)) in
  if count < 1 || (count > 1 && (expect || up || method_ = "CONNECT")) then
    failwith "use one request for Expect or switching";
  with_socket (fun fd ->
    let address = (gethostbyname host).h_addr_list.(0) in
    connect fd (ADDR_INET (address,port));
    let k = ref cfresh in
    let event ev = k := paced_client !k ev in
    let flush n =
      let data = string !k.c_left in
      let rec loop off =
        if off < n then (
          let sent = write_piece fd data off (n-off) in
          event (Sent (Big.of_int sent)); loop (off+sent))
      in loop 0
    in
    let delivered = ref 0 in
    let stream xs =
      let tail = string (List.filteri (fun i _ -> i >= !delivered) xs) in
      print_string tail; Stdlib.flush Stdlib.stdout;
      delivered := !delivered + String.length tail
    in
    let rec receive waiting =
      let next, fresh = guarded_poll !k in
      k := next;
      let waiting = match fresh with
      | None -> waiting
      | Some (i,r) ->
        Printf.eprintf "owner=%s status=%s trailers=%d\n%!" (Big.to_string i)
          (Big.to_string r.rsp_status) (List.length r.rsp_trailers);
        stream r.rsp_body; delivered := 0;
        if unsafe_reuse r then failwith "response with faulty framing, treated as incomplete";
        if waiting && !k.c_mode = MSend && Big.equal r.rsp_status (Big.of_int 100) then (
          flush (List.length !k.c_left); false)
        else waiting
      in
      if !k.c_wait <> [] then (
        if !k.c_mode = MClosed || !k.c_mode = MSwitched then failwith "response incomplete or refused";
        if fresh = None then (
          let q = List.hd !k.c_wait in
          Option.iter stream (partial_r q.req_method !k.c_in);
          if waiting && select [fd] [] [] 1. = ([],[],[]) then (
            flush (List.length !k.c_left); receive false)
          else (
            let e,y = read_piece fd in
            event (if e = EOpen then Input y else Ended e); receive waiting))
        else receive waiting)
    in
    try
      for _ = 1 to count do
        event (Start u);
        if !k.c_left = [] then failwith "cannot start request";
        flush (if expect then Big.to_int header else List.length u);
        if sequential then receive expect
      done;
      if not sequential then receive expect;
      if !k.c_mode = MSwitched then prerr_endline "switched" else event Abort
    with exn -> event Abort; raise exn)

(* A single fixed loopback peer. Each upstream transaction finishes before
   the next one begins, including for pipelined downstream input. *)
let proxy port fd =
  let relay q u =
    let rec read_reply peer e x =
      match proxy_out q e x with
      | MoreUp ->
          if e <> EOpen then failwith "unexpected upstream EOF";
          let e',y = read_piece peer in read_reply peer e' (x @ y)
      | FailedUp -> false
      | Deliver (wire,z,again) ->
          send fd wire;
          if again then read_reply peer e z else true
    in
    with_socket (fun peer ->
      try
        connect peer (ADDR_INET (inet_addr_loopback,port));
        send peer u;
        read_reply peer EOpen []
      with Unix_error (_,("connect"|"read"),_) -> false)
  in
  let rec next e x =
    match proxy_in e x with
    | EndDown -> ()
    | Local wire -> send fd wire
    | MoreDown ->
        (match proxy_early x with
         | Some msg -> send fd msg
         | None ->
             if e <> EOpen then failwith "unexpected downstream EOF";
             let e',y = read_piece fd in next e' (x @ y))
    | Forward (q,u,tail,last) ->
        if relay q u then (if not last then next e tail)
        else send fd (unavailable q)
  in next EOpen []

let unwrap = function Some x -> x | None -> failwith "outside supported protocol domain"

(* The verified HTTP/2 machine reports cumulative control and data bytes.
   Check each prefix before writing any newly produced suffix. *)
let incremental fd =
  let sent = ref "" in
  fun bytes ->
    let s = string bytes in
    if not (String.starts_with ~prefix:!sent s) then failwith "output changed";
    let off = String.length !sent in
    send fd (octets (String.sub s off (String.length s - off)));
    sent := s

let h2_server fd =
  let control = incremental fd and payload = incremental fd in
  send fd h2_hello;
  let rec read_all x =
    match read_piece fd with
    | EOpen,y ->
        let x = x @ y in
        let ack,out = unwrap (h2_serve x) in
        control ack; payload out; read_all x
    | _ -> ()
  in read_all []

let h2_client host port m path count =
  if count < 1 || count > 32 then failwith "use 1..32 streams";
  let body = if m = "POST" then octets (In_channel.input_all Stdlib.stdin) else [] in
  let a = octets (host ^ ":" ^ string_of_int port) in
  let jobs = List.init count (fun _ -> ((octets m,a),octets path),body) in
  let req = unwrap (h2_open jobs) in
  with_socket (fun fd ->
    connect fd (ADDR_INET ((gethostbyname host).h_addr_list.(0),port));
    send fd req;
    let control = incremental fd in
    let rec read_all x =
      match read_piece fd with
      | EOpen,y ->
          let x = x @ y in
          let ack,rs = unwrap (h2_read jobs x) in
          control ack;
          if List.length rs < count then read_all x else (
            let ordered = List.sort (fun ((i,_),_) ((j,_),_) -> Big.compare i j) rs in
            List.iteri (fun i ((sid,st),b) ->
              if i >= count || not (Big.equal sid (Big.of_int (2*i+1))) then failwith "stream mismatch";
              Printf.eprintf "stream=%s status=%s\n%!" (Big.to_string sid) (Big.to_string st);
              print_string (string b)) ordered)
      | _ -> failwith "incomplete HTTP/2 exchange"
    in read_all [])

(* Length-delimited octets on local pipes only. No QUIC framing here. *)
let get_blob n = octets (really_input_string Stdlib.stdin (int_of_string n))
let put_blob tag b =
  let s = string b in Printf.printf "%s %d\n%s%!" tag (String.length s) s
let h3_worker server authority =
  let st = ref ref3_empty in
  let command cmd =
    match String.split_on_char ' ' cmd with
    | ["control"] -> put_blob "wire" ref3_control
    | ["check";n] -> put_blob (if ref3_control_ok (get_blob n) then "ok" else "reject") []
    | ["request";m;an;bn] when not server && (m="GET" || m="POST") ->
        let a = get_blob an in
        put_blob "wire" (unwrap (ref3_request (m="POST") a (get_blob bn)))
    | ["step";id;fin;n] ->
        let sid = Big.of_string id in
        if Big.sign sid < 0 then failwith "negative stream";
        let next,act = scoped_step server (octets authority) !st sid (get_blob n) (fin="1") in
        st := next;
        (match act with
        | H3Wait -> put_blob "wait" []
        | H3Write w -> put_blob "write" w
        | H3Done b -> put_blob "done" b
        | H3Reject -> put_blob "reject" [])
    | _ -> failwith "bad QUIC adapter command"
  in
  let rec loop () = match input_line Stdlib.stdin with
    | line -> command line; loop ()
    | exception End_of_file -> ()
  in loop ()

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  try match Array.to_list Sys.argv with
  | [_;"translate";kind;src;dst;context] ->
      let version = function "1" -> Big.one | "2" -> Big.of_int 2 | "3" -> Big.of_int 3
        | _ -> failwith "use 1, 2 or 3" in
      let src,dst = version src,version dst in
      let input = octets (In_channel.input_all Stdlib.stdin) in
      let result = match kind,context with
        | "request",("http"|"https") -> bridge_request_as src dst (context="https") input
        | "response",m -> bridge_response src dst (octets m) input
        | _ -> failwith "translate request SRC DST http|https or translate response SRC DST METHOD"
      in print_string (string (unwrap result))
  | [_;"server";p] -> listen_local serve (int_of_string p)
  | [_;"proxy";p;up] ->
      if int_of_string p = int_of_string up then failwith "loop";
      listen_local (proxy (int_of_string up)) (int_of_string p)
  | [_;"h2-server";p] -> listen_local h2_server (int_of_string p)
  | [_;"h2-client";host;p;m;path;n] -> h2_client host (int_of_string p) m path (int_of_string n)
  | [_;"quic-worker";("server"|"client" as mode);authority] -> h3_worker (mode="server") authority
  | _::"client"::host::p::m::t::flags ->
      let has s = List.mem s flags in
      let count = List.fold_left (fun n f ->
        if String.starts_with ~prefix:"--count=" f then int_of_string (String.sub f 8 (String.length f - 8))
        else if List.mem f ["--stdin";"--chunk";"--expect";"--upgrade";"--sequential"] then n
        else failwith ("unknown flag " ^ f)) 1 flags in
      let body = if has "--stdin" then In_channel.input_all Stdlib.stdin else "" in
      run host (int_of_string p) m t body (has "--chunk") (has "--expect") (has "--upgrade") count (has "--sequential")
  | _ -> failwith "server PORT | client HOST PORT METHOD TARGET [--stdin] [--chunk] [--expect] [--upgrade] [--count=N] [--sequential]"
  with exn -> prerr_endline (Printexc.to_string exn); exit 1
