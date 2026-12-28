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

let read_piece ?(size=4096) fd =
  let b = Bytes.create size in
  match read fd b 0 (Bytes.length b) with
  | 0 -> EFin, []
  | n -> EOpen, octets (Bytes.sub_string b 0 n)
  | exception Unix_error ((ECONNRESET | ETIMEDOUT | EAGAIN | EWOULDBLOCK),_,_) -> ELost, []

let write_piece fd s off len =
  let n = write_substring fd s off (min len 4096) in
  if n = 0 then failwith "zero byte write";
  n

let timestamp () =
  let t = gmtime (time ()) in
  Some { c_year = Big.of_int (t.tm_year + 1900); c_month = Big.of_int (t.tm_mon + 1);
         c_day = Big.of_int t.tm_mday; c_hour = Big.of_int t.tm_hour;
         c_min = Big.of_int t.tm_min; c_sec = Big.of_int t.tm_sec }

(* The server's controller gives the orders, before and after a switch of
   protocols. Each decision gets one reading of the clock. *)
let serve fd =
  let rec loop shown k =
    let k = desk_decide (timestamp ()) k in
    match desk_next k with
    | DStop -> ()
    | DProceed -> loop shown k
    | DWrite w ->
        let s = string w in
        loop 0 (desk_did k (DWrote (Big.of_int (write_piece fd s 0 (String.length s)))))
    | DRead ->
        let shown = match desk_shown k with
          | Some prefix when List.length prefix > shown ->
              let total = List.length prefix in
              Printf.eprintf "request body prefix=%d\n%!" total; total
          | _ -> shown in
        loop shown (desk_did k (match read_piece fd with EOpen,y -> DCame y | e,_ -> DGone e))
  in loop 0 desk_open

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

(* The controller says what to do; this loop moves the octets, keeps the
   one second clock and prints what is reported. *)
let run host port method_ target body chunk expect up count sequential =
  let authority = host ^ ":" ^ string_of_int port in
  let user = match user_session (octets method_) (octets target) (octets authority)
                     (octets body) chunk expect up (Big.of_int count) sequential with
    | Some u -> u | None -> failwith "unsupported request" in
  with_socket (fun fd ->
    connect fd (ADDR_INET ((gethostbyname host).h_addr_list.(0),port));
    let delivered = ref 0 in
    let stream xs =
      let tail = string (List.filteri (fun i _ -> i >= !delivered) xs) in
      print_string tail; Stdlib.flush Stdlib.stdout;
      delivered := !delivered + String.length tail
    in
    let rec loop u =
      match user_next u with
      | Write w,u ->
          let s = string w in
          loop (user_did u (Wrote (Big.of_int (write_piece fd s 0 (String.length s)))))
      | Listen timed,u ->
          Option.iter stream (arriving u);
          loop (user_did u (
            if timed && select [fd] [] [] 1. = ([],[],[]) then TimedOut
            else match read_piece fd with EOpen,y -> Came y | e,_ -> Gone e))
      | Report (i,r,complete),u ->
          Printf.eprintf "owner=%s status=%s trailers=%d\n%!" (Big.to_string i)
            (Big.to_string r.rsp_status) (List.length r.rsp_trailers);
          stream r.rsp_body; delivered := 0;
          if not complete then prerr_endline "response with faulty framing, treated as incomplete";
          loop u
      | Finished switched,_ -> if switched then prerr_endline "switched"
      | Broken,_ -> failwith "response incomplete or refused"
    in loop user)

(* The proxy's controller gives the orders. Here are only the two sockets:
   the peer is one fixed loopback port, and a new connection for each Dial. *)
let proxy port fd =
  let peer = ref None in
  let hang () = Option.iter close !peer; peer := None in
  let up () = Option.get !peer in
  let dial () =
    let s = socket PF_INET SOCK_STREAM 0 in
    peer := Some s;
    setsockopt_float s SO_RCVTIMEO 10.; setsockopt_float s SO_SNDTIMEO 10.;
    match connect s (ADDR_INET (inet_addr_loopback,port)) with
    | () -> Connected | exception Unix_error _ -> Unreachable in
  let write fd w = let s = string w in write_piece fd s 0 (String.length s) in
  let rec loop r =
    let order,r = relay_next r in
    match order with
    | Quit -> ()
    | Proceed -> loop r
    | Release -> hang (); loop r
    | Dial -> loop (relay_did r (dial ()))
    | WriteDown w -> loop (relay_did r (SentDown (Big.of_int (write fd w))))
    | WriteUp w -> loop (relay_did r (match write (up ()) w with
        | n -> SentUp (Big.of_int n) | exception (Unix_error _ | Failure _) -> UpEnds ELost))
    | ReadDown -> loop (relay_did r (match read_piece fd with EOpen,y -> FromDown y | e,_ -> DownEnds e))
    | ReadUp -> loop (relay_did r (match read_piece (up ()) with EOpen,y -> FromUp y | e,_ -> UpEnds e))
  in Fun.protect ~finally:hang (fun () -> loop relay_open)

let unwrap = function Some x -> x | None -> failwith "outside supported protocol domain"

(* Both HTTP/2 programs follow the extracted controller. *)
let rec multiplex fd m =
  match mux_next m with
  | H2Write w -> let s = string w in
      multiplex fd (mux_did m (H2Wrote (Big.of_int (write_piece fd s 0 (String.length s)))))
  | H2Read -> multiplex fd (mux_did m (match read_piece ~size:65536 fd with EOpen,y -> H2Came y | _ -> H2Gone))
  | H2Report rs ->
      let answered (sid,r) =
        let sid = Big.to_string sid in
        match r with
        | Answered (st,b) ->
            Printf.eprintf "stream=%s status=%s\n%!" sid (Big.to_string st);
            print_string (string b); true
        | WasReset -> Printf.eprintf "stream=%s reset\n%!" sid; false
        | Unprocessed -> Printf.eprintf "stream=%s unprocessed\n%!" sid; false
        | Lost -> Printf.eprintf "stream=%s lost\n%!" sid; false in
      let all = List.for_all Fun.id (List.map answered rs) in
      multiplex fd (mux_shown m);
      if not all then failwith "not every request was answered"
  | H2Finished -> ()
  | H2Broken r -> failwith (match r with
      | NotHttp2 -> "the peer does not speak HTTP/2"
      | _ -> (match blame r with
          | Violation -> "the peer broke the protocol"
          | LocalLimit -> "the peer went past a limit of this program, or asked for what it does not support"
          | AuditOnly -> "the connection did not pass the audit of this program, which does not show a fault of the peer")
          ^ "; GOAWAY with error " ^ Big.to_string (reason_code r))

let h2_server fd = multiplex fd (unwrap mux_server)

let h2_client host port m path count =
  let body = if m = "POST" then octets (In_channel.input_all Stdlib.stdin) else [] in
  let a = octets (host ^ ":" ^ string_of_int port) in
  let client = unwrap (mux_client (List.init count (fun _ -> ((octets m,a),octets path),body))) in
  with_socket (fun fd ->
    connect fd (ADDR_INET ((gethostbyname host).h_addr_list.(0),port));
    multiplex fd client)

(* One QUIC connection. Events come on standard input and the controller's
   actions go to standard output, as length-delimited octets on local
   pipes. The other end of the pipes, quic.py, carries the actions out. *)
let h3_worker did life conn =
  let blob n = octets (really_input_string Stdlib.stdin (int_of_string n)) in
  let put tag b = let s = string b in Printf.printf "%s %d\n%s" tag (String.length s) s in
  let show = function
    | H3Send (id,b,fin) -> put (Printf.sprintf "send %s %d" (Big.to_string id) (Bool.to_int fin)) b
    | H3Drop (id,code) -> Printf.printf "drop %s %s\n" (Big.to_string id) (Big.to_string code)
    | H3Quit (id,code) -> Printf.printf "quit %s %s\n" (Big.to_string id) (Big.to_string code)
    | H3Give rs -> List.iter (fun (id,r) ->
        let line kind = put (Printf.sprintf "give %s %s" (Big.to_string id) kind) in
        match r with
        | Answered3 (st,b) -> line ("status=" ^ Big.to_string st) b
        | WasReset3 code -> line ("reset=" ^ Big.to_string code) []
        | Unprocessed3 -> line "unprocessed" []
        | Malformed3 -> line "malformed" []
        | Lost3 -> line "lost" []
        | Cancelled3 -> line "cancelled" []) rs;
        Printf.printf "given\n"
    | H3Close code -> Printf.printf "close %s\n" (Big.to_string code) in
  let event line = match String.split_on_char ' ' line with
    | ["begin";n] -> H3Begin (blob n)
    | ["came";id;fin;n] -> H3Came { r3_sid = Big.of_string id; r3_data = blob n; r3_fin = (fin="1") }
    | ["reset";id;code] -> H3Reset (Big.of_string id, Big.of_string code)
    | ["stopped";id;code] -> H3Stopped (Big.of_string id, Big.of_string code)
    | ["leave"] -> H3Leave
    | ["cancel";id] -> H3Cancel (Big.of_string id)
    | ["ends"] -> H3Ends
    | _ -> failwith "bad event" in
  (* Why the connection is given up goes to the user alone. *)
  let explain = function
    | OfPeer Violation -> "the peer broke the protocol"
    | OfPeer LocalLimit -> "the peer went past a limit of this program"
    | OfPeer AuditOnly -> "the connection did not pass the audit of this program, which does not show a fault of the peer"
    | OfTransport -> "the transport reported what QUIC excludes; this shows no fault of the peer"
    | OfThisSide -> "this program failed" in
  let rec loop c = match input_line Stdlib.stdin with
    | line ->
        let next,actions = did c (event line) in
        (match life next, life c with
         | Failed3 _, Failed3 _ -> ()
         | Failed3 w, _ -> prerr_endline (explain (blame3 w))
         | _ -> ());
        List.iter show actions; Printf.printf "end\n%!"; loop next
    | exception End_of_file -> ()
  in loop conn
let h3_static = h3_worker conn3_did (fun c -> c.c_life)
(* With the dynamic table: its size and how many streams may wait, as this
   side announces them. *)
let h3_dynamic = h3_worker dyn3_did (fun y -> y.y_base.c_life)
let h3_jobs n =
  let rec job n = if n = 0 then [] else
    match String.split_on_char ' ' (input_line Stdlib.stdin) with
    | ["job";m;path;len] -> let b = octets (really_input_string Stdlib.stdin (int_of_string len)) in ((octets m,octets path),b) :: job (n-1)
    | _ -> failwith "bad job" in
  job n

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
  | [_;"quic-worker";"server";authority] -> h3_static (conn3_server (octets authority))
  | [_;"quic-worker";"client";authority;n] -> h3_static (unwrap (conn3_client (octets authority) (h3_jobs (int_of_string n))))
  | [_;"quic-worker";"server";authority;room;wait] -> h3_dynamic (dyn3_server (octets authority) (Big.of_string room) (Big.of_string wait))
  | [_;"quic-worker";"client";authority;n;room;wait] ->
      h3_dynamic (unwrap (dyn3_client (octets authority) (h3_jobs (int_of_string n)) (Big.of_string room) (Big.of_string wait)))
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
