(* TCP adapter. All wire parsing and encoding lives in the extracted core. *)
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
  Some { c_year = Z.of_int (t.tm_year + 1900); c_month = Z.of_int (t.tm_mon + 1);
         c_day = Z.of_int t.tm_mday; c_hour = Z.of_int t.tm_hour;
         c_min = Z.of_int t.tm_min; c_sec = Z.of_int t.tm_sec }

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

let listen_local port = with_socket (fun sock ->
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
          event (Sent (Z.of_int sent)); loop (off+sent))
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
        Printf.eprintf "owner=%s status=%s trailers=%d\n%!" (Z.to_string i)
          (Z.to_string r.rsp_status) (List.length r.rsp_trailers);
        stream r.rsp_body; delivered := 0;
        if waiting && !k.c_mode = MSend && Z.equal r.rsp_status (Z.of_int 100) then (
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
        flush (if expect then Z.to_int header else List.length u);
        if sequential then receive expect
      done;
      if not sequential then receive expect;
      if !k.c_mode = MSwitched then prerr_endline "switched" else event Abort
    with exn -> event Abort; raise exn)

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  try match Array.to_list Sys.argv with
  | [_;"server";p] -> listen_local (int_of_string p)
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
