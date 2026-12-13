(* An HTTP Garden origin server backed by the extracted reference parser.
   Usage: fvh_server [PORT] [PROFILE]   (PROFILE: strict | lenient | tomcat | bit mask) *)
open Http_spec
open Fvh_common

let respond fd status reason body close =
  let msg =
    Printf.sprintf "HTTP/1.1 %d %s\r\nContent-Length: %d\r\n%s\r\n%s" status reason
      (String.length body) (if close then "Connection: close\r\n" else "") body
  in
  let b = Bytes.of_string msg in
  let rec w o = if o < Bytes.length b then w (o + Unix.write fd b o (Bytes.length b - o)) in
  (try w 0 with Unix.Unix_error _ -> ())

let serve p fd =
  let buf = Bytes.create 65536 in
  let rec loop pending =
    (* parse as many requests as the buffered input allows *)
    match spec p (explode pending) with
    | OAccept (r, rest, close) ->
        respond fd 200 "OK" (garden_json r) close;
        if not close then loop (implode rest)
    | OReject s ->
        let s = Z.to_int s in
        respond fd s (if s = 400 then "Bad Request" else "Error") "" true
    | ONeedMore ->
        let n = try Unix.read fd buf 0 (Bytes.length buf) with Unix.Unix_error _ -> 0 in
        if n > 0 then loop (pending ^ Bytes.sub_string buf 0 n)
  in
  loop "";
  (try Unix.close fd with Unix.Unix_error _ -> ())

let () =
  let port = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 80 in
  let p = if Array.length Sys.argv > 2 then profile_of_string Sys.argv.(2) else strict in
  let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt sock Unix.SO_REUSEADDR true;
  Unix.bind sock (Unix.ADDR_INET (Unix.inet_addr_any, port));
  Unix.listen sock 64;
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  while true do
    let fd, _ = Unix.accept sock in
    Unix.setsockopt_float fd Unix.SO_RCVTIMEO 5.0;
    serve p fd
  done
