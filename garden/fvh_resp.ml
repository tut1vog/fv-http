(* Read responses with the extracted response spec (RStream.rstream) or check
   requests with the request spec, one job per input line.

   Usage: fvh_resp PROFILE < jobs
     PROFILE: curl | strict | lenient | ua | proxy   (response profiles)
   Each input line is one of
     R METHOD UP EOF B64   read the bytes B64 as the responses to one
                           outstanding request METHOD (UP = 1 if it offered
                           Upgrade); EOF = 1 if the connection is closed
                           after these bytes
     Q B64                 parse B64 as one request with [spec strict] and
                           check [client_ok]
   and gives one JSON line:
     R: {"ex":[{"st":S,"body":B64,"tr":N,"hdr":[[n,v]..]},...],"stop":K,"rest":B64}
        ex: the responses of the first exchange (interim ones first), K one
        of extra | close | tunnel | reject | wait
     Q: {"ok":"accept"|"reject"|"more","status":N,"client_ok":bool} *)
open Http_spec
open Fvh_common

let b64d s =
  let v c =
    match c with
    | 'A' .. 'Z' -> Char.code c - 65
    | 'a' .. 'z' -> Char.code c - 71
    | '0' .. '9' -> Char.code c + 4
    | '+' -> 62
    | '/' -> 63
    | _ -> -1
  in
  let b = Buffer.create (String.length s) in
  let acc = ref 0 and bits = ref 0 in
  String.iter
    (fun c ->
      let x = v c in
      if x >= 0 then begin
        acc := (!acc lsl 6) lor x;
        bits := !bits + 6;
        if !bits >= 8 then begin
          bits := !bits - 8;
          Buffer.add_char b (Char.chr ((!acc lsr !bits) land 255))
        end
      end)
    s;
  Buffer.contents b

let rprofile_of_string = function
  | "curl" -> curl_rprofile
  | "strict" -> rstrict
  | "lenient" -> rlenient
  | "ua" -> rfloor RoleUA
  | "proxy" -> rfloor RoleProxy
  | s -> failwith ("unknown response profile " ^ s)

let json_fields fs =
  String.concat ","
    (List.map (fun (n, v) -> Printf.sprintf "[\"%s\",\"%s\"]" (b64 (implode n)) (b64 (implode v))) fs)

let json_resp (r : response) =
  Printf.sprintf "{\"st\":%s,\"body\":\"%s\",\"tr\":%d,\"hdr\":[%s]}" (Z.to_string r.rsp_status)
    (b64 (implode r.rsp_body)) (List.length r.rsp_trailers) (json_fields r.rsp_fields)

let read_responses rp m up eof x =
  let ex, stop = rstream rp eof [ (explode m, up) ] (explode x) in
  let ex = match ex with [] -> [] | e :: _ -> e in
  let k, rest =
    match stop with
    | RSExtra r -> ("extra", r)
    | RSClose r -> ("close", r)
    | RSTunnel r -> ("tunnel", r)
    | RSReject -> ("reject", [])
    | RSWait -> ("wait", [])
  in
  Printf.sprintf "{\"ex\":[%s],\"stop\":\"%s\",\"rest\":\"%s\"}"
    (String.concat "," (List.map json_resp ex)) k (b64 (implode rest))

let check_request x =
  match spec strict (explode x) with
  | OAccept (r, _, _) ->
      Printf.sprintf "{\"ok\":\"accept\",\"status\":0,\"client_ok\":%b}" (client_ok r)
  | OReject s -> Printf.sprintf "{\"ok\":\"reject\",\"status\":%s,\"client_ok\":false}" (Z.to_string s)
  | ONeedMore -> "{\"ok\":\"more\",\"status\":0,\"client_ok\":false}"

let () =
  let rp = rprofile_of_string (if Array.length Sys.argv > 1 then Sys.argv.(1) else "curl") in
  try
    while true do
      let line = input_line stdin in
      let out =
        match String.split_on_char ' ' (String.trim line) with
        | [ "R"; m; up; eof; x ] -> read_responses rp m (up = "1") (eof = "1") (b64d x)
        | [ "R"; m; up; eof ] -> read_responses rp m (up = "1") (eof = "1") ""
        | [ "Q"; x ] -> check_request (b64d x)
        | _ -> "{\"error\":\"bad job\"}"
      in
      print_endline out
    done
  with End_of_file -> ()
