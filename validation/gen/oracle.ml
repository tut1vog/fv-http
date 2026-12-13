(* Line-oriented driver for the extracted spec, used by gen.py and
   examples.py.  Input lines:
     REQ <hex>                     spec strict
     REQL <hex>                    spec lenient
     RESP <method-hex> <eof> <hex> spec_resp rstrict
     RESPL <method-hex> <eof> <hex> spec_resp rlenient
     DATE <hex>                    http_date (current year 2026), as Unix seconds
     ETAG <hex>                    etag_list [value]
   One output line per input line, fields separated by TAB, byte strings
   hex-encoded. *)
open Http_spec

let explode s = List.init (String.length s) (String.get s)
let implode l = String.init (List.length l) (List.nth l)
let hex l = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) l)
let unhex s = List.init (String.length s / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub s (2 * i) 2)))
let fields fs = String.concat "," (List.map (fun (n, v) -> hex n ^ ":" ^ hex v) fs)

let req p x =
  match spec p x with
  | OAccept (r, rest, close) ->
      let (a, b) = r.req_version in
      Printf.sprintf "ACCEPT\t%s\t%s\t%s.%s\t%s\t%s\t%s\t%s\t%b" (hex r.req_method) (hex r.req_target)
        (Z.to_string a) (Z.to_string b) (fields r.req_fields) (hex r.req_body)
        (fields r.req_trailers) (hex rest) close
  | OReject s -> "REJECT\t" ^ Z.to_string s
  | ONeedMore -> "MORE"

let resp rp m eof x =
  match spec_resp rp eof m x with
  | RAccept (r, rest, c) ->
      let (a, b) = r.rsp_version in
      Printf.sprintf "ACCEPT\t%s.%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s" (Z.to_string a) (Z.to_string b)
        (Z.to_string r.rsp_status) (hex r.rsp_reason) (fields r.rsp_fields) (hex r.rsp_body)
        (fields r.rsp_trailers) (hex rest)
        (match c with CKeep -> "keep" | CClose -> "close" | CTunnel -> "tunnel")
  | RReject -> "REJECT"
  | RNeedMore -> "MORE"

let () =
  try while true do
    let line = input_line stdin in
    let w = String.split_on_char ' ' line in
    let out = match w with
      | ["REQ"; h] -> req strict (unhex h)
      | ["REQL"; h] -> req lenient (unhex h)
      | ["RESP"; m; e; h] -> resp rstrict (unhex m) (e = "1") (unhex h)
      | ["RESPL"; m; e; h] -> resp rlenient (unhex m) (e = "1") (unhex h)
      | ["DATE"; h] -> (match http_date (Z.of_int 2026) (unhex h) with Some t -> "OK\t" ^ Z.to_string (Z.sub t (Z.of_string "62167219200")) | None -> "NONE")
      | ["ETAG"; h] -> (match etag_list [unhex h] with
          | None -> "BAD"
          | Some None -> "STAR"
          | Some (Some l) -> "LIST\t" ^ String.concat "," (List.map (fun e -> (if e.weak then "W" else "S") ^ hex e.opaque) l))
      | _ -> "ERR" in
    print_endline out
  done with End_of_file -> ()
