(* Shared helpers: profiles, request streams, Garden-style JSON. *)
open Http_spec

let explode s = List.init (String.length s) (String.get s)
let implode l = String.init (List.length l) (List.nth l)
let implode l = let b = Buffer.create 64 in List.iter (Buffer.add_char b) l; ignore implode; Buffer.contents b

let flag_names =
  [| "bare_lf_start"; "bare_lf_fields"; "bare_lf_trailer"; "skip_leading_empty";
     "lenient_request_line"; "consume_ws_lines"; "unfold_obs_fold_fields";
     "unfold_obs_fold_trailer"; "te_with_cl"; "cl_duplicates"; "te_in_http10";
     "other_codings"; "bare_cr_start"; "bare_cr_fields"; "bare_cr_trailer";
     "bare_cr_chunk"; "nul_sp_fields"; "nul_sp_trailer"; "ctl_fields"; "ctl_trailer"; "userinfo_ok"; "chunked_params"; "comp_params" |]

let n_profiles = 1 lsl Array.length flag_names

(* fvh_explain enumerates only the first 12 flags (the framing choices);
   the byte-level choices (bare CR, NUL, CTL) stay off there. *)
let n_explain_profiles = 1 lsl 12

let profile_of_bits n =
  let f i = n land (1 lsl i) <> 0 in
  { bare_lf_start = f 0; bare_lf_fields = f 1; bare_lf_trailer = f 2;
    skip_leading_empty = f 3; lenient_request_line = f 4; consume_ws_lines = f 5;
    unfold_obs_fold_fields = f 6; unfold_obs_fold_trailer = f 7; te_with_cl = f 8;
    cl_duplicates = f 9; te_in_http10 = f 10; other_codings = f 11;
    bare_cr_start = f 12; bare_cr_fields = f 13; bare_cr_trailer = f 14; bare_cr_chunk = f 15;
    nul_sp_fields = f 16; nul_sp_trailer = f 17; ctl_fields = f 18; ctl_trailer = f 19;
    userinfo_ok = f 20; chunked_params = f 21; ws_colon = false; comp_params = f 22 }

let profile_of_string = function
  | "strict" -> strict
  | "lenient" -> lenient_req
  | "tomcat" -> tomcat_profile
  | "envoy" -> envoy_profile
  | s -> profile_of_bits (int_of_string s)

(* Run the one-request spec repeatedly over a connection's input.  Returns the
   accepted requests and how the connection ends. *)
type stop = Closed | Rejected of int | Waiting

let stream p input =
  let rec go x acc =
    match spec p x with
    | OAccept (r, rest, close) ->
        if close then (List.rev (r :: acc), Closed) else go rest (r :: acc)
    | OReject s -> (List.rev acc, Rejected (Z.to_int s))
    | ONeedMore -> (List.rev acc, Waiting)
  in
  go (explode input) []

(* Base64 (RFC 4648) *)
let b64 s =
  let tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" in
  let n = String.length s in
  let b = Buffer.create ((n + 2) / 3 * 4) in
  let byte i = if i < n then Char.code s.[i] else 0 in
  let i = ref 0 in
  while !i < n do
    let v = (byte !i lsl 16) lor (byte (!i + 1) lsl 8) lor byte (!i + 2) in
    Buffer.add_char b tbl.[(v lsr 18) land 63];
    Buffer.add_char b tbl.[(v lsr 12) land 63];
    Buffer.add_char b (if !i + 1 < n then tbl.[(v lsr 6) land 63] else '=');
    Buffer.add_char b (if !i + 2 < n then tbl.[v land 63] else '=');
    i := !i + 3
  done;
  Buffer.contents b

(* The JSON an HTTP Garden origin server returns for one request. *)
let garden_json (r : request) =
  let s = implode in
  let (maj, mn) = r.req_version in
  let headers =
    String.concat ","
      (List.map (fun (n, v) -> Printf.sprintf "[\"%s\",\"%s\"]" (b64 (s n)) (b64 (s v))) r.req_fields)
  in
  Printf.sprintf "{\"headers\":[%s],\"body\":\"%s\",\"method\":\"%s\",\"uri\":\"%s\",\"version\":\"%s\"}"
    headers (b64 (s r.req_body)) (b64 (s r.req_method)) (b64 (s r.req_target))
    (b64 (Printf.sprintf "%s.%s" (Z.to_string maj) (Z.to_string mn)))
