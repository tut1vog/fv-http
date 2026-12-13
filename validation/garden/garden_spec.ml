(* For each hex-encoded payload on stdin (one per line) print one line:
     strict<TAB>STREAM<TAB>lenient<TAB>STREAM{<TAB>MASKS<TAB>STREAM}
   where STREAM is the request stream the one-request spec produces when run
   repeatedly over the connection, as  req;req;...|END  with
   req = method_hex,target_hex,maj.min,body_hex  and END = closed, waiting or
   reject:<status>.  The trailing pairs list every distinct stream over the
   4096 framing profiles of garden/fvh_explain, with the profile numbers
   (comma separated) that produce it. *)
open Http_spec
open Fvh_common

let hex s = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) s)

let unhex s =
  String.init (String.length s / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub s (2 * i) 2)))

let show p input =
  let reqs, stop = stream p input in
  let req (r : request) =
    let maj, mn = r.req_version in
    Printf.sprintf "%s,%s,%s.%s,%s" (hex r.req_method) (hex r.req_target) (Z.to_string maj)
      (Z.to_string mn) (hex r.req_body)
  in
  let e = match stop with Closed -> "closed" | Waiting -> "waiting" | Rejected s -> Printf.sprintf "reject:%d" s in
  String.concat ";" (List.map req reqs) ^ "|" ^ e

let () =
  try
    while true do
      let line = String.trim (input_line stdin) in
      let input = unhex line in
      let tbl = Hashtbl.create 16 and order = ref [] in
      for n = 0 to n_explain_profiles - 1 do
        let k = show (profile_of_bits n) input in
        match Hashtbl.find_opt tbl k with
        | None -> Hashtbl.add tbl k [ n ]; order := k :: !order
        | Some l -> Hashtbl.replace tbl k (n :: l)
      done;
      let rest =
        List.rev_map
          (fun k ->
            String.concat "," (List.rev_map string_of_int (Hashtbl.find tbl k)) ^ "\t" ^ k)
          !order
      in
      print_string
        (String.concat "\t" ([ "strict"; show strict input; "lenient"; show lenient_req input ] @ rest));
      print_newline ()
    done
  with End_of_file -> ()
