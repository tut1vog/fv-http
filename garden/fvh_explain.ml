(* For a payload on stdin, print the request stream every profile produces,
   one JSON line per distinct outcome with the profiles (as bit masks) that
   produce it.  Requests are summarised as [method, target, version, body]. *)
open Http_spec
open Fvh_common

let summary (r : request) =
  let (maj, mn) = r.req_version in
  Printf.sprintf "[\"%s\",\"%s\",\"%s\",\"%s\"]" (b64 (implode r.req_method))
    (b64 (implode r.req_target)) (b64 (Printf.sprintf "%s.%s" (Z.to_string maj) (Z.to_string mn))) (b64 (implode r.req_body))

let () =
  let input = In_channel.input_all stdin in
  let tbl = Hashtbl.create 16 in
  let order = ref [] in
  for n = 0 to n_explain_profiles - 1 do
    let reqs, _ = stream (profile_of_bits n) input in
    let key = "[" ^ String.concat "," (List.map summary reqs) ^ "]" in
    (match Hashtbl.find_opt tbl key with
     | None -> Hashtbl.add tbl key [ n ]; order := key :: !order
     | Some l -> Hashtbl.replace tbl key (n :: l))
  done;
  List.iter
    (fun key ->
      let ps = List.rev (Hashtbl.find tbl key) in
      Printf.printf "{\"requests\":%s,\"profiles\":[%s]}\n" key
        (String.concat "," (List.map string_of_int ps)))
    (List.rev !order)
