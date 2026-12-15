(* Line driver for the extracted nginx HTTP/2 and HTTP/3 section models.
     H2 <fields>   ngx_h2_section, rfc_rejects
     H3 <fields>   ngx3_section, h3_rejects
   <fields> is "-" (empty) or name:value pairs joined by ",", each side in hex.
   Output: ACCEPT <kept fields>\t<rfc> | REJECT\t<rfc>, where <rfc> is
   RFC-REJECTS when every RFC receiver refuses the section, else RFC-SOME. *)
open Ngx_h2h3_dump
let implode l = String.init (List.length l) (List.nth l)
let hex l = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) l)
let unhex s = List.init (String.length s / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub s (2 * i) 2)))
let fields s =
  if s = "-" then [] else
  List.map (fun p -> match String.split_on_char ':' p with
    | [n; v] -> (unhex n, unhex v) | _ -> failwith "pair") (String.split_on_char ',' s)
let show kept = if kept = [] then "-" else
  String.concat "," (List.map (fun (n, v) -> hex n ^ ":" ^ hex v) kept)
let () =
  try while true do
    let line = input_line stdin in
    let out = match String.split_on_char ' ' line with
      | [v; f] ->
          let fs = fields f in
          let sec, rej = if v = "H2" then ngx_h2_section fs, rfc_rejects fs
                         else ngx3_section fs, h3_rejects fs in
          let rfc = if rej then "RFC-REJECTS" else "RFC-SOME" in
          (match sec with Some (_, kept) -> "ACCEPT " ^ show kept ^ "\t" ^ rfc
                        | None -> "REJECT\t" ^ rfc)
      | _ -> "?" in
    print_endline out
  done with End_of_file -> ()
