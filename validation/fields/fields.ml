(* Line driver for the field parsers (see FieldsDump.v):
     DATE <hex>   http_date 2026        -> OK <seconds> | NONE
     ETAG <hex>   etag_list [v]         -> LIST W/S<hex>,... | STAR | BAD
     RANGE <hex>  parse_ranges          -> BYTES a-b,a-,-n,... | OTHER | INVALID
     CRANGE <hex> parse_content_range   -> SAT a z len | UNSAT len | NONE
     CC <hex>     cc [Cache-Control: v] -> name[=hexarg];...
     DELTA <hex>  delta                 -> OK n | NONE *)
open Fields_dump
let implode l = String.init (List.length l) (List.nth l)
let explode s = List.init (String.length s) (String.get s)
let hex l = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) l)
let unhex s = List.init (String.length s / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub s (2 * i) 2)))
let z = Z.to_string
let () =
  try while true do
    let line = input_line stdin in
    let out = match String.split_on_char ' ' line with
      | ["DATE"; h] -> (match http_date (Z.of_int 2026) (unhex h) with Some t -> "OK\t" ^ Z.to_string (Z.sub t (Z.of_string "62167219200")) | None -> "NONE")
      | ["ETAG"; h] -> (match etag_list [unhex h] with
          | None -> "BAD" | Some None -> "STAR"
          | Some (Some l) -> "LIST\t" ^ String.concat "," (List.map (fun e -> (if e.weak then "W" else "S") ^ hex e.opaque) l))
      | ["RANGE"; h] -> (match parse_ranges (unhex h) with
          | RBytes l -> "BYTES\t" ^ String.concat "," (List.map (function
              | SInt (a, Some b) -> z a ^ "-" ^ z b | SInt (a, None) -> z a ^ "-" | SSuffix n -> "-" ^ z n) l)
          | ROther -> "OTHER" | RInvalid -> "INVALID")
      | ["CRANGE"; h] -> (match parse_content_range (unhex h) with
          | Some (CRSat (a, b, l)) -> Printf.sprintf "SAT\t%s\t%s\t%s" (z a) (z b) (z l)
          | Some (CRUnsat l) -> "UNSAT\t" ^ z l | Some (CRSatU _) -> "SAT-UNKNOWN" | None -> "NONE")
      | ["CC"; h] -> "DIRS\t" ^ String.concat ";" (List.map (fun d ->
            hex d.d_name ^ (match d.d_arg with Some a -> "=" ^ hex a | None -> ""))
            (cc [(explode "Cache-Control", unhex h)]))
      | ["DELTA"; h] -> (match delta (unhex h) with Some n -> "OK\t" ^ z n | None -> "NONE")
      | _ -> "ERR" in
    print_endline out
  done with End_of_file -> ()
