(* Differential test: fv-http nginx models vs fv-nginx models (= the C code). *)
open Bridge_diff
let z = Big_int_Z.big_int_of_int
let zi = Big_int_Z.int_of_big_int
let to_bytes s = List.init (String.length s) (String.get s)
let to_z s = List.map (fun c -> z (Char.code c)) (to_bytes s)
let of_bytes l = String.of_seq (List.to_seq l)
let sub s i j = String.sub s i (j - i)
let esc s = String.escaped s
let fails = Hashtbl.create 16
let report kind input msg =
  let n = try Hashtbl.find fails kind with Not_found -> 0 in
  Hashtbl.replace fails kind (n + 1);
  if n < 5 then Printf.printf "[%s] %S: %s\n" kind input msg

(* ---------- generators ---------- *)
let pick a = a.(Random.int (Array.length a))
let rnd_byte () = Char.chr (Random.int 256)
let mutate s =
  let s = Bytes.of_string s in
  let n = Bytes.length s in
  if n > 0 then
    for _ = 1 to 1 + Random.int 2 do
      let i = Random.int n in
      Bytes.set s i (if Random.bool () then rnd_byte () else pick [|' ';'\r';'\n';':';'/';'?';'#';'.';'[';']';'%';'_';'0';'9';'a';'H'|])
    done;
  let s = Bytes.to_string s in
  match Random.int 6 with
  | 0 when n > 1 -> let i = Random.int n in String.sub s 0 i
  | 1 -> let i = Random.int (n+1) in String.sub s 0 i ^ String.make 1 (rnd_byte ()) ^ String.sub s i (n - i)
  | _ -> s

let methods = [|"GET";"HEAD";"POST";"CONNECT";"TRACE";"M-SEARCH";"_";"GE";"GETX";"get";"OPTIONS";"PROPFIND"|]
let hosts = [|"a";"example.com";"a.b.";"[::1]";"[v1.x]";"a..b";"";"h:80";"h:99999";"h:";"h:0080";"[::1]:443";"A.B";"x-y"|]
let paths = [|"/";"/a/b";"/a?b";"/a#f";"/%41";"/a+b";"/./x";"/a.b";"?x";"";"/\x80\xff";"/a b"|]
let vers = [|" HTTP/1.1";" HTTP/1.0";"";" HTTP/1.01";" HTTP/1.999";" HTTP/2.0";" HTTP/0.9";"  HTTP/1.1  ";" HTTP/1.1000";" HTTP/11.1"|]
let eols = [|"\r\n";"\n";"\r\r\n";"\r";""|]
let gen_reqline () =
  let lead = pick [|"";"";"\r\n";"\n";"\r";"\r\r\n\n"|] in
  let m = pick methods in
  let target =
    match Random.int 4 with
    | 0 -> pick paths
    | 1 -> pick [|"http";"https";"h2+x.-";"H"|] ^ "://" ^ pick hosts ^ pick paths
    | 2 -> pick hosts
    | _ -> pick hosts ^ ":" ^ pick [|"443";"0";"";"x1";"65536"|] in
  let sp = pick [|" ";" ";"  "|] in
  let s = lead ^ m ^ sp ^ target ^ pick vers ^ pick eols ^ pick [|"";"Host: a\r\n\r\n";"rest"|] in
  if Random.int 3 = 0 then mutate s else s

(* ---------- request line ---------- *)
let spec_sub s p q = match p, q with PAt a, PAt b -> Some (sub s (zi a) (zi b)) | _ -> None
let check_reqline s =
  let x = to_bytes s in
  let r = parse (to_z s) (z 0) fresh in
  let rc = zi r.r_rc in
  match ngx_reqline x with
  | LMore -> if rc <> -2 then report "rl-more" s (Printf.sprintf "spec rc %d" rc)
  | LErr -> if not (rc >= 10 && rc <= 13) then report "rl-err" s (Printf.sprintf "spec rc %d" rc)
  | LDone (((m, t), (maj, mi)), x') ->
    if rc <> 0 then report "rl-done" s (Printf.sprintf "spec rc %d" rc)
    else begin
      let m = of_bytes m and t = of_bytes t in
      let pos = match r.r_pos with Some p -> zi p | None -> -1 in
      if pos <> String.length s - List.length x' then report "rl-pos" s "";
      (match r.r_version with Some v when zi v = zi maj * 1000 + zi mi -> () | _ -> report "rl-ver" s "");
      let st = r.r_st in
      (match st.s_rs, st.s_me with
       | PAt a, PAt b -> if sub s (zi a) (zi b + 1) <> m then report "rl-method" s m
       | _ -> report "rl-method" s "no ptr");
      let spec_host = spec_sub s st.s_hs st.s_he in
      let fv_host = match rl_host (to_bytes m) (to_bytes t) with Some h -> Some (of_bytes h) | None -> None in
      if spec_host <> fv_host then
        report "rl-host" s (Printf.sprintf "C validates %s, model %s"
          (match spec_host with Some h -> esc h | None -> "-") (match fv_host with Some h -> esc h | None -> "-"))
    end

(* ---------- validate_host ---------- *)
let check_vh s =
  let a = validate_host (to_bytes s) in
  let b = match host_model (to_z s) with Some _ -> true | None -> false in
  if a <> b then report "vh" s (Printf.sprintf "model %b C %b" a b)

(* ---------- header lines + caller loop ---------- *)
let spec_headers s =
  let zs = to_z s in
  let n = String.length s in
  let rec go pos acc =
    match parse0 false false zs (z pos) fresh0 with
    | OAgain0 _ -> `More
    | OInval _ -> `Err
    | OHDone (k, _) -> `Done (List.rev acc, String.sub s (zi k + 1) (n - zi k - 1))
    | ODone0 (k, m) ->
      let g o = match o with Some v -> zi v | None -> -1 in
      let acc = if m.inv = Some (z 1) then acc
        else (sub s (g m.hns) (g m.hne), sub s (g m.hvs) (g m.hve)) :: acc in
      go (zi k + 1) acc
  in go 0 []
let gen_headers () =
  let line () = match Random.int 8 with
    | 0 -> "Host: a"
    | 1 -> "X_Y: z"
    | 2 -> "a@b:  v  "
    | 3 -> "k:" ^ pick [|"";" ";"v\x01w";"v\x00";"a  b  "|]
    | 4 -> " folded"
    | 5 -> "HTTP/1.1 200 OK"
    | 6 -> "Connection: close, keep-alive"
    | _ -> "Content-Length: 5" in
  let b = Buffer.create 64 in
  for _ = 0 to Random.int 4 do Buffer.add_string b (line ()); Buffer.add_string b (pick eols) done;
  Buffer.add_string b (pick [|"\r\n";"\n";"";"\r";"\rx"|]);
  Buffer.add_string b (pick [|"";"body"|]);
  let s = Buffer.contents b in if Random.int 3 = 0 then mutate s else s
let check_headers s =
  let a = match ngx_headers (to_bytes s) with
    | HDone (fs, r) -> `Done (List.map (fun (n, v) -> (of_bytes n, of_bytes v)) fs, of_bytes r)
    | HErr -> `Err | HMore -> `More in
  let b = spec_headers s in
  if a <> b then report "hdr" s
    (let p = function `Done (fs, r) -> Printf.sprintf "Done(%d,%S)" (List.length fs) r | `Err -> "Err" | `More -> "More" in
     Printf.sprintf "model %s C %s" (p a) (p b))

(* ---------- chunked + caller ---------- *)
let maxoff = Big_int_Z.big_int_of_string "9223372036854775807"
let lim = Big_int_Z.div_big_int maxoff (z 16)
let spec_chunked s =
  let zs = to_z s and n = String.length s in
  let body = Buffer.create 16 in
  let rec go pos q sz =
    let r = chunked false zs (z pos) q sz in
    match zi r.r_rc0 with
    | -4 -> let p = match r.r_pos0 with Some p -> zi p | None -> -1 in `Done (Buffer.contents body, String.sub s p (n - p))
    | -1 -> `Err
    | -2 -> `More
    | 0 ->
      let p = match r.r_pos0 with Some p -> zi p | None -> -1 in
      let size = r.r_size in
      if Big_int_Z.lt_big_int (z (n - p)) size then `More
      else (let k = zi size in Buffer.add_string body (String.sub s p k); go (p + k) CData (z 0))
    | _ -> `Err
  in go 0 CStart (z 0)
let gen_chunked () =
  let b = Buffer.create 64 in
  for _ = 0 to Random.int 3 do
    let d = pick [|"a";"hello";"";"0123456789abcdef0"|] in
    let sz = if d = "" then "1" else Printf.sprintf (if Random.bool () then "%x" else "%X") (String.length d) in
    let sz = pick [|sz; sz; "0" ^ sz; sz ^ ";e=v"; sz ^ " "; "7ffffffffffffff7"; "7fffffffffffffff"; "8000000000000000"; "07ffffffffffffff"|] in
    Buffer.add_string b sz; Buffer.add_string b (pick eols); Buffer.add_string b d; Buffer.add_string b (pick [|"\r\n";"\r\n";"\n";""|])
  done;
  Buffer.add_string b (pick [|"0\r\n\r\n";"0;x\r\n\r\n";"0\r\nT: v\r\n\r\n";"0\n\n";"0\r\n";""|]);
  Buffer.add_string b (pick [|"";"next"|]);
  let s = Buffer.contents b in if Random.int 3 = 0 then mutate s else s
let check_chunked s =
  let a = match ngx_chunked lim (to_bytes s) with
    | NDone (bd, r) -> `Done (of_bytes bd, of_bytes r) | NError -> `Err | NAgain -> `More in
  let b = spec_chunked s in
  if a <> b then report "chunked" s
    (let p = function `Done (bd, r) -> Printf.sprintf "Done(%S,%S)" bd r | `Err -> "Err" | `More -> "More" in
     Printf.sprintf "model %s C %s" (p a) (p b))

let () =
  Random.init (try int_of_string Sys.argv.(1) with _ -> 1);
  let n = try int_of_string Sys.argv.(2) with _ -> 100000 in
  for _ = 1 to n do
    check_reqline (gen_reqline ());
    check_vh (let h = pick hosts in if Random.bool () then mutate h else h);
    check_headers (gen_headers ());
    check_chunked (gen_chunked ())
  done;
  Printf.printf "%d iterations\n" n;
  Hashtbl.iter (fun k v -> Printf.printf "  %s: %d mismatches\n" k v) fails
