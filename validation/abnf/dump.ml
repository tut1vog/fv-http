(* Prints every extracted rule as one line: NAME<TAB>s-expression. *)
open Grammar_dump
let rec sx b = function
  | REps -> Buffer.add_string b "E"
  | RRange (lo, hi) -> Printf.bprintf b "(R %d %d)" (Char.code lo) (Char.code hi)
  | RSeq (x, y) -> Buffer.add_string b "(S "; sx b x; Buffer.add_char b ' '; sx b y; Buffer.add_char b ')'
  | RAlt (x, y) -> Buffer.add_string b "(A "; sx b x; Buffer.add_char b ' '; sx b y; Buffer.add_char b ')'
  | RStar x -> Buffer.add_string b "(T "; sx b x; Buffer.add_char b ')'
let rules = [
  "ALPHA", aLPHA; "DIGIT", dIGIT; "HEXDIG", hEXDIG; "SP_r", sP_r; "HTAB_r", hTAB_r;
  "DQUOTE", dQUOTE; "VCHAR", vCHAR; "CRLF", cRLF; "WSP", wSP; "OWS", oWS; "RWS", rWS;
  "BWS", bWS; "tchar", tchar; "token", token; "obs_text", obs_text; "qdtext", qdtext;
  "quoted_pair", quoted_pair; "quoted_string", quoted_string; "field_name", field_name;
  "field_vchar", field_vchar; "field_content", field_content; "field_value", field_value;
  "field_line_rest", field_line_rest; "HTTP_name", hTTP_name; "HTTP_version", hTTP_version;
  "method_r", method_r; "unreserved", unreserved; "pct_encoded", pct_encoded;
  "sub_delims", sub_delims; "pchar", pchar; "segment", segment; "segment_nz", segment_nz;
  "query", query; "scheme_r", scheme_r; "userinfo", userinfo; "dec_octet", dec_octet;
  "IPv4address", iPv4address; "h16", h16; "ls32", ls32; "IPv6address", iPv6address;
  "IPvFuture", iPvFuture; "IP_literal", iP_literal; "reg_name", reg_name;
  "uri_host", uri_host; "port", port; "authority", authority; "path_abempty", path_abempty;
  "path_absolute", path_absolute; "path_rootless", path_rootless; "hier_part", hier_part;
  "absolute_URI", absolute_URI; "absolute_path", absolute_path; "origin_form", origin_form;
  "absolute_form", absolute_form; "authority_form", authority_form;
  "connect_authority", connect_authority; "host_value", host_value; "host_ne", host_ne;
  "http_rest_noui", http_rest_noui; "http_rest_ui", http_rest_ui;
  "asterisk_form", asterisk_form; "request_target", request_target;
  "chunk_size", chunk_size; "chunk_ext_val", chunk_ext_val; "chunk_ext", chunk_ext;
  "zeros", zeros; "transfer_parameter", transfer_parameter;
  "transfer_coding", transfer_coding; "content_length", content_length;
  "status_code", status_code; "reason_phrase", reason_phrase ]
let () = List.iter (fun (n, r) -> let b = Buffer.create 256 in sx b r;
  Printf.printf "%s\t%s\n" n (Buffer.contents b)) rules
