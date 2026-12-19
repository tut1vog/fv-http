From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.18".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "x86".
  Definition model := "64".
  Definition abi := "standard".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "hap_h1.c".
  Definition normalized := true.
End Info.

Definition __266 : ident := $"_266".
Definition __267 : ident := $"_267".
Definition ___builtin_ais_annot : ident := $"__builtin_ais_annot".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_read16_reversed : ident := $"__builtin_read16_reversed".
Definition ___builtin_read32_reversed : ident := $"__builtin_read32_reversed".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___builtin_write16_reversed : ident := $"__builtin_write16_reversed".
Definition ___builtin_write32_reversed : ident := $"__builtin_write32_reversed".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition ___compound : ident := $"__compound".
Definition ___stringlit_1 : ident := $"__stringlit_1".
Definition ___stringlit_10 : ident := $"__stringlit_10".
Definition ___stringlit_11 : ident := $"__stringlit_11".
Definition ___stringlit_12 : ident := $"__stringlit_12".
Definition ___stringlit_13 : ident := $"__stringlit_13".
Definition ___stringlit_14 : ident := $"__stringlit_14".
Definition ___stringlit_15 : ident := $"__stringlit_15".
Definition ___stringlit_16 : ident := $"__stringlit_16".
Definition ___stringlit_17 : ident := $"__stringlit_17".
Definition ___stringlit_18 : ident := $"__stringlit_18".
Definition ___stringlit_19 : ident := $"__stringlit_19".
Definition ___stringlit_2 : ident := $"__stringlit_2".
Definition ___stringlit_20 : ident := $"__stringlit_20".
Definition ___stringlit_21 : ident := $"__stringlit_21".
Definition ___stringlit_22 : ident := $"__stringlit_22".
Definition ___stringlit_23 : ident := $"__stringlit_23".
Definition ___stringlit_24 : ident := $"__stringlit_24".
Definition ___stringlit_25 : ident := $"__stringlit_25".
Definition ___stringlit_26 : ident := $"__stringlit_26".
Definition ___stringlit_27 : ident := $"__stringlit_27".
Definition ___stringlit_28 : ident := $"__stringlit_28".
Definition ___stringlit_3 : ident := $"__stringlit_3".
Definition ___stringlit_4 : ident := $"__stringlit_4".
Definition ___stringlit_5 : ident := $"__stringlit_5".
Definition ___stringlit_6 : ident := $"__stringlit_6".
Definition ___stringlit_7 : ident := $"__stringlit_7".
Definition ___stringlit_8 : ident := $"__stringlit_8".
Definition ___stringlit_9 : ident := $"__stringlit_9".
Definition __flag : ident := $"_flag".
Definition __res : ident := $"_res".
Definition __res__1 : ident := $"_res__1".
Definition __res__10 : ident := $"_res__10".
Definition __res__11 : ident := $"_res__11".
Definition __res__12 : ident := $"_res__12".
Definition __res__13 : ident := $"_res__13".
Definition __res__14 : ident := $"_res__14".
Definition __res__15 : ident := $"_res__15".
Definition __res__16 : ident := $"_res__16".
Definition __res__17 : ident := $"_res__17".
Definition __res__18 : ident := $"_res__18".
Definition __res__19 : ident := $"_res__19".
Definition __res__2 : ident := $"_res__2".
Definition __res__20 : ident := $"_res__20".
Definition __res__21 : ident := $"_res__21".
Definition __res__22 : ident := $"_res__22".
Definition __res__23 : ident := $"_res__23".
Definition __res__24 : ident := $"_res__24".
Definition __res__25 : ident := $"_res__25".
Definition __res__26 : ident := $"_res__26".
Definition __res__27 : ident := $"_res__27".
Definition __res__3 : ident := $"_res__3".
Definition __res__4 : ident := $"_res__4".
Definition __res__5 : ident := $"_res__5".
Definition __res__6 : ident := $"_res__6".
Definition __res__7 : ident := $"_res__7".
Definition __res__8 : ident := $"_res__8".
Definition __res__9 : ident := $"_res__9".
Definition __ret : ident := $"_ret".
Definition _acc_hreq_vio : ident := $"acc_hreq_vio".
Definition _acc_hres_vio : ident := $"acc_hres_vio".
Definition _authority : ident := $"authority".
Definition _bad_authority : ident := $"bad_authority".
Definition _body_len : ident := $"body_len".
Definition _brackets : ident := $"brackets".
Definition _c : ident := $"c".
Definition _check_prev : ident := $"check_prev".
Definition _chr : ident := $"chr".
Definition _cl : ident := $"cl".
Definition _col : ident := $"col".
Definition _count : ident := $"count".
Definition _curr_len : ident := $"curr_len".
Definition _dst : ident := $"dst".
Definition _e : ident := $"e".
Definition _end : ident := $"end".
Definition _eol : ident := $"eol".
Definition _err_code : ident := $"err_code".
Definition _err_pos : ident := $"err_pos".
Definition _err_state : ident := $"err_state".
Definition _fail : ident := $"fail".
Definition _find_http_meth : ident := $"find_http_meth".
Definition _fixed : ident := $"fixed".
Definition _flag : ident := $"flag".
Definition _flags : ident := $"flags".
Definition _format : ident := $"format".
Definition _found : ident := $"found".
Definition _global : ident := $"global".
Definition _global__1 : ident := $"global__1".
Definition _h1_do_not_close_on_insecure_t_e : ident := $"h1_do_not_close_on_insecure_t_e".
Definition _h1_headers_to_hdr_list : ident := $"h1_headers_to_hdr_list".
Definition _h1_parse_connection_header : ident := $"h1_parse_connection_header".
Definition _h1_parse_upgrade_header : ident := $"h1_parse_upgrade_header".
Definition _h1_parse_xfer_enc_header : ident := $"h1_parse_xfer_enc_header".
Definition _h1_sl : ident := $"h1_sl".
Definition _h1_validate_connect_authority : ident := $"h1_validate_connect_authority".
Definition _h1_validate_mismatch_authority : ident := $"h1_validate_mismatch_authority".
Definition _h1m : ident := $"h1m".
Definition _h1m__1 : ident := $"h1m__1".
Definition _hdr : ident := $"hdr".
Definition _hdr_count : ident := $"hdr_count".
Definition _hdr_num : ident := $"hdr_num".
Definition _host : ident := $"host".
Definition _host__1 : ident := $"host__1".
Definition _host_hdr : ident := $"host_hdr".
Definition _host_idx : ident := $"host_idx".
Definition _host_port : ident := $"host_port".
Definition _http_authority_has_forbidden_char : ident := $"http_authority_has_forbidden_char".
Definition _http_char_classes : ident := $"http_char_classes".
Definition _http_del_hdr : ident := $"http_del_hdr".
Definition _http_find_hdr_value_end : ident := $"http_find_hdr_value_end".
Definition _http_get_host_port : ident := $"http_get_host_port".
Definition _http_harden_fn : ident := $"http_harden_fn".
Definition _http_hdng_chk : ident := $"http_hdng_chk".
Definition _http_hdng_chk__1 : ident := $"http_hdng_chk__1".
Definition _http_hdr : ident := $"http_hdr".
Definition _http_is_default_port : ident := $"http_is_default_port".
Definition _http_known_methods : ident := $"http_known_methods".
Definition _http_msg_complete_header : ident := $"http_msg_complete_header".
Definition _http_msg_hdr_first : ident := $"http_msg_hdr_first".
Definition _http_msg_hdr_l1_lf : ident := $"http_msg_hdr_l1_lf".
Definition _http_msg_hdr_l1_lws : ident := $"http_msg_hdr_l1_lws".
Definition _http_msg_hdr_l1_sp : ident := $"http_msg_hdr_l1_sp".
Definition _http_msg_hdr_l2_lf : ident := $"http_msg_hdr_l2_lf".
Definition _http_msg_hdr_l2_lws : ident := $"http_msg_hdr_l2_lws".
Definition _http_msg_hdr_name : ident := $"http_msg_hdr_name".
Definition _http_msg_hdr_val : ident := $"http_msg_hdr_val".
Definition _http_msg_hdr_val2 : ident := $"http_msg_hdr_val2".
Definition _http_msg_invalid : ident := $"http_msg_invalid".
Definition _http_msg_last_lf : ident := $"http_msg_last_lf".
Definition _http_msg_ood : ident := $"http_msg_ood".
Definition _http_msg_req09_uri : ident := $"http_msg_req09_uri".
Definition _http_msg_req09_uri_e : ident := $"http_msg_req09_uri_e".
Definition _http_msg_req09_ver : ident := $"http_msg_req09_ver".
Definition _http_msg_rpbefore : ident := $"http_msg_rpbefore".
Definition _http_msg_rpbefore_cr : ident := $"http_msg_rpbefore_cr".
Definition _http_msg_rpcode : ident := $"http_msg_rpcode".
Definition _http_msg_rpcode_sp : ident := $"http_msg_rpcode_sp".
Definition _http_msg_rpline_end : ident := $"http_msg_rpline_end".
Definition _http_msg_rpline_eol : ident := $"http_msg_rpline_eol".
Definition _http_msg_rpreason : ident := $"http_msg_rpreason".
Definition _http_msg_rpver : ident := $"http_msg_rpver".
Definition _http_msg_rpver_sp : ident := $"http_msg_rpver_sp".
Definition _http_msg_rqbefore : ident := $"http_msg_rqbefore".
Definition _http_msg_rqbefore_cr : ident := $"http_msg_rqbefore_cr".
Definition _http_msg_rqline_end : ident := $"http_msg_rqline_end".
Definition _http_msg_rqline_eol : ident := $"http_msg_rqline_eol".
Definition _http_msg_rqmeth : ident := $"http_msg_rqmeth".
Definition _http_msg_rqmeth_sp : ident := $"http_msg_rqmeth_sp".
Definition _http_msg_rquri : ident := $"http_msg_rquri".
Definition _http_msg_rquri2 : ident := $"http_msg_rquri2".
Definition _http_msg_rquri_sp : ident := $"http_msg_rquri_sp".
Definition _http_msg_rqver : ident := $"http_msg_rqver".
Definition _http_msg_rsp_reason : ident := $"http_msg_rsp_reason".
Definition _http_output_full : ident := $"http_output_full".
Definition _http_parse_authority : ident := $"http_parse_authority".
Definition _http_parse_cont_len_header : ident := $"http_parse_cont_len_header".
Definition _http_parse_scheme : ident := $"http_parse_scheme".
Definition _http_set_hdr : ident := $"http_set_hdr".
Definition _http_uri_parser : ident := $"http_uri_parser".
Definition _http_uri_parser_init : ident := $"http_uri_parser_init".
Definition _i : ident := $"i".
Definition _invalid_authority : ident := $"invalid_authority".
Definition _invalid_char : ident := $"invalid_char".
Definition _invalid_host : ident := $"invalid_host".
Definition _isalnum : ident := $"isalnum".
Definition _isalpha : ident := $"isalpha".
Definition _isdigit : ident := $"isdigit".
Definition _islower : ident := $"islower".
Definition _ist : ident := $"ist".
Definition _ist1 : ident := $"ist1".
Definition _ist2 : ident := $"ist2".
Definition _ist2__1 : ident := $"ist2__1".
Definition _ist__1 : ident := $"ist__1".
Definition _ist_lc : ident := $"ist_lc".
Definition _istcat : ident := $"istcat".
Definition _istend : ident := $"istend".
Definition _isteq : ident := $"isteq".
Definition _isteqi : ident := $"isteqi".
Definition _istfind : ident := $"istfind".
Definition _istlen : ident := $"istlen".
Definition _istnext : ident := $"istnext".
Definition _istptr : ident := $"istptr".
Definition _isttest : ident := $"isttest".
Definition _isttrim : ident := $"isttrim".
Definition _isupper : ident := $"isupper".
Definition _keep_h1_headers_to_hdr_list : ident := $"keep_h1_headers_to_hdr_list".
Definition _l : ident := $"l".
Definition _len : ident := $"len".
Definition _m : ident := $"m".
Definition _main : ident := $"main".
Definition _memset : ident := $"memset".
Definition _meth : ident := $"meth".
Definition _mismatch : ident := $"mismatch".
Definition _n : ident := $"n".
Definition _new_host : ident := $"new_host".
Definition _next : ident := $"next".
Definition _no_userinfo : ident := $"no_userinfo".
Definition _not_first : ident := $"not_first".
Definition _not_found : ident := $"not_found".
Definition _ofs : ident := $"ofs".
Definition _p : ident := $"p".
Definition _parser : ident := $"parser".
Definition _port : ident := $"port".
Definition _ptr : ident := $"ptr".
Definition _qdpair : ident := $"qdpair".
Definition _quoted : ident := $"quoted".
Definition _r : ident := $"r".
Definition _restart : ident := $"restart".
Definition _restarting : ident := $"restarting".
Definition _ret : ident := $"ret".
Definition _ret__1 : ident := $"ret__1".
Definition _rq : ident := $"rq".
Definition _rules : ident := $"rules".
Definition _s : ident := $"s".
Definition _scheme : ident := $"scheme".
Definition _schm : ident := $"schm".
Definition _size : ident := $"size".
Definition _skip : ident := $"skip".
Definition _skip_update : ident := $"skip_update".
Definition _skip_val : ident := $"skip_val".
Definition _sl : ident := $"sl".
Definition _slp : ident := $"slp".
Definition _sol : ident := $"sol".
Definition _sov : ident := $"sov".
Definition _src : ident := $"src".
Definition _st : ident := $"st".
Definition _start : ident := $"start".
Definition _state : ident := $"state".
Definition _status : ident := $"status".
Definition _stop : ident := $"stop".
Definition _str : ident := $"str".
Definition _tolower : ident := $"tolower".
Definition _try_again : ident := $"try_again".
Definition _u : ident := $"u".
Definition _uri : ident := $"uri".
Definition _uri_host : ident := $"uri_host".
Definition _uri_port : ident := $"uri_port".
Definition _v : ident := $"v".
Definition _value : ident := $"value".
Definition _word : ident := $"word".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'100 : ident := 227%positive.
Definition _t'101 : ident := 228%positive.
Definition _t'102 : ident := 229%positive.
Definition _t'103 : ident := 230%positive.
Definition _t'104 : ident := 231%positive.
Definition _t'105 : ident := 232%positive.
Definition _t'106 : ident := 233%positive.
Definition _t'107 : ident := 234%positive.
Definition _t'108 : ident := 235%positive.
Definition _t'109 : ident := 236%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'110 : ident := 237%positive.
Definition _t'111 : ident := 238%positive.
Definition _t'112 : ident := 239%positive.
Definition _t'113 : ident := 240%positive.
Definition _t'114 : ident := 241%positive.
Definition _t'115 : ident := 242%positive.
Definition _t'116 : ident := 243%positive.
Definition _t'117 : ident := 244%positive.
Definition _t'118 : ident := 245%positive.
Definition _t'119 : ident := 246%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'120 : ident := 247%positive.
Definition _t'121 : ident := 248%positive.
Definition _t'122 : ident := 249%positive.
Definition _t'123 : ident := 250%positive.
Definition _t'124 : ident := 251%positive.
Definition _t'125 : ident := 252%positive.
Definition _t'126 : ident := 253%positive.
Definition _t'127 : ident := 254%positive.
Definition _t'128 : ident := 255%positive.
Definition _t'129 : ident := 256%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'130 : ident := 257%positive.
Definition _t'131 : ident := 258%positive.
Definition _t'132 : ident := 259%positive.
Definition _t'133 : ident := 260%positive.
Definition _t'134 : ident := 261%positive.
Definition _t'135 : ident := 262%positive.
Definition _t'136 : ident := 263%positive.
Definition _t'137 : ident := 264%positive.
Definition _t'138 : ident := 265%positive.
Definition _t'139 : ident := 266%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'140 : ident := 267%positive.
Definition _t'141 : ident := 268%positive.
Definition _t'142 : ident := 269%positive.
Definition _t'143 : ident := 270%positive.
Definition _t'144 : ident := 271%positive.
Definition _t'145 : ident := 272%positive.
Definition _t'146 : ident := 273%positive.
Definition _t'147 : ident := 274%positive.
Definition _t'148 : ident := 275%positive.
Definition _t'149 : ident := 276%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'150 : ident := 277%positive.
Definition _t'151 : ident := 278%positive.
Definition _t'152 : ident := 279%positive.
Definition _t'153 : ident := 280%positive.
Definition _t'154 : ident := 281%positive.
Definition _t'155 : ident := 282%positive.
Definition _t'156 : ident := 283%positive.
Definition _t'157 : ident := 284%positive.
Definition _t'158 : ident := 285%positive.
Definition _t'159 : ident := 286%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'160 : ident := 287%positive.
Definition _t'161 : ident := 288%positive.
Definition _t'162 : ident := 289%positive.
Definition _t'163 : ident := 290%positive.
Definition _t'164 : ident := 291%positive.
Definition _t'165 : ident := 292%positive.
Definition _t'166 : ident := 293%positive.
Definition _t'167 : ident := 294%positive.
Definition _t'168 : ident := 295%positive.
Definition _t'169 : ident := 296%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'170 : ident := 297%positive.
Definition _t'171 : ident := 298%positive.
Definition _t'172 : ident := 299%positive.
Definition _t'173 : ident := 300%positive.
Definition _t'174 : ident := 301%positive.
Definition _t'175 : ident := 302%positive.
Definition _t'176 : ident := 303%positive.
Definition _t'177 : ident := 304%positive.
Definition _t'178 : ident := 305%positive.
Definition _t'179 : ident := 306%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'180 : ident := 307%positive.
Definition _t'181 : ident := 308%positive.
Definition _t'182 : ident := 309%positive.
Definition _t'183 : ident := 310%positive.
Definition _t'184 : ident := 311%positive.
Definition _t'185 : ident := 312%positive.
Definition _t'186 : ident := 313%positive.
Definition _t'187 : ident := 314%positive.
Definition _t'188 : ident := 315%positive.
Definition _t'189 : ident := 316%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'190 : ident := 317%positive.
Definition _t'191 : ident := 318%positive.
Definition _t'192 : ident := 319%positive.
Definition _t'193 : ident := 320%positive.
Definition _t'194 : ident := 321%positive.
Definition _t'195 : ident := 322%positive.
Definition _t'196 : ident := 323%positive.
Definition _t'197 : ident := 324%positive.
Definition _t'198 : ident := 325%positive.
Definition _t'199 : ident := 326%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'20 : ident := 147%positive.
Definition _t'200 : ident := 327%positive.
Definition _t'201 : ident := 328%positive.
Definition _t'202 : ident := 329%positive.
Definition _t'203 : ident := 330%positive.
Definition _t'204 : ident := 331%positive.
Definition _t'205 : ident := 332%positive.
Definition _t'206 : ident := 333%positive.
Definition _t'207 : ident := 334%positive.
Definition _t'208 : ident := 335%positive.
Definition _t'209 : ident := 336%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'210 : ident := 337%positive.
Definition _t'211 : ident := 338%positive.
Definition _t'212 : ident := 339%positive.
Definition _t'213 : ident := 340%positive.
Definition _t'214 : ident := 341%positive.
Definition _t'215 : ident := 342%positive.
Definition _t'216 : ident := 343%positive.
Definition _t'217 : ident := 344%positive.
Definition _t'218 : ident := 345%positive.
Definition _t'219 : ident := 346%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'220 : ident := 347%positive.
Definition _t'221 : ident := 348%positive.
Definition _t'222 : ident := 349%positive.
Definition _t'223 : ident := 350%positive.
Definition _t'224 : ident := 351%positive.
Definition _t'225 : ident := 352%positive.
Definition _t'226 : ident := 353%positive.
Definition _t'227 : ident := 354%positive.
Definition _t'228 : ident := 355%positive.
Definition _t'229 : ident := 356%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'230 : ident := 357%positive.
Definition _t'231 : ident := 358%positive.
Definition _t'232 : ident := 359%positive.
Definition _t'233 : ident := 360%positive.
Definition _t'234 : ident := 361%positive.
Definition _t'235 : ident := 362%positive.
Definition _t'236 : ident := 363%positive.
Definition _t'237 : ident := 364%positive.
Definition _t'238 : ident := 365%positive.
Definition _t'239 : ident := 366%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'240 : ident := 367%positive.
Definition _t'241 : ident := 368%positive.
Definition _t'242 : ident := 369%positive.
Definition _t'243 : ident := 370%positive.
Definition _t'244 : ident := 371%positive.
Definition _t'245 : ident := 372%positive.
Definition _t'246 : ident := 373%positive.
Definition _t'247 : ident := 374%positive.
Definition _t'248 : ident := 375%positive.
Definition _t'249 : ident := 376%positive.
Definition _t'25 : ident := 152%positive.
Definition _t'250 : ident := 377%positive.
Definition _t'251 : ident := 378%positive.
Definition _t'252 : ident := 379%positive.
Definition _t'253 : ident := 380%positive.
Definition _t'254 : ident := 381%positive.
Definition _t'255 : ident := 382%positive.
Definition _t'256 : ident := 383%positive.
Definition _t'257 : ident := 384%positive.
Definition _t'258 : ident := 385%positive.
Definition _t'259 : ident := 386%positive.
Definition _t'26 : ident := 153%positive.
Definition _t'260 : ident := 387%positive.
Definition _t'261 : ident := 388%positive.
Definition _t'262 : ident := 389%positive.
Definition _t'263 : ident := 390%positive.
Definition _t'264 : ident := 391%positive.
Definition _t'265 : ident := 392%positive.
Definition _t'266 : ident := 393%positive.
Definition _t'267 : ident := 394%positive.
Definition _t'268 : ident := 395%positive.
Definition _t'269 : ident := 396%positive.
Definition _t'27 : ident := 154%positive.
Definition _t'270 : ident := 397%positive.
Definition _t'271 : ident := 398%positive.
Definition _t'272 : ident := 399%positive.
Definition _t'273 : ident := 400%positive.
Definition _t'274 : ident := 401%positive.
Definition _t'275 : ident := 402%positive.
Definition _t'276 : ident := 403%positive.
Definition _t'277 : ident := 404%positive.
Definition _t'278 : ident := 405%positive.
Definition _t'279 : ident := 406%positive.
Definition _t'28 : ident := 155%positive.
Definition _t'280 : ident := 407%positive.
Definition _t'281 : ident := 408%positive.
Definition _t'282 : ident := 409%positive.
Definition _t'283 : ident := 410%positive.
Definition _t'284 : ident := 411%positive.
Definition _t'285 : ident := 412%positive.
Definition _t'286 : ident := 413%positive.
Definition _t'287 : ident := 414%positive.
Definition _t'288 : ident := 415%positive.
Definition _t'289 : ident := 416%positive.
Definition _t'29 : ident := 156%positive.
Definition _t'290 : ident := 417%positive.
Definition _t'291 : ident := 418%positive.
Definition _t'292 : ident := 419%positive.
Definition _t'293 : ident := 420%positive.
Definition _t'294 : ident := 421%positive.
Definition _t'295 : ident := 422%positive.
Definition _t'296 : ident := 423%positive.
Definition _t'297 : ident := 424%positive.
Definition _t'298 : ident := 425%positive.
Definition _t'299 : ident := 426%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'30 : ident := 157%positive.
Definition _t'300 : ident := 427%positive.
Definition _t'301 : ident := 428%positive.
Definition _t'302 : ident := 429%positive.
Definition _t'303 : ident := 430%positive.
Definition _t'304 : ident := 431%positive.
Definition _t'305 : ident := 432%positive.
Definition _t'306 : ident := 433%positive.
Definition _t'307 : ident := 434%positive.
Definition _t'308 : ident := 435%positive.
Definition _t'309 : ident := 436%positive.
Definition _t'31 : ident := 158%positive.
Definition _t'310 : ident := 437%positive.
Definition _t'311 : ident := 438%positive.
Definition _t'312 : ident := 439%positive.
Definition _t'313 : ident := 440%positive.
Definition _t'314 : ident := 441%positive.
Definition _t'315 : ident := 442%positive.
Definition _t'316 : ident := 443%positive.
Definition _t'317 : ident := 444%positive.
Definition _t'318 : ident := 445%positive.
Definition _t'319 : ident := 446%positive.
Definition _t'32 : ident := 159%positive.
Definition _t'320 : ident := 447%positive.
Definition _t'321 : ident := 448%positive.
Definition _t'322 : ident := 449%positive.
Definition _t'323 : ident := 450%positive.
Definition _t'324 : ident := 451%positive.
Definition _t'325 : ident := 452%positive.
Definition _t'326 : ident := 453%positive.
Definition _t'327 : ident := 454%positive.
Definition _t'328 : ident := 455%positive.
Definition _t'329 : ident := 456%positive.
Definition _t'33 : ident := 160%positive.
Definition _t'330 : ident := 457%positive.
Definition _t'331 : ident := 458%positive.
Definition _t'332 : ident := 459%positive.
Definition _t'333 : ident := 460%positive.
Definition _t'334 : ident := 461%positive.
Definition _t'335 : ident := 462%positive.
Definition _t'336 : ident := 463%positive.
Definition _t'337 : ident := 464%positive.
Definition _t'338 : ident := 465%positive.
Definition _t'339 : ident := 466%positive.
Definition _t'34 : ident := 161%positive.
Definition _t'340 : ident := 467%positive.
Definition _t'341 : ident := 468%positive.
Definition _t'342 : ident := 469%positive.
Definition _t'343 : ident := 470%positive.
Definition _t'344 : ident := 471%positive.
Definition _t'345 : ident := 472%positive.
Definition _t'346 : ident := 473%positive.
Definition _t'347 : ident := 474%positive.
Definition _t'348 : ident := 475%positive.
Definition _t'349 : ident := 476%positive.
Definition _t'35 : ident := 162%positive.
Definition _t'350 : ident := 477%positive.
Definition _t'351 : ident := 478%positive.
Definition _t'352 : ident := 479%positive.
Definition _t'353 : ident := 480%positive.
Definition _t'354 : ident := 481%positive.
Definition _t'355 : ident := 482%positive.
Definition _t'356 : ident := 483%positive.
Definition _t'357 : ident := 484%positive.
Definition _t'358 : ident := 485%positive.
Definition _t'359 : ident := 486%positive.
Definition _t'36 : ident := 163%positive.
Definition _t'360 : ident := 487%positive.
Definition _t'361 : ident := 488%positive.
Definition _t'362 : ident := 489%positive.
Definition _t'363 : ident := 490%positive.
Definition _t'364 : ident := 491%positive.
Definition _t'365 : ident := 492%positive.
Definition _t'366 : ident := 493%positive.
Definition _t'367 : ident := 494%positive.
Definition _t'368 : ident := 495%positive.
Definition _t'369 : ident := 496%positive.
Definition _t'37 : ident := 164%positive.
Definition _t'370 : ident := 497%positive.
Definition _t'371 : ident := 498%positive.
Definition _t'372 : ident := 499%positive.
Definition _t'373 : ident := 500%positive.
Definition _t'374 : ident := 501%positive.
Definition _t'375 : ident := 502%positive.
Definition _t'376 : ident := 503%positive.
Definition _t'377 : ident := 504%positive.
Definition _t'378 : ident := 505%positive.
Definition _t'379 : ident := 506%positive.
Definition _t'38 : ident := 165%positive.
Definition _t'380 : ident := 507%positive.
Definition _t'381 : ident := 508%positive.
Definition _t'382 : ident := 509%positive.
Definition _t'383 : ident := 510%positive.
Definition _t'384 : ident := 511%positive.
Definition _t'385 : ident := 512%positive.
Definition _t'386 : ident := 513%positive.
Definition _t'387 : ident := 514%positive.
Definition _t'388 : ident := 515%positive.
Definition _t'389 : ident := 516%positive.
Definition _t'39 : ident := 166%positive.
Definition _t'390 : ident := 517%positive.
Definition _t'391 : ident := 518%positive.
Definition _t'392 : ident := 519%positive.
Definition _t'393 : ident := 520%positive.
Definition _t'394 : ident := 521%positive.
Definition _t'395 : ident := 522%positive.
Definition _t'396 : ident := 523%positive.
Definition _t'397 : ident := 524%positive.
Definition _t'398 : ident := 525%positive.
Definition _t'399 : ident := 526%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'40 : ident := 167%positive.
Definition _t'400 : ident := 527%positive.
Definition _t'401 : ident := 528%positive.
Definition _t'402 : ident := 529%positive.
Definition _t'403 : ident := 530%positive.
Definition _t'404 : ident := 531%positive.
Definition _t'405 : ident := 532%positive.
Definition _t'406 : ident := 533%positive.
Definition _t'407 : ident := 534%positive.
Definition _t'408 : ident := 535%positive.
Definition _t'409 : ident := 536%positive.
Definition _t'41 : ident := 168%positive.
Definition _t'410 : ident := 537%positive.
Definition _t'411 : ident := 538%positive.
Definition _t'42 : ident := 169%positive.
Definition _t'43 : ident := 170%positive.
Definition _t'44 : ident := 171%positive.
Definition _t'45 : ident := 172%positive.
Definition _t'46 : ident := 173%positive.
Definition _t'47 : ident := 174%positive.
Definition _t'48 : ident := 175%positive.
Definition _t'49 : ident := 176%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'50 : ident := 177%positive.
Definition _t'51 : ident := 178%positive.
Definition _t'52 : ident := 179%positive.
Definition _t'53 : ident := 180%positive.
Definition _t'54 : ident := 181%positive.
Definition _t'55 : ident := 182%positive.
Definition _t'56 : ident := 183%positive.
Definition _t'57 : ident := 184%positive.
Definition _t'58 : ident := 185%positive.
Definition _t'59 : ident := 186%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'60 : ident := 187%positive.
Definition _t'61 : ident := 188%positive.
Definition _t'62 : ident := 189%positive.
Definition _t'63 : ident := 190%positive.
Definition _t'64 : ident := 191%positive.
Definition _t'65 : ident := 192%positive.
Definition _t'66 : ident := 193%positive.
Definition _t'67 : ident := 194%positive.
Definition _t'68 : ident := 195%positive.
Definition _t'69 : ident := 196%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'70 : ident := 197%positive.
Definition _t'71 : ident := 198%positive.
Definition _t'72 : ident := 199%positive.
Definition _t'73 : ident := 200%positive.
Definition _t'74 : ident := 201%positive.
Definition _t'75 : ident := 202%positive.
Definition _t'76 : ident := 203%positive.
Definition _t'77 : ident := 204%positive.
Definition _t'78 : ident := 205%positive.
Definition _t'79 : ident := 206%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'80 : ident := 207%positive.
Definition _t'81 : ident := 208%positive.
Definition _t'82 : ident := 209%positive.
Definition _t'83 : ident := 210%positive.
Definition _t'84 : ident := 211%positive.
Definition _t'85 : ident := 212%positive.
Definition _t'86 : ident := 213%positive.
Definition _t'87 : ident := 214%positive.
Definition _t'88 : ident := 215%positive.
Definition _t'89 : ident := 216%positive.
Definition _t'9 : ident := 136%positive.
Definition _t'90 : ident := 217%positive.
Definition _t'91 : ident := 218%positive.
Definition _t'92 : ident := 219%positive.
Definition _t'93 : ident := 220%positive.
Definition _t'94 : ident := 221%positive.
Definition _t'95 : ident := 222%positive.
Definition _t'96 : ident := 223%positive.
Definition _t'97 : ident := 224%positive.
Definition _t'98 : ident := 225%positive.
Definition _t'99 : ident := 226%positive.

Definition v___stringlit_8 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 80) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 78) ::
                Init_int8 (Int.repr 83) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_20 := {|
  gvar_info := (tarray tschar 13);
  gvar_init := (Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_23 := {|
  gvar_info := (tarray tschar 15);
  gvar_init := (Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_3 := {|
  gvar_info := (tarray tschar 7);
  gvar_init := (Init_int8 (Int.repr 68) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 76) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_14 := {|
  gvar_info := (tarray tschar 11);
  gvar_init := (Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_16 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_22 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_6 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 72) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 68) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_28 := {|
  gvar_info := (tarray tschar 6);
  gvar_init := (Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_5 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 83) :: Init_int8 (Int.repr 84) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_9 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 47) ::
                Init_int8 (Int.repr 47) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_13 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_4 := {|
  gvar_info := (tarray tschar 4);
  gvar_init := (Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 85) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_26 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_18 := {|
  gvar_info := (tarray tschar 3);
  gvar_init := (Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_24 := {|
  gvar_info := (tarray tschar 18);
  gvar_init := (Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_7 := {|
  gvar_info := (tarray tschar 4);
  gvar_init := (Init_int8 (Int.repr 71) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_11 := {|
  gvar_info := (tarray tschar 9);
  gvar_init := (Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 58) ::
                Init_int8 (Int.repr 47) :: Init_int8 (Int.repr 47) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_15 := {|
  gvar_info := (tarray tschar 6);
  gvar_init := (Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_1 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 78) :: Init_int8 (Int.repr 78) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 67) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_25 := {|
  gvar_info := (tarray tschar 11);
  gvar_init := (Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_2 := {|
  gvar_info := (tarray tschar 6);
  gvar_init := (Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 67) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_19 := {|
  gvar_info := (tarray tschar 4);
  gvar_init := (Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_27 := {|
  gvar_info := (tarray tschar 8);
  gvar_init := (Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_10 := {|
  gvar_info := (tarray tschar 3);
  gvar_init := (Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_17 := {|
  gvar_info := (tarray tschar 10);
  gvar_init := (Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_12 := {|
  gvar_info := (tarray tschar 4);
  gvar_init := (Init_int8 (Int.repr 52) :: Init_int8 (Int.repr 52) ::
                Init_int8 (Int.repr 51) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_21 := {|
  gvar_info := (tarray tschar 1);
  gvar_init := (Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition f_islower := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oge (Etempvar _c tint) (Econst_int (Int.repr 97) tint)
                 tint)
    (Sset _t'1
      (Ecast
        (Ebinop Ole (Etempvar _c tint) (Econst_int (Int.repr 122) tint) tint)
        tbool))
    (Sset _t'1 (Econst_int (Int.repr 0) tint)))
  (Sreturn (Some (Etempvar _t'1 tint))))
|}.

Definition f_isupper := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oge (Etempvar _c tint) (Econst_int (Int.repr 65) tint)
                 tint)
    (Sset _t'1
      (Ecast
        (Ebinop Ole (Etempvar _c tint) (Econst_int (Int.repr 90) tint) tint)
        tbool))
    (Sset _t'1 (Econst_int (Int.repr 0) tint)))
  (Sreturn (Some (Etempvar _t'1 tint))))
|}.

Definition f_tolower := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _isupper (Tfunction (tint :: nil) tint cc_default))
      ((Etempvar _c tint) :: nil))
    (Sifthenelse (Etempvar _t'1 tint)
      (Sset _t'2
        (Ecast
          (Ebinop Oadd
            (Ebinop Osub (Etempvar _c tint) (Econst_int (Int.repr 65) tint)
              tint) (Econst_int (Int.repr 97) tint) tint) tint))
      (Sset _t'2 (Ecast (Etempvar _c tint) tint))))
  (Sreturn (Some (Etempvar _t'2 tint))))
|}.

Definition f_isdigit := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oge (Etempvar _c tint) (Econst_int (Int.repr 48) tint)
                 tint)
    (Sset _t'1
      (Ecast
        (Ebinop Ole (Etempvar _c tint) (Econst_int (Int.repr 57) tint) tint)
        tbool))
    (Sset _t'1 (Econst_int (Int.repr 0) tint)))
  (Sreturn (Some (Etempvar _t'1 tint))))
|}.

Definition f_isalpha := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _islower (Tfunction (tint :: nil) tint cc_default))
      ((Etempvar _c tint) :: nil))
    (Sifthenelse (Etempvar _t'1 tint)
      (Sset _t'2 (Econst_int (Int.repr 1) tint))
      (Ssequence
        (Scall (Some _t'3)
          (Evar _isupper (Tfunction (tint :: nil) tint cc_default))
          ((Etempvar _c tint) :: nil))
        (Sset _t'2 (Ecast (Etempvar _t'3 tint) tbool)))))
  (Sreturn (Some (Etempvar _t'2 tint))))
|}.

Definition f_isalnum := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _isalpha (Tfunction (tint :: nil) tint cc_default))
      ((Etempvar _c tint) :: nil))
    (Sifthenelse (Etempvar _t'1 tint)
      (Sset _t'2 (Econst_int (Int.repr 1) tint))
      (Ssequence
        (Scall (Some _t'3)
          (Evar _isdigit (Tfunction (tint :: nil) tint cc_default))
          ((Etempvar _c tint) :: nil))
        (Sset _t'2 (Ecast (Etempvar _t'3 tint) tbool)))))
  (Sreturn (Some (Etempvar _t'2 tint))))
|}.

Definition f_memset := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr tvoid)) :: (_c, tint) :: (_n, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_p, (tptr tuchar)) :: (_i, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _p (Etempvar _s (tptr tvoid)))
  (Ssequence
    (Ssequence
      (Sset _i (Ecast (Econst_int (Int.repr 0) tint) tulong))
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tulong) (Etempvar _n tulong)
                         tint)
            Sskip
            Sbreak)
          (Sassign
            (Ederef
              (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _i tulong)
                (tptr tuchar)) tuchar) (Ecast (Etempvar _c tint) tuchar)))
        (Sset _i
          (Ebinop Oadd (Etempvar _i tulong) (Econst_int (Int.repr 1) tint)
            tulong))))
    (Sreturn (Some (Etempvar _s (tptr tvoid))))))
|}.

Definition v_global := {|
  gvar_info := (Tstruct _global__1 noattr);
  gvar_init := (Init_space 8 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_ist_lc := {|
  gvar_info := (tarray tuchar 256);
  gvar_init := (Init_int8 (Int.repr 0) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 3) ::
                Init_int8 (Int.repr 4) :: Init_int8 (Int.repr 5) ::
                Init_int8 (Int.repr 6) :: Init_int8 (Int.repr 7) ::
                Init_int8 (Int.repr 8) :: Init_int8 (Int.repr 9) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 11) ::
                Init_int8 (Int.repr 12) :: Init_int8 (Int.repr 13) ::
                Init_int8 (Int.repr 14) :: Init_int8 (Int.repr 15) ::
                Init_int8 (Int.repr 16) :: Init_int8 (Int.repr 17) ::
                Init_int8 (Int.repr 18) :: Init_int8 (Int.repr 19) ::
                Init_int8 (Int.repr 20) :: Init_int8 (Int.repr 21) ::
                Init_int8 (Int.repr 22) :: Init_int8 (Int.repr 23) ::
                Init_int8 (Int.repr 24) :: Init_int8 (Int.repr 25) ::
                Init_int8 (Int.repr 26) :: Init_int8 (Int.repr 27) ::
                Init_int8 (Int.repr 28) :: Init_int8 (Int.repr 29) ::
                Init_int8 (Int.repr 30) :: Init_int8 (Int.repr 31) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 33) ::
                Init_int8 (Int.repr 34) :: Init_int8 (Int.repr 35) ::
                Init_int8 (Int.repr 36) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 38) :: Init_int8 (Int.repr 39) ::
                Init_int8 (Int.repr 40) :: Init_int8 (Int.repr 41) ::
                Init_int8 (Int.repr 42) :: Init_int8 (Int.repr 43) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 47) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 49) ::
                Init_int8 (Int.repr 50) :: Init_int8 (Int.repr 51) ::
                Init_int8 (Int.repr 52) :: Init_int8 (Int.repr 53) ::
                Init_int8 (Int.repr 54) :: Init_int8 (Int.repr 55) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 57) ::
                Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 59) ::
                Init_int8 (Int.repr 60) :: Init_int8 (Int.repr 61) ::
                Init_int8 (Int.repr 62) :: Init_int8 (Int.repr 63) ::
                Init_int8 (Int.repr 64) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 106) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 113) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 122) :: Init_int8 (Int.repr 91) ::
                Init_int8 (Int.repr 92) :: Init_int8 (Int.repr 93) ::
                Init_int8 (Int.repr 94) :: Init_int8 (Int.repr 95) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 106) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 113) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 122) :: Init_int8 (Int.repr 123) ::
                Init_int8 (Int.repr 124) :: Init_int8 (Int.repr 125) ::
                Init_int8 (Int.repr 126) :: Init_int8 (Int.repr 127) ::
                Init_int8 (Int.repr 128) :: Init_int8 (Int.repr 129) ::
                Init_int8 (Int.repr 130) :: Init_int8 (Int.repr 131) ::
                Init_int8 (Int.repr 132) :: Init_int8 (Int.repr 133) ::
                Init_int8 (Int.repr 134) :: Init_int8 (Int.repr 135) ::
                Init_int8 (Int.repr 136) :: Init_int8 (Int.repr 137) ::
                Init_int8 (Int.repr 138) :: Init_int8 (Int.repr 139) ::
                Init_int8 (Int.repr 140) :: Init_int8 (Int.repr 141) ::
                Init_int8 (Int.repr 142) :: Init_int8 (Int.repr 143) ::
                Init_int8 (Int.repr 144) :: Init_int8 (Int.repr 145) ::
                Init_int8 (Int.repr 146) :: Init_int8 (Int.repr 147) ::
                Init_int8 (Int.repr 148) :: Init_int8 (Int.repr 149) ::
                Init_int8 (Int.repr 150) :: Init_int8 (Int.repr 151) ::
                Init_int8 (Int.repr 152) :: Init_int8 (Int.repr 153) ::
                Init_int8 (Int.repr 154) :: Init_int8 (Int.repr 155) ::
                Init_int8 (Int.repr 156) :: Init_int8 (Int.repr 157) ::
                Init_int8 (Int.repr 158) :: Init_int8 (Int.repr 159) ::
                Init_int8 (Int.repr 160) :: Init_int8 (Int.repr 161) ::
                Init_int8 (Int.repr 162) :: Init_int8 (Int.repr 163) ::
                Init_int8 (Int.repr 164) :: Init_int8 (Int.repr 165) ::
                Init_int8 (Int.repr 166) :: Init_int8 (Int.repr 167) ::
                Init_int8 (Int.repr 168) :: Init_int8 (Int.repr 169) ::
                Init_int8 (Int.repr 170) :: Init_int8 (Int.repr 171) ::
                Init_int8 (Int.repr 172) :: Init_int8 (Int.repr 173) ::
                Init_int8 (Int.repr 174) :: Init_int8 (Int.repr 175) ::
                Init_int8 (Int.repr 176) :: Init_int8 (Int.repr 177) ::
                Init_int8 (Int.repr 178) :: Init_int8 (Int.repr 179) ::
                Init_int8 (Int.repr 180) :: Init_int8 (Int.repr 181) ::
                Init_int8 (Int.repr 182) :: Init_int8 (Int.repr 183) ::
                Init_int8 (Int.repr 184) :: Init_int8 (Int.repr 185) ::
                Init_int8 (Int.repr 186) :: Init_int8 (Int.repr 187) ::
                Init_int8 (Int.repr 188) :: Init_int8 (Int.repr 189) ::
                Init_int8 (Int.repr 190) :: Init_int8 (Int.repr 191) ::
                Init_int8 (Int.repr 192) :: Init_int8 (Int.repr 193) ::
                Init_int8 (Int.repr 194) :: Init_int8 (Int.repr 195) ::
                Init_int8 (Int.repr 196) :: Init_int8 (Int.repr 197) ::
                Init_int8 (Int.repr 198) :: Init_int8 (Int.repr 199) ::
                Init_int8 (Int.repr 200) :: Init_int8 (Int.repr 201) ::
                Init_int8 (Int.repr 202) :: Init_int8 (Int.repr 203) ::
                Init_int8 (Int.repr 204) :: Init_int8 (Int.repr 205) ::
                Init_int8 (Int.repr 206) :: Init_int8 (Int.repr 207) ::
                Init_int8 (Int.repr 208) :: Init_int8 (Int.repr 209) ::
                Init_int8 (Int.repr 210) :: Init_int8 (Int.repr 211) ::
                Init_int8 (Int.repr 212) :: Init_int8 (Int.repr 213) ::
                Init_int8 (Int.repr 214) :: Init_int8 (Int.repr 215) ::
                Init_int8 (Int.repr 216) :: Init_int8 (Int.repr 217) ::
                Init_int8 (Int.repr 218) :: Init_int8 (Int.repr 219) ::
                Init_int8 (Int.repr 220) :: Init_int8 (Int.repr 221) ::
                Init_int8 (Int.repr 222) :: Init_int8 (Int.repr 223) ::
                Init_int8 (Int.repr 224) :: Init_int8 (Int.repr 225) ::
                Init_int8 (Int.repr 226) :: Init_int8 (Int.repr 227) ::
                Init_int8 (Int.repr 228) :: Init_int8 (Int.repr 229) ::
                Init_int8 (Int.repr 230) :: Init_int8 (Int.repr 231) ::
                Init_int8 (Int.repr 232) :: Init_int8 (Int.repr 233) ::
                Init_int8 (Int.repr 234) :: Init_int8 (Int.repr 235) ::
                Init_int8 (Int.repr 236) :: Init_int8 (Int.repr 237) ::
                Init_int8 (Int.repr 238) :: Init_int8 (Int.repr 239) ::
                Init_int8 (Int.repr 240) :: Init_int8 (Int.repr 241) ::
                Init_int8 (Int.repr 242) :: Init_int8 (Int.repr 243) ::
                Init_int8 (Int.repr 244) :: Init_int8 (Int.repr 245) ::
                Init_int8 (Int.repr 246) :: Init_int8 (Int.repr 247) ::
                Init_int8 (Int.repr 248) :: Init_int8 (Int.repr 249) ::
                Init_int8 (Int.repr 250) :: Init_int8 (Int.repr 251) ::
                Init_int8 (Int.repr 252) :: Init_int8 (Int.repr 253) ::
                Init_int8 (Int.repr 254) :: Init_int8 (Int.repr 255) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_http_char_classes := {|
  gvar_info := (tarray tuchar 256);
  gvar_init := (Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 15) ::
                Init_int8 (Int.repr 21) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 21) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 1) :: Init_int8 (Int.repr 1) ::
                Init_int8 (Int.repr 14) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 66) ::
                Init_int8 (Int.repr 224) :: Init_int8 (Int.repr 224) ::
                Init_int8 (Int.repr 224) :: Init_int8 (Int.repr 224) ::
                Init_int8 (Int.repr 224) :: Init_int8 (Int.repr 224) ::
                Init_int8 (Int.repr 224) :: Init_int8 (Int.repr 224) ::
                Init_int8 (Int.repr 224) :: Init_int8 (Int.repr 224) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 96) ::
                Init_int8 (Int.repr 96) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 2) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 2) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 1) ::
                Init_space 128 :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_http_known_methods := {|
  gvar_info := (tarray (Tstruct _ist noattr) 8);
  gvar_init := (Init_addrof ___stringlit_8 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 7) ::
                Init_addrof ___stringlit_7 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 3) ::
                Init_addrof ___stringlit_6 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 4) ::
                Init_addrof ___stringlit_5 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 4) ::
                Init_addrof ___stringlit_4 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 3) ::
                Init_addrof ___stringlit_3 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 6) ::
                Init_addrof ___stringlit_2 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 5) ::
                Init_addrof ___stringlit_1 (Ptrofs.repr 0) ::
                Init_int64 (Int64.repr 7) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_h1_do_not_close_on_insecure_t_e := {|
  gvar_info := tint;
  gvar_init := (Init_int32 (Int.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_http_hdng_chk := {|
  gvar_info := (Tstruct _http_hdng_chk__1 noattr);
  gvar_init := (Init_space 12 :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_http_harden_fn := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_flag, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((__flag, tuint) :: (__ret, tint) :: (_t'5, tuint) ::
               (_t'4, tuint) :: (_t'3, tuint) :: (_t'2, tuint) ::
               (_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset __flag (Etempvar _flag tuint))
  (Ssequence
    (Sset __ret (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Ssequence
        (Sset _t'1
          (Efield (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
            _rules tuint))
        (Ssequence
          (Sset _t'2
            (Efield (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
              _found tuint))
          (Sifthenelse (Ebinop Oand
                         (Ebinop Oor (Etempvar _t'1 tuint)
                           (Eunop Onotint (Etempvar _t'2 tuint) tuint) tuint)
                         (Etempvar __flag tuint) tuint)
            (Ssequence
              (Ssequence
                (Sset _t'5
                  (Efield
                    (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                    _found tuint))
                (Sassign
                  (Efield
                    (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                    _found tuint)
                  (Ebinop Oor (Etempvar _t'5 tuint) (Etempvar __flag tuint)
                    tuint)))
              (Ssequence
                (Sset _t'3
                  (Efield
                    (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                    _rules tuint))
                (Sifthenelse (Ebinop Oand (Etempvar _t'3 tuint)
                               (Etempvar __flag tuint) tuint)
                  (Ssequence
                    (Ssequence
                      (Sset _t'4
                        (Efield
                          (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                          _fixed tuint))
                      (Sassign
                        (Efield
                          (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                          _fixed tuint)
                        (Ebinop Oor (Etempvar _t'4 tuint)
                          (Etempvar __flag tuint) tuint)))
                    (Sset __ret (Econst_int (Int.repr 1) tint)))
                  Sskip)))
            Sskip)))
      (Sreturn (Some (Etempvar __ret tint))))))
|}.

Definition f_ist2 := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_ptr, (tptr tvoid)) :: (_len, tulong) :: nil);
  fn_vars := ((___compound, (Tstruct _ist noattr)) :: nil);
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Sassign
        (Efield (Evar ___compound (Tstruct _ist noattr)) _ptr (tptr tschar))
        (Ecast (Etempvar _ptr (tptr tvoid)) (tptr tschar)))
      (Sassign (Efield (Evar ___compound (Tstruct _ist noattr)) _len tulong)
        (Etempvar _len tulong)))
    (Sassign
      (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
        (Tstruct _ist noattr)) (Evar ___compound (Tstruct _ist noattr))))
  (Sreturn None))
|}.

Definition f_isttest := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sset _t'1
      (Efield (Evar _ist__1 (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Sreturn (Some (Ebinop One (Etempvar _t'1 (tptr tschar))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)))))
|}.

Definition f_istptr := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sset _t'1
      (Efield (Evar _ist__1 (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Sreturn (Some (Etempvar _t'1 (tptr tschar))))))
|}.

Definition f_istlen := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sset _t'1 (Efield (Evar _ist__1 (Tstruct _ist noattr)) _len tulong))
    (Sreturn (Some (Etempvar _t'1 tulong)))))
|}.

Definition f_istend := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'2, tulong) :: (_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sset _t'1
      (Efield (Evar _ist__1 (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Ssequence
      (Sset _t'2 (Efield (Evar _ist__1 (Tstruct _ist noattr)) _len tulong))
      (Sreturn (Some (Ebinop Oadd (Etempvar _t'1 (tptr tschar))
                       (Etempvar _t'2 tulong) (tptr tschar)))))))
|}.

Definition f_istnext := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) ::
              (_ret, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'3, tulong) :: (_t'2, (tptr tschar)) :: (_t'1, tulong) ::
               nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _ret (Tstruct _ist noattr))
      (Evar _ist__1 (Tstruct _ist noattr)))
    (Ssequence
      (Ssequence
        (Sset _t'1 (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong))
        (Sifthenelse (Etempvar _t'1 tulong)
          (Ssequence
            (Ssequence
              (Sset _t'3
                (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong))
              (Sassign (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong)
                (Ebinop Osub (Etempvar _t'3 tulong)
                  (Econst_int (Int.repr 1) tint) tulong)))
            (Ssequence
              (Sset _t'2
                (Efield (Evar _ret (Tstruct _ist noattr)) _ptr (tptr tschar)))
              (Sassign
                (Efield (Evar _ret (Tstruct _ist noattr)) _ptr (tptr tschar))
                (Ebinop Oadd (Etempvar _t'2 (tptr tschar))
                  (Econst_int (Int.repr 1) tint) (tptr tschar)))))
          Sskip))
      (Ssequence
        (Sassign
          (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
            (Tstruct _ist noattr)) (Evar _ret (Tstruct _ist noattr)))
        (Sreturn None)))))
|}.

Definition f_isttrim := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_ist__1, (Tstruct _ist noattr)) :: (_size, tulong) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) ::
              (_ret, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _ret (Tstruct _ist noattr))
      (Evar _ist__1 (Tstruct _ist noattr)))
    (Ssequence
      (Ssequence
        (Sset _t'1 (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong))
        (Sifthenelse (Ebinop Ogt (Etempvar _t'1 tulong)
                       (Etempvar _size tulong) tint)
          (Sassign (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong)
            (Etempvar _size tulong))
          Sskip))
      (Ssequence
        (Sassign
          (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
            (Tstruct _ist noattr)) (Evar _ret (Tstruct _ist noattr)))
        (Sreturn None)))))
|}.

Definition f_isteq := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_ist1, (Tstruct _ist noattr)) ::
                (_ist2__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist1, (Tstruct _ist noattr)) ::
              (_ist2__1, (Tstruct _ist noattr)) ::
              (_l, (Tstruct _ist noattr)) :: (_r, (Tstruct _ist noattr)) ::
              nil);
  fn_temps := ((_t'3, (tptr tschar)) :: (_t'2, (tptr tschar)) ::
               (_t'1, tulong) :: (_t'7, tulong) :: (_t'6, tulong) ::
               (_t'5, tschar) :: (_t'4, tschar) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist1 (Tstruct _ist noattr))
    (Etempvar _ist1 (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _ist2__1 (Tstruct _ist noattr))
      (Etempvar _ist2__1 (Tstruct _ist noattr)))
    (Ssequence
      (Sassign (Evar _l (Tstruct _ist noattr))
        (Evar _ist1 (Tstruct _ist noattr)))
      (Ssequence
        (Sassign (Evar _r (Tstruct _ist noattr))
          (Evar _ist2__1 (Tstruct _ist noattr)))
        (Ssequence
          (Ssequence
            (Sset _t'6 (Efield (Evar _l (Tstruct _ist noattr)) _len tulong))
            (Ssequence
              (Sset _t'7
                (Efield (Evar _r (Tstruct _ist noattr)) _len tulong))
              (Sifthenelse (Ebinop One (Etempvar _t'6 tulong)
                             (Etempvar _t'7 tulong) tint)
                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                Sskip)))
          (Ssequence
            (Sloop
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'1
                      (Efield (Evar _l (Tstruct _ist noattr)) _len tulong))
                    (Sassign
                      (Efield (Evar _l (Tstruct _ist noattr)) _len tulong)
                      (Ebinop Osub (Etempvar _t'1 tulong)
                        (Econst_int (Int.repr 1) tint) tulong)))
                  (Sifthenelse (Etempvar _t'1 tulong) Sskip Sbreak))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'2
                          (Efield (Evar _l (Tstruct _ist noattr)) _ptr
                            (tptr tschar)))
                        (Sassign
                          (Efield (Evar _l (Tstruct _ist noattr)) _ptr
                            (tptr tschar))
                          (Ebinop Oadd (Etempvar _t'2 (tptr tschar))
                            (Econst_int (Int.repr 1) tint) (tptr tschar))))
                      (Sset _t'3
                        (Efield (Evar _r (Tstruct _ist noattr)) _ptr
                          (tptr tschar))))
                    (Sassign
                      (Efield (Evar _r (Tstruct _ist noattr)) _ptr
                        (tptr tschar))
                      (Ebinop Oadd (Etempvar _t'3 (tptr tschar))
                        (Econst_int (Int.repr 1) tint) (tptr tschar))))
                  (Ssequence
                    (Sset _t'4 (Ederef (Etempvar _t'2 (tptr tschar)) tschar))
                    (Ssequence
                      (Sset _t'5
                        (Ederef (Etempvar _t'3 (tptr tschar)) tschar))
                      (Sifthenelse (Ebinop One (Etempvar _t'4 tschar)
                                     (Etempvar _t'5 tschar) tint)
                        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                        Sskip)))))
              Sskip)
            (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))))
|}.

Definition f_isteqi := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_ist1, (Tstruct _ist noattr)) ::
                (_ist2__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist1, (Tstruct _ist noattr)) ::
              (_ist2__1, (Tstruct _ist noattr)) ::
              (_l, (Tstruct _ist noattr)) :: (_r, (Tstruct _ist noattr)) ::
              nil);
  fn_temps := ((_t'2, tint) :: (_t'1, tulong) :: (_t'16, tulong) ::
               (_t'15, tulong) :: (_t'14, tuchar) :: (_t'13, tschar) ::
               (_t'12, (tptr tschar)) :: (_t'11, tuchar) ::
               (_t'10, tschar) :: (_t'9, (tptr tschar)) :: (_t'8, tschar) ::
               (_t'7, (tptr tschar)) :: (_t'6, tschar) ::
               (_t'5, (tptr tschar)) :: (_t'4, (tptr tschar)) ::
               (_t'3, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist1 (Tstruct _ist noattr))
    (Etempvar _ist1 (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _ist2__1 (Tstruct _ist noattr))
      (Etempvar _ist2__1 (Tstruct _ist noattr)))
    (Ssequence
      (Sassign (Evar _l (Tstruct _ist noattr))
        (Evar _ist1 (Tstruct _ist noattr)))
      (Ssequence
        (Sassign (Evar _r (Tstruct _ist noattr))
          (Evar _ist2__1 (Tstruct _ist noattr)))
        (Ssequence
          (Ssequence
            (Sset _t'15 (Efield (Evar _l (Tstruct _ist noattr)) _len tulong))
            (Ssequence
              (Sset _t'16
                (Efield (Evar _r (Tstruct _ist noattr)) _len tulong))
              (Sifthenelse (Ebinop One (Etempvar _t'15 tulong)
                             (Etempvar _t'16 tulong) tint)
                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                Sskip)))
          (Ssequence
            (Sloop
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'1
                      (Efield (Evar _l (Tstruct _ist noattr)) _len tulong))
                    (Sassign
                      (Efield (Evar _l (Tstruct _ist noattr)) _len tulong)
                      (Ebinop Osub (Etempvar _t'1 tulong)
                        (Econst_int (Int.repr 1) tint) tulong)))
                  (Sifthenelse (Etempvar _t'1 tulong) Sskip Sbreak))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'5
                        (Efield (Evar _l (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Ssequence
                        (Sset _t'6
                          (Ederef (Etempvar _t'5 (tptr tschar)) tschar))
                        (Ssequence
                          (Sset _t'7
                            (Efield (Evar _r (Tstruct _ist noattr)) _ptr
                              (tptr tschar)))
                          (Ssequence
                            (Sset _t'8
                              (Ederef (Etempvar _t'7 (tptr tschar)) tschar))
                            (Sifthenelse (Ebinop One (Etempvar _t'6 tschar)
                                           (Etempvar _t'8 tschar) tint)
                              (Ssequence
                                (Sset _t'9
                                  (Efield (Evar _l (Tstruct _ist noattr))
                                    _ptr (tptr tschar)))
                                (Ssequence
                                  (Sset _t'10
                                    (Ederef (Etempvar _t'9 (tptr tschar))
                                      tschar))
                                  (Ssequence
                                    (Sset _t'11
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _ist_lc (tarray tuchar 256))
                                          (Ecast (Etempvar _t'10 tschar)
                                            tuchar) (tptr tuchar)) tuchar))
                                    (Ssequence
                                      (Sset _t'12
                                        (Efield
                                          (Evar _r (Tstruct _ist noattr))
                                          _ptr (tptr tschar)))
                                      (Ssequence
                                        (Sset _t'13
                                          (Ederef
                                            (Etempvar _t'12 (tptr tschar))
                                            tschar))
                                        (Ssequence
                                          (Sset _t'14
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _ist_lc (tarray tuchar 256))
                                                (Ecast
                                                  (Etempvar _t'13 tschar)
                                                  tuchar) (tptr tuchar))
                                              tuchar))
                                          (Sset _t'2
                                            (Ecast
                                              (Ebinop One
                                                (Etempvar _t'11 tuchar)
                                                (Etempvar _t'14 tuchar) tint)
                                              tbool))))))))
                              (Sset _t'2 (Econst_int (Int.repr 0) tint)))))))
                    (Sifthenelse (Etempvar _t'2 tint)
                      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                      Sskip))
                  (Ssequence
                    (Ssequence
                      (Sset _t'4
                        (Efield (Evar _l (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Sassign
                        (Efield (Evar _l (Tstruct _ist noattr)) _ptr
                          (tptr tschar))
                        (Ebinop Oadd (Etempvar _t'4 (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar))))
                    (Ssequence
                      (Sset _t'3
                        (Efield (Evar _r (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Sassign
                        (Efield (Evar _r (Tstruct _ist noattr)) _ptr
                          (tptr tschar))
                        (Ebinop Oadd (Etempvar _t'3 (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar)))))))
              Sskip)
            (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))))
|}.

Definition f_istcat := {|
  fn_return := tlong;
  fn_callconv := cc_default;
  fn_params := ((_dst, (tptr (Tstruct _ist noattr))) ::
                (_src, (Tstruct _ist noattr)) :: (_count, tulong) :: nil);
  fn_vars := ((_src, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_s, (tptr tschar)) :: (_t'3, (tptr tschar)) ::
               (_t'2, tulong) :: (_t'1, tint) :: (_t'11, tulong) ::
               (_t'10, (tptr tschar)) :: (_t'9, tulong) :: (_t'8, tschar) ::
               (_t'7, (tptr tschar)) :: (_t'6, tulong) :: (_t'5, tulong) ::
               (_t'4, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _src (Tstruct _ist noattr))
    (Etempvar _src (Tstruct _ist noattr)))
  (Ssequence
    (Sset _s (Efield (Evar _src (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Ssequence
      (Sloop
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'9
                (Efield
                  (Ederef (Etempvar _dst (tptr (Tstruct _ist noattr)))
                    (Tstruct _ist noattr)) _len tulong))
              (Sifthenelse (Ebinop Olt (Etempvar _t'9 tulong)
                             (Etempvar _count tulong) tint)
                (Ssequence
                  (Sset _t'10
                    (Efield (Evar _src (Tstruct _ist noattr)) _ptr
                      (tptr tschar)))
                  (Ssequence
                    (Sset _t'11
                      (Efield (Evar _src (Tstruct _ist noattr)) _len tulong))
                    (Sset _t'1
                      (Ecast
                        (Ebinop One (Etempvar _s (tptr tschar))
                          (Ebinop Oadd (Etempvar _t'10 (tptr tschar))
                            (Etempvar _t'11 tulong) (tptr tschar)) tint)
                        tbool))))
                (Sset _t'1 (Econst_int (Int.repr 0) tint))))
            (Sifthenelse (Etempvar _t'1 tint) Sskip Sbreak))
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'2
                    (Efield
                      (Ederef (Etempvar _dst (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr)) _len tulong))
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _dst (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr)) _len tulong)
                    (Ebinop Oadd (Etempvar _t'2 tulong)
                      (Econst_int (Int.repr 1) tint) tulong)))
                (Sset _t'3 (Etempvar _s (tptr tschar))))
              (Sset _s
                (Ebinop Oadd (Etempvar _t'3 (tptr tschar))
                  (Econst_int (Int.repr 1) tint) (tptr tschar))))
            (Ssequence
              (Sset _t'7
                (Efield
                  (Ederef (Etempvar _dst (tptr (Tstruct _ist noattr)))
                    (Tstruct _ist noattr)) _ptr (tptr tschar)))
              (Ssequence
                (Sset _t'8 (Ederef (Etempvar _t'3 (tptr tschar)) tschar))
                (Sassign
                  (Ederef
                    (Ebinop Oadd (Etempvar _t'7 (tptr tschar))
                      (Etempvar _t'2 tulong) (tptr tschar)) tschar)
                  (Etempvar _t'8 tschar))))))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'4
            (Efield (Evar _src (Tstruct _ist noattr)) _ptr (tptr tschar)))
          (Ssequence
            (Sset _t'5
              (Efield (Evar _src (Tstruct _ist noattr)) _len tulong))
            (Sifthenelse (Ebinop Oeq (Etempvar _s (tptr tschar))
                           (Ebinop Oadd (Etempvar _t'4 (tptr tschar))
                             (Etempvar _t'5 tulong) (tptr tschar)) tint)
              (Ssequence
                (Sset _t'6
                  (Efield
                    (Ederef (Etempvar _dst (tptr (Tstruct _ist noattr)))
                      (Tstruct _ist noattr)) _len tulong))
                (Sreturn (Some (Etempvar _t'6 tulong))))
              Sskip)))
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))))))
|}.

Definition f_istfind := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_ist__1, (Tstruct _ist noattr)) :: (_chr, tschar) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) ::
              (_ret, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'2, (tptr tschar)) :: (_t'1, tulong) :: (_t'6, tulong) ::
               (_t'5, (tptr tschar)) :: (_t'4, tschar) ::
               (_t'3, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _ret (Tstruct _ist noattr))
      (Evar _ist__1 (Tstruct _ist noattr)))
    (Ssequence
      (Sloop
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'1
                (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong))
              (Sassign (Efield (Evar _ret (Tstruct _ist noattr)) _len tulong)
                (Ebinop Osub (Etempvar _t'1 tulong)
                  (Econst_int (Int.repr 1) tint) tulong)))
            (Sifthenelse (Etempvar _t'1 tulong) Sskip Sbreak))
          (Ssequence
            (Ssequence
              (Sset _t'2
                (Efield (Evar _ret (Tstruct _ist noattr)) _ptr (tptr tschar)))
              (Sassign
                (Efield (Evar _ret (Tstruct _ist noattr)) _ptr (tptr tschar))
                (Ebinop Oadd (Etempvar _t'2 (tptr tschar))
                  (Econst_int (Int.repr 1) tint) (tptr tschar))))
            (Ssequence
              (Sset _t'4 (Ederef (Etempvar _t'2 (tptr tschar)) tschar))
              (Sifthenelse (Ebinop Oeq (Etempvar _t'4 tschar)
                             (Etempvar _chr tschar) tint)
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'5
                        (Efield (Evar _ret (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Ssequence
                        (Sset _t'6
                          (Efield (Evar _ret (Tstruct _ist noattr)) _len
                            tulong))
                        (Scall None
                          (Evar _ist2 (Tfunction
                                        ((tptr (Tstruct _ist noattr)) ::
                                         (tptr tvoid) :: tulong :: nil) tvoid
                                        {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                          ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                             (tptr (Tstruct _ist noattr))) ::
                           (Ebinop Osub (Etempvar _t'5 (tptr tschar))
                             (Econst_int (Int.repr 1) tint) (tptr tschar)) ::
                           (Ebinop Oadd (Etempvar _t'6 tulong)
                             (Econst_int (Int.repr 1) tint) tulong) :: nil))))
                    (Sassign
                      (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr))
                      (Evar __res__2 (Tstruct _ist noattr))))
                  (Sreturn None))
                Sskip))))
        Sskip)
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'3
              (Efield (Evar _ret (Tstruct _ist noattr)) _ptr (tptr tschar)))
            (Scall None
              (Evar _ist2 (Tfunction
                            ((tptr (Tstruct _ist noattr)) :: (tptr tvoid) ::
                             tulong :: nil) tvoid
                            {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
              ((Eaddrof (Evar __res__1 (Tstruct _ist noattr))
                 (tptr (Tstruct _ist noattr))) ::
               (Etempvar _t'3 (tptr tschar)) ::
               (Econst_int (Int.repr 0) tint) :: nil)))
          (Sassign
            (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
              (Tstruct _ist noattr)) (Evar __res__1 (Tstruct _ist noattr))))
        (Sreturn None)))))
|}.

Definition f_http_set_hdr := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_hdr, (tptr (Tstruct _http_hdr noattr))) ::
                (_n, (Tstruct _ist noattr)) :: (_v, (Tstruct _ist noattr)) ::
                nil);
  fn_vars := ((_n, (Tstruct _ist noattr)) :: (_v, (Tstruct _ist noattr)) ::
              nil);
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign (Evar _n (Tstruct _ist noattr))
    (Etempvar _n (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _v (Tstruct _ist noattr))
      (Etempvar _v (Tstruct _ist noattr)))
    (Ssequence
      (Sassign
        (Efield
          (Ederef (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
            (Tstruct _http_hdr noattr)) _n (Tstruct _ist noattr))
        (Evar _n (Tstruct _ist noattr)))
      (Sassign
        (Efield
          (Ederef (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
            (Tstruct _http_hdr noattr)) _v (Tstruct _ist noattr))
        (Evar _v (Tstruct _ist noattr))))))
|}.

Definition f_http_del_hdr := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_hdr, (tptr (Tstruct _http_hdr noattr))) ::
                (_n, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_n, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_src, tint) :: (_dst, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'3, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _n (Tstruct _ist noattr))
    (Etempvar _n (Tstruct _ist noattr)))
  (Ssequence
    (Sset _src (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sset _dst (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Sloop
          (Ssequence
            (Scall (Some _t'2)
              (Evar _isteqi (Tfunction
                              ((Tstruct _ist noattr) ::
                               (Tstruct _ist noattr) :: nil) tint cc_default))
              ((Efield
                 (Ederef
                   (Ebinop Oadd
                     (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                     (Etempvar _src tint) (tptr (Tstruct _http_hdr noattr)))
                   (Tstruct _http_hdr noattr)) _n (Tstruct _ist noattr)) ::
               (Evar _n (Tstruct _ist noattr)) :: nil))
            (Sifthenelse (Eunop Onotbool (Etempvar _t'2 tint) tint)
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _src tint)
                               (Etempvar _dst tint) tint)
                  (Sassign
                    (Ederef
                      (Ebinop Oadd
                        (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                        (Etempvar _dst tint)
                        (tptr (Tstruct _http_hdr noattr)))
                      (Tstruct _http_hdr noattr))
                    (Ederef
                      (Ebinop Oadd
                        (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                        (Etempvar _src tint)
                        (tptr (Tstruct _http_hdr noattr)))
                      (Tstruct _http_hdr noattr)))
                  Sskip)
                (Sset _dst
                  (Ebinop Oadd (Etempvar _dst tint)
                    (Econst_int (Int.repr 1) tint) tint)))
              Sskip))
          (Ssequence
            (Ssequence
              (Sset _t'1 (Etempvar _src tint))
              (Sset _src
                (Ebinop Oadd (Etempvar _t'1 tint)
                  (Econst_int (Int.repr 1) tint) tint)))
            (Ssequence
              (Sset _t'3
                (Efield
                  (Efield
                    (Ederef
                      (Ebinop Oadd
                        (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                        (Etempvar _t'1 tint)
                        (tptr (Tstruct _http_hdr noattr)))
                      (Tstruct _http_hdr noattr)) _n (Tstruct _ist noattr))
                  _len tulong))
              (Sifthenelse (Etempvar _t'3 tulong) Sskip Sbreak))))
        (Sreturn (Some (Etempvar _dst tint)))))))
|}.

Definition f_http_uri_parser_init := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _http_uri_parser noattr))) ::
                (_uri, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_uri, (Tstruct _ist noattr)) ::
              (_parser, (Tstruct _http_uri_parser noattr)) :: nil);
  fn_temps := ((_t'2, tulong) :: (_t'1, (tptr tschar)) :: (_t'3, tschar) ::
               nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _uri (Tstruct _ist noattr))
    (Etempvar _uri (Tstruct _ist noattr)))
  (Ssequence
    (Sassign
      (Efield (Evar _parser (Tstruct _http_uri_parser noattr)) _uri
        (Tstruct _ist noattr)) (Evar _uri (Tstruct _ist noattr)))
    (Ssequence
      (Sassign
        (Efield (Evar _parser (Tstruct _http_uri_parser noattr)) _state tint)
        (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Sassign
          (Efield (Evar _parser (Tstruct _http_uri_parser noattr)) _format
            tint) (Econst_int (Int.repr 0) tint))
        (Ssequence
          (Ssequence
            (Scall (Some _t'2)
              (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil) tulong
                              cc_default))
              ((Efield (Evar _parser (Tstruct _http_uri_parser noattr)) _uri
                 (Tstruct _ist noattr)) :: nil))
            (Sifthenelse (Eunop Onotbool (Etempvar _t'2 tulong) tint)
              (Sassign
                (Efield (Evar _parser (Tstruct _http_uri_parser noattr))
                  _format tint) (Econst_int (Int.repr 0) tint))
              (Ssequence
                (Scall (Some _t'1)
                  (Evar _istptr (Tfunction ((Tstruct _ist noattr) :: nil)
                                  (tptr tschar) cc_default))
                  ((Efield (Evar _parser (Tstruct _http_uri_parser noattr))
                     _uri (Tstruct _ist noattr)) :: nil))
                (Ssequence
                  (Sset _t'3 (Ederef (Etempvar _t'1 (tptr tschar)) tschar))
                  (Sswitch (Etempvar _t'3 tschar)
                    (LScons (Some 42)
                      (Ssequence
                        (Sassign
                          (Efield
                            (Evar _parser (Tstruct _http_uri_parser noattr))
                            _format tint) (Econst_int (Int.repr 1) tint))
                        Sbreak)
                      (LScons (Some 47)
                        (Ssequence
                          (Sassign
                            (Efield
                              (Evar _parser (Tstruct _http_uri_parser noattr))
                              _format tint) (Econst_int (Int.repr 2) tint))
                          Sbreak)
                        (LScons None
                          (Ssequence
                            (Sassign
                              (Efield
                                (Evar _parser (Tstruct _http_uri_parser noattr))
                                _format tint) (Econst_int (Int.repr 3) tint))
                            Sbreak)
                          LSnil))))))))
          (Ssequence
            (Sassign
              (Ederef
                (Etempvar __res (tptr (Tstruct _http_uri_parser noattr)))
                (Tstruct _http_uri_parser noattr))
              (Evar _parser (Tstruct _http_uri_parser noattr)))
            (Sreturn None)))))))
|}.

Definition f_http_authority_has_forbidden_char := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_ist__1, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_ofs, tulong) :: (_len, tulong) :: (_p, (tptr tschar)) ::
               (_brackets, tint) :: (_c, tuchar) :: (_t'14, tint) ::
               (_t'13, tint) :: (_t'12, tint) :: (_t'11, tint) ::
               (_t'10, tint) :: (_t'9, tint) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, (tptr tschar)) ::
               (_t'1, tulong) :: (_t'16, tschar) :: (_t'15, tschar) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _ist__1 (Tstruct _ist noattr))
    (Etempvar _ist__1 (Tstruct _ist noattr)))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil) tulong
                        cc_default))
        ((Evar _ist__1 (Tstruct _ist noattr)) :: nil))
      (Sset _len (Etempvar _t'1 tulong)))
    (Ssequence
      (Ssequence
        (Scall (Some _t'2)
          (Evar _istptr (Tfunction ((Tstruct _ist noattr) :: nil)
                          (tptr tschar) cc_default))
          ((Evar _ist__1 (Tstruct _ist noattr)) :: nil))
        (Sset _p (Etempvar _t'2 (tptr tschar))))
      (Ssequence
        (Sset _brackets (Econst_int (Int.repr 0) tint))
        (Ssequence
          (Ssequence
            (Sset _ofs (Ecast (Econst_int (Int.repr 0) tint) tulong))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _ofs tulong)
                               (Etempvar _len tulong) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Ssequence
                    (Sset _t'16
                      (Ederef
                        (Ebinop Oadd (Etempvar _p (tptr tschar))
                          (Etempvar _ofs tulong) (tptr tschar)) tschar))
                    (Sset _c (Ecast (Etempvar _t'16 tschar) tuchar)))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sifthenelse (Ebinop Olt
                                                     (Etempvar _c tuchar)
                                                     (Econst_int (Int.repr 33) tint)
                                                     tint)
                                        (Sset _t'5
                                          (Econst_int (Int.repr 1) tint))
                                        (Sset _t'5
                                          (Ecast
                                            (Ebinop Ogt (Etempvar _c tuchar)
                                              (Econst_int (Int.repr 126) tint)
                                              tint) tbool)))
                                      (Sifthenelse (Etempvar _t'5 tint)
                                        (Sset _t'6
                                          (Econst_int (Int.repr 1) tint))
                                        (Sset _t'6
                                          (Ecast
                                            (Ebinop Oeq (Etempvar _c tuchar)
                                              (Econst_int (Int.repr 44) tint)
                                              tint) tbool))))
                                    (Sifthenelse (Etempvar _t'6 tint)
                                      (Sset _t'7
                                        (Econst_int (Int.repr 1) tint))
                                      (Sset _t'7
                                        (Ecast
                                          (Ebinop Oeq (Etempvar _c tuchar)
                                            (Econst_int (Int.repr 35) tint)
                                            tint) tbool))))
                                  (Sifthenelse (Etempvar _t'7 tint)
                                    (Sset _t'8
                                      (Econst_int (Int.repr 1) tint))
                                    (Sset _t'8
                                      (Ecast
                                        (Ebinop Oeq (Etempvar _c tuchar)
                                          (Econst_int (Int.repr 47) tint)
                                          tint) tbool))))
                                (Sifthenelse (Etempvar _t'8 tint)
                                  (Sset _t'9 (Econst_int (Int.repr 1) tint))
                                  (Sset _t'9
                                    (Ecast
                                      (Ebinop Oeq (Etempvar _c tuchar)
                                        (Econst_int (Int.repr 37) tint) tint)
                                      tbool))))
                              (Sifthenelse (Etempvar _t'9 tint)
                                (Sset _t'10 (Econst_int (Int.repr 1) tint))
                                (Sset _t'10
                                  (Ecast
                                    (Ebinop Oeq (Etempvar _c tuchar)
                                      (Econst_int (Int.repr 63) tint) tint)
                                    tbool))))
                            (Sifthenelse (Etempvar _t'10 tint)
                              (Sset _t'11 (Econst_int (Int.repr 1) tint))
                              (Sset _t'11
                                (Ecast
                                  (Ebinop Oeq (Etempvar _c tuchar)
                                    (Econst_int (Int.repr 64) tint) tint)
                                  tbool))))
                          (Sifthenelse (Etempvar _t'11 tint)
                            (Sset _t'12 (Econst_int (Int.repr 1) tint))
                            (Sset _t'12
                              (Ecast
                                (Ebinop Oeq (Etempvar _c tuchar)
                                  (Econst_int (Int.repr 91) tint) tint)
                                tbool))))
                        (Sifthenelse (Etempvar _t'12 tint)
                          (Sset _t'13 (Econst_int (Int.repr 1) tint))
                          (Sset _t'13
                            (Ecast
                              (Ebinop Oeq (Etempvar _c tuchar)
                                (Econst_int (Int.repr 92) tint) tint) tbool))))
                      (Sifthenelse (Etempvar _t'13 tint)
                        (Sset _t'14 (Econst_int (Int.repr 1) tint))
                        (Sset _t'14
                          (Ecast
                            (Ebinop Oeq (Etempvar _c tuchar)
                              (Econst_int (Int.repr 93) tint) tint) tbool))))
                    (Sifthenelse (Etempvar _t'14 tint)
                      (Ssequence
                        (Ssequence
                          (Sifthenelse (Ebinop Oeq (Etempvar _c tuchar)
                                         (Econst_int (Int.repr 91) tint)
                                         tint)
                            (Sset _t'3
                              (Ecast
                                (Ebinop Oeq (Etempvar _ofs tulong)
                                  (Econst_int (Int.repr 0) tint) tint) tbool))
                            (Sset _t'3 (Econst_int (Int.repr 0) tint)))
                          (Sifthenelse (Etempvar _t'3 tint)
                            (Sset _t'4 (Econst_int (Int.repr 1) tint))
                            (Sifthenelse (Ebinop Oeq (Etempvar _c tuchar)
                                           (Econst_int (Int.repr 93) tint)
                                           tint)
                              (Sifthenelse (Ebinop Oeq (Etempvar _ofs tulong)
                                             (Ebinop Osub
                                               (Etempvar _len tulong)
                                               (Econst_int (Int.repr 1) tint)
                                               tulong) tint)
                                (Ssequence
                                  (Sset _t'4
                                    (Ecast (Econst_int (Int.repr 1) tint)
                                      tbool))
                                  (Sset _t'4
                                    (Ecast (Etempvar _t'4 tint) tbool)))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'15
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _p (tptr tschar))
                                            (Ebinop Oadd
                                              (Etempvar _ofs tulong)
                                              (Econst_int (Int.repr 1) tint)
                                              tulong) (tptr tschar)) tschar))
                                      (Sset _t'4
                                        (Ecast
                                          (Ebinop Oeq (Etempvar _t'15 tschar)
                                            (Econst_int (Int.repr 58) tint)
                                            tint) tbool)))
                                    (Sset _t'4
                                      (Ecast (Etempvar _t'4 tint) tbool)))
                                  (Sset _t'4
                                    (Ecast (Etempvar _t'4 tint) tbool))))
                              (Sset _t'4
                                (Ecast (Econst_int (Int.repr 0) tint) tbool)))))
                        (Sifthenelse (Etempvar _t'4 tint)
                          (Sset _brackets
                            (Ebinop Oxor (Etempvar _brackets tint)
                              (Econst_int (Int.repr 1) tint) tint))
                          (Sreturn (Some (Econst_int (Int.repr 1) tint)))))
                      Sskip))))
              (Sset _ofs
                (Ebinop Oadd (Etempvar _ofs tulong)
                  (Econst_int (Int.repr 1) tint) tulong))))
          (Sreturn (Some (Etempvar _brackets tint))))))))
|}.

Definition f_find_http_meth := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_str, (tptr tschar)) :: (_len, tint) :: nil);
  fn_vars := ((_m, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'8, tint) :: (_t'7, tint) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall None
      (Evar _ist2 (Tfunction
                    ((tptr (Tstruct _ist noattr)) :: (tptr tvoid) ::
                     tulong :: nil) tvoid
                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
      ((Eaddrof (Evar __res (Tstruct _ist noattr))
         (tptr (Tstruct _ist noattr))) :: (Etempvar _str (tptr tschar)) ::
       (Etempvar _len tint) :: nil))
    (Sassign (Evar _m (Tstruct _ist noattr))
      (Evar __res (Tstruct _ist noattr))))
  (Ssequence
    (Scall (Some _t'8)
      (Evar _isteq (Tfunction
                     ((Tstruct _ist noattr) :: (Tstruct _ist noattr) :: nil)
                     tint cc_default))
      ((Evar _m (Tstruct _ist noattr)) ::
       (Ederef
         (Ebinop Oadd
           (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
           (Econst_int (Int.repr 1) tint) (tptr (Tstruct _ist noattr)))
         (Tstruct _ist noattr)) :: nil))
    (Sifthenelse (Etempvar _t'8 tint)
      (Sreturn (Some (Econst_int (Int.repr 1) tint)))
      (Ssequence
        (Scall (Some _t'7)
          (Evar _isteq (Tfunction
                         ((Tstruct _ist noattr) :: (Tstruct _ist noattr) ::
                          nil) tint cc_default))
          ((Evar _m (Tstruct _ist noattr)) ::
           (Ederef
             (Ebinop Oadd
               (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
               (Econst_int (Int.repr 4) tint) (tptr (Tstruct _ist noattr)))
             (Tstruct _ist noattr)) :: nil))
        (Sifthenelse (Etempvar _t'7 tint)
          (Sreturn (Some (Econst_int (Int.repr 4) tint)))
          (Ssequence
            (Scall (Some _t'6)
              (Evar _isteq (Tfunction
                             ((Tstruct _ist noattr) ::
                              (Tstruct _ist noattr) :: nil) tint cc_default))
              ((Evar _m (Tstruct _ist noattr)) ::
               (Ederef
                 (Ebinop Oadd
                   (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
                   (Econst_int (Int.repr 2) tint)
                   (tptr (Tstruct _ist noattr))) (Tstruct _ist noattr)) ::
               nil))
            (Sifthenelse (Etempvar _t'6 tint)
              (Sreturn (Some (Econst_int (Int.repr 2) tint)))
              (Ssequence
                (Scall (Some _t'5)
                  (Evar _isteq (Tfunction
                                 ((Tstruct _ist noattr) ::
                                  (Tstruct _ist noattr) :: nil) tint
                                 cc_default))
                  ((Evar _m (Tstruct _ist noattr)) ::
                   (Ederef
                     (Ebinop Oadd
                       (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
                       (Econst_int (Int.repr 3) tint)
                       (tptr (Tstruct _ist noattr))) (Tstruct _ist noattr)) ::
                   nil))
                (Sifthenelse (Etempvar _t'5 tint)
                  (Sreturn (Some (Econst_int (Int.repr 3) tint)))
                  (Ssequence
                    (Scall (Some _t'4)
                      (Evar _isteq (Tfunction
                                     ((Tstruct _ist noattr) ::
                                      (Tstruct _ist noattr) :: nil) tint
                                     cc_default))
                      ((Evar _m (Tstruct _ist noattr)) ::
                       (Ederef
                         (Ebinop Oadd
                           (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
                           (Econst_int (Int.repr 6) tint)
                           (tptr (Tstruct _ist noattr)))
                         (Tstruct _ist noattr)) :: nil))
                    (Sifthenelse (Etempvar _t'4 tint)
                      (Sreturn (Some (Econst_int (Int.repr 6) tint)))
                      (Ssequence
                        (Scall (Some _t'3)
                          (Evar _isteq (Tfunction
                                         ((Tstruct _ist noattr) ::
                                          (Tstruct _ist noattr) :: nil) tint
                                         cc_default))
                          ((Evar _m (Tstruct _ist noattr)) ::
                           (Ederef
                             (Ebinop Oadd
                               (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
                               (Econst_int (Int.repr 5) tint)
                               (tptr (Tstruct _ist noattr)))
                             (Tstruct _ist noattr)) :: nil))
                        (Sifthenelse (Etempvar _t'3 tint)
                          (Sreturn (Some (Econst_int (Int.repr 5) tint)))
                          (Ssequence
                            (Scall (Some _t'2)
                              (Evar _isteq (Tfunction
                                             ((Tstruct _ist noattr) ::
                                              (Tstruct _ist noattr) :: nil)
                                             tint cc_default))
                              ((Evar _m (Tstruct _ist noattr)) ::
                               (Ederef
                                 (Ebinop Oadd
                                   (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
                                   (Econst_int (Int.repr 7) tint)
                                   (tptr (Tstruct _ist noattr)))
                                 (Tstruct _ist noattr)) :: nil))
                            (Sifthenelse (Etempvar _t'2 tint)
                              (Sreturn (Some (Econst_int (Int.repr 7) tint)))
                              (Ssequence
                                (Scall (Some _t'1)
                                  (Evar _isteq (Tfunction
                                                 ((Tstruct _ist noattr) ::
                                                  (Tstruct _ist noattr) ::
                                                  nil) tint cc_default))
                                  ((Evar _m (Tstruct _ist noattr)) ::
                                   (Ederef
                                     (Ebinop Oadd
                                       (Evar _http_known_methods (tarray (Tstruct _ist noattr) 8))
                                       (Econst_int (Int.repr 0) tint)
                                       (tptr (Tstruct _ist noattr)))
                                     (Tstruct _ist noattr)) :: nil))
                                (Sifthenelse (Etempvar _t'1 tint)
                                  (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                  (Sreturn (Some (Econst_int (Int.repr 8) tint))))))))))))))))))))
|}.

Definition f_http_get_host_port := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_host, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_host, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) ::
              (__res__4, (Tstruct _ist noattr)) ::
              (__res__5, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_start, (tptr tschar)) :: (_end, (tptr tschar)) ::
               (_ptr, (tptr tschar)) :: (_t'5, tint) ::
               (_t'4, (tptr tschar)) :: (_t'3, tint) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr tschar)) ::
               (_t'7, tschar) :: (_t'6, tschar) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _host (Tstruct _ist noattr))
    (Etempvar _host (Tstruct _ist noattr)))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _istptr (Tfunction ((Tstruct _ist noattr) :: nil) (tptr tschar)
                        cc_default))
        ((Evar _host (Tstruct _ist noattr)) :: nil))
      (Sset _start (Etempvar _t'1 (tptr tschar))))
    (Ssequence
      (Ssequence
        (Scall (Some _t'2)
          (Evar _istend (Tfunction ((Tstruct _ist noattr) :: nil)
                          (tptr tschar) cc_default))
          ((Evar _host (Tstruct _ist noattr)) :: nil))
        (Sset _end (Etempvar _t'2 (tptr tschar))))
      (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar _start (tptr tschar))
                       (Etempvar _end (tptr tschar)) tint)
          (Ssequence
            (Ssequence
              (Scall None
                (Evar _ist2 (Tfunction
                              ((tptr (Tstruct _ist noattr)) ::
                               (tptr tvoid) :: tulong :: nil) tvoid
                              {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                ((Eaddrof (Evar __res__5 (Tstruct _ist noattr))
                   (tptr (Tstruct _ist noattr))) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Econst_int (Int.repr 0) tint) :: nil))
              (Sassign
                (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                  (Tstruct _ist noattr))
                (Evar __res__5 (Tstruct _ist noattr))))
            (Sreturn None))
          Sskip)
        (Ssequence
          (Ssequence
            (Sset _ptr (Etempvar _end (tptr tschar)))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Ogt (Etempvar _ptr (tptr tschar))
                               (Etempvar _start (tptr tschar)) tint)
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'4
                          (Ecast
                            (Ebinop Osub (Etempvar _ptr (tptr tschar))
                              (Econst_int (Int.repr 1) tint) (tptr tschar))
                            (tptr tschar)))
                        (Sset _ptr (Etempvar _t'4 (tptr tschar))))
                      (Ssequence
                        (Sset _t'7
                          (Ederef (Etempvar _t'4 (tptr tschar)) tschar))
                        (Scall (Some _t'5)
                          (Evar _isdigit (Tfunction (tint :: nil) tint
                                           cc_default))
                          ((Ecast (Etempvar _t'7 tschar) tuchar) :: nil))))
                    (Sset _t'3 (Ecast (Etempvar _t'5 tint) tbool)))
                  (Sset _t'3 (Econst_int (Int.repr 0) tint)))
                (Sifthenelse (Etempvar _t'3 tint) Sskip Sbreak))
              Sskip))
          (Ssequence
            (Ssequence
              (Sset _t'6 (Ederef (Etempvar _ptr (tptr tschar)) tschar))
              (Sifthenelse (Ebinop One (Etempvar _t'6 tschar)
                             (Econst_int (Int.repr 58) tint) tint)
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _ist2 (Tfunction
                                    ((tptr (Tstruct _ist noattr)) ::
                                     (tptr tvoid) :: tulong :: nil) tvoid
                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__4 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Econst_int (Int.repr 0) tint) :: nil))
                    (Sassign
                      (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr))
                      (Evar __res__4 (Tstruct _ist noattr))))
                  (Sreturn None))
                Sskip))
            (Ssequence
              (Sifthenelse (Ebinop Oeq
                             (Ebinop Oadd (Etempvar _ptr (tptr tschar))
                               (Econst_int (Int.repr 1) tint) (tptr tschar))
                             (Etempvar _end (tptr tschar)) tint)
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _isttrim (Tfunction
                                       ((tptr (Tstruct _ist noattr)) ::
                                        (Tstruct _ist noattr) :: tulong ::
                                        nil) tvoid
                                       {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__3 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Evar _host (Tstruct _ist noattr)) ::
                       (Econst_int (Int.repr 0) tint) :: nil))
                    (Sassign
                      (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr))
                      (Evar __res__3 (Tstruct _ist noattr))))
                  (Sreturn None))
                Sskip)
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _ist2 (Tfunction
                                    ((tptr (Tstruct _ist noattr)) ::
                                     (tptr tvoid) :: tulong :: nil) tvoid
                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__1 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Etempvar _ptr (tptr tschar)) ::
                       (Ebinop Osub (Etempvar _end (tptr tschar))
                         (Etempvar _ptr (tptr tschar)) tlong) :: nil))
                    (Scall None
                      (Evar _istnext (Tfunction
                                       ((tptr (Tstruct _ist noattr)) ::
                                        (Tstruct _ist noattr) :: nil) tvoid
                                       {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Evar __res__1 (Tstruct _ist noattr)) :: nil)))
                  (Sassign
                    (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                      (Tstruct _ist noattr))
                    (Evar __res__2 (Tstruct _ist noattr))))
                (Sreturn None)))))))))
|}.

Definition f_http_is_default_port := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_schm, (Tstruct _ist noattr)) ::
                (_port, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_schm, (Tstruct _ist noattr)) ::
              (_port, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) ::
              (__res__4, (Tstruct _ist noattr)) ::
              (__res__5, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'11, tint) :: (_t'10, tint) :: (_t'9, tint) ::
               (_t'8, tint) :: (_t'7, tint) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _schm (Tstruct _ist noattr))
    (Etempvar _schm (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _port (Tstruct _ist noattr))
      (Etempvar _port (Tstruct _ist noattr)))
    (Ssequence
      (Ssequence
        (Scall (Some _t'1)
          (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil) tulong
                          cc_default))
          ((Evar _port (Tstruct _ist noattr)) :: nil))
        (Sifthenelse (Eunop Onotbool (Etempvar _t'1 tulong) tint)
          (Sreturn (Some (Econst_int (Int.repr 1) tint)))
          Sskip))
      (Ssequence
        (Scall (Some _t'11)
          (Evar _isttest (Tfunction ((Tstruct _ist noattr) :: nil) tint
                           cc_default))
          ((Evar _schm (Tstruct _ist noattr)) :: nil))
        (Sifthenelse (Eunop Onotbool (Etempvar _t'11 tint) tint)
          (Ssequence
            (Ssequence
              (Ssequence
                (Scall None
                  (Evar _ist2 (Tfunction
                                ((tptr (Tstruct _ist noattr)) ::
                                 (tptr tvoid) :: tulong :: nil) tvoid
                                {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                  ((Eaddrof (Evar __res__5 (Tstruct _ist noattr))
                     (tptr (Tstruct _ist noattr))) ::
                   (Evar ___stringlit_12 (tarray tschar 4)) ::
                   (Ebinop Osub (Esizeof (tarray tschar 4) tulong)
                     (Econst_int (Int.repr 1) tint) tulong) :: nil))
                (Scall (Some _t'2)
                  (Evar _isteq (Tfunction
                                 ((Tstruct _ist noattr) ::
                                  (Tstruct _ist noattr) :: nil) tint
                                 cc_default))
                  ((Evar _port (Tstruct _ist noattr)) ::
                   (Evar __res__5 (Tstruct _ist noattr)) :: nil)))
              (Sifthenelse (Etempvar _t'2 tint)
                (Sset _t'3 (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _ist2 (Tfunction
                                    ((tptr (Tstruct _ist noattr)) ::
                                     (tptr tvoid) :: tulong :: nil) tvoid
                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__4 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Evar ___stringlit_10 (tarray tschar 3)) ::
                       (Ebinop Osub (Esizeof (tarray tschar 3) tulong)
                         (Econst_int (Int.repr 1) tint) tulong) :: nil))
                    (Scall (Some _t'4)
                      (Evar _isteq (Tfunction
                                     ((Tstruct _ist noattr) ::
                                      (Tstruct _ist noattr) :: nil) tint
                                     cc_default))
                      ((Evar _port (Tstruct _ist noattr)) ::
                       (Evar __res__4 (Tstruct _ist noattr)) :: nil)))
                  (Sset _t'3 (Ecast (Etempvar _t'4 tint) tbool)))))
            (Sreturn (Some (Etempvar _t'3 tint))))
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Scall None
                    (Evar _ist2 (Tfunction
                                  ((tptr (Tstruct _ist noattr)) ::
                                   (tptr tvoid) :: tulong :: nil) tvoid
                                  {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                    ((Eaddrof (Evar __res__3 (Tstruct _ist noattr))
                       (tptr (Tstruct _ist noattr))) ::
                     (Evar ___stringlit_12 (tarray tschar 4)) ::
                     (Ebinop Osub (Esizeof (tarray tschar 4) tulong)
                       (Econst_int (Int.repr 1) tint) tulong) :: nil))
                  (Scall (Some _t'5)
                    (Evar _isteq (Tfunction
                                   ((Tstruct _ist noattr) ::
                                    (Tstruct _ist noattr) :: nil) tint
                                   cc_default))
                    ((Evar _port (Tstruct _ist noattr)) ::
                     (Evar __res__3 (Tstruct _ist noattr)) :: nil)))
                (Sifthenelse (Etempvar _t'5 tint)
                  (Ssequence
                    (Ssequence
                      (Scall None
                        (Evar _ist2 (Tfunction
                                      ((tptr (Tstruct _ist noattr)) ::
                                       (tptr tvoid) :: tulong :: nil) tvoid
                                      {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                        ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                           (tptr (Tstruct _ist noattr))) ::
                         (Evar ___stringlit_11 (tarray tschar 9)) ::
                         (Ebinop Osub (Esizeof (tarray tschar 9) tulong)
                           (Econst_int (Int.repr 1) tint) tulong) :: nil))
                      (Scall (Some _t'7)
                        (Evar _isteqi (Tfunction
                                        ((Tstruct _ist noattr) ::
                                         (Tstruct _ist noattr) :: nil) tint
                                        cc_default))
                        ((Evar _schm (Tstruct _ist noattr)) ::
                         (Evar __res__2 (Tstruct _ist noattr)) :: nil)))
                    (Sset _t'6 (Ecast (Etempvar _t'7 tint) tbool)))
                  (Sset _t'6 (Econst_int (Int.repr 0) tint))))
              (Sifthenelse (Etempvar _t'6 tint)
                (Sset _t'8 (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _ist2 (Tfunction
                                    ((tptr (Tstruct _ist noattr)) ::
                                     (tptr tvoid) :: tulong :: nil) tvoid
                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__1 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Evar ___stringlit_10 (tarray tschar 3)) ::
                       (Ebinop Osub (Esizeof (tarray tschar 3) tulong)
                         (Econst_int (Int.repr 1) tint) tulong) :: nil))
                    (Scall (Some _t'9)
                      (Evar _isteq (Tfunction
                                     ((Tstruct _ist noattr) ::
                                      (Tstruct _ist noattr) :: nil) tint
                                     cc_default))
                      ((Evar _port (Tstruct _ist noattr)) ::
                       (Evar __res__1 (Tstruct _ist noattr)) :: nil)))
                  (Sifthenelse (Etempvar _t'9 tint)
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Scall None
                            (Evar _ist2 (Tfunction
                                          ((tptr (Tstruct _ist noattr)) ::
                                           (tptr tvoid) :: tulong :: nil)
                                          tvoid
                                          {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                            ((Eaddrof (Evar __res (Tstruct _ist noattr))
                               (tptr (Tstruct _ist noattr))) ::
                             (Evar ___stringlit_9 (tarray tschar 8)) ::
                             (Ebinop Osub (Esizeof (tarray tschar 8) tulong)
                               (Econst_int (Int.repr 1) tint) tulong) :: nil))
                          (Scall (Some _t'10)
                            (Evar _isteqi (Tfunction
                                            ((Tstruct _ist noattr) ::
                                             (Tstruct _ist noattr) :: nil)
                                            tint cc_default))
                            ((Evar _schm (Tstruct _ist noattr)) ::
                             (Evar __res (Tstruct _ist noattr)) :: nil)))
                        (Sset _t'8 (Ecast (Etempvar _t'10 tint) tbool)))
                      (Sset _t'8 (Ecast (Etempvar _t'8 tint) tbool)))
                    (Sset _t'8 (Ecast (Econst_int (Int.repr 0) tint) tbool))))))
            (Sreturn (Some (Etempvar _t'8 tint)))))))))
|}.

Definition f_http_parse_scheme := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_parser, (tptr (Tstruct _http_uri_parser noattr))) :: nil);
  fn_vars := ((__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_ptr, (tptr tschar)) :: (_start, (tptr tschar)) ::
               (_end, (tptr tschar)) :: (_t'14, tint) ::
               (_t'13, (tptr tschar)) :: (_t'12, tint) ::
               (_t'11, (tptr tschar)) :: (_t'10, tint) ::
               (_t'9, (tptr tschar)) :: (_t'8, tint) :: (_t'7, tint) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, (tptr tschar)) :: (_t'2, (tptr tschar)) ::
               (_t'1, (tptr tschar)) :: (_t'24, tint) :: (_t'23, tint) ::
               (_t'22, tschar) :: (_t'21, tschar) :: (_t'20, tschar) ::
               (_t'19, tschar) :: (_t'18, tschar) :: (_t'17, tschar) ::
               (_t'16, tschar) :: (_t'15, tschar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'24
      (Efield
        (Ederef (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
          (Tstruct _http_uri_parser noattr)) _state tint))
    (Sifthenelse (Ebinop Oge (Etempvar _t'24 tint)
                   (Econst_int (Int.repr 1) tint) tint)
      (Sgoto _not_found)
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'23
        (Efield
          (Ederef (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
            (Tstruct _http_uri_parser noattr)) _format tint))
      (Sifthenelse (Ebinop One (Etempvar _t'23 tint)
                     (Econst_int (Int.repr 3) tint) tint)
        (Sgoto _not_found)
        Sskip))
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _istptr (Tfunction ((Tstruct _ist noattr) :: nil)
                              (tptr tschar) cc_default))
              ((Efield
                 (Ederef
                   (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                   (Tstruct _http_uri_parser noattr)) _uri
                 (Tstruct _ist noattr)) :: nil))
            (Sset _t'2 (Ecast (Etempvar _t'1 (tptr tschar)) (tptr tschar))))
          (Sset _start (Etempvar _t'2 (tptr tschar))))
        (Sset _ptr (Etempvar _t'2 (tptr tschar))))
      (Ssequence
        (Ssequence
          (Scall (Some _t'3)
            (Evar _istend (Tfunction ((Tstruct _ist noattr) :: nil)
                            (tptr tschar) cc_default))
            ((Efield
               (Ederef
                 (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                 (Tstruct _http_uri_parser noattr)) _uri
               (Tstruct _ist noattr)) :: nil))
          (Sset _end (Etempvar _t'3 (tptr tschar))))
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'22 (Ederef (Etempvar _ptr (tptr tschar)) tschar))
              (Scall (Some _t'14)
                (Evar _isalpha (Tfunction (tint :: nil) tint cc_default))
                ((Ecast (Etempvar _t'22 tschar) tuchar) :: nil)))
            (Sifthenelse (Etempvar _t'14 tint)
              (Ssequence
                (Sset _ptr
                  (Ebinop Oadd (Etempvar _ptr (tptr tschar))
                    (Econst_int (Int.repr 1) tint) (tptr tschar)))
                (Ssequence
                  (Sloop
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Ebinop Olt
                                       (Etempvar _ptr (tptr tschar))
                                       (Etempvar _end (tptr tschar)) tint)
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'21
                                    (Ederef (Etempvar _ptr (tptr tschar))
                                      tschar))
                                  (Scall (Some _t'5)
                                    (Evar _isalnum (Tfunction (tint :: nil)
                                                     tint cc_default))
                                    ((Ecast (Etempvar _t'21 tschar) tuchar) ::
                                     nil)))
                                (Sifthenelse (Etempvar _t'5 tint)
                                  (Sset _t'6 (Econst_int (Int.repr 1) tint))
                                  (Ssequence
                                    (Sset _t'20
                                      (Ederef (Etempvar _ptr (tptr tschar))
                                        tschar))
                                    (Sset _t'6
                                      (Ecast
                                        (Ebinop Oeq (Etempvar _t'20 tschar)
                                          (Econst_int (Int.repr 43) tint)
                                          tint) tbool)))))
                              (Sifthenelse (Etempvar _t'6 tint)
                                (Sset _t'7 (Econst_int (Int.repr 1) tint))
                                (Ssequence
                                  (Sset _t'19
                                    (Ederef (Etempvar _ptr (tptr tschar))
                                      tschar))
                                  (Sset _t'7
                                    (Ecast
                                      (Ebinop Oeq (Etempvar _t'19 tschar)
                                        (Econst_int (Int.repr 45) tint) tint)
                                      tbool)))))
                            (Sifthenelse (Etempvar _t'7 tint)
                              (Sset _t'4
                                (Ecast (Econst_int (Int.repr 1) tint) tbool))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'18
                                    (Ederef (Etempvar _ptr (tptr tschar))
                                      tschar))
                                  (Sset _t'4
                                    (Ecast
                                      (Ebinop Oeq (Etempvar _t'18 tschar)
                                        (Econst_int (Int.repr 46) tint) tint)
                                      tbool)))
                                (Sset _t'4
                                  (Ecast (Etempvar _t'4 tint) tbool)))))
                          (Sset _t'4 (Econst_int (Int.repr 0) tint)))
                        (Sifthenelse (Etempvar _t'4 tint) Sskip Sbreak))
                      (Sset _ptr
                        (Ebinop Oadd (Etempvar _ptr (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar))))
                    Sskip)
                  (Ssequence
                    (Ssequence
                      (Sifthenelse (Ebinop Oeq (Etempvar _ptr (tptr tschar))
                                     (Etempvar _end (tptr tschar)) tint)
                        (Sset _t'8 (Econst_int (Int.repr 1) tint))
                        (Ssequence
                          (Ssequence
                            (Sset _t'9 (Etempvar _ptr (tptr tschar)))
                            (Sset _ptr
                              (Ebinop Oadd (Etempvar _t'9 (tptr tschar))
                                (Econst_int (Int.repr 1) tint) (tptr tschar))))
                          (Ssequence
                            (Sset _t'17
                              (Ederef (Etempvar _t'9 (tptr tschar)) tschar))
                            (Sset _t'8
                              (Ecast
                                (Ebinop One (Etempvar _t'17 tschar)
                                  (Econst_int (Int.repr 58) tint) tint)
                                tbool)))))
                      (Sifthenelse (Etempvar _t'8 tint)
                        (Sgoto _not_found)
                        Sskip))
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Ebinop Oeq
                                       (Etempvar _ptr (tptr tschar))
                                       (Etempvar _end (tptr tschar)) tint)
                          (Sset _t'10 (Econst_int (Int.repr 1) tint))
                          (Ssequence
                            (Ssequence
                              (Sset _t'11 (Etempvar _ptr (tptr tschar)))
                              (Sset _ptr
                                (Ebinop Oadd (Etempvar _t'11 (tptr tschar))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr tschar))))
                            (Ssequence
                              (Sset _t'16
                                (Ederef (Etempvar _t'11 (tptr tschar))
                                  tschar))
                              (Sset _t'10
                                (Ecast
                                  (Ebinop One (Etempvar _t'16 tschar)
                                    (Econst_int (Int.repr 47) tint) tint)
                                  tbool)))))
                        (Sifthenelse (Etempvar _t'10 tint)
                          (Sgoto _not_found)
                          Sskip))
                      (Ssequence
                        (Sifthenelse (Ebinop Oeq
                                       (Etempvar _ptr (tptr tschar))
                                       (Etempvar _end (tptr tschar)) tint)
                          (Sset _t'12 (Econst_int (Int.repr 1) tint))
                          (Ssequence
                            (Ssequence
                              (Sset _t'13 (Etempvar _ptr (tptr tschar)))
                              (Sset _ptr
                                (Ebinop Oadd (Etempvar _t'13 (tptr tschar))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr tschar))))
                            (Ssequence
                              (Sset _t'15
                                (Ederef (Etempvar _t'13 (tptr tschar))
                                  tschar))
                              (Sset _t'12
                                (Ecast
                                  (Ebinop One (Etempvar _t'15 tschar)
                                    (Econst_int (Int.repr 47) tint) tint)
                                  tbool)))))
                        (Sifthenelse (Etempvar _t'12 tint)
                          (Sgoto _not_found)
                          Sskip))))))
              (Sgoto _not_found)))
          (Ssequence
            (Ssequence
              (Scall None
                (Evar _ist2 (Tfunction
                              ((tptr (Tstruct _ist noattr)) ::
                               (tptr tvoid) :: tulong :: nil) tvoid
                              {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                ((Eaddrof (Evar __res__3 (Tstruct _ist noattr))
                   (tptr (Tstruct _ist noattr))) ::
                 (Etempvar _ptr (tptr tschar)) ::
                 (Ebinop Osub (Etempvar _end (tptr tschar))
                   (Etempvar _ptr (tptr tschar)) tlong) :: nil))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                    (Tstruct _http_uri_parser noattr)) _uri
                  (Tstruct _ist noattr))
                (Evar __res__3 (Tstruct _ist noattr))))
            (Ssequence
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                    (Tstruct _http_uri_parser noattr)) _state tint)
                (Econst_int (Int.repr 1) tint))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _ist2 (Tfunction
                                    ((tptr (Tstruct _ist noattr)) ::
                                     (tptr tvoid) :: tulong :: nil) tvoid
                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Etempvar _start (tptr tschar)) ::
                       (Ebinop Osub (Etempvar _ptr (tptr tschar))
                         (Etempvar _start (tptr tschar)) tlong) :: nil))
                    (Sassign
                      (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr))
                      (Evar __res__2 (Tstruct _ist noattr))))
                  (Sreturn None))
                (Ssequence
                  (Slabel _not_found
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                          (Tstruct _http_uri_parser noattr)) _state tint)
                      (Econst_int (Int.repr 1) tint)))
                  (Ssequence
                    (Ssequence
                      (Scall None
                        (Evar _ist2 (Tfunction
                                      ((tptr (Tstruct _ist noattr)) ::
                                       (tptr tvoid) :: tulong :: nil) tvoid
                                      {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                        ((Eaddrof (Evar __res__1 (Tstruct _ist noattr))
                           (tptr (Tstruct _ist noattr))) ::
                         (Econst_int (Int.repr 0) tint) ::
                         (Econst_int (Int.repr 0) tint) :: nil))
                      (Sassign
                        (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                          (Tstruct _ist noattr))
                        (Evar __res__1 (Tstruct _ist noattr))))
                    (Sreturn None)))))))))))
|}.

Definition f_http_parse_authority := {|
  fn_return := tvoid;
  fn_callconv := {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|};
  fn_params := ((__res, (tptr (Tstruct _ist noattr))) ::
                (_parser, (tptr (Tstruct _http_uri_parser noattr))) ::
                (_no_userinfo, tint) :: nil);
  fn_vars := ((__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) ::
              (__res__4, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_ptr, (tptr tschar)) :: (_start, (tptr tschar)) ::
               (_end, (tptr tschar)) :: (_t'8, tint) ::
               (_t'7, (tptr tschar)) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, (tptr tschar)) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr tschar)) ::
               (_t'15, tint) :: (_t'14, tint) :: (_t'13, tint) ::
               (_t'12, tschar) :: (_t'11, tschar) :: (_t'10, tschar) ::
               (_t'9, tschar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'15
      (Efield
        (Ederef (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
          (Tstruct _http_uri_parser noattr)) _state tint))
    (Sifthenelse (Ebinop Oge (Etempvar _t'15 tint)
                   (Econst_int (Int.repr 2) tint) tint)
      (Sgoto _not_found)
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'14
        (Efield
          (Ederef (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
            (Tstruct _http_uri_parser noattr)) _format tint))
      (Sifthenelse (Ebinop One (Etempvar _t'14 tint)
                     (Econst_int (Int.repr 3) tint) tint)
        (Sgoto _not_found)
        Sskip))
    (Ssequence
      (Ssequence
        (Sset _t'13
          (Efield
            (Ederef
              (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
              (Tstruct _http_uri_parser noattr)) _state tint))
        (Sifthenelse (Ebinop Olt (Etempvar _t'13 tint)
                       (Econst_int (Int.repr 1) tint) tint)
          (Scall None
            (Evar _http_parse_scheme (Tfunction
                                       ((tptr (Tstruct _ist noattr)) ::
                                        (tptr (Tstruct _http_uri_parser noattr)) ::
                                        nil) tvoid
                                       {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
            ((Eaddrof (Evar __res__4 (Tstruct _ist noattr))
               (tptr (Tstruct _ist noattr))) ::
             (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr))) ::
             nil))
          Sskip))
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Scall (Some _t'1)
                (Evar _istptr (Tfunction ((Tstruct _ist noattr) :: nil)
                                (tptr tschar) cc_default))
                ((Efield
                   (Ederef
                     (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                     (Tstruct _http_uri_parser noattr)) _uri
                   (Tstruct _ist noattr)) :: nil))
              (Sset _t'2 (Ecast (Etempvar _t'1 (tptr tschar)) (tptr tschar))))
            (Sset _start (Etempvar _t'2 (tptr tschar))))
          (Sset _ptr (Etempvar _t'2 (tptr tschar))))
        (Ssequence
          (Ssequence
            (Scall (Some _t'3)
              (Evar _istend (Tfunction ((Tstruct _ist noattr) :: nil)
                              (tptr tschar) cc_default))
              ((Efield
                 (Ederef
                   (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                   (Tstruct _http_uri_parser noattr)) _uri
                 (Tstruct _ist noattr)) :: nil))
            (Sset _end (Etempvar _t'3 (tptr tschar))))
          (Ssequence
            (Sloop
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sifthenelse (Ebinop Olt (Etempvar _ptr (tptr tschar))
                                     (Etempvar _end (tptr tschar)) tint)
                        (Ssequence
                          (Sset _t'12
                            (Ederef (Etempvar _ptr (tptr tschar)) tschar))
                          (Sset _t'4
                            (Ecast
                              (Ebinop One (Etempvar _t'12 tschar)
                                (Econst_int (Int.repr 47) tint) tint) tbool)))
                        (Sset _t'4 (Econst_int (Int.repr 0) tint)))
                      (Sifthenelse (Etempvar _t'4 tint)
                        (Ssequence
                          (Sset _t'11
                            (Ederef (Etempvar _ptr (tptr tschar)) tschar))
                          (Sset _t'5
                            (Ecast
                              (Ebinop One (Etempvar _t'11 tschar)
                                (Econst_int (Int.repr 63) tint) tint) tbool)))
                        (Sset _t'5 (Econst_int (Int.repr 0) tint))))
                    (Sifthenelse (Etempvar _t'5 tint)
                      (Ssequence
                        (Sset _t'10
                          (Ederef (Etempvar _ptr (tptr tschar)) tschar))
                        (Sset _t'6
                          (Ecast
                            (Ebinop One (Etempvar _t'10 tschar)
                              (Econst_int (Int.repr 35) tint) tint) tbool)))
                      (Sset _t'6 (Econst_int (Int.repr 0) tint))))
                  (Sifthenelse (Etempvar _t'6 tint) Sskip Sbreak))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'7 (Etempvar _ptr (tptr tschar)))
                      (Sset _ptr
                        (Ebinop Oadd (Etempvar _t'7 (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar))))
                    (Ssequence
                      (Sset _t'9
                        (Ederef (Etempvar _t'7 (tptr tschar)) tschar))
                      (Sifthenelse (Ebinop Oeq (Etempvar _t'9 tschar)
                                     (Econst_int (Int.repr 64) tint) tint)
                        (Sset _t'8
                          (Ecast (Etempvar _no_userinfo tint) tbool))
                        (Sset _t'8 (Econst_int (Int.repr 0) tint)))))
                  (Sifthenelse (Etempvar _t'8 tint)
                    (Sset _start (Etempvar _ptr (tptr tschar)))
                    Sskip)))
              Sskip)
            (Ssequence
              (Slabel _authority
                (Ssequence
                  (Scall None
                    (Evar _ist2 (Tfunction
                                  ((tptr (Tstruct _ist noattr)) ::
                                   (tptr tvoid) :: tulong :: nil) tvoid
                                  {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                    ((Eaddrof (Evar __res__3 (Tstruct _ist noattr))
                       (tptr (Tstruct _ist noattr))) ::
                     (Etempvar _ptr (tptr tschar)) ::
                     (Ebinop Osub (Etempvar _end (tptr tschar))
                       (Etempvar _ptr (tptr tschar)) tlong) :: nil))
                  (Sassign
                    (Efield
                      (Ederef
                        (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                        (Tstruct _http_uri_parser noattr)) _uri
                      (Tstruct _ist noattr))
                    (Evar __res__3 (Tstruct _ist noattr)))))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                      (Tstruct _http_uri_parser noattr)) _state tint)
                  (Econst_int (Int.repr 2) tint))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Scall None
                        (Evar _ist2 (Tfunction
                                      ((tptr (Tstruct _ist noattr)) ::
                                       (tptr tvoid) :: tulong :: nil) tvoid
                                      {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                        ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                           (tptr (Tstruct _ist noattr))) ::
                         (Etempvar _start (tptr tschar)) ::
                         (Ebinop Osub (Etempvar _ptr (tptr tschar))
                           (Etempvar _start (tptr tschar)) tlong) :: nil))
                      (Sassign
                        (Ederef (Etempvar __res (tptr (Tstruct _ist noattr)))
                          (Tstruct _ist noattr))
                        (Evar __res__2 (Tstruct _ist noattr))))
                    (Sreturn None))
                  (Ssequence
                    (Slabel _not_found
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _parser (tptr (Tstruct _http_uri_parser noattr)))
                            (Tstruct _http_uri_parser noattr)) _state tint)
                        (Econst_int (Int.repr 2) tint)))
                    (Ssequence
                      (Ssequence
                        (Scall None
                          (Evar _ist2 (Tfunction
                                        ((tptr (Tstruct _ist noattr)) ::
                                         (tptr tvoid) :: tulong :: nil) tvoid
                                        {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                          ((Eaddrof (Evar __res__1 (Tstruct _ist noattr))
                             (tptr (Tstruct _ist noattr))) ::
                           (Econst_int (Int.repr 0) tint) ::
                           (Econst_int (Int.repr 0) tint) :: nil))
                        (Sassign
                          (Ederef
                            (Etempvar __res (tptr (Tstruct _ist noattr)))
                            (Tstruct _ist noattr))
                          (Evar __res__1 (Tstruct _ist noattr))))
                      (Sreturn None))))))))))))
|}.

Definition f_http_parse_cont_len_header := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_value, (tptr (Tstruct _ist noattr))) ::
                (_body_len, (tptr tulong)) :: (_not_first, tint) :: nil);
  fn_vars := ((_word, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_e, (tptr tschar)) :: (_n, (tptr tschar)) :: (_cl, tulong) ::
               (_check_prev, tint) :: (_c, tuint) :: (_t'5, (tptr tschar)) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'21, (tptr tschar)) :: (_t'20, tulong) ::
               (_t'19, (tptr tschar)) :: (_t'18, (tptr tschar)) ::
               (_t'17, (tptr tschar)) :: (_t'16, tuchar) ::
               (_t'15, tschar) :: (_t'14, (tptr tschar)) ::
               (_t'13, tschar) :: (_t'12, (tptr tschar)) ::
               (_t'11, (tptr tschar)) :: (_t'10, (tptr tschar)) ::
               (_t'9, tschar) :: (_t'8, tuchar) :: (_t'7, tschar) ::
               (_t'6, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _check_prev (Etempvar _not_first tint))
  (Ssequence
    (Ssequence
      (Sset _t'21
        (Efield
          (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
            (Tstruct _ist noattr)) _ptr (tptr tschar)))
      (Sassign (Efield (Evar _word (Tstruct _ist noattr)) _ptr (tptr tschar))
        (Etempvar _t'21 (tptr tschar))))
    (Ssequence
      (Ssequence
        (Sset _t'19
          (Efield
            (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
              (Tstruct _ist noattr)) _ptr (tptr tschar)))
        (Ssequence
          (Sset _t'20
            (Efield
              (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                (Tstruct _ist noattr)) _len tulong))
          (Sset _e
            (Ebinop Oadd (Etempvar _t'19 (tptr tschar))
              (Etempvar _t'20 tulong) (tptr tschar)))))
      (Ssequence
        (Sloop
          (Ssequence
            Sskip
            (Ssequence
              (Ssequence
                (Sset _t'18
                  (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                    (tptr tschar)))
                (Sifthenelse (Ebinop Oge (Etempvar _t'18 (tptr tschar))
                               (Etempvar _e (tptr tschar)) tint)
                  (Sgoto _fail)
                  Sskip))
              (Ssequence
                (Ssequence
                  (Sset _t'14
                    (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                      (tptr tschar)))
                  (Ssequence
                    (Sset _t'15
                      (Ederef (Etempvar _t'14 (tptr tschar)) tschar))
                    (Ssequence
                      (Sset _t'16
                        (Ederef
                          (Ebinop Oadd
                            (Evar _http_char_classes (tarray tuchar 256))
                            (Ecast (Etempvar _t'15 tschar) tuchar)
                            (tptr tuchar)) tuchar))
                      (Sifthenelse (Ebinop Oand (Etempvar _t'16 tuchar)
                                     (Econst_int (Int.repr 4) tint) tint)
                        (Ssequence
                          (Ssequence
                            (Sset _t'17
                              (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                                (tptr tschar)))
                            (Sassign
                              (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                                (tptr tschar))
                              (Ebinop Oadd (Etempvar _t'17 (tptr tschar))
                                (Econst_int (Int.repr 1) tint) (tptr tschar))))
                          Scontinue)
                        Sskip))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _cl
                        (Ecast (Econst_int (Int.repr 0) tint) tulong))
                      (Sset _n
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar))))
                    (Sloop
                      (Ssequence
                        (Sifthenelse (Ebinop Olt (Etempvar _n (tptr tschar))
                                       (Etempvar _e (tptr tschar)) tint)
                          Sskip
                          Sbreak)
                        (Ssequence
                          (Ssequence
                            (Sset _t'13
                              (Ederef (Etempvar _n (tptr tschar)) tschar))
                            (Sset _c
                              (Ebinop Osub (Etempvar _t'13 tschar)
                                (Econst_int (Int.repr 48) tint) tint)))
                          (Ssequence
                            (Sifthenelse (Ebinop Ogt (Etempvar _c tuint)
                                           (Econst_int (Int.repr 9) tint)
                                           tint)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'12
                                    (Efield
                                      (Evar _word (Tstruct _ist noattr)) _ptr
                                      (tptr tschar)))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _n (tptr tschar))
                                                 (Etempvar _t'12 (tptr tschar))
                                                 tint)
                                    (Sgoto _fail)
                                    Sskip))
                                Sbreak)
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Sifthenelse (Eunop Onotbool
                                               (Etempvar _cl tulong) tint)
                                  (Ssequence
                                    (Sset _t'11
                                      (Efield
                                        (Evar _word (Tstruct _ist noattr))
                                        _ptr (tptr tschar)))
                                    (Sset _t'2
                                      (Ecast
                                        (Ebinop Ogt
                                          (Etempvar _n (tptr tschar))
                                          (Etempvar _t'11 (tptr tschar))
                                          tint) tbool)))
                                  (Sset _t'2 (Econst_int (Int.repr 0) tint)))
                                (Sifthenelse (Etempvar _t'2 tint)
                                  (Ssequence
                                    (Ssequence
                                      (Scall (Some _t'1)
                                        (Evar _http_harden_fn (Tfunction
                                                                (tuint ::
                                                                 nil) tint
                                                                cc_default))
                                        ((Econst_int (Int.repr 4096) tint) ::
                                         nil))
                                      (Sifthenelse (Etempvar _t'1 tint)
                                        (Sgoto _fail)
                                        Sskip))
                                    (Sassign
                                      (Efield
                                        (Evar _word (Tstruct _ist noattr))
                                        _ptr (tptr tschar))
                                      (Etempvar _n (tptr tschar))))
                                  Sskip))
                              (Ssequence
                                (Sifthenelse (Ebinop Ogt
                                               (Etempvar _cl tulong)
                                               (Ebinop Odiv
                                                 (Ebinop Oadd
                                                   (Ebinop Omul
                                                     (Econst_long (Int64.repr 9223372036854775807) tlong)
                                                     (Econst_long (Int64.repr 2) tulong)
                                                     tulong)
                                                   (Econst_long (Int64.repr 1) tulong)
                                                   tulong)
                                                 (Econst_long (Int64.repr 10) tulong)
                                                 tulong) tint)
                                  (Sgoto _fail)
                                  Sskip)
                                (Ssequence
                                  (Sset _cl
                                    (Ebinop Omul (Etempvar _cl tulong)
                                      (Econst_long (Int64.repr 10) tulong)
                                      tulong))
                                  (Ssequence
                                    (Sifthenelse (Ebinop Olt
                                                   (Ebinop Oadd
                                                     (Etempvar _cl tulong)
                                                     (Etempvar _c tuint)
                                                     tulong)
                                                   (Etempvar _cl tulong)
                                                   tint)
                                      (Sgoto _fail)
                                      Sskip)
                                    (Sset _cl
                                      (Ebinop Oadd (Etempvar _cl tulong)
                                        (Etempvar _c tuint) tulong)))))))))
                      (Sset _n
                        (Ebinop Oadd (Etempvar _n (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar)))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'10
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Sassign
                        (Efield (Evar _word (Tstruct _ist noattr)) _len
                          tulong)
                        (Ebinop Osub (Etempvar _n (tptr tschar))
                          (Etempvar _t'10 (tptr tschar)) tlong)))
                    (Ssequence
                      (Sloop
                        (Ssequence
                          (Sifthenelse (Ebinop Olt
                                         (Etempvar _n (tptr tschar))
                                         (Etempvar _e (tptr tschar)) tint)
                            Sskip
                            Sbreak)
                          (Ssequence
                            (Sset _t'7
                              (Ederef (Etempvar _n (tptr tschar)) tschar))
                            (Ssequence
                              (Sset _t'8
                                (Ederef
                                  (Ebinop Oadd
                                    (Evar _http_char_classes (tarray tuchar 256))
                                    (Ecast (Etempvar _t'7 tschar) tuchar)
                                    (tptr tuchar)) tuchar))
                              (Sifthenelse (Eunop Onotbool
                                             (Ebinop Oand
                                               (Etempvar _t'8 tuchar)
                                               (Econst_int (Int.repr 4) tint)
                                               tint) tint)
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'9
                                      (Ederef (Etempvar _n (tptr tschar))
                                        tschar))
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _t'9 tschar)
                                                   (Econst_int (Int.repr 44) tint)
                                                   tint)
                                      (Sgoto _fail)
                                      Sskip))
                                  Sbreak)
                                Sskip))))
                        (Sset _n
                          (Ebinop Oadd (Etempvar _n (tptr tschar))
                            (Econst_int (Int.repr 1) tint) (tptr tschar))))
                      (Ssequence
                        (Ssequence
                          (Sifthenelse (Etempvar _check_prev tint)
                            (Ssequence
                              (Sset _t'6
                                (Ederef (Etempvar _body_len (tptr tulong))
                                  tulong))
                              (Sifthenelse (Ebinop One (Etempvar _cl tulong)
                                             (Etempvar _t'6 tulong) tint)
                                (Sset _t'3
                                  (Ecast (Econst_int (Int.repr 1) tint)
                                    tbool))
                                (Ssequence
                                  (Ssequence
                                    (Scall (Some _t'4)
                                      (Evar _http_harden_fn (Tfunction
                                                              (tuint :: nil)
                                                              tint
                                                              cc_default))
                                      ((Econst_int (Int.repr 8192) tint) ::
                                       nil))
                                    (Sset _t'3
                                      (Ecast (Etempvar _t'4 tint) tbool)))
                                  (Sset _t'3
                                    (Ecast (Etempvar _t'3 tint) tbool)))))
                            (Sset _t'3 (Econst_int (Int.repr 0) tint)))
                          (Sifthenelse (Etempvar _t'3 tint)
                            (Sgoto _fail)
                            Sskip))
                        (Ssequence
                          (Sassign
                            (Ederef (Etempvar _body_len (tptr tulong))
                              tulong) (Etempvar _cl tulong))
                          (Ssequence
                            (Sassign
                              (Ederef
                                (Etempvar _value (tptr (Tstruct _ist noattr)))
                                (Tstruct _ist noattr))
                              (Evar _word (Tstruct _ist noattr)))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'5 (Etempvar _n (tptr tschar)))
                                  (Sset _n
                                    (Ebinop Oadd
                                      (Etempvar _t'5 (tptr tschar))
                                      (Econst_int (Int.repr 1) tint)
                                      (tptr tschar))))
                                (Sifthenelse (Ebinop Oeq
                                               (Etempvar _t'5 (tptr tschar))
                                               (Etempvar _e (tptr tschar))
                                               tint)
                                  Sbreak
                                  Sskip))
                              (Ssequence
                                (Sassign
                                  (Efield (Evar _word (Tstruct _ist noattr))
                                    _ptr (tptr tschar))
                                  (Etempvar _n (tptr tschar)))
                                (Sset _check_prev
                                  (Econst_int (Int.repr 1) tint)))))))))))))
          Sskip)
        (Ssequence
          (Sreturn (Some (Eunop Onotbool (Etempvar _not_first tint) tint)))
          (Slabel _fail
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))))))))
|}.

Definition f_http_find_hdr_value_end := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr tschar)) :: (_e, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_quoted, tint) :: (_qdpair, tint) :: (_t'1, tint) ::
               (_t'5, tschar) :: (_t'4, tschar) :: (_t'3, tschar) ::
               (_t'2, tschar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tint) tint))
      (Sset _qdpair (Etempvar _t'1 tint)))
    (Sset _quoted (Etempvar _t'1 tint)))
  (Ssequence
    (Sloop
      (Ssequence
        (Sifthenelse (Ebinop Olt (Etempvar _s (tptr tschar))
                       (Etempvar _e (tptr tschar)) tint)
          Sskip
          Sbreak)
        (Sifthenelse (Etempvar _qdpair tint)
          (Sset _qdpair (Econst_int (Int.repr 0) tint))
          (Sifthenelse (Etempvar _quoted tint)
            (Ssequence
              (Sset _t'4 (Ederef (Etempvar _s (tptr tschar)) tschar))
              (Sifthenelse (Ebinop Oeq (Etempvar _t'4 tschar)
                             (Econst_int (Int.repr 92) tint) tint)
                (Sset _qdpair (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Sset _t'5 (Ederef (Etempvar _s (tptr tschar)) tschar))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'5 tschar)
                                 (Econst_int (Int.repr 34) tint) tint)
                    (Sset _quoted (Econst_int (Int.repr 0) tint))
                    Sskip))))
            (Ssequence
              (Sset _t'2 (Ederef (Etempvar _s (tptr tschar)) tschar))
              (Sifthenelse (Ebinop Oeq (Etempvar _t'2 tschar)
                             (Econst_int (Int.repr 34) tint) tint)
                (Sset _quoted (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Sset _t'3 (Ederef (Etempvar _s (tptr tschar)) tschar))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tschar)
                                 (Econst_int (Int.repr 44) tint) tint)
                    (Sreturn (Some (Etempvar _s (tptr tschar))))
                    Sskip)))))))
      (Sset _s
        (Ebinop Oadd (Etempvar _s (tptr tschar))
          (Econst_int (Int.repr 1) tint) (tptr tschar))))
    (Sreturn (Some (Etempvar _s (tptr tschar))))))
|}.

Definition f_h1_parse_xfer_enc_header := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_value, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_value, (Tstruct _ist noattr)) ::
              (_word, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_e, (tptr tschar)) :: (_n, (tptr tschar)) :: (_ret, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, (tptr tschar)) ::
               (_t'4, (tptr tschar)) :: (_t'3, (tptr tschar)) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr tschar)) ::
               (_t'27, tuint) :: (_t'26, (tptr tschar)) ::
               (_t'25, (tptr tschar)) :: (_t'24, tuchar) ::
               (_t'23, tschar) :: (_t'22, (tptr tschar)) ::
               (_t'21, (tptr tschar)) :: (_t'20, (tptr tschar)) ::
               (_t'19, tuchar) :: (_t'18, tschar) :: (_t'17, tulong) ::
               (_t'16, (tptr tschar)) :: (_t'15, tulong) ::
               (_t'14, tulong) :: (_t'13, tuint) :: (_t'12, tuint) ::
               (_t'11, tuint) :: (_t'10, tuint) :: (_t'9, tuint) ::
               (_t'8, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _value (Tstruct _ist noattr))
    (Etempvar _value (Tstruct _ist noattr)))
  (Ssequence
    (Sset _ret (Econst_int (Int.repr 1) tint))
    (Ssequence
      (Ssequence
        (Ssequence
          (Scall (Some _t'1)
            (Evar _istptr (Tfunction ((Tstruct _ist noattr) :: nil)
                            (tptr tschar) cc_default))
            ((Evar _value (Tstruct _ist noattr)) :: nil))
          (Scall (Some _t'2)
            (Evar _istend (Tfunction ((Tstruct _ist noattr) :: nil)
                            (tptr tschar) cc_default))
            ((Evar _value (Tstruct _ist noattr)) :: nil)))
        (Sifthenelse (Ebinop Oeq (Etempvar _t'1 (tptr tschar))
                       (Etempvar _t'2 (tptr tschar)) tint)
          (Ssequence
            (Sset _ret (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
            (Sgoto _end))
          Sskip))
      (Ssequence
        (Ssequence
          (Sset _t'27
            (Efield
              (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                (Tstruct _h1m noattr)) _flags tuint))
          (Sassign
            (Efield
              (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                (Tstruct _h1m noattr)) _flags tuint)
            (Ebinop Oor (Etempvar _t'27 tuint)
              (Econst_int (Int.repr 512) tint) tuint)))
        (Ssequence
          (Ssequence
            (Sset _t'26
              (Efield (Evar _value (Tstruct _ist noattr)) _ptr (tptr tschar)))
            (Sassign
              (Efield (Evar _word (Tstruct _ist noattr)) _ptr (tptr tschar))
              (Ebinop Osub (Etempvar _t'26 (tptr tschar))
                (Econst_int (Int.repr 1) tint) (tptr tschar))))
          (Ssequence
            (Ssequence
              (Scall (Some _t'3)
                (Evar _istend (Tfunction ((Tstruct _ist noattr) :: nil)
                                (tptr tschar) cc_default))
                ((Evar _value (Tstruct _ist noattr)) :: nil))
              (Sset _e (Etempvar _t'3 (tptr tschar))))
            (Ssequence
              (Sloop
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'25
                          (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                            (tptr tschar)))
                        (Sset _t'4
                          (Ecast
                            (Ebinop Oadd (Etempvar _t'25 (tptr tschar))
                              (Econst_int (Int.repr 1) tint) (tptr tschar))
                            (tptr tschar))))
                      (Sassign
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)) (Etempvar _t'4 (tptr tschar))))
                    (Sifthenelse (Ebinop Olt (Etempvar _t'4 (tptr tschar))
                                   (Etempvar _e (tptr tschar)) tint)
                      Sskip
                      Sbreak))
                  (Ssequence
                    (Ssequence
                      (Sset _t'22
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Ssequence
                        (Sset _t'23
                          (Ederef (Etempvar _t'22 (tptr tschar)) tschar))
                        (Ssequence
                          (Sset _t'24
                            (Ederef
                              (Ebinop Oadd
                                (Evar _http_char_classes (tarray tuchar 256))
                                (Ecast (Etempvar _t'23 tschar) tuchar)
                                (tptr tuchar)) tuchar))
                          (Sifthenelse (Ebinop Oand (Etempvar _t'24 tuchar)
                                         (Econst_int (Int.repr 4) tint) tint)
                            Scontinue
                            Sskip))))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'21
                            (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                              (tptr tschar)))
                          (Scall (Some _t'5)
                            (Evar _http_find_hdr_value_end (Tfunction
                                                             ((tptr tschar) ::
                                                              (tptr tschar) ::
                                                              nil)
                                                             (tptr tschar)
                                                             cc_default))
                            ((Etempvar _t'21 (tptr tschar)) ::
                             (Etempvar _e (tptr tschar)) :: nil)))
                        (Sset _n (Etempvar _t'5 (tptr tschar))))
                      (Ssequence
                        (Sifthenelse (Ebinop Oeq
                                       (Ebinop Oadd
                                         (Etempvar _n (tptr tschar))
                                         (Econst_int (Int.repr 1) tint)
                                         (tptr tschar))
                                       (Etempvar _e (tptr tschar)) tint)
                          (Sset _ret
                            (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                          Sskip)
                        (Ssequence
                          (Ssequence
                            (Sset _t'20
                              (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                                (tptr tschar)))
                            (Sassign
                              (Efield (Evar _word (Tstruct _ist noattr)) _len
                                tulong)
                              (Ebinop Osub (Etempvar _n (tptr tschar))
                                (Etempvar _t'20 (tptr tschar)) tlong)))
                          (Ssequence
                            (Sloop
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'15
                                      (Efield
                                        (Evar _word (Tstruct _ist noattr))
                                        _len tulong))
                                    (Sifthenelse (Etempvar _t'15 tulong)
                                      (Ssequence
                                        (Sset _t'16
                                          (Efield
                                            (Evar _word (Tstruct _ist noattr))
                                            _ptr (tptr tschar)))
                                        (Ssequence
                                          (Sset _t'17
                                            (Efield
                                              (Evar _word (Tstruct _ist noattr))
                                              _len tulong))
                                          (Ssequence
                                            (Sset _t'18
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _t'16 (tptr tschar))
                                                  (Ebinop Osub
                                                    (Etempvar _t'17 tulong)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tulong) (tptr tschar))
                                                tschar))
                                            (Ssequence
                                              (Sset _t'19
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                    (Ecast
                                                      (Etempvar _t'18 tschar)
                                                      tuchar) (tptr tuchar))
                                                  tuchar))
                                              (Sset _t'6
                                                (Ecast
                                                  (Ebinop Oand
                                                    (Etempvar _t'19 tuchar)
                                                    (Econst_int (Int.repr 4) tint)
                                                    tint) tbool))))))
                                      (Sset _t'6
                                        (Econst_int (Int.repr 0) tint))))
                                  (Sifthenelse (Etempvar _t'6 tint)
                                    Sskip
                                    Sbreak))
                                (Ssequence
                                  (Sset _t'14
                                    (Efield
                                      (Evar _word (Tstruct _ist noattr)) _len
                                      tulong))
                                  (Sassign
                                    (Efield
                                      (Evar _word (Tstruct _ist noattr)) _len
                                      tulong)
                                    (Ebinop Osub (Etempvar _t'14 tulong)
                                      (Econst_int (Int.repr 1) tint) tulong))))
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Sset _t'13
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _flags tuint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _flags tuint)
                                  (Ebinop Oand (Etempvar _t'13 tuint)
                                    (Eunop Onotint
                                      (Econst_int (Int.repr 2) tint) tint)
                                    tuint)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'8
                                    (Efield
                                      (Evar _word (Tstruct _ist noattr)) _len
                                      tulong))
                                  (Sifthenelse (Eunop Onotbool
                                                 (Etempvar _t'8 tulong) tint)
                                    (Sset _ret
                                      (Eunop Oneg
                                        (Econst_int (Int.repr 1) tint) tint))
                                    (Ssequence
                                      (Ssequence
                                        (Scall None
                                          (Evar _ist2 (Tfunction
                                                        ((tptr (Tstruct _ist noattr)) ::
                                                         (tptr tvoid) ::
                                                         tulong :: nil) tvoid
                                                        {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                          ((Eaddrof
                                             (Evar __res (Tstruct _ist noattr))
                                             (tptr (Tstruct _ist noattr))) ::
                                           (Evar ___stringlit_13 (tarray tschar 8)) ::
                                           (Ebinop Osub
                                             (Esizeof (tarray tschar 8) tulong)
                                             (Econst_int (Int.repr 1) tint)
                                             tulong) :: nil))
                                        (Scall (Some _t'7)
                                          (Evar _isteqi (Tfunction
                                                          ((Tstruct _ist noattr) ::
                                                           (Tstruct _ist noattr) ::
                                                           nil) tint
                                                          cc_default))
                                          ((Evar _word (Tstruct _ist noattr)) ::
                                           (Evar __res (Tstruct _ist noattr)) ::
                                           nil)))
                                      (Sifthenelse (Etempvar _t'7 tint)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'12
                                              (Efield
                                                (Ederef
                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                  (Tstruct _h1m noattr))
                                                _flags tuint))
                                            (Sifthenelse (Ebinop Oand
                                                           (Etempvar _t'12 tuint)
                                                           (Econst_int (Int.repr 65536) tint)
                                                           tuint)
                                              (Sset _ret
                                                (Eunop Oneg
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))
                                              Sskip))
                                          (Ssequence
                                            (Sset _t'11
                                              (Efield
                                                (Ederef
                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                  (Tstruct _h1m noattr))
                                                _flags tuint))
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                  (Tstruct _h1m noattr))
                                                _flags tuint)
                                              (Ebinop Oor
                                                (Etempvar _t'11 tuint)
                                                (Ebinop Oor
                                                  (Econst_int (Int.repr 65536) tint)
                                                  (Econst_int (Int.repr 2) tint)
                                                  tint) tuint))))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'10
                                              (Efield
                                                (Ederef
                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                  (Tstruct _h1m noattr))
                                                _flags tuint))
                                            (Sifthenelse (Ebinop Oeq
                                                           (Ebinop Oand
                                                             (Etempvar _t'10 tuint)
                                                             (Ebinop Oor
                                                               (Econst_int (Int.repr 4) tint)
                                                               (Econst_int (Int.repr 65536) tint)
                                                               tint) tuint)
                                                           (Econst_int (Int.repr 65536) tint)
                                                           tint)
                                              (Ssequence
                                                (Sset _ret
                                                  (Eunop Oneg
                                                    (Econst_int (Int.repr 2) tint)
                                                    tint))
                                                (Sgoto _end))
                                              Sskip))
                                          (Ssequence
                                            (Sset _t'9
                                              (Efield
                                                (Ederef
                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                  (Tstruct _h1m noattr))
                                                _flags tuint))
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                  (Tstruct _h1m noattr))
                                                _flags tuint)
                                              (Ebinop Oor
                                                (Etempvar _t'9 tuint)
                                                (Econst_int (Int.repr 131072) tint)
                                                tuint))))))))
                                (Sassign
                                  (Efield (Evar _word (Tstruct _ist noattr))
                                    _ptr (tptr tschar))
                                  (Etempvar _n (tptr tschar)))))))))))
                Sskip)
              (Slabel _end (Sreturn (Some (Etempvar _ret tint)))))))))))
|}.

Definition f_h1_validate_connect_authority := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_scheme, (Tstruct _ist noattr)) ::
                (_authority, (Tstruct _ist noattr)) ::
                (_host_hdr, (tptr (Tstruct _ist noattr))) :: nil);
  fn_vars := ((_scheme, (Tstruct _ist noattr)) ::
              (_authority, (Tstruct _ist noattr)) ::
              (_uri_host, (Tstruct _ist noattr)) ::
              (_uri_port, (Tstruct _ist noattr)) ::
              (_host, (Tstruct _ist noattr)) ::
              (_host_port, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'18, tulong) :: (_t'17, tint) :: (_t'16, tint) ::
               (_t'15, tint) :: (_t'14, tint) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, tulong) :: (_t'8, tint) :: (_t'7, tint) ::
               (_t'6, tulong) :: (_t'5, tulong) :: (_t'4, tulong) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'20, tulong) :: (_t'19, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _scheme (Tstruct _ist noattr))
    (Etempvar _scheme (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _authority (Tstruct _ist noattr))
      (Etempvar _authority (Tstruct _ist noattr)))
    (Ssequence
      (Ssequence
        (Ssequence
          (Scall (Some _t'1)
            (Evar _isttest (Tfunction ((Tstruct _ist noattr) :: nil) tint
                             cc_default))
            ((Evar _scheme (Tstruct _ist noattr)) :: nil))
          (Sifthenelse (Etempvar _t'1 tint)
            (Sset _t'2 (Econst_int (Int.repr 1) tint))
            (Ssequence
              (Scall (Some _t'3)
                (Evar _isttest (Tfunction ((Tstruct _ist noattr) :: nil) tint
                                 cc_default))
                ((Evar _authority (Tstruct _ist noattr)) :: nil))
              (Sset _t'2
                (Ecast (Eunop Onotbool (Etempvar _t'3 tint) tint) tbool)))))
        (Sifthenelse (Etempvar _t'2 tint) (Sgoto _invalid_authority) Sskip))
      (Ssequence
        (Sassign (Evar _uri_host (Tstruct _ist noattr))
          (Evar _authority (Tstruct _ist noattr)))
        (Ssequence
          (Ssequence
            (Scall None
              (Evar _http_get_host_port (Tfunction
                                          ((tptr (Tstruct _ist noattr)) ::
                                           (Tstruct _ist noattr) :: nil)
                                          tvoid
                                          {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
              ((Eaddrof (Evar __res__3 (Tstruct _ist noattr))
                 (tptr (Tstruct _ist noattr))) ::
               (Evar _authority (Tstruct _ist noattr)) :: nil))
            (Sassign (Evar _uri_port (Tstruct _ist noattr))
              (Evar __res__3 (Tstruct _ist noattr))))
          (Ssequence
            (Ssequence
              (Scall (Some _t'4)
                (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil)
                                tulong cc_default))
                ((Evar _uri_port (Tstruct _ist noattr)) :: nil))
              (Sifthenelse (Eunop Onotbool (Etempvar _t'4 tulong) tint)
                (Sgoto _invalid_authority)
                Sskip))
            (Ssequence
              (Ssequence
                (Scall (Some _t'5)
                  (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil)
                                  tulong cc_default))
                  ((Evar _uri_port (Tstruct _ist noattr)) :: nil))
                (Ssequence
                  (Sset _t'20
                    (Efield (Evar _uri_host (Tstruct _ist noattr)) _len
                      tulong))
                  (Sassign
                    (Efield (Evar _uri_host (Tstruct _ist noattr)) _len
                      tulong)
                    (Ebinop Osub (Etempvar _t'20 tulong)
                      (Ebinop Oadd (Etempvar _t'5 tulong)
                        (Econst_int (Int.repr 1) tint) tulong) tulong))))
              (Ssequence
                (Ssequence
                  (Scall (Some _t'6)
                    (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil)
                                    tulong cc_default))
                    ((Evar _uri_host (Tstruct _ist noattr)) :: nil))
                  (Sifthenelse (Eunop Onotbool (Etempvar _t'6 tulong) tint)
                    (Sgoto _invalid_authority)
                    Sskip))
                (Ssequence
                  (Ssequence
                    (Sifthenelse (Eunop Onotbool
                                   (Etempvar _host_hdr (tptr (Tstruct _ist noattr)))
                                   tint)
                      (Sset _t'7 (Econst_int (Int.repr 1) tint))
                      (Ssequence
                        (Scall (Some _t'8)
                          (Evar _isttest (Tfunction
                                           ((Tstruct _ist noattr) :: nil)
                                           tint cc_default))
                          ((Ederef
                             (Etempvar _host_hdr (tptr (Tstruct _ist noattr)))
                             (Tstruct _ist noattr)) :: nil))
                        (Sset _t'7
                          (Ecast (Eunop Onotbool (Etempvar _t'8 tint) tint)
                            tbool))))
                    (Sifthenelse (Etempvar _t'7 tint) (Sgoto _end) Sskip))
                  (Ssequence
                    (Sassign (Evar _host (Tstruct _ist noattr))
                      (Ederef
                        (Etempvar _host_hdr (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr)))
                    (Ssequence
                      (Ssequence
                        (Scall None
                          (Evar _http_get_host_port (Tfunction
                                                      ((tptr (Tstruct _ist noattr)) ::
                                                       (Tstruct _ist noattr) ::
                                                       nil) tvoid
                                                      {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                          ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                             (tptr (Tstruct _ist noattr))) ::
                           (Ederef
                             (Etempvar _host_hdr (tptr (Tstruct _ist noattr)))
                             (Tstruct _ist noattr)) :: nil))
                        (Sassign (Evar _host_port (Tstruct _ist noattr))
                          (Evar __res__2 (Tstruct _ist noattr))))
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'10)
                            (Evar _isttest (Tfunction
                                             ((Tstruct _ist noattr) :: nil)
                                             tint cc_default))
                            ((Evar _host_port (Tstruct _ist noattr)) :: nil))
                          (Sifthenelse (Etempvar _t'10 tint)
                            (Ssequence
                              (Scall (Some _t'9)
                                (Evar _istlen (Tfunction
                                                ((Tstruct _ist noattr) ::
                                                 nil) tulong cc_default))
                                ((Evar _host_port (Tstruct _ist noattr)) ::
                                 nil))
                              (Ssequence
                                (Sset _t'19
                                  (Efield (Evar _host (Tstruct _ist noattr))
                                    _len tulong))
                                (Sassign
                                  (Efield (Evar _host (Tstruct _ist noattr))
                                    _len tulong)
                                  (Ebinop Osub (Etempvar _t'19 tulong)
                                    (Ebinop Oadd (Etempvar _t'9 tulong)
                                      (Econst_int (Int.repr 1) tint) tulong)
                                    tulong))))
                            Sskip))
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'18)
                              (Evar _istlen (Tfunction
                                              ((Tstruct _ist noattr) :: nil)
                                              tulong cc_default))
                              ((Evar _host_port (Tstruct _ist noattr)) ::
                               nil))
                            (Sifthenelse (Etempvar _t'18 tulong)
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Scall (Some _t'11)
                                      (Evar _isteqi (Tfunction
                                                      ((Tstruct _ist noattr) ::
                                                       (Tstruct _ist noattr) ::
                                                       nil) tint cc_default))
                                      ((Evar _host (Tstruct _ist noattr)) ::
                                       (Evar _uri_host (Tstruct _ist noattr)) ::
                                       nil))
                                    (Sifthenelse (Eunop Onotbool
                                                   (Etempvar _t'11 tint)
                                                   tint)
                                      (Sset _t'12
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Scall (Some _t'13)
                                          (Evar _isteq (Tfunction
                                                         ((Tstruct _ist noattr) ::
                                                          (Tstruct _ist noattr) ::
                                                          nil) tint
                                                         cc_default))
                                          ((Evar _host_port (Tstruct _ist noattr)) ::
                                           (Evar _uri_port (Tstruct _ist noattr)) ::
                                           nil))
                                        (Sset _t'12
                                          (Ecast
                                            (Eunop Onotbool
                                              (Etempvar _t'13 tint) tint)
                                            tbool)))))
                                  (Sifthenelse (Etempvar _t'12 tint)
                                    (Sgoto _invalid_host)
                                    Sskip))
                                (Ssequence
                                  (Ssequence
                                    (Scall None
                                      (Evar _ist2 (Tfunction
                                                    ((tptr (Tstruct _ist noattr)) ::
                                                     (tptr tvoid) ::
                                                     tulong :: nil) tvoid
                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                      ((Eaddrof
                                         (Evar __res__1 (Tstruct _ist noattr))
                                         (tptr (Tstruct _ist noattr))) ::
                                       (Econst_int (Int.repr 0) tint) ::
                                       (Econst_int (Int.repr 0) tint) :: nil))
                                    (Scall (Some _t'14)
                                      (Evar _http_is_default_port (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                      ((Evar __res__1 (Tstruct _ist noattr)) ::
                                       (Evar _uri_port (Tstruct _ist noattr)) ::
                                       nil)))
                                  (Sifthenelse (Etempvar _t'14 tint)
                                    (Sassign
                                      (Ederef
                                        (Etempvar _host_hdr (tptr (Tstruct _ist noattr)))
                                        (Tstruct _ist noattr))
                                      (Evar _host (Tstruct _ist noattr)))
                                    Sskip)))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Scall None
                                      (Evar _ist2 (Tfunction
                                                    ((tptr (Tstruct _ist noattr)) ::
                                                     (tptr tvoid) ::
                                                     tulong :: nil) tvoid
                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                      ((Eaddrof
                                         (Evar __res (Tstruct _ist noattr))
                                         (tptr (Tstruct _ist noattr))) ::
                                       (Econst_int (Int.repr 0) tint) ::
                                       (Econst_int (Int.repr 0) tint) :: nil))
                                    (Scall (Some _t'15)
                                      (Evar _http_is_default_port (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                      ((Evar __res (Tstruct _ist noattr)) ::
                                       (Evar _uri_port (Tstruct _ist noattr)) ::
                                       nil)))
                                  (Sifthenelse (Eunop Onotbool
                                                 (Etempvar _t'15 tint) tint)
                                    (Sset _t'16
                                      (Econst_int (Int.repr 1) tint))
                                    (Ssequence
                                      (Scall (Some _t'17)
                                        (Evar _isteqi (Tfunction
                                                        ((Tstruct _ist noattr) ::
                                                         (Tstruct _ist noattr) ::
                                                         nil) tint
                                                        cc_default))
                                        ((Evar _host (Tstruct _ist noattr)) ::
                                         (Evar _uri_host (Tstruct _ist noattr)) ::
                                         nil))
                                      (Sset _t'16
                                        (Ecast
                                          (Eunop Onotbool
                                            (Etempvar _t'17 tint) tint)
                                          tbool)))))
                                (Sifthenelse (Etempvar _t'16 tint)
                                  (Sgoto _invalid_host)
                                  Sskip))))
                          (Ssequence
                            (Slabel _end
                              (Sreturn (Some (Econst_int (Int.repr 0) tint))))
                            (Ssequence
                              (Slabel _invalid_authority
                                (Sreturn (Some (Eunop Oneg
                                                 (Econst_int (Int.repr 1) tint)
                                                 tint))))
                              (Slabel _invalid_host
                                (Sreturn (Some (Eunop Oneg
                                                 (Econst_int (Int.repr 2) tint)
                                                 tint)))))))))))))))))))
|}.

Definition f_h1_validate_mismatch_authority := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_scheme, (Tstruct _ist noattr)) ::
                (_authority, (Tstruct _ist noattr)) ::
                (_host_hdr, (Tstruct _ist noattr)) :: nil);
  fn_vars := ((_scheme, (Tstruct _ist noattr)) ::
              (_authority, (Tstruct _ist noattr)) ::
              (_host_hdr, (Tstruct _ist noattr)) ::
              (_uri_host, (Tstruct _ist noattr)) ::
              (_uri_port, (Tstruct _ist noattr)) ::
              (_host, (Tstruct _ist noattr)) ::
              (_host_port, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_t'15, tint) :: (_t'14, tint) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tint) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tulong) ::
               (_t'3, tint) :: (_t'2, tulong) :: (_t'1, tint) ::
               (_t'17, tulong) :: (_t'16, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _scheme (Tstruct _ist noattr))
    (Etempvar _scheme (Tstruct _ist noattr)))
  (Ssequence
    (Sassign (Evar _authority (Tstruct _ist noattr))
      (Etempvar _authority (Tstruct _ist noattr)))
    (Ssequence
      (Sassign (Evar _host_hdr (Tstruct _ist noattr))
        (Etempvar _host_hdr (Tstruct _ist noattr)))
      (Ssequence
        (Ssequence
          (Scall (Some _t'1)
            (Evar _isttest (Tfunction ((Tstruct _ist noattr) :: nil) tint
                             cc_default))
            ((Evar _scheme (Tstruct _ist noattr)) :: nil))
          (Sifthenelse (Eunop Onotbool (Etempvar _t'1 tint) tint)
            (Sgoto _mismatch)
            Sskip))
        (Ssequence
          (Sassign (Evar _uri_host (Tstruct _ist noattr))
            (Evar _authority (Tstruct _ist noattr)))
          (Ssequence
            (Ssequence
              (Scall None
                (Evar _http_get_host_port (Tfunction
                                            ((tptr (Tstruct _ist noattr)) ::
                                             (Tstruct _ist noattr) :: nil)
                                            tvoid
                                            {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                ((Eaddrof (Evar __res__1 (Tstruct _ist noattr))
                   (tptr (Tstruct _ist noattr))) ::
                 (Evar _authority (Tstruct _ist noattr)) :: nil))
              (Sassign (Evar _uri_port (Tstruct _ist noattr))
                (Evar __res__1 (Tstruct _ist noattr))))
            (Ssequence
              (Ssequence
                (Scall (Some _t'3)
                  (Evar _isttest (Tfunction ((Tstruct _ist noattr) :: nil)
                                   tint cc_default))
                  ((Evar _uri_port (Tstruct _ist noattr)) :: nil))
                (Sifthenelse (Etempvar _t'3 tint)
                  (Ssequence
                    (Scall (Some _t'2)
                      (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil)
                                      tulong cc_default))
                      ((Evar _uri_port (Tstruct _ist noattr)) :: nil))
                    (Ssequence
                      (Sset _t'17
                        (Efield (Evar _uri_host (Tstruct _ist noattr)) _len
                          tulong))
                      (Sassign
                        (Efield (Evar _uri_host (Tstruct _ist noattr)) _len
                          tulong)
                        (Ebinop Osub (Etempvar _t'17 tulong)
                          (Ebinop Oadd (Etempvar _t'2 tulong)
                            (Econst_int (Int.repr 1) tint) tulong) tulong))))
                  Sskip))
              (Ssequence
                (Sassign (Evar _host (Tstruct _ist noattr))
                  (Evar _host_hdr (Tstruct _ist noattr)))
                (Ssequence
                  (Ssequence
                    (Scall None
                      (Evar _http_get_host_port (Tfunction
                                                  ((tptr (Tstruct _ist noattr)) ::
                                                   (Tstruct _ist noattr) ::
                                                   nil) tvoid
                                                  {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                      ((Eaddrof (Evar __res (Tstruct _ist noattr))
                         (tptr (Tstruct _ist noattr))) ::
                       (Evar _host_hdr (Tstruct _ist noattr)) :: nil))
                    (Sassign (Evar _host_port (Tstruct _ist noattr))
                      (Evar __res (Tstruct _ist noattr))))
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'5)
                        (Evar _isttest (Tfunction
                                         ((Tstruct _ist noattr) :: nil) tint
                                         cc_default))
                        ((Evar _host_port (Tstruct _ist noattr)) :: nil))
                      (Sifthenelse (Etempvar _t'5 tint)
                        (Ssequence
                          (Scall (Some _t'4)
                            (Evar _istlen (Tfunction
                                            ((Tstruct _ist noattr) :: nil)
                                            tulong cc_default))
                            ((Evar _host_port (Tstruct _ist noattr)) :: nil))
                          (Ssequence
                            (Sset _t'16
                              (Efield (Evar _host (Tstruct _ist noattr)) _len
                                tulong))
                            (Sassign
                              (Efield (Evar _host (Tstruct _ist noattr)) _len
                                tulong)
                              (Ebinop Osub (Etempvar _t'16 tulong)
                                (Ebinop Oadd (Etempvar _t'4 tulong)
                                  (Econst_int (Int.repr 1) tint) tulong)
                                tulong))))
                        Sskip))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'13)
                            (Evar _isttest (Tfunction
                                             ((Tstruct _ist noattr) :: nil)
                                             tint cc_default))
                            ((Evar _uri_port (Tstruct _ist noattr)) :: nil))
                          (Sifthenelse (Eunop Onotbool (Etempvar _t'13 tint)
                                         tint)
                            (Ssequence
                              (Scall (Some _t'15)
                                (Evar _isttest (Tfunction
                                                 ((Tstruct _ist noattr) ::
                                                  nil) tint cc_default))
                                ((Evar _host_port (Tstruct _ist noattr)) ::
                                 nil))
                              (Sset _t'14
                                (Ecast
                                  (Eunop Onotbool (Etempvar _t'15 tint) tint)
                                  tbool)))
                            (Sset _t'14 (Econst_int (Int.repr 0) tint))))
                        (Sifthenelse (Etempvar _t'14 tint)
                          (Sgoto _mismatch)
                          (Ssequence
                            (Ssequence
                              (Scall (Some _t'10)
                                (Evar _isttest (Tfunction
                                                 ((Tstruct _ist noattr) ::
                                                  nil) tint cc_default))
                                ((Evar _uri_port (Tstruct _ist noattr)) ::
                                 nil))
                              (Sifthenelse (Etempvar _t'10 tint)
                                (Ssequence
                                  (Scall (Some _t'12)
                                    (Evar _http_is_default_port (Tfunction
                                                                  ((Tstruct _ist noattr) ::
                                                                   (Tstruct _ist noattr) ::
                                                                   nil) tint
                                                                  cc_default))
                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                     (Evar _uri_port (Tstruct _ist noattr)) ::
                                     nil))
                                  (Sset _t'11
                                    (Ecast
                                      (Eunop Onotbool (Etempvar _t'12 tint)
                                        tint) tbool)))
                                (Sset _t'11 (Econst_int (Int.repr 0) tint))))
                            (Sifthenelse (Etempvar _t'11 tint)
                              (Sgoto _mismatch)
                              (Ssequence
                                (Ssequence
                                  (Scall (Some _t'7)
                                    (Evar _isttest (Tfunction
                                                     ((Tstruct _ist noattr) ::
                                                      nil) tint cc_default))
                                    ((Evar _host_port (Tstruct _ist noattr)) ::
                                     nil))
                                  (Sifthenelse (Etempvar _t'7 tint)
                                    (Ssequence
                                      (Scall (Some _t'9)
                                        (Evar _http_is_default_port (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                        ((Evar _scheme (Tstruct _ist noattr)) ::
                                         (Evar _host_port (Tstruct _ist noattr)) ::
                                         nil))
                                      (Sset _t'8
                                        (Ecast
                                          (Eunop Onotbool
                                            (Etempvar _t'9 tint) tint) tbool)))
                                    (Sset _t'8
                                      (Econst_int (Int.repr 0) tint))))
                                (Sifthenelse (Etempvar _t'8 tint)
                                  (Sgoto _mismatch)
                                  (Ssequence
                                    (Scall (Some _t'6)
                                      (Evar _isteqi (Tfunction
                                                      ((Tstruct _ist noattr) ::
                                                       (Tstruct _ist noattr) ::
                                                       nil) tint cc_default))
                                      ((Evar _uri_host (Tstruct _ist noattr)) ::
                                       (Evar _host (Tstruct _ist noattr)) ::
                                       nil))
                                    (Sifthenelse (Eunop Onotbool
                                                   (Etempvar _t'6 tint) tint)
                                      (Sgoto _mismatch)
                                      Sskip))))))))
                      (Ssequence
                        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                        (Slabel _mismatch
                          (Sreturn (Some (Eunop Oneg
                                           (Econst_int (Int.repr 1) tint)
                                           tint))))))))))))))))
|}.

Definition f_h1_parse_connection_header := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_value, (tptr (Tstruct _ist noattr))) :: nil);
  fn_vars := ((_word, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_e, (tptr tschar)) :: (_n, (tptr tschar)) ::
               (_p, (tptr tschar)) :: (_t'9, tint) ::
               (_t'8, (tptr tschar)) :: (_t'7, tulong) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr tschar)) ::
               (_t'44, (tptr tschar)) :: (_t'43, tulong) ::
               (_t'42, (tptr tschar)) :: (_t'41, tuint) ::
               (_t'40, (tptr tschar)) :: (_t'39, tuchar) ::
               (_t'38, tschar) :: (_t'37, (tptr tschar)) ::
               (_t'36, (tptr tschar)) :: (_t'35, (tptr tschar)) ::
               (_t'34, tuchar) :: (_t'33, tschar) :: (_t'32, tulong) ::
               (_t'31, (tptr tschar)) :: (_t'30, tulong) ::
               (_t'29, tulong) :: (_t'28, tuint) :: (_t'27, tuint) ::
               (_t'26, tuint) :: (_t'25, tuint) :: (_t'24, tuint) ::
               (_t'23, (tptr tschar)) :: (_t'22, (tptr tschar)) ::
               (_t'21, tulong) :: (_t'20, (tptr tschar)) ::
               (_t'19, tulong) :: (_t'18, (tptr tschar)) :: (_t'17, tuint) ::
               (_t'16, tulong) :: (_t'15, (tptr tschar)) :: (_t'14, tuint) ::
               (_t'13, tulong) :: (_t'12, (tptr tschar)) ::
               (_t'11, tulong) :: (_t'10, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'44
      (Efield
        (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
          (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Sassign (Efield (Evar _word (Tstruct _ist noattr)) _ptr (tptr tschar))
      (Ebinop Osub (Etempvar _t'44 (tptr tschar))
        (Econst_int (Int.repr 1) tint) (tptr tschar))))
  (Ssequence
    (Sset _p
      (Efield
        (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
          (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Ssequence
      (Ssequence
        (Sset _t'42
          (Efield
            (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
              (Tstruct _ist noattr)) _ptr (tptr tschar)))
        (Ssequence
          (Sset _t'43
            (Efield
              (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                (Tstruct _ist noattr)) _len tulong))
          (Sset _e
            (Ebinop Oadd (Etempvar _t'42 (tptr tschar))
              (Etempvar _t'43 tulong) (tptr tschar)))))
      (Ssequence
        (Ssequence
          (Sset _t'41
            (Efield
              (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                (Tstruct _h1m noattr)) _flags tuint))
          (Sifthenelse (Ebinop Oand (Etempvar _t'41 tuint)
                         (Econst_int (Int.repr 4096) tint) tuint)
            (Sassign
              (Efield
                (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                  (Tstruct _ist noattr)) _len tulong)
              (Econst_int (Int.repr 0) tint))
            Sskip))
        (Ssequence
          (Sloop
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'40
                      (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                        (tptr tschar)))
                    (Sset _t'1
                      (Ecast
                        (Ebinop Oadd (Etempvar _t'40 (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar))
                        (tptr tschar))))
                  (Sassign
                    (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                      (tptr tschar)) (Etempvar _t'1 (tptr tschar))))
                (Sifthenelse (Ebinop Olt (Etempvar _t'1 (tptr tschar))
                               (Etempvar _e (tptr tschar)) tint)
                  Sskip
                  Sbreak))
              (Ssequence
                (Ssequence
                  (Sset _t'37
                    (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                      (tptr tschar)))
                  (Ssequence
                    (Sset _t'38
                      (Ederef (Etempvar _t'37 (tptr tschar)) tschar))
                    (Ssequence
                      (Sset _t'39
                        (Ederef
                          (Ebinop Oadd
                            (Evar _http_char_classes (tarray tuchar 256))
                            (Ecast (Etempvar _t'38 tschar) tuchar)
                            (tptr tuchar)) tuchar))
                      (Sifthenelse (Ebinop Oand (Etempvar _t'39 tuchar)
                                     (Econst_int (Int.repr 4) tint) tint)
                        Scontinue
                        Sskip))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'36
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Scall (Some _t'2)
                        (Evar _http_find_hdr_value_end (Tfunction
                                                         ((tptr tschar) ::
                                                          (tptr tschar) ::
                                                          nil) (tptr tschar)
                                                         cc_default))
                        ((Etempvar _t'36 (tptr tschar)) ::
                         (Etempvar _e (tptr tschar)) :: nil)))
                    (Sset _n (Etempvar _t'2 (tptr tschar))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'35
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Sassign
                        (Efield (Evar _word (Tstruct _ist noattr)) _len
                          tulong)
                        (Ebinop Osub (Etempvar _n (tptr tschar))
                          (Etempvar _t'35 (tptr tschar)) tlong)))
                    (Ssequence
                      (Sloop
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'30
                                (Efield (Evar _word (Tstruct _ist noattr))
                                  _len tulong))
                              (Sifthenelse (Etempvar _t'30 tulong)
                                (Ssequence
                                  (Sset _t'31
                                    (Efield
                                      (Evar _word (Tstruct _ist noattr)) _ptr
                                      (tptr tschar)))
                                  (Ssequence
                                    (Sset _t'32
                                      (Efield
                                        (Evar _word (Tstruct _ist noattr))
                                        _len tulong))
                                    (Ssequence
                                      (Sset _t'33
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _t'31 (tptr tschar))
                                            (Ebinop Osub
                                              (Etempvar _t'32 tulong)
                                              (Econst_int (Int.repr 1) tint)
                                              tulong) (tptr tschar)) tschar))
                                      (Ssequence
                                        (Sset _t'34
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _http_char_classes (tarray tuchar 256))
                                              (Ecast (Etempvar _t'33 tschar)
                                                tuchar) (tptr tuchar))
                                            tuchar))
                                        (Sset _t'3
                                          (Ecast
                                            (Ebinop Oand
                                              (Etempvar _t'34 tuchar)
                                              (Econst_int (Int.repr 4) tint)
                                              tint) tbool))))))
                                (Sset _t'3 (Econst_int (Int.repr 0) tint))))
                            (Sifthenelse (Etempvar _t'3 tint) Sskip Sbreak))
                          (Ssequence
                            (Sset _t'29
                              (Efield (Evar _word (Tstruct _ist noattr)) _len
                                tulong))
                            (Sassign
                              (Efield (Evar _word (Tstruct _ist noattr)) _len
                                tulong)
                              (Ebinop Osub (Etempvar _t'29 tulong)
                                (Econst_int (Int.repr 1) tint) tulong))))
                        Sskip)
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Scall None
                              (Evar _ist2 (Tfunction
                                            ((tptr (Tstruct _ist noattr)) ::
                                             (tptr tvoid) :: tulong :: nil)
                                            tvoid
                                            {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                              ((Eaddrof (Evar __res__2 (Tstruct _ist noattr))
                                 (tptr (Tstruct _ist noattr))) ::
                               (Evar ___stringlit_14 (tarray tschar 11)) ::
                               (Ebinop Osub
                                 (Esizeof (tarray tschar 11) tulong)
                                 (Econst_int (Int.repr 1) tint) tulong) ::
                               nil))
                            (Scall (Some _t'6)
                              (Evar _isteqi (Tfunction
                                              ((Tstruct _ist noattr) ::
                                               (Tstruct _ist noattr) :: nil)
                                              tint cc_default))
                              ((Evar _word (Tstruct _ist noattr)) ::
                               (Evar __res__2 (Tstruct _ist noattr)) :: nil)))
                          (Sifthenelse (Etempvar _t'6 tint)
                            (Ssequence
                              (Ssequence
                                (Sset _t'28
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _flags tuint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _flags tuint)
                                  (Ebinop Oor (Etempvar _t'28 tuint)
                                    (Econst_int (Int.repr 64) tint) tuint)))
                              (Ssequence
                                (Sset _t'27
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _flags tuint))
                                (Sifthenelse (Ebinop Oand
                                               (Etempvar _t'27 tuint)
                                               (Econst_int (Int.repr 4096) tint)
                                               tuint)
                                  (Sgoto _skip_val)
                                  Sskip)))
                            (Ssequence
                              (Ssequence
                                (Scall None
                                  (Evar _ist2 (Tfunction
                                                ((tptr (Tstruct _ist noattr)) ::
                                                 (tptr tvoid) :: tulong ::
                                                 nil) tvoid
                                                {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                  ((Eaddrof
                                     (Evar __res__1 (Tstruct _ist noattr))
                                     (tptr (Tstruct _ist noattr))) ::
                                   (Evar ___stringlit_15 (tarray tschar 6)) ::
                                   (Ebinop Osub
                                     (Esizeof (tarray tschar 6) tulong)
                                     (Econst_int (Int.repr 1) tint) tulong) ::
                                   nil))
                                (Scall (Some _t'5)
                                  (Evar _isteqi (Tfunction
                                                  ((Tstruct _ist noattr) ::
                                                   (Tstruct _ist noattr) ::
                                                   nil) tint cc_default))
                                  ((Evar _word (Tstruct _ist noattr)) ::
                                   (Evar __res__1 (Tstruct _ist noattr)) ::
                                   nil)))
                              (Sifthenelse (Etempvar _t'5 tint)
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'26
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _flags
                                        tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _flags
                                        tuint)
                                      (Ebinop Oor (Etempvar _t'26 tuint)
                                        (Econst_int (Int.repr 32) tint)
                                        tuint)))
                                  (Ssequence
                                    (Sset _t'25
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _flags
                                        tuint))
                                    (Sifthenelse (Ebinop Oand
                                                   (Etempvar _t'25 tuint)
                                                   (Econst_int (Int.repr 4096) tint)
                                                   tuint)
                                      (Sgoto _skip_val)
                                      Sskip)))
                                (Ssequence
                                  (Ssequence
                                    (Scall None
                                      (Evar _ist2 (Tfunction
                                                    ((tptr (Tstruct _ist noattr)) ::
                                                     (tptr tvoid) ::
                                                     tulong :: nil) tvoid
                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                      ((Eaddrof
                                         (Evar __res (Tstruct _ist noattr))
                                         (tptr (Tstruct _ist noattr))) ::
                                       (Evar ___stringlit_16 (tarray tschar 8)) ::
                                       (Ebinop Osub
                                         (Esizeof (tarray tschar 8) tulong)
                                         (Econst_int (Int.repr 1) tint)
                                         tulong) :: nil))
                                    (Scall (Some _t'4)
                                      (Evar _isteqi (Tfunction
                                                      ((Tstruct _ist noattr) ::
                                                       (Tstruct _ist noattr) ::
                                                       nil) tint cc_default))
                                      ((Evar _word (Tstruct _ist noattr)) ::
                                       (Evar __res (Tstruct _ist noattr)) ::
                                       nil)))
                                  (Sifthenelse (Etempvar _t'4 tint)
                                    (Ssequence
                                      (Sset _t'24
                                        (Efield
                                          (Ederef
                                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                            (Tstruct _h1m noattr)) _flags
                                          tuint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                            (Tstruct _h1m noattr)) _flags
                                          tuint)
                                        (Ebinop Oor (Etempvar _t'24 tuint)
                                          (Econst_int (Int.repr 128) tint)
                                          tuint)))
                                    Sskip))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'17
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _flags tuint))
                            (Sifthenelse (Ebinop Oand (Etempvar _t'17 tuint)
                                           (Econst_int (Int.repr 4096) tint)
                                           tuint)
                              (Ssequence
                                (Sset _t'18
                                  (Efield
                                    (Ederef
                                      (Etempvar _value (tptr (Tstruct _ist noattr)))
                                      (Tstruct _ist noattr)) _ptr
                                    (tptr tschar)))
                                (Ssequence
                                  (Sset _t'19
                                    (Efield
                                      (Ederef
                                        (Etempvar _value (tptr (Tstruct _ist noattr)))
                                        (Tstruct _ist noattr)) _len tulong))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Ebinop Oadd
                                                   (Etempvar _t'18 (tptr tschar))
                                                   (Etempvar _t'19 tulong)
                                                   (tptr tschar))
                                                 (Etempvar _p (tptr tschar))
                                                 tint)
                                    (Ssequence
                                      (Sset _t'23
                                        (Efield
                                          (Ederef
                                            (Etempvar _value (tptr (Tstruct _ist noattr)))
                                            (Tstruct _ist noattr)) _ptr
                                          (tptr tschar)))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _value (tptr (Tstruct _ist noattr)))
                                            (Tstruct _ist noattr)) _len
                                          tulong)
                                        (Ebinop Osub
                                          (Etempvar _n (tptr tschar))
                                          (Etempvar _t'23 (tptr tschar))
                                          tlong)))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'21
                                          (Efield
                                            (Ederef
                                              (Etempvar _value (tptr (Tstruct _ist noattr)))
                                              (Tstruct _ist noattr)) _len
                                            tulong))
                                        (Sifthenelse (Etempvar _t'21 tulong)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'7
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _value (tptr (Tstruct _ist noattr)))
                                                    (Tstruct _ist noattr))
                                                  _len tulong))
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _value (tptr (Tstruct _ist noattr)))
                                                    (Tstruct _ist noattr))
                                                  _len tulong)
                                                (Ebinop Oadd
                                                  (Etempvar _t'7 tulong)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tulong)))
                                            (Ssequence
                                              (Sset _t'22
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _value (tptr (Tstruct _ist noattr)))
                                                    (Tstruct _ist noattr))
                                                  _ptr (tptr tschar)))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _t'22 (tptr tschar))
                                                    (Etempvar _t'7 tulong)
                                                    (tptr tschar)) tschar)
                                                (Econst_int (Int.repr 44) tint))))
                                          Sskip))
                                      (Ssequence
                                        (Sset _t'20
                                          (Efield
                                            (Ederef
                                              (Etempvar _value (tptr (Tstruct _ist noattr)))
                                              (Tstruct _ist noattr)) _ptr
                                            (tptr tschar)))
                                        (Scall None
                                          (Evar _istcat (Tfunction
                                                          ((tptr (Tstruct _ist noattr)) ::
                                                           (Tstruct _ist noattr) ::
                                                           tulong :: nil)
                                                          tlong cc_default))
                                          ((Etempvar _value (tptr (Tstruct _ist noattr))) ::
                                           (Evar _word (Tstruct _ist noattr)) ::
                                           (Ebinop Osub
                                             (Etempvar _e (tptr tschar))
                                             (Etempvar _t'20 (tptr tschar))
                                             tlong) :: nil)))))))
                              Sskip))
                          (Slabel _skip_val
                            (Ssequence
                              (Ssequence
                                (Sset _t'8
                                  (Ecast (Etempvar _n (tptr tschar))
                                    (tptr tschar)))
                                (Sset _p (Etempvar _t'8 (tptr tschar))))
                              (Sassign
                                (Efield (Evar _word (Tstruct _ist noattr))
                                  _ptr (tptr tschar))
                                (Etempvar _t'8 (tptr tschar))))))))))))
            Sskip)
          (Ssequence
            (Ssequence
              (Sset _t'14
                (Efield
                  (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                    (Tstruct _h1m noattr)) _flags tuint))
              (Sifthenelse (Ebinop Oand (Etempvar _t'14 tuint)
                             (Econst_int (Int.repr 4096) tint) tuint)
                (Ssequence
                  (Sset _t'15
                    (Efield
                      (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr)) _ptr (tptr tschar)))
                  (Ssequence
                    (Sset _t'16
                      (Efield
                        (Ederef
                          (Etempvar _value (tptr (Tstruct _ist noattr)))
                          (Tstruct _ist noattr)) _len tulong))
                    (Sset _t'9
                      (Ecast
                        (Ebinop Olt
                          (Ebinop Oadd (Etempvar _t'15 (tptr tschar))
                            (Etempvar _t'16 tulong) (tptr tschar))
                          (Etempvar _e (tptr tschar)) tint) tbool))))
                (Sset _t'9 (Econst_int (Int.repr 0) tint))))
            (Sifthenelse (Etempvar _t'9 tint)
              (Ssequence
                (Sset _t'10
                  (Efield
                    (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                      (Tstruct _ist noattr)) _ptr (tptr tschar)))
                (Ssequence
                  (Sset _t'11
                    (Efield
                      (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr)) _len tulong))
                  (Ssequence
                    (Sset _t'12
                      (Efield
                        (Ederef
                          (Etempvar _value (tptr (Tstruct _ist noattr)))
                          (Tstruct _ist noattr)) _ptr (tptr tschar)))
                    (Ssequence
                      (Sset _t'13
                        (Efield
                          (Ederef
                            (Etempvar _value (tptr (Tstruct _ist noattr)))
                            (Tstruct _ist noattr)) _len tulong))
                      (Scall None
                        (Evar _memset (Tfunction
                                        ((tptr tvoid) :: tint :: tulong ::
                                         nil) (tptr tvoid) cc_default))
                        ((Ebinop Oadd (Etempvar _t'10 (tptr tschar))
                           (Etempvar _t'11 tulong) (tptr tschar)) ::
                         (Econst_int (Int.repr 32) tint) ::
                         (Ebinop Osub (Etempvar _e (tptr tschar))
                           (Ebinop Oadd (Etempvar _t'12 (tptr tschar))
                             (Etempvar _t'13 tulong) (tptr tschar)) tlong) ::
                         nil))))))
              Sskip)))))))
|}.

Definition f_h1_parse_upgrade_header := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_value, (tptr (Tstruct _ist noattr))) :: nil);
  fn_vars := ((_word, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_e, (tptr tschar)) :: (_n, (tptr tschar)) ::
               (_p, (tptr tschar)) :: (_t'13, tulong) :: (_t'12, tint) ::
               (_t'11, (tptr tschar)) :: (_t'10, tulong) :: (_t'9, tint) ::
               (_t'8, tint) :: (_t'7, tint) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr tschar)) ::
               (_t'44, (tptr tschar)) :: (_t'43, tulong) ::
               (_t'42, (tptr tschar)) :: (_t'41, (tptr tschar)) ::
               (_t'40, tuchar) :: (_t'39, tschar) ::
               (_t'38, (tptr tschar)) :: (_t'37, (tptr tschar)) ::
               (_t'36, (tptr tschar)) :: (_t'35, tuchar) ::
               (_t'34, tschar) :: (_t'33, tulong) ::
               (_t'32, (tptr tschar)) :: (_t'31, tulong) ::
               (_t'30, tulong) :: (_t'29, tuint) :: (_t'28, tuint) ::
               (_t'27, (tptr tschar)) :: (_t'26, (tptr tschar)) ::
               (_t'25, tulong) :: (_t'24, (tptr tschar)) ::
               (_t'23, tulong) :: (_t'22, (tptr tschar)) ::
               (_t'21, tulong) :: (_t'20, (tptr tschar)) :: (_t'19, tuint) ::
               (_t'18, tulong) :: (_t'17, (tptr tschar)) ::
               (_t'16, tulong) :: (_t'15, (tptr tschar)) :: (_t'14, tuint) ::
               nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'44
      (Efield
        (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
          (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Sassign (Efield (Evar _word (Tstruct _ist noattr)) _ptr (tptr tschar))
      (Ebinop Osub (Etempvar _t'44 (tptr tschar))
        (Econst_int (Int.repr 1) tint) (tptr tschar))))
  (Ssequence
    (Sset _p
      (Efield
        (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
          (Tstruct _ist noattr)) _ptr (tptr tschar)))
    (Ssequence
      (Ssequence
        (Sset _t'42
          (Efield
            (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
              (Tstruct _ist noattr)) _ptr (tptr tschar)))
        (Ssequence
          (Sset _t'43
            (Efield
              (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                (Tstruct _ist noattr)) _len tulong))
          (Sset _e
            (Ebinop Oadd (Etempvar _t'42 (tptr tschar))
              (Etempvar _t'43 tulong) (tptr tschar)))))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
              (Tstruct _ist noattr)) _len tulong)
          (Econst_int (Int.repr 0) tint))
        (Ssequence
          (Sloop
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'41
                      (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                        (tptr tschar)))
                    (Sset _t'1
                      (Ecast
                        (Ebinop Oadd (Etempvar _t'41 (tptr tschar))
                          (Econst_int (Int.repr 1) tint) (tptr tschar))
                        (tptr tschar))))
                  (Sassign
                    (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                      (tptr tschar)) (Etempvar _t'1 (tptr tschar))))
                (Sifthenelse (Ebinop Olt (Etempvar _t'1 (tptr tschar))
                               (Etempvar _e (tptr tschar)) tint)
                  Sskip
                  Sbreak))
              (Ssequence
                (Ssequence
                  (Sset _t'38
                    (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                      (tptr tschar)))
                  (Ssequence
                    (Sset _t'39
                      (Ederef (Etempvar _t'38 (tptr tschar)) tschar))
                    (Ssequence
                      (Sset _t'40
                        (Ederef
                          (Ebinop Oadd
                            (Evar _http_char_classes (tarray tuchar 256))
                            (Ecast (Etempvar _t'39 tschar) tuchar)
                            (tptr tuchar)) tuchar))
                      (Sifthenelse (Ebinop Oand (Etempvar _t'40 tuchar)
                                     (Econst_int (Int.repr 4) tint) tint)
                        Scontinue
                        Sskip))))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'37
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Scall (Some _t'2)
                        (Evar _http_find_hdr_value_end (Tfunction
                                                         ((tptr tschar) ::
                                                          (tptr tschar) ::
                                                          nil) (tptr tschar)
                                                         cc_default))
                        ((Etempvar _t'37 (tptr tschar)) ::
                         (Etempvar _e (tptr tschar)) :: nil)))
                    (Sset _n (Etempvar _t'2 (tptr tschar))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'36
                        (Efield (Evar _word (Tstruct _ist noattr)) _ptr
                          (tptr tschar)))
                      (Sassign
                        (Efield (Evar _word (Tstruct _ist noattr)) _len
                          tulong)
                        (Ebinop Osub (Etempvar _n (tptr tschar))
                          (Etempvar _t'36 (tptr tschar)) tlong)))
                    (Ssequence
                      (Sloop
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'31
                                (Efield (Evar _word (Tstruct _ist noattr))
                                  _len tulong))
                              (Sifthenelse (Etempvar _t'31 tulong)
                                (Ssequence
                                  (Sset _t'32
                                    (Efield
                                      (Evar _word (Tstruct _ist noattr)) _ptr
                                      (tptr tschar)))
                                  (Ssequence
                                    (Sset _t'33
                                      (Efield
                                        (Evar _word (Tstruct _ist noattr))
                                        _len tulong))
                                    (Ssequence
                                      (Sset _t'34
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _t'32 (tptr tschar))
                                            (Ebinop Osub
                                              (Etempvar _t'33 tulong)
                                              (Econst_int (Int.repr 1) tint)
                                              tulong) (tptr tschar)) tschar))
                                      (Ssequence
                                        (Sset _t'35
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _http_char_classes (tarray tuchar 256))
                                              (Ecast (Etempvar _t'34 tschar)
                                                tuchar) (tptr tuchar))
                                            tuchar))
                                        (Sset _t'3
                                          (Ecast
                                            (Ebinop Oand
                                              (Etempvar _t'35 tuchar)
                                              (Econst_int (Int.repr 4) tint)
                                              tint) tbool))))))
                                (Sset _t'3 (Econst_int (Int.repr 0) tint))))
                            (Sifthenelse (Etempvar _t'3 tint) Sskip Sbreak))
                          (Ssequence
                            (Sset _t'30
                              (Efield (Evar _word (Tstruct _ist noattr)) _len
                                tulong))
                            (Sassign
                              (Efield (Evar _word (Tstruct _ist noattr)) _len
                                tulong)
                              (Ebinop Osub (Etempvar _t'30 tulong)
                                (Econst_int (Int.repr 1) tint) tulong))))
                        Sskip)
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Scall None
                              (Evar _ist2 (Tfunction
                                            ((tptr (Tstruct _ist noattr)) ::
                                             (tptr tvoid) :: tulong :: nil)
                                            tvoid
                                            {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                              ((Eaddrof (Evar __res__3 (Tstruct _ist noattr))
                                 (tptr (Tstruct _ist noattr))) ::
                               (Evar ___stringlit_17 (tarray tschar 10)) ::
                               (Ebinop Osub
                                 (Esizeof (tarray tschar 10) tulong)
                                 (Econst_int (Int.repr 1) tint) tulong) ::
                               nil))
                            (Scall (Some _t'9)
                              (Evar _isteqi (Tfunction
                                              ((Tstruct _ist noattr) ::
                                               (Tstruct _ist noattr) :: nil)
                                              tint cc_default))
                              ((Evar _word (Tstruct _ist noattr)) ::
                               (Evar __res__3 (Tstruct _ist noattr)) :: nil)))
                          (Sifthenelse (Etempvar _t'9 tint)
                            (Ssequence
                              (Sset _t'29
                                (Efield
                                  (Ederef
                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                    (Tstruct _h1m noattr)) _flags tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                    (Tstruct _h1m noattr)) _flags tuint)
                                (Ebinop Oor (Etempvar _t'29 tuint)
                                  (Econst_int (Int.repr 32768) tint) tuint)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'28
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _flags tuint))
                                (Sifthenelse (Ebinop Oand
                                               (Etempvar _t'28 tuint)
                                               (Econst_int (Int.repr 4096) tint)
                                               tuint)
                                  (Ssequence
                                    (Ssequence
                                      (Scall None
                                        (Evar _ist2 (Tfunction
                                                      ((tptr (Tstruct _ist noattr)) ::
                                                       (tptr tvoid) ::
                                                       tulong :: nil) tvoid
                                                      {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                        ((Eaddrof
                                           (Evar __res__2 (Tstruct _ist noattr))
                                           (tptr (Tstruct _ist noattr))) ::
                                         (Evar ___stringlit_19 (tarray tschar 4)) ::
                                         (Ebinop Osub
                                           (Esizeof (tarray tschar 4) tulong)
                                           (Econst_int (Int.repr 1) tint)
                                           tulong) :: nil))
                                      (Scall (Some _t'7)
                                        (Evar _isteqi (Tfunction
                                                        ((Tstruct _ist noattr) ::
                                                         (Tstruct _ist noattr) ::
                                                         nil) tint
                                                        cc_default))
                                        ((Evar _word (Tstruct _ist noattr)) ::
                                         (Evar __res__2 (Tstruct _ist noattr)) ::
                                         nil)))
                                    (Sifthenelse (Etempvar _t'7 tint)
                                      (Sset _t'6
                                        (Ecast (Econst_int (Int.repr 1) tint)
                                          tbool))
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Scall None
                                              (Evar _ist2 (Tfunction
                                                            ((tptr (Tstruct _ist noattr)) ::
                                                             (tptr tvoid) ::
                                                             tulong :: nil)
                                                            tvoid
                                                            {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                              ((Eaddrof
                                                 (Evar __res__1 (Tstruct _ist noattr))
                                                 (tptr (Tstruct _ist noattr))) ::
                                               (Evar ___stringlit_18 (tarray tschar 3)) ::
                                               (Ebinop Osub
                                                 (Esizeof (tarray tschar 3) tulong)
                                                 (Econst_int (Int.repr 1) tint)
                                                 tulong) :: nil))
                                            (Scall (Some _t'8)
                                              (Evar _isteqi (Tfunction
                                                              ((Tstruct _ist noattr) ::
                                                               (Tstruct _ist noattr) ::
                                                               nil) tint
                                                              cc_default))
                                              ((Evar _word (Tstruct _ist noattr)) ::
                                               (Evar __res__1 (Tstruct _ist noattr)) ::
                                               nil)))
                                          (Sset _t'6
                                            (Ecast (Etempvar _t'8 tint)
                                              tbool)))
                                        (Sset _t'6
                                          (Ecast (Etempvar _t'6 tint) tbool)))))
                                  (Sset _t'6 (Econst_int (Int.repr 0) tint))))
                              (Sifthenelse (Etempvar _t'6 tint)
                                (Sgoto _skip_val)
                                (Ssequence
                                  (Ssequence
                                    (Scall None
                                      (Evar _ist2 (Tfunction
                                                    ((tptr (Tstruct _ist noattr)) ::
                                                     (tptr tvoid) ::
                                                     tulong :: nil) tvoid
                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                      ((Eaddrof
                                         (Evar __res (Tstruct _ist noattr))
                                         (tptr (Tstruct _ist noattr))) ::
                                       (Evar ___stringlit_20 (tarray tschar 13)) ::
                                       (Ebinop Osub
                                         (Esizeof (tarray tschar 13) tulong)
                                         (Econst_int (Int.repr 1) tint)
                                         tulong) :: nil))
                                    (Scall (Some _t'5)
                                      (Evar _isteqi (Tfunction
                                                      ((Tstruct _ist noattr) ::
                                                       (Tstruct _ist noattr) ::
                                                       nil) tint cc_default))
                                      ((Evar _word (Tstruct _ist noattr)) ::
                                       (Evar __res (Tstruct _ist noattr)) ::
                                       nil)))
                                  (Sifthenelse (Eunop Onotbool
                                                 (Etempvar _t'5 tint) tint)
                                    (Ssequence
                                      (Scall (Some _t'4)
                                        (Evar _http_harden_fn (Tfunction
                                                                (tuint ::
                                                                 nil) tint
                                                                cc_default))
                                        ((Econst_int (Int.repr 262144) tint) ::
                                         nil))
                                      (Sifthenelse (Etempvar _t'4 tint)
                                        (Sgoto _skip_val)
                                        Sskip))
                                    Sskip))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'22
                              (Efield
                                (Ederef
                                  (Etempvar _value (tptr (Tstruct _ist noattr)))
                                  (Tstruct _ist noattr)) _ptr (tptr tschar)))
                            (Ssequence
                              (Sset _t'23
                                (Efield
                                  (Ederef
                                    (Etempvar _value (tptr (Tstruct _ist noattr)))
                                    (Tstruct _ist noattr)) _len tulong))
                              (Sifthenelse (Ebinop Oeq
                                             (Ebinop Oadd
                                               (Etempvar _t'22 (tptr tschar))
                                               (Etempvar _t'23 tulong)
                                               (tptr tschar))
                                             (Etempvar _p (tptr tschar))
                                             tint)
                                (Ssequence
                                  (Sset _t'27
                                    (Efield
                                      (Ederef
                                        (Etempvar _value (tptr (Tstruct _ist noattr)))
                                        (Tstruct _ist noattr)) _ptr
                                      (tptr tschar)))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _value (tptr (Tstruct _ist noattr)))
                                        (Tstruct _ist noattr)) _len tulong)
                                    (Ebinop Osub (Etempvar _n (tptr tschar))
                                      (Etempvar _t'27 (tptr tschar)) tlong)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'25
                                      (Efield
                                        (Ederef
                                          (Etempvar _value (tptr (Tstruct _ist noattr)))
                                          (Tstruct _ist noattr)) _len tulong))
                                    (Sifthenelse (Etempvar _t'25 tulong)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'10
                                            (Efield
                                              (Ederef
                                                (Etempvar _value (tptr (Tstruct _ist noattr)))
                                                (Tstruct _ist noattr)) _len
                                              tulong))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _value (tptr (Tstruct _ist noattr)))
                                                (Tstruct _ist noattr)) _len
                                              tulong)
                                            (Ebinop Oadd
                                              (Etempvar _t'10 tulong)
                                              (Econst_int (Int.repr 1) tint)
                                              tulong)))
                                        (Ssequence
                                          (Sset _t'26
                                            (Efield
                                              (Ederef
                                                (Etempvar _value (tptr (Tstruct _ist noattr)))
                                                (Tstruct _ist noattr)) _ptr
                                              (tptr tschar)))
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _t'26 (tptr tschar))
                                                (Etempvar _t'10 tulong)
                                                (tptr tschar)) tschar)
                                            (Econst_int (Int.repr 44) tint))))
                                      Sskip))
                                  (Ssequence
                                    (Sset _t'24
                                      (Efield
                                        (Ederef
                                          (Etempvar _value (tptr (Tstruct _ist noattr)))
                                          (Tstruct _ist noattr)) _ptr
                                        (tptr tschar)))
                                    (Scall None
                                      (Evar _istcat (Tfunction
                                                      ((tptr (Tstruct _ist noattr)) ::
                                                       (Tstruct _ist noattr) ::
                                                       tulong :: nil) tlong
                                                      cc_default))
                                      ((Etempvar _value (tptr (Tstruct _ist noattr))) ::
                                       (Evar _word (Tstruct _ist noattr)) ::
                                       (Ebinop Osub
                                         (Etempvar _e (tptr tschar))
                                         (Etempvar _t'24 (tptr tschar))
                                         tlong) :: nil)))))))
                          (Slabel _skip_val
                            (Ssequence
                              (Ssequence
                                (Sset _t'11
                                  (Ecast (Etempvar _n (tptr tschar))
                                    (tptr tschar)))
                                (Sset _p (Etempvar _t'11 (tptr tschar))))
                              (Sassign
                                (Efield (Evar _word (Tstruct _ist noattr))
                                  _ptr (tptr tschar))
                                (Etempvar _t'11 (tptr tschar))))))))))))
            Sskip)
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'19
                  (Efield
                    (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                      (Tstruct _h1m noattr)) _flags tuint))
                (Sifthenelse (Ebinop Oand (Etempvar _t'19 tuint)
                               (Econst_int (Int.repr 4096) tint) tuint)
                  (Ssequence
                    (Sset _t'20
                      (Efield
                        (Ederef
                          (Etempvar _value (tptr (Tstruct _ist noattr)))
                          (Tstruct _ist noattr)) _ptr (tptr tschar)))
                    (Ssequence
                      (Sset _t'21
                        (Efield
                          (Ederef
                            (Etempvar _value (tptr (Tstruct _ist noattr)))
                            (Tstruct _ist noattr)) _len tulong))
                      (Sset _t'12
                        (Ecast
                          (Ebinop Olt
                            (Ebinop Oadd (Etempvar _t'20 (tptr tschar))
                              (Etempvar _t'21 tulong) (tptr tschar))
                            (Etempvar _e (tptr tschar)) tint) tbool))))
                  (Sset _t'12 (Econst_int (Int.repr 0) tint))))
              (Sifthenelse (Etempvar _t'12 tint)
                (Ssequence
                  (Sset _t'15
                    (Efield
                      (Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                        (Tstruct _ist noattr)) _ptr (tptr tschar)))
                  (Ssequence
                    (Sset _t'16
                      (Efield
                        (Ederef
                          (Etempvar _value (tptr (Tstruct _ist noattr)))
                          (Tstruct _ist noattr)) _len tulong))
                    (Ssequence
                      (Sset _t'17
                        (Efield
                          (Ederef
                            (Etempvar _value (tptr (Tstruct _ist noattr)))
                            (Tstruct _ist noattr)) _ptr (tptr tschar)))
                      (Ssequence
                        (Sset _t'18
                          (Efield
                            (Ederef
                              (Etempvar _value (tptr (Tstruct _ist noattr)))
                              (Tstruct _ist noattr)) _len tulong))
                        (Scall None
                          (Evar _memset (Tfunction
                                          ((tptr tvoid) :: tint :: tulong ::
                                           nil) (tptr tvoid) cc_default))
                          ((Ebinop Oadd (Etempvar _t'15 (tptr tschar))
                             (Etempvar _t'16 tulong) (tptr tschar)) ::
                           (Econst_int (Int.repr 32) tint) ::
                           (Ebinop Osub (Etempvar _e (tptr tschar))
                             (Ebinop Oadd (Etempvar _t'17 (tptr tschar))
                               (Etempvar _t'18 tulong) (tptr tschar)) tlong) ::
                           nil))))))
                Sskip))
            (Ssequence
              (Scall (Some _t'13)
                (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil)
                                tulong cc_default))
                ((Ederef (Etempvar _value (tptr (Tstruct _ist noattr)))
                   (Tstruct _ist noattr)) :: nil))
              (Sifthenelse (Etempvar _t'13 tulong)
                (Ssequence
                  (Sset _t'14
                    (Efield
                      (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                        (Tstruct _h1m noattr)) _flags tuint))
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                        (Tstruct _h1m noattr)) _flags tuint)
                    (Ebinop Oor (Etempvar _t'14 tuint)
                      (Econst_int (Int.repr 262144) tint) tuint)))
                Sskip))))))))
|}.

Definition f_h1_headers_to_hdr_list := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_start, (tptr tschar)) :: (_stop, (tptr tschar)) ::
                (_hdr, (tptr (Tstruct _http_hdr noattr))) ::
                (_hdr_num, tuint) ::
                (_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_slp, (tptr (Tunion _h1_sl noattr))) :: nil);
  fn_vars := ((_sl, (Tunion _h1_sl noattr)) :: (_n, (Tstruct _ist noattr)) ::
              (_v, (Tstruct _ist noattr)) :: (_body_len, tulong) ::
              (_parser, (Tstruct _http_uri_parser noattr)) ::
              (_scheme, (Tstruct _ist noattr)) ::
              (_authority, (Tstruct _ist noattr)) ::
              (_host__1, (Tstruct _ist noattr)) ::
              (_uri_host, (Tstruct _ist noattr)) ::
              (_uri_port, (Tstruct _ist noattr)) ::
              (_new_host, (Tstruct _ist noattr)) ::
              (_port, (Tstruct _ist noattr)) ::
              (__res, (Tstruct _ist noattr)) ::
              (__res__1, (Tstruct _ist noattr)) ::
              (__res__2, (Tstruct _ist noattr)) ::
              (__res__3, (Tstruct _ist noattr)) ::
              (__res__4, (Tstruct _ist noattr)) ::
              (__res__5, (Tstruct _ist noattr)) ::
              (__res__6, (Tstruct _ist noattr)) ::
              (__res__7, (Tstruct _ist noattr)) ::
              (__res__8, (Tstruct _ist noattr)) ::
              (__res__9, (Tstruct _ist noattr)) ::
              (__res__10, (Tstruct _http_uri_parser noattr)) ::
              (__res__11, (Tstruct _ist noattr)) ::
              (__res__12, (Tstruct _ist noattr)) ::
              (__res__13, (Tstruct _ist noattr)) ::
              (__res__14, (Tstruct _ist noattr)) ::
              (__res__15, (Tstruct _ist noattr)) ::
              (__res__16, (Tstruct _ist noattr)) ::
              (__res__17, (Tstruct _ist noattr)) ::
              (__res__18, (Tstruct _ist noattr)) ::
              (__res__19, (Tstruct _ist noattr)) ::
              (__res__20, (Tstruct _ist noattr)) ::
              (__res__21, (Tstruct _ist noattr)) ::
              (__res__22, (Tstruct _ist noattr)) ::
              (__res__23, (Tstruct _ist noattr)) ::
              (__res__24, (Tstruct _ist noattr)) ::
              (__res__25, (Tstruct _ist noattr)) ::
              (__res__26, (Tstruct _ist noattr)) ::
              (__res__27, (Tstruct _ist noattr)) :: nil);
  fn_temps := ((_state, tint) :: (_ptr, (tptr tschar)) ::
               (_end, (tptr tschar)) :: (_hdr_count, tuint) ::
               (_skip, tuint) :: (_sol, tuint) :: (_col, tuint) ::
               (_eol, tuint) :: (_sov, tuint) :: (_skip_update, tint) ::
               (_restarting, tint) :: (_host_idx, tint) :: (_ret, tint) ::
               (_i, tulong) :: (_ret__1, tint) :: (_bad_authority, tint) ::
               (_host, (tptr (Tstruct _ist noattr))) :: (_t'166, tulong) ::
               (_t'165, tuint) :: (_t'164, tuint) :: (_t'163, tint) ::
               (_t'162, tint) :: (_t'161, tuint) :: (_t'160, tint) ::
               (_t'159, tint) :: (_t'158, tint) :: (_t'157, tint) ::
               (_t'156, tint) :: (_t'155, tulong) :: (_t'154, tint) ::
               (_t'153, tint) :: (_t'152, tint) :: (_t'151, tint) ::
               (_t'150, tulong) :: (_t'149, tint) :: (_t'148, tint) ::
               (_t'147, tint) :: (_t'146, tint) :: (_t'145, tint) ::
               (_t'144, tulong) :: (_t'143, tint) :: (_t'142, tint) ::
               (_t'141, tint) :: (_t'140, tint) :: (_t'139, tint) ::
               (_t'138, tint) :: (_t'137, tint) :: (_t'136, tint) ::
               (_t'135, tint) :: (_t'134, tulong) :: (_t'133, tint) ::
               (_t'132, tint) :: (_t'131, tulong) ::
               (_t'130, (tptr tschar)) :: (_t'129, tint) ::
               (_t'128, (tptr tschar)) :: (_t'127, tulong) ::
               (_t'126, tulong) :: (_t'125, (tptr tschar)) ::
               (_t'124, (tptr tschar)) :: (_t'123, tint) :: (_t'122, tint) ::
               (_t'121, tint) :: (_t'120, tint) :: (_t'119, tulong) ::
               (_t'118, tint) :: (_t'117, tint) :: (_t'116, tuint) ::
               (_t'115, (tptr tschar)) :: (_t'114, tuint) ::
               (_t'113, tint) :: (_t'112, tint) :: (_t'111, tint) ::
               (_t'110, tint) :: (_t'109, tint) :: (_t'108, tint) ::
               (_t'107, tint) :: (_t'106, tint) :: (_t'105, tint) ::
               (_t'104, tulong) :: (_t'103, tint) :: (_t'102, tint) ::
               (_t'101, tint) :: (_t'100, tint) :: (_t'99, tint) ::
               (_t'98, tint) :: (_t'97, tint) :: (_t'96, tint) ::
               (_t'95, tint) :: (_t'94, tint) :: (_t'93, tint) ::
               (_t'92, tint) :: (_t'91, tint) :: (_t'90, tint) ::
               (_t'89, tulong) :: (_t'88, tint) :: (_t'87, tint) ::
               (_t'86, tint) :: (_t'85, tulong) :: (_t'84, tint) ::
               (_t'83, tint) :: (_t'82, tint) :: (_t'81, tint) ::
               (_t'80, tint) :: (_t'79, tint) :: (_t'78, (tptr tschar)) ::
               (_t'77, (tptr tschar)) :: (_t'76, tint) :: (_t'75, tint) ::
               (_t'74, tint) :: (_t'73, (tptr tschar)) :: (_t'72, tint) ::
               (_t'71, tint) :: (_t'70, tint) :: (_t'69, (tptr tschar)) ::
               (_t'68, (tptr tschar)) :: (_t'67, (tptr tschar)) ::
               (_t'66, (tptr tschar)) :: (_t'65, tint) :: (_t'64, tint) ::
               (_t'63, tint) :: (_t'62, (tptr tschar)) ::
               (_t'61, (tptr tschar)) :: (_t'60, tint) :: (_t'59, tint) ::
               (_t'58, tint) :: (_t'57, tint) :: (_t'56, tint) ::
               (_t'55, tint) :: (_t'54, tint) :: (_t'53, (tptr tschar)) ::
               (_t'52, (tptr tschar)) :: (_t'51, (tptr tschar)) ::
               (_t'50, tuint) :: (_t'49, (tptr tschar)) ::
               (_t'48, (tptr tschar)) :: (_t'47, (tptr tschar)) ::
               (_t'46, tint) :: (_t'45, (tptr tschar)) :: (_t'44, tint) ::
               (_t'43, tint) :: (_t'42, tint) :: (_t'41, (tptr tschar)) ::
               (_t'40, (tptr tschar)) :: (_t'39, tint) :: (_t'38, tint) ::
               (_t'37, (tptr tschar)) :: (_t'36, (tptr tschar)) ::
               (_t'35, (tptr tschar)) :: (_t'34, (tptr tschar)) ::
               (_t'33, (tptr tschar)) :: (_t'32, (tptr tschar)) ::
               (_t'31, tuint) :: (_t'30, tuint) :: (_t'29, tint) ::
               (_t'28, (tptr tschar)) :: (_t'27, (tptr tschar)) ::
               (_t'26, (tptr tschar)) :: (_t'25, tint) ::
               (_t'24, (tptr tschar)) :: (_t'23, (tptr tschar)) ::
               (_t'22, tint) :: (_t'21, (tptr tschar)) :: (_t'20, tint) ::
               (_t'19, (tptr tschar)) :: (_t'18, tint) ::
               (_t'17, (tptr tschar)) :: (_t'16, tint) :: (_t'15, tint) ::
               (_t'14, (tptr tschar)) :: (_t'13, (tptr tschar)) ::
               (_t'12, (tptr tschar)) :: (_t'11, tint) ::
               (_t'10, (Tstruct _ist noattr)) ::
               (_t'9, (Tstruct _ist noattr)) :: (_t'8, tint) ::
               (_t'7, tulong) :: (_t'6, tuint) :: (_t'5, tint) ::
               (_t'4, tuint) :: (_t'3, tuint) :: (_t'2, tuint) ::
               (_t'1, tuint) :: (_t'411, tuint) :: (_t'410, tint) ::
               (_t'409, tint) :: (_t'408, tuint) :: (_t'407, tuint) ::
               (_t'406, tuchar) :: (_t'405, tschar) :: (_t'404, tuchar) ::
               (_t'403, tschar) :: (_t'402, tschar) :: (_t'401, tschar) ::
               (_t'400, tschar) :: (_t'399, tuchar) :: (_t'398, tschar) ::
               (_t'397, (tptr tschar)) :: (_t'396, tulong) ::
               (_t'395, tuchar) :: (_t'394, tschar) ::
               (_t'393, (tptr tschar)) :: (_t'392, tulong) ::
               (_t'391, (tptr tschar)) :: (_t'390, (tptr tschar)) ::
               (_t'389, tuchar) :: (_t'388, tschar) :: (_t'387, tuchar) ::
               (_t'386, tschar) :: (_t'385, tuchar) :: (_t'384, tschar) ::
               (_t'383, tuint) :: (_t'382, tint) :: (_t'381, tint) ::
               (_t'380, tschar) :: (_t'379, tschar) ::
               (_t'378, (tptr tschar)) :: (_t'377, tuchar) ::
               (_t'376, tschar) :: (_t'375, tuint) :: (_t'374, tint) ::
               (_t'373, tint) :: (_t'372, tschar) :: (_t'371, tuchar) ::
               (_t'370, tschar) :: (_t'369, tuchar) :: (_t'368, tschar) ::
               (_t'367, tuchar) :: (_t'366, tschar) :: (_t'365, tuchar) ::
               (_t'364, tschar) :: (_t'363, (tptr tschar)) ::
               (_t'362, tschar) :: (_t'361, (tptr tschar)) ::
               (_t'360, tschar) :: (_t'359, (tptr tschar)) ::
               (_t'358, tschar) :: (_t'357, (tptr tschar)) ::
               (_t'356, tulong) :: (_t'355, tuint) :: (_t'354, tuint) ::
               (_t'353, tuint) :: (_t'352, tschar) :: (_t'351, tuchar) ::
               (_t'350, tschar) :: (_t'349, tulong) :: (_t'348, tschar) ::
               (_t'347, tuchar) :: (_t'346, tschar) :: (_t'345, tuchar) ::
               (_t'344, tschar) :: (_t'343, tschar) :: (_t'342, tschar) ::
               (_t'341, tuchar) :: (_t'340, tschar) ::
               (_t'339, (tptr tschar)) :: (_t'338, tulong) ::
               (_t'337, tschar) :: (_t'336, (tptr tschar)) ::
               (_t'335, tschar) :: (_t'334, (tptr tschar)) ::
               (_t'333, tschar) :: (_t'332, (tptr tschar)) ::
               (_t'331, tuint) :: (_t'330, tuchar) :: (_t'329, tschar) ::
               (_t'328, tuchar) :: (_t'327, tschar) :: (_t'326, tuchar) ::
               (_t'325, tschar) :: (_t'324, (tptr tschar)) ::
               (_t'323, tint) :: (_t'322, tushort) :: (_t'321, tuint) ::
               (_t'320, tint) :: (_t'319, tschar) :: (_t'318, tushort) ::
               (_t'317, tuchar) :: (_t'316, tschar) :: (_t'315, tuchar) ::
               (_t'314, tschar) :: (_t'313, (tptr tschar)) ::
               (_t'312, tuint) :: (_t'311, tint) :: (_t'310, tint) ::
               (_t'309, tulong) :: (_t'308, tuchar) :: (_t'307, tschar) ::
               (_t'306, (tptr tschar)) :: (_t'305, tuchar) ::
               (_t'304, tschar) :: (_t'303, tuchar) :: (_t'302, tschar) ::
               (_t'301, tuchar) :: (_t'300, tschar) ::
               (_t'299, (tptr tschar)) :: (_t'298, tuint) ::
               (_t'297, tschar) :: (_t'296, tschar) :: (_t'295, tuchar) ::
               (_t'294, tschar) :: (_t'293, tschar) :: (_t'292, tschar) ::
               (_t'291, tuint) :: (_t'290, tschar) :: (_t'289, tint) ::
               (_t'288, tint) :: (_t'287, tschar) :: (_t'286, tuchar) ::
               (_t'285, tschar) :: (_t'284, tschar) :: (_t'283, tschar) ::
               (_t'282, tint) :: (_t'281, tuint) :: (_t'280, tuint) ::
               (_t'279, tuint) :: (_t'278, tuint) :: (_t'277, tint) ::
               (_t'276, tuchar) :: (_t'275, tschar) :: (_t'274, tuchar) ::
               (_t'273, tschar) :: (_t'272, tschar) :: (_t'271, tschar) ::
               (_t'270, tuchar) :: (_t'269, tschar) :: (_t'268, tschar) ::
               (_t'267, tschar) :: (_t'266, tuint) :: (_t'265, tuint) ::
               (_t'264, tint) :: (_t'263, tuint) :: (_t'262, tuint) ::
               (_t'261, tint) :: (_t'260, tschar) :: (_t'259, tschar) ::
               (_t'258, tuchar) :: (_t'257, tschar) :: (_t'256, tschar) ::
               (_t'255, tschar) :: (_t'254, tuchar) :: (_t'253, tschar) ::
               (_t'252, tuchar) :: (_t'251, tschar) :: (_t'250, tuchar) ::
               (_t'249, tschar) :: (_t'248, tuchar) :: (_t'247, tschar) ::
               (_t'246, (tptr tschar)) :: (_t'245, tulong) ::
               (_t'244, tulong) :: (_t'243, tint) :: (_t'242, tint) ::
               (_t'241, tint) :: (_t'240, tuint) :: (_t'239, tschar) ::
               (_t'238, (tptr tschar)) :: (_t'237, tulong) ::
               (_t'236, tschar) :: (_t'235, (tptr tschar)) ::
               (_t'234, tschar) :: (_t'233, (tptr tschar)) ::
               (_t'232, tuint) :: (_t'231, tint) :: (_t'230, tschar) ::
               (_t'229, (tptr tschar)) :: (_t'228, tulong) ::
               (_t'227, tschar) :: (_t'226, (tptr tschar)) ::
               (_t'225, tschar) :: (_t'224, (tptr tschar)) ::
               (_t'223, tuint) :: (_t'222, tint) :: (_t'221, tuint) ::
               (_t'220, tint) :: (_t'219, tuint) :: (_t'218, tint) ::
               (_t'217, tulong) :: (_t'216, tuint) :: (_t'215, tuint) ::
               (_t'214, tulong) :: (_t'213, tulong) :: (_t'212, tulong) ::
               (_t'211, tuint) :: (_t'210, tuchar) :: (_t'209, tschar) ::
               (_t'208, tschar) :: (_t'207, tschar) :: (_t'206, tint) ::
               (_t'205, tint) :: (_t'204, tint) :: (_t'203, tuint) ::
               (_t'202, tint) :: (_t'201, (tptr tschar)) :: (_t'200, tint) ::
               (_t'199, tint) :: (_t'198, tuint) :: (_t'197, tint) ::
               (_t'196, (tptr tschar)) :: (_t'195, (tptr tschar)) ::
               (_t'194, (tptr tschar)) :: (_t'193, (tptr tschar)) ::
               (_t'192, tint) :: (_t'191, tint) :: (_t'190, tulong) ::
               (_t'189, tuint) :: (_t'188, tint) ::
               (_t'187, (tptr tschar)) :: (_t'186, tint) ::
               (_t'185, tuint) :: (_t'184, tint) ::
               (_t'183, (tptr tschar)) :: (_t'182, tint) ::
               (_t'181, tulong) :: (_t'180, tint) :: (_t'179, tuint) ::
               (_t'178, tuint) :: (_t'177, tint) :: (_t'176, tuint) ::
               (_t'175, tuint) :: (_t'174, tuint) :: (_t'173, tuint) ::
               (_t'172, tuint) :: (_t'171, tuint) :: (_t'170, tuint) ::
               (_t'169, tuint) :: (_t'168, tuint) :: (_t'167, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _skip (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Slabel _try_again
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'1
                        (Ecast (Econst_int (Int.repr 0) tint) tuint))
                      (Sset _sov (Etempvar _t'1 tuint)))
                    (Sset _t'2 (Ecast (Etempvar _t'1 tuint) tuint)))
                  (Sset _eol (Etempvar _t'2 tuint)))
                (Sset _t'3 (Ecast (Etempvar _t'2 tuint) tuint)))
              (Sset _col (Etempvar _t'3 tuint)))
            (Sset _t'4 (Ecast (Etempvar _t'3 tuint) tuint)))
          (Sset _sol (Etempvar _t'4 tuint)))
        (Sset _hdr_count (Etempvar _t'4 tuint))))
    (Ssequence
      (Sassign
        (Efield
          (Efield (Evar _sl (Tunion _h1_sl noattr)) _st
            (Tstruct __267 noattr)) _status tushort)
        (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'5 (Ecast (Econst_int (Int.repr 0) tint) tint))
            (Sset _restarting (Etempvar _t'5 tint)))
          (Sset _skip_update (Etempvar _t'5 tint)))
        (Ssequence
          (Sset _host_idx (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
          (Ssequence
            (Ssequence
              (Sset _t'408
                (Efield
                  (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                    (Tstruct _h1m noattr)) _flags tuint))
              (Sifthenelse (Ebinop Oand (Etempvar _t'408 tuint)
                             (Econst_int (Int.repr 2048) tint) tuint)
                (Ssequence
                  (Sset _state (Econst_int (Int.repr 16) tint))
                  (Ssequence
                    (Ssequence
                      (Sset _t'411
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _flags tuint))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _flags tuint)
                        (Ebinop Oand (Etempvar _t'411 tuint)
                          (Ebinop Oor
                            (Ebinop Oor
                              (Ebinop Oor
                                (Ebinop Oor
                                  (Ebinop Oor
                                    (Ebinop Oor
                                      (Ebinop Oor
                                        (Ebinop Oor
                                          (Ebinop Oor
                                            (Econst_int (Int.repr 4) tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Econst_int (Int.repr 1024) tint)
                                          tint)
                                        (Econst_int (Int.repr 2048) tint)
                                        tint)
                                      (Econst_int (Int.repr 4096) tint) tint)
                                    (Econst_int (Int.repr 8192) tint) tint)
                                  (Econst_int (Int.repr 16384) tint) tint)
                                (Econst_int (Int.repr 32) tint) tint)
                              (Econst_int (Int.repr 64) tint) tint)
                            (Econst_int (Int.repr 16) tint) tint) tuint)))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'6
                              (Ecast (Econst_int (Int.repr 0) tint) tuint))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _next tuint)
                              (Etempvar _t'6 tuint)))
                          (Sset _t'7 (Ecast (Etempvar _t'6 tuint) tulong)))
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                              (Tstruct _h1m noattr)) _body_len tulong)
                          (Etempvar _t'7 tulong)))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _curr_len tulong)
                        (Etempvar _t'7 tulong)))))
                (Ssequence
                  (Sset _state
                    (Efield
                      (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                        (Tstruct _h1m noattr)) _state tint))
                  (Ssequence
                    (Ssequence
                      (Sset _t'409
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _state tint))
                      (Sifthenelse (Ebinop One (Etempvar _t'409 tint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        (Ssequence
                          (Sset _t'410
                            (Efield
                              (Ederef
                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                (Tstruct _h1m noattr)) _state tint))
                          (Sset _t'8
                            (Ecast
                              (Ebinop One (Etempvar _t'410 tint)
                                (Econst_int (Int.repr 8) tint) tint) tbool)))
                        (Sset _t'8 (Econst_int (Int.repr 0) tint))))
                    (Sifthenelse (Etempvar _t'8 tint)
                      (Sset _restarting (Econst_int (Int.repr 1) tint))
                      Sskip)))))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Scall None
                          (Evar _ist2 (Tfunction
                                        ((tptr (Tstruct _ist noattr)) ::
                                         (tptr tvoid) :: tulong :: nil) tvoid
                                        {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                          ((Eaddrof (Evar __res__27 (Tstruct _ist noattr))
                             (tptr (Tstruct _ist noattr))) ::
                           (Etempvar _start (tptr tschar)) ::
                           (Econst_int (Int.repr 0) tint) :: nil))
                        (Sset _t'9
                          (Ecast (Evar __res__27 (Tstruct _ist noattr))
                            (Tstruct _ist noattr))))
                      (Sassign
                        (Efield
                          (Efield (Evar _sl (Tunion _h1_sl noattr)) _rq
                            (Tstruct __266 noattr)) _v (Tstruct _ist noattr))
                        (Etempvar _t'9 (Tstruct _ist noattr))))
                    (Sset _t'10
                      (Ecast (Etempvar _t'9 (Tstruct _ist noattr))
                        (Tstruct _ist noattr))))
                  (Sassign
                    (Efield
                      (Efield (Evar _sl (Tunion _h1_sl noattr)) _rq
                        (Tstruct __266 noattr)) _u (Tstruct _ist noattr))
                    (Etempvar _t'10 (Tstruct _ist noattr))))
                (Sassign
                  (Efield
                    (Efield (Evar _sl (Tunion _h1_sl noattr)) _rq
                      (Tstruct __266 noattr)) _m (Tstruct _ist noattr))
                  (Etempvar _t'10 (Tstruct _ist noattr))))
              (Ssequence
                (Ssequence
                  (Sset _t'407
                    (Efield
                      (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                        (Tstruct _h1m noattr)) _next tuint))
                  (Sset _ptr
                    (Ebinop Oadd (Etempvar _start (tptr tschar))
                      (Etempvar _t'407 tuint) (tptr tschar))))
                (Ssequence
                  (Sset _end (Etempvar _stop (tptr tschar)))
                  (Ssequence
                    (Sifthenelse (Ebinop Oge (Etempvar _ptr (tptr tschar))
                                   (Etempvar _end (tptr tschar)) tint)
                      (Sgoto _http_msg_ood)
                      Sskip)
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Eunop Onotbool
                                       (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                       tint)
                          (Sset _t'11 (Econst_int (Int.repr 1) tint))
                          (Sset _t'11
                            (Ecast (Etempvar _restarting tint) tbool)))
                        (Sifthenelse (Etempvar _t'11 tint)
                          (Sset _skip_update (Econst_int (Int.repr 1) tint))
                          Sskip))
                      (Ssequence
                        (Sswitch (Etempvar _state tint)
                          (LScons (Some 0)
                            (Ssequence
                              (Slabel _http_msg_rqbefore Sskip)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'405
                                    (Ederef (Etempvar _ptr (tptr tschar))
                                      tschar))
                                  (Ssequence
                                    (Sset _t'406
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _http_char_classes (tarray tuchar 256))
                                          (Ecast (Etempvar _t'405 tschar)
                                            tuchar) (tptr tuchar)) tuchar))
                                    (Sifthenelse (Ebinop Oand
                                                   (Etempvar _t'406 tuchar)
                                                   (Econst_int (Int.repr 32) tint)
                                                   tint)
                                      (Ssequence
                                        (Sset _skip
                                          (Ecast
                                            (Ebinop Oadd
                                              (Etempvar _skip tuint)
                                              (Ebinop Osub
                                                (Etempvar _ptr (tptr tschar))
                                                (Etempvar _start (tptr tschar))
                                                tlong) tlong) tuint))
                                        (Ssequence
                                          (Sset _start
                                            (Etempvar _ptr (tptr tschar)))
                                          (Ssequence
                                            (Sset _sol
                                              (Econst_int (Int.repr 0) tint))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Efield
                                                    (Efield
                                                      (Evar _sl (Tunion _h1_sl noattr))
                                                      _rq
                                                      (Tstruct __266 noattr))
                                                    _m (Tstruct _ist noattr))
                                                  _ptr (tptr tschar))
                                                (Etempvar _ptr (tptr tschar)))
                                              (Ssequence
                                                (Sset _hdr_count
                                                  (Econst_int (Int.repr 0) tint))
                                                (Ssequence
                                                  (Sset _state
                                                    (Econst_int (Int.repr 2) tint))
                                                  (Sgoto _http_msg_rqmeth)))))))
                                      Sskip)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'403
                                      (Ederef (Etempvar _ptr (tptr tschar))
                                        tschar))
                                    (Ssequence
                                      (Sset _t'404
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _http_char_classes (tarray tuchar 256))
                                            (Ecast (Etempvar _t'403 tschar)
                                              tuchar) (tptr tuchar)) tuchar))
                                      (Sifthenelse (Eunop Onotbool
                                                     (Ebinop Oand
                                                       (Etempvar _t'404 tuchar)
                                                       (Econst_int (Int.repr 16) tint)
                                                       tint) tint)
                                        (Ssequence
                                          (Sset _state
                                            (Econst_int (Int.repr 0) tint))
                                          (Sgoto _http_msg_invalid))
                                        Sskip)))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'402
                                        (Ederef (Etempvar _ptr (tptr tschar))
                                          tschar))
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _t'402 tschar)
                                                     (Econst_int (Int.repr 10) tint)
                                                     tint)
                                        (Sloop
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'12
                                                (Ecast
                                                  (Ebinop Oadd
                                                    (Etempvar _ptr (tptr tschar))
                                                    (Econst_int (Int.repr 1) tint)
                                                    (tptr tschar))
                                                  (tptr tschar)))
                                              (Sset _ptr
                                                (Etempvar _t'12 (tptr tschar))))
                                            (Sifthenelse (Ebinop Olt
                                                           (Etempvar _t'12 (tptr tschar))
                                                           (Etempvar _end (tptr tschar))
                                                           tint)
                                              (Sgoto _http_msg_rqbefore)
                                              (Ssequence
                                                (Sset _state
                                                  (Econst_int (Int.repr 0) tint))
                                                (Sgoto _http_msg_ood))))
                                          Sbreak)
                                        Sskip))
                                    (Sloop
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'13
                                            (Ecast
                                              (Ebinop Oadd
                                                (Etempvar _ptr (tptr tschar))
                                                (Econst_int (Int.repr 1) tint)
                                                (tptr tschar)) (tptr tschar)))
                                          (Sset _ptr
                                            (Etempvar _t'13 (tptr tschar))))
                                        (Sifthenelse (Ebinop Olt
                                                       (Etempvar _t'13 (tptr tschar))
                                                       (Etempvar _end (tptr tschar))
                                                       tint)
                                          (Sgoto _http_msg_rqbefore_cr)
                                          (Ssequence
                                            (Sset _state
                                              (Econst_int (Int.repr 1) tint))
                                            (Sgoto _http_msg_ood))))
                                      Sbreak)))))
                            (LScons (Some 1)
                              (Ssequence
                                (Slabel _http_msg_rqbefore_cr Sskip)
                                (Ssequence
                                  (Sloop
                                    (Ssequence
                                      (Sset _t'401
                                        (Ederef (Etempvar _ptr (tptr tschar))
                                          tschar))
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _t'401 tschar)
                                                     (Econst_int (Int.repr 10) tint)
                                                     tint)
                                        (Ssequence
                                          (Sset _state
                                            (Econst_int (Int.repr 1) tint))
                                          (Sgoto _http_msg_invalid))
                                        Sskip))
                                    Sbreak)
                                  (Sloop
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'14
                                          (Ecast
                                            (Ebinop Oadd
                                              (Etempvar _ptr (tptr tschar))
                                              (Econst_int (Int.repr 1) tint)
                                              (tptr tschar)) (tptr tschar)))
                                        (Sset _ptr
                                          (Etempvar _t'14 (tptr tschar))))
                                      (Sifthenelse (Ebinop Olt
                                                     (Etempvar _t'14 (tptr tschar))
                                                     (Etempvar _end (tptr tschar))
                                                     tint)
                                        (Sgoto _http_msg_rqbefore)
                                        (Ssequence
                                          (Sset _state
                                            (Econst_int (Int.repr 0) tint))
                                          (Sgoto _http_msg_ood))))
                                    Sbreak)))
                              (LScons (Some 2)
                                (Ssequence
                                  (Slabel _http_msg_rqmeth Sskip)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'398
                                        (Ederef (Etempvar _ptr (tptr tschar))
                                          tschar))
                                      (Ssequence
                                        (Sset _t'399
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _http_char_classes (tarray tuchar 256))
                                              (Ecast (Etempvar _t'398 tschar)
                                                tuchar) (tptr tuchar))
                                            tuchar))
                                        (Sifthenelse (Ebinop Oand
                                                       (Etempvar _t'399 tuchar)
                                                       (Econst_int (Int.repr 32) tint)
                                                       tint)
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'400
                                                  (Ederef
                                                    (Etempvar _ptr (tptr tschar))
                                                    tschar))
                                                (Scall (Some _t'16)
                                                  (Evar _islower (Tfunction
                                                                   (tint ::
                                                                    nil) tint
                                                                   cc_default))
                                                  ((Ecast
                                                     (Etempvar _t'400 tschar)
                                                     tuchar) :: nil)))
                                              (Sifthenelse (Etempvar _t'16 tint)
                                                (Ssequence
                                                  (Scall (Some _t'15)
                                                    (Evar _http_harden_fn 
                                                    (Tfunction (tuint :: nil)
                                                      tint cc_default))
                                                    ((Econst_int (Int.repr 2) tint) ::
                                                     nil))
                                                  (Sifthenelse (Etempvar _t'15 tint)
                                                    (Ssequence
                                                      (Sset _state
                                                        (Econst_int (Int.repr 2) tint))
                                                      (Sgoto _http_msg_invalid))
                                                    Sskip))
                                                Sskip))
                                            (Sloop
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'17
                                                    (Ecast
                                                      (Ebinop Oadd
                                                        (Etempvar _ptr (tptr tschar))
                                                        (Econst_int (Int.repr 1) tint)
                                                        (tptr tschar))
                                                      (tptr tschar)))
                                                  (Sset _ptr
                                                    (Etempvar _t'17 (tptr tschar))))
                                                (Sifthenelse (Ebinop Olt
                                                               (Etempvar _t'17 (tptr tschar))
                                                               (Etempvar _end (tptr tschar))
                                                               tint)
                                                  (Sgoto _http_msg_rqmeth)
                                                  (Ssequence
                                                    (Sset _state
                                                      (Econst_int (Int.repr 2) tint))
                                                    (Sgoto _http_msg_ood))))
                                              Sbreak))
                                          Sskip)))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'394
                                          (Ederef
                                            (Etempvar _ptr (tptr tschar))
                                            tschar))
                                        (Ssequence
                                          (Sset _t'395
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _http_char_classes (tarray tuchar 256))
                                                (Ecast
                                                  (Etempvar _t'394 tschar)
                                                  tuchar) (tptr tuchar))
                                              tuchar))
                                          (Sifthenelse (Ebinop Oand
                                                         (Etempvar _t'395 tuchar)
                                                         (Econst_int (Int.repr 8) tint)
                                                         tint)
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'397
                                                  (Efield
                                                    (Efield
                                                      (Efield
                                                        (Evar _sl (Tunion _h1_sl noattr))
                                                        _rq
                                                        (Tstruct __266 noattr))
                                                      _m
                                                      (Tstruct _ist noattr))
                                                    _ptr (tptr tschar)))
                                                (Sassign
                                                  (Efield
                                                    (Efield
                                                      (Efield
                                                        (Evar _sl (Tunion _h1_sl noattr))
                                                        _rq
                                                        (Tstruct __266 noattr))
                                                      _m
                                                      (Tstruct _ist noattr))
                                                    _len tulong)
                                                  (Ebinop Osub
                                                    (Etempvar _ptr (tptr tschar))
                                                    (Etempvar _t'397 (tptr tschar))
                                                    tlong)))
                                              (Ssequence
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'396
                                                      (Efield
                                                        (Efield
                                                          (Efield
                                                            (Evar _sl (Tunion _h1_sl noattr))
                                                            _rq
                                                            (Tstruct __266 noattr))
                                                          _m
                                                          (Tstruct _ist noattr))
                                                        _len tulong))
                                                    (Scall (Some _t'18)
                                                      (Evar _find_http_meth 
                                                      (Tfunction
                                                        ((tptr tschar) ::
                                                         tint :: nil) tint
                                                        cc_default))
                                                      ((Etempvar _start (tptr tschar)) ::
                                                       (Etempvar _t'396 tulong) ::
                                                       nil)))
                                                  (Sassign
                                                    (Efield
                                                      (Efield
                                                        (Evar _sl (Tunion _h1_sl noattr))
                                                        _rq
                                                        (Tstruct __266 noattr))
                                                      _meth tint)
                                                    (Etempvar _t'18 tint)))
                                                (Sloop
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'19
                                                        (Ecast
                                                          (Ebinop Oadd
                                                            (Etempvar _ptr (tptr tschar))
                                                            (Econst_int (Int.repr 1) tint)
                                                            (tptr tschar))
                                                          (tptr tschar)))
                                                      (Sset _ptr
                                                        (Etempvar _t'19 (tptr tschar))))
                                                    (Sifthenelse (Ebinop Olt
                                                                   (Etempvar _t'19 (tptr tschar))
                                                                   (Etempvar _end (tptr tschar))
                                                                   tint)
                                                      (Sgoto _http_msg_rqmeth_sp)
                                                      (Ssequence
                                                        (Sset _state
                                                          (Econst_int (Int.repr 3) tint))
                                                        (Sgoto _http_msg_ood))))
                                                  Sbreak)))
                                            Sskip)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'388
                                            (Ederef
                                              (Etempvar _ptr (tptr tschar))
                                              tschar))
                                          (Ssequence
                                            (Sset _t'389
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _http_char_classes (tarray tuchar 256))
                                                  (Ecast
                                                    (Etempvar _t'388 tschar)
                                                    tuchar) (tptr tuchar))
                                                tuchar))
                                            (Sifthenelse (Ebinop Oand
                                                           (Etempvar _t'389 tuchar)
                                                           (Econst_int (Int.repr 16) tint)
                                                           tint)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'393
                                                    (Efield
                                                      (Efield
                                                        (Efield
                                                          (Evar _sl (Tunion _h1_sl noattr))
                                                          _rq
                                                          (Tstruct __266 noattr))
                                                        _m
                                                        (Tstruct _ist noattr))
                                                      _ptr (tptr tschar)))
                                                  (Sassign
                                                    (Efield
                                                      (Efield
                                                        (Efield
                                                          (Evar _sl (Tunion _h1_sl noattr))
                                                          _rq
                                                          (Tstruct __266 noattr))
                                                        _m
                                                        (Tstruct _ist noattr))
                                                      _len tulong)
                                                    (Ebinop Osub
                                                      (Etempvar _ptr (tptr tschar))
                                                      (Etempvar _t'393 (tptr tschar))
                                                      tlong)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'391
                                                        (Efield
                                                          (Efield
                                                            (Efield
                                                              (Evar _sl (Tunion _h1_sl noattr))
                                                              _rq
                                                              (Tstruct __266 noattr))
                                                            _m
                                                            (Tstruct _ist noattr))
                                                          _ptr (tptr tschar)))
                                                      (Ssequence
                                                        (Sset _t'392
                                                          (Efield
                                                            (Efield
                                                              (Efield
                                                                (Evar _sl (Tunion _h1_sl noattr))
                                                                _rq
                                                                (Tstruct __266 noattr))
                                                              _m
                                                              (Tstruct _ist noattr))
                                                            _len tulong))
                                                        (Scall (Some _t'20)
                                                          (Evar _find_http_meth 
                                                          (Tfunction
                                                            ((tptr tschar) ::
                                                             tint :: nil)
                                                            tint cc_default))
                                                          ((Etempvar _t'391 (tptr tschar)) ::
                                                           (Etempvar _t'392 tulong) ::
                                                           nil))))
                                                    (Sassign
                                                      (Efield
                                                        (Efield
                                                          (Evar _sl (Tunion _h1_sl noattr))
                                                          _rq
                                                          (Tstruct __266 noattr))
                                                        _meth tint)
                                                      (Etempvar _t'20 tint)))
                                                  (Ssequence
                                                    (Slabel _http_msg_req09_uri
                                                      (Sassign
                                                        (Efield
                                                          (Efield
                                                            (Efield
                                                              (Evar _sl (Tunion _h1_sl noattr))
                                                              _rq
                                                              (Tstruct __266 noattr))
                                                            _u
                                                            (Tstruct _ist noattr))
                                                          _ptr (tptr tschar))
                                                        (Etempvar _ptr (tptr tschar))))
                                                    (Ssequence
                                                      (Slabel _http_msg_req09_uri_e
                                                        (Ssequence
                                                          (Sset _t'390
                                                            (Efield
                                                              (Efield
                                                                (Efield
                                                                  (Evar _sl (Tunion _h1_sl noattr))
                                                                  _rq
                                                                  (Tstruct __266 noattr))
                                                                _u
                                                                (Tstruct _ist noattr))
                                                              _ptr
                                                              (tptr tschar)))
                                                          (Sassign
                                                            (Efield
                                                              (Efield
                                                                (Efield
                                                                  (Evar _sl (Tunion _h1_sl noattr))
                                                                  _rq
                                                                  (Tstruct __266 noattr))
                                                                _u
                                                                (Tstruct _ist noattr))
                                                              _len tulong)
                                                            (Ebinop Osub
                                                              (Etempvar _ptr (tptr tschar))
                                                              (Etempvar _t'390 (tptr tschar))
                                                              tlong))))
                                                      (Ssequence
                                                        (Slabel _http_msg_req09_ver
                                                          (Ssequence
                                                            (Scall None
                                                              (Evar _ist2 
                                                              (Tfunction
                                                                ((tptr (Tstruct _ist noattr)) ::
                                                                 (tptr tvoid) ::
                                                                 tulong ::
                                                                 nil) tvoid
                                                                {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                              ((Eaddrof
                                                                 (Evar __res__26 (Tstruct _ist noattr))
                                                                 (tptr (Tstruct _ist noattr))) ::
                                                               (Etempvar _ptr (tptr tschar)) ::
                                                               (Econst_int (Int.repr 0) tint) ::
                                                               nil))
                                                            (Sassign
                                                              (Efield
                                                                (Efield
                                                                  (Evar _sl (Tunion _h1_sl noattr))
                                                                  _rq
                                                                  (Tstruct __266 noattr))
                                                                _v
                                                                (Tstruct _ist noattr))
                                                              (Evar __res__26 (Tstruct _ist noattr)))))
                                                        (Sgoto _http_msg_rqline_eol))))))
                                              Sskip)))
                                        (Ssequence
                                          (Sset _state
                                            (Econst_int (Int.repr 2) tint))
                                          (Sgoto _http_msg_invalid))))))
                                (LScons (Some 3)
                                  (Ssequence
                                    (Slabel _http_msg_rqmeth_sp Sskip)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'386
                                          (Ederef
                                            (Etempvar _ptr (tptr tschar))
                                            tschar))
                                        (Ssequence
                                          (Sset _t'387
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _http_char_classes (tarray tuchar 256))
                                                (Ecast
                                                  (Etempvar _t'386 tschar)
                                                  tuchar) (tptr tuchar))
                                              tuchar))
                                          (Sifthenelse (Eunop Onotbool
                                                         (Ebinop Oand
                                                           (Etempvar _t'387 tuchar)
                                                           (Econst_int (Int.repr 4) tint)
                                                           tint) tint)
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Efield
                                                    (Efield
                                                      (Evar _sl (Tunion _h1_sl noattr))
                                                      _rq
                                                      (Tstruct __266 noattr))
                                                    _u (Tstruct _ist noattr))
                                                  _ptr (tptr tschar))
                                                (Etempvar _ptr (tptr tschar)))
                                              (Sgoto _http_msg_rquri))
                                            Sskip)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'384
                                            (Ederef
                                              (Etempvar _ptr (tptr tschar))
                                              tschar))
                                          (Ssequence
                                            (Sset _t'385
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _http_char_classes (tarray tuchar 256))
                                                  (Ecast
                                                    (Etempvar _t'384 tschar)
                                                    tuchar) (tptr tuchar))
                                                tuchar))
                                            (Sifthenelse (Ebinop Oand
                                                           (Etempvar _t'385 tuchar)
                                                           (Econst_int (Int.repr 8) tint)
                                                           tint)
                                              (Sloop
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'21
                                                      (Ecast
                                                        (Ebinop Oadd
                                                          (Etempvar _ptr (tptr tschar))
                                                          (Econst_int (Int.repr 1) tint)
                                                          (tptr tschar))
                                                        (tptr tschar)))
                                                    (Sset _ptr
                                                      (Etempvar _t'21 (tptr tschar))))
                                                  (Sifthenelse (Ebinop Olt
                                                                 (Etempvar _t'21 (tptr tschar))
                                                                 (Etempvar _end (tptr tschar))
                                                                 tint)
                                                    (Sgoto _http_msg_rqmeth_sp)
                                                    (Ssequence
                                                      (Sset _state
                                                        (Econst_int (Int.repr 3) tint))
                                                      (Sgoto _http_msg_ood))))
                                                Sbreak)
                                              Sskip)))
                                        (Sgoto _http_msg_req09_uri))))
                                  (LScons (Some 4)
                                    (Ssequence
                                      (Slabel _http_msg_rquri Sskip)
                                      (Ssequence
                                        (Sifthenelse (Ebinop Oge
                                                       (Etempvar _ptr (tptr tschar))
                                                       (Etempvar _end (tptr tschar))
                                                       tint)
                                          (Ssequence
                                            (Sset _state
                                              (Econst_int (Int.repr 4) tint))
                                            (Sgoto _http_msg_ood))
                                          Sskip)
                                        (Ssequence
                                          (Slabel _http_msg_rquri2 Sskip)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'379
                                                (Ederef
                                                  (Etempvar _ptr (tptr tschar))
                                                  tschar))
                                              (Sifthenelse (Ebinop Ole
                                                             (Ecast
                                                               (Ebinop Osub
                                                                 (Etempvar _t'379 tschar)
                                                                 (Econst_int (Int.repr 33) tint)
                                                                 tint)
                                                               tuchar)
                                                             (Econst_int (Int.repr 93) tint)
                                                             tint)
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'380
                                                      (Ederef
                                                        (Etempvar _ptr (tptr tschar))
                                                        tschar))
                                                    (Sifthenelse (Ebinop Oeq
                                                                   (Etempvar _t'380 tschar)
                                                                   (Econst_int (Int.repr 35) tint)
                                                                   tint)
                                                      (Ssequence
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'382
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                  (Tstruct _h1m noattr))
                                                                _err_pos
                                                                tint))
                                                            (Sifthenelse 
                                                              (Ebinop Olt
                                                                (Etempvar _t'382 tint)
                                                                (Eunop Oneg
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint) tint)
                                                              (Sset _t'22
                                                                (Econst_int (Int.repr 1) tint))
                                                              (Ssequence
                                                                (Sset _t'383
                                                                  (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                (Sset _t'22
                                                                  (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'383 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                          (Sifthenelse (Etempvar _t'22 tint)
                                                            (Sgoto _invalid_char)
                                                            Sskip))
                                                        (Ssequence
                                                          (Sset _t'381
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                (Tstruct _h1m noattr))
                                                              _err_pos tint))
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _t'381 tint)
                                                              (Eunop Oneg
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tint)
                                                            (Sassign
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                  (Tstruct _h1m noattr))
                                                                _err_pos
                                                                tint)
                                                              (Ebinop Oadd
                                                                (Ebinop Osub
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  (Etempvar _start (tptr tschar))
                                                                  tlong)
                                                                (Etempvar _skip tuint)
                                                                tlong))
                                                            Sskip)))
                                                      Sskip))
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'23
                                                          (Ecast
                                                            (Ebinop Oadd
                                                              (Etempvar _ptr (tptr tschar))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar))
                                                            (tptr tschar)))
                                                        (Sset _ptr
                                                          (Etempvar _t'23 (tptr tschar))))
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _t'23 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                        (Sgoto _http_msg_rquri2)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 4) tint))
                                                          (Sgoto _http_msg_ood))))
                                                    Sbreak))
                                                Sskip))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'376
                                                  (Ederef
                                                    (Etempvar _ptr (tptr tschar))
                                                    tschar))
                                                (Ssequence
                                                  (Sset _t'377
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _http_char_classes (tarray tuchar 256))
                                                        (Ecast
                                                          (Etempvar _t'376 tschar)
                                                          tuchar)
                                                        (tptr tuchar))
                                                      tuchar))
                                                  (Sifthenelse (Ebinop Oand
                                                                 (Etempvar _t'377 tuchar)
                                                                 (Econst_int (Int.repr 8) tint)
                                                                 tint)
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'378
                                                          (Efield
                                                            (Efield
                                                              (Efield
                                                                (Evar _sl (Tunion _h1_sl noattr))
                                                                _rq
                                                                (Tstruct __266 noattr))
                                                              _u
                                                              (Tstruct _ist noattr))
                                                            _ptr
                                                            (tptr tschar)))
                                                        (Sassign
                                                          (Efield
                                                            (Efield
                                                              (Efield
                                                                (Evar _sl (Tunion _h1_sl noattr))
                                                                _rq
                                                                (Tstruct __266 noattr))
                                                              _u
                                                              (Tstruct _ist noattr))
                                                            _len tulong)
                                                          (Ebinop Osub
                                                            (Etempvar _ptr (tptr tschar))
                                                            (Etempvar _t'378 (tptr tschar))
                                                            tlong)))
                                                      (Sloop
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'24
                                                              (Ecast
                                                                (Ebinop Oadd
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (tptr tschar))
                                                                (tptr tschar)))
                                                            (Sset _ptr
                                                              (Etempvar _t'24 (tptr tschar))))
                                                          (Sifthenelse 
                                                            (Ebinop Olt
                                                              (Etempvar _t'24 (tptr tschar))
                                                              (Etempvar _end (tptr tschar))
                                                              tint)
                                                            (Sgoto _http_msg_rquri_sp)
                                                            (Ssequence
                                                              (Sset _state
                                                                (Econst_int (Int.repr 5) tint))
                                                              (Sgoto _http_msg_ood))))
                                                        Sbreak))
                                                    Sskip)))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'372
                                                    (Ederef
                                                      (Etempvar _ptr (tptr tschar))
                                                      tschar))
                                                  (Sifthenelse (Ebinop Oge
                                                                 (Ecast
                                                                   (Etempvar _t'372 tschar)
                                                                   tuchar)
                                                                 (Econst_int (Int.repr 128) tint)
                                                                 tint)
                                                    (Ssequence
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'374
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                (Tstruct _h1m noattr))
                                                              _err_pos tint))
                                                          (Sifthenelse 
                                                            (Ebinop Olt
                                                              (Etempvar _t'374 tint)
                                                              (Eunop Oneg
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tint)
                                                            (Sset _t'25
                                                              (Econst_int (Int.repr 1) tint))
                                                            (Ssequence
                                                              (Sset _t'375
                                                                (Efield
                                                                  (Evar _global (Tstruct _global__1 noattr))
                                                                  _acc_hreq_vio
                                                                  tuint))
                                                              (Sset _t'25
                                                                (Ecast
                                                                  (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'375 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                  tbool)))))
                                                        (Sifthenelse (Etempvar _t'25 tint)
                                                          (Sgoto _invalid_char)
                                                          Sskip))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'373
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                (Tstruct _h1m noattr))
                                                              _err_pos tint))
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _t'373 tint)
                                                              (Eunop Oneg
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tint)
                                                            (Sassign
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                  (Tstruct _h1m noattr))
                                                                _err_pos
                                                                tint)
                                                              (Ebinop Oadd
                                                                (Ebinop Osub
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  (Etempvar _start (tptr tschar))
                                                                  tlong)
                                                                (Etempvar _skip tuint)
                                                                tlong))
                                                            Sskip))
                                                        (Sloop
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'26
                                                                (Ecast
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                  (tptr tschar)))
                                                              (Sset _ptr
                                                                (Etempvar _t'26 (tptr tschar))))
                                                            (Sifthenelse 
                                                              (Ebinop Olt
                                                                (Etempvar _t'26 (tptr tschar))
                                                                (Etempvar _end (tptr tschar))
                                                                tint)
                                                              (Sgoto _http_msg_rquri)
                                                              (Ssequence
                                                                (Sset _state
                                                                  (Econst_int (Int.repr 4) tint))
                                                                (Sgoto _http_msg_ood))))
                                                          Sbreak)))
                                                    Sskip))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'370
                                                      (Ederef
                                                        (Etempvar _ptr (tptr tschar))
                                                        tschar))
                                                    (Ssequence
                                                      (Sset _t'371
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _http_char_classes (tarray tuchar 256))
                                                            (Ecast
                                                              (Etempvar _t'370 tschar)
                                                              tuchar)
                                                            (tptr tuchar))
                                                          tuchar))
                                                      (Sifthenelse (Ebinop Oand
                                                                    (Etempvar _t'371 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                        (Sgoto _http_msg_req09_uri_e)
                                                        Sskip)))
                                                  (Ssequence
                                                    (Slabel _invalid_char
                                                      Sskip)
                                                    (Ssequence
                                                      (Sset _state
                                                        (Econst_int (Int.repr 4) tint))
                                                      (Sgoto _http_msg_invalid))))))))))
                                    (LScons (Some 5)
                                      (Ssequence
                                        (Slabel _http_msg_rquri_sp Sskip)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'368
                                              (Ederef
                                                (Etempvar _ptr (tptr tschar))
                                                tschar))
                                            (Ssequence
                                              (Sset _t'369
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                    (Ecast
                                                      (Etempvar _t'368 tschar)
                                                      tuchar) (tptr tuchar))
                                                  tuchar))
                                              (Sifthenelse (Eunop Onotbool
                                                             (Ebinop Oand
                                                               (Etempvar _t'369 tuchar)
                                                               (Econst_int (Int.repr 4) tint)
                                                               tint) tint)
                                                (Ssequence
                                                  (Sassign
                                                    (Efield
                                                      (Efield
                                                        (Efield
                                                          (Evar _sl (Tunion _h1_sl noattr))
                                                          _rq
                                                          (Tstruct __266 noattr))
                                                        _v
                                                        (Tstruct _ist noattr))
                                                      _ptr (tptr tschar))
                                                    (Etempvar _ptr (tptr tschar)))
                                                  (Sgoto _http_msg_rqver))
                                                Sskip)))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'366
                                                (Ederef
                                                  (Etempvar _ptr (tptr tschar))
                                                  tschar))
                                              (Ssequence
                                                (Sset _t'367
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _http_char_classes (tarray tuchar 256))
                                                      (Ecast
                                                        (Etempvar _t'366 tschar)
                                                        tuchar)
                                                      (tptr tuchar)) tuchar))
                                                (Sifthenelse (Ebinop Oand
                                                               (Etempvar _t'367 tuchar)
                                                               (Econst_int (Int.repr 8) tint)
                                                               tint)
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'27
                                                          (Ecast
                                                            (Ebinop Oadd
                                                              (Etempvar _ptr (tptr tschar))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar))
                                                            (tptr tschar)))
                                                        (Sset _ptr
                                                          (Etempvar _t'27 (tptr tschar))))
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _t'27 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                        (Sgoto _http_msg_rquri_sp)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 5) tint))
                                                          (Sgoto _http_msg_ood))))
                                                    Sbreak)
                                                  Sskip)))
                                            (Sgoto _http_msg_req09_ver))))
                                      (LScons (Some 6)
                                        (Ssequence
                                          (Slabel _http_msg_rqver Sskip)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'364
                                                (Ederef
                                                  (Etempvar _ptr (tptr tschar))
                                                  tschar))
                                              (Ssequence
                                                (Sset _t'365
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _http_char_classes (tarray tuchar 256))
                                                      (Ecast
                                                        (Etempvar _t'364 tschar)
                                                        tuchar)
                                                      (tptr tuchar)) tuchar))
                                                (Sifthenelse (Ebinop Oand
                                                               (Etempvar _t'365 tuchar)
                                                               (Econst_int (Int.repr 64) tint)
                                                               tint)
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'28
                                                          (Ecast
                                                            (Ebinop Oadd
                                                              (Etempvar _ptr (tptr tschar))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar))
                                                            (tptr tschar)))
                                                        (Sset _ptr
                                                          (Etempvar _t'28 (tptr tschar))))
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _t'28 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                        (Sgoto _http_msg_rqver)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 6) tint))
                                                          (Sgoto _http_msg_ood))))
                                                    Sbreak)
                                                  Sskip)))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'350
                                                  (Ederef
                                                    (Etempvar _ptr (tptr tschar))
                                                    tschar))
                                                (Ssequence
                                                  (Sset _t'351
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _http_char_classes (tarray tuchar 256))
                                                        (Ecast
                                                          (Etempvar _t'350 tschar)
                                                          tuchar)
                                                        (tptr tuchar))
                                                      tuchar))
                                                  (Sifthenelse (Ebinop Oand
                                                                 (Etempvar _t'351 tuchar)
                                                                 (Econst_int (Int.repr 16) tint)
                                                                 tint)
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'363
                                                          (Efield
                                                            (Efield
                                                              (Efield
                                                                (Evar _sl (Tunion _h1_sl noattr))
                                                                _rq
                                                                (Tstruct __266 noattr))
                                                              _v
                                                              (Tstruct _ist noattr))
                                                            _ptr
                                                            (tptr tschar)))
                                                        (Sassign
                                                          (Efield
                                                            (Efield
                                                              (Efield
                                                                (Evar _sl (Tunion _h1_sl noattr))
                                                                _rq
                                                                (Tstruct __266 noattr))
                                                              _v
                                                              (Tstruct _ist noattr))
                                                            _len tulong)
                                                          (Ebinop Osub
                                                            (Etempvar _ptr (tptr tschar))
                                                            (Etempvar _t'363 (tptr tschar))
                                                            tlong)))
                                                      (Ssequence
                                                        (Slabel _http_msg_rqline_eol
                                                          (Sifthenelse 
                                                            (Eunop Onotbool
                                                              (Etempvar _skip_update tint)
                                                              tint)
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'356
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                  (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'356 tulong)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'357
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'358
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'357 (tptr tschar))
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _t'358 tschar)
                                                                    (Econst_int (Int.repr 49) tint)
                                                                    tint)
                                                                    (Sset _t'29
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Ssequence
                                                                    (Sset _t'359
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'360
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'359 (tptr tschar))
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'360 tschar)
                                                                    (Econst_int (Int.repr 49) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'361
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'362
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'361 (tptr tschar))
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'29
                                                                    (Ecast
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'362 tschar)
                                                                    (Econst_int (Int.repr 49) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'29
                                                                    (Ecast
                                                                    (Etempvar _t'29 tint)
                                                                    tbool)))
                                                                    (Sset _t'29
                                                                    (Ecast
                                                                    (Etempvar _t'29 tint)
                                                                    tbool)))
                                                                    (Ssequence
                                                                    (Sset _t'29
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))
                                                                    (Sset _t'29
                                                                    (Ecast
                                                                    (Etempvar _t'29 tint)
                                                                    tbool)))))))))
                                                                    (Sset _t'29
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                (Sifthenelse (Etempvar _t'29 tint)
                                                                  (Ssequence
                                                                    (Sset _t'355
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Etempvar _t'355 tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)))
                                                                  Sskip))
                                                              (Ssequence
                                                                (Sifthenelse 
                                                                  (Ebinop Oge
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Etempvar _hdr_num tuint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 6) tint))
                                                                    (Sgoto _http_output_full))
                                                                  Sskip)
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'354
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'354 tuint)
                                                                    (Econst_int (Int.repr 1024) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'30
                                                                    (Etempvar _hdr_count tuint))
                                                                    (Sset _hdr_count
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'30 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__25 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_27 (tarray tschar 8)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 8) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil)))
                                                                    (Scall None
                                                                    (Evar _http_set_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _t'30 tuint)
                                                                    (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar __res__25 (Tstruct _ist noattr)) ::
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _m
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    Sskip))
                                                                  (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Etempvar _hdr_num tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 6) tint))
                                                                    (Sgoto _http_output_full))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _t'353
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'353 tuint)
                                                                    (Econst_int (Int.repr 1024) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'31
                                                                    (Etempvar _hdr_count tuint))
                                                                    (Sset _hdr_count
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'31 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__24 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_28 (tarray tschar 6)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 6) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil)))
                                                                    (Scall None
                                                                    (Evar _http_set_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _t'31 tuint)
                                                                    (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar __res__24 (Tstruct _ist noattr)) ::
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    Sskip))))))
                                                            Sskip))
                                                        (Ssequence
                                                          (Sset _sol
                                                            (Ecast
                                                              (Ebinop Osub
                                                                (Etempvar _ptr (tptr tschar))
                                                                (Etempvar _start (tptr tschar))
                                                                tlong) tuint))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'352
                                                                (Ederef
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  tschar))
                                                              (Sifthenelse 
                                                                (Ebinop Oeq
                                                                  (Etempvar _t'352 tschar)
                                                                  (Econst_int (Int.repr 13) tint)
                                                                  tint)
                                                                (Sloop
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'32
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'32 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'32 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rqline_end)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 7) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                  Sbreak)
                                                                Sskip))
                                                            (Sgoto _http_msg_rqline_end)))))
                                                    Sskip)))
                                              (Ssequence
                                                (Sset _state
                                                  (Econst_int (Int.repr 6) tint))
                                                (Sgoto _http_msg_invalid)))))
                                        (LScons (Some 7)
                                          (Ssequence
                                            (Slabel _http_msg_rqline_end
                                              Sskip)
                                            (Ssequence
                                              (Sifthenelse (Etempvar _restarting tint)
                                                (Sgoto _restart)
                                                Sskip)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'349
                                                    (Efield
                                                      (Efield
                                                        (Efield
                                                          (Evar _sl (Tunion _h1_sl noattr))
                                                          _rq
                                                          (Tstruct __266 noattr))
                                                        _v
                                                        (Tstruct _ist noattr))
                                                      _len tulong))
                                                  (Sifthenelse (Ebinop Oeq
                                                                 (Etempvar _t'349 tulong)
                                                                 (Econst_int (Int.repr 0) tint)
                                                                 tint)
                                                    (Sgoto _http_msg_last_lf)
                                                    Sskip))
                                                (Ssequence
                                                  (Sloop
                                                    (Ssequence
                                                      (Sset _t'348
                                                        (Ederef
                                                          (Etempvar _ptr (tptr tschar))
                                                          tschar))
                                                      (Sifthenelse (Ebinop One
                                                                    (Etempvar _t'348 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 7) tint))
                                                          (Sgoto _http_msg_invalid))
                                                        Sskip))
                                                    Sbreak)
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'33
                                                          (Ecast
                                                            (Ebinop Oadd
                                                              (Etempvar _ptr (tptr tschar))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar))
                                                            (tptr tschar)))
                                                        (Sset _ptr
                                                          (Etempvar _t'33 (tptr tschar))))
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _t'33 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                        (Sgoto _http_msg_hdr_first)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 16) tint))
                                                          (Sgoto _http_msg_ood))))
                                                    Sbreak)))))
                                          (LScons (Some 8)
                                            (Ssequence
                                              (Slabel _http_msg_rpbefore
                                                Sskip)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'346
                                                    (Ederef
                                                      (Etempvar _ptr (tptr tschar))
                                                      tschar))
                                                  (Ssequence
                                                    (Sset _t'347
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _http_char_classes (tarray tuchar 256))
                                                          (Ecast
                                                            (Etempvar _t'346 tschar)
                                                            tuchar)
                                                          (tptr tuchar))
                                                        tuchar))
                                                    (Sifthenelse (Ebinop Oand
                                                                   (Etempvar _t'347 tuchar)
                                                                   (Econst_int (Int.repr 32) tint)
                                                                   tint)
                                                      (Ssequence
                                                        (Sset _skip
                                                          (Ecast
                                                            (Ebinop Oadd
                                                              (Etempvar _skip tuint)
                                                              (Ebinop Osub
                                                                (Etempvar _ptr (tptr tschar))
                                                                (Etempvar _start (tptr tschar))
                                                                tlong) tlong)
                                                            tuint))
                                                        (Ssequence
                                                          (Sset _start
                                                            (Etempvar _ptr (tptr tschar)))
                                                          (Ssequence
                                                            (Sset _sol
                                                              (Econst_int (Int.repr 0) tint))
                                                            (Ssequence
                                                              (Sassign
                                                                (Efield
                                                                  (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                  _ptr
                                                                  (tptr tschar))
                                                                (Etempvar _ptr (tptr tschar)))
                                                              (Ssequence
                                                                (Sset _hdr_count
                                                                  (Econst_int (Int.repr 0) tint))
                                                                (Ssequence
                                                                  (Sset _state
                                                                    (Econst_int (Int.repr 10) tint))
                                                                  (Sgoto _http_msg_rpver)))))))
                                                      Sskip)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'344
                                                      (Ederef
                                                        (Etempvar _ptr (tptr tschar))
                                                        tschar))
                                                    (Ssequence
                                                      (Sset _t'345
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _http_char_classes (tarray tuchar 256))
                                                            (Ecast
                                                              (Etempvar _t'344 tschar)
                                                              tuchar)
                                                            (tptr tuchar))
                                                          tuchar))
                                                      (Sifthenelse (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'345 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 8) tint))
                                                          (Sgoto _http_msg_invalid))
                                                        Sskip)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'343
                                                        (Ederef
                                                          (Etempvar _ptr (tptr tschar))
                                                          tschar))
                                                      (Sifthenelse (Ebinop Oeq
                                                                    (Etempvar _t'343 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                        (Sloop
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'34
                                                                (Ecast
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                  (tptr tschar)))
                                                              (Sset _ptr
                                                                (Etempvar _t'34 (tptr tschar))))
                                                            (Sifthenelse 
                                                              (Ebinop Olt
                                                                (Etempvar _t'34 (tptr tschar))
                                                                (Etempvar _end (tptr tschar))
                                                                tint)
                                                              (Sgoto _http_msg_rpbefore)
                                                              (Ssequence
                                                                (Sset _state
                                                                  (Econst_int (Int.repr 8) tint))
                                                                (Sgoto _http_msg_ood))))
                                                          Sbreak)
                                                        Sskip))
                                                    (Sloop
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'35
                                                            (Ecast
                                                              (Ebinop Oadd
                                                                (Etempvar _ptr (tptr tschar))
                                                                (Econst_int (Int.repr 1) tint)
                                                                (tptr tschar))
                                                              (tptr tschar)))
                                                          (Sset _ptr
                                                            (Etempvar _t'35 (tptr tschar))))
                                                        (Sifthenelse 
                                                          (Ebinop Olt
                                                            (Etempvar _t'35 (tptr tschar))
                                                            (Etempvar _end (tptr tschar))
                                                            tint)
                                                          (Sgoto _http_msg_rpbefore_cr)
                                                          (Ssequence
                                                            (Sset _state
                                                              (Econst_int (Int.repr 9) tint))
                                                            (Sgoto _http_msg_ood))))
                                                      Sbreak)))))
                                            (LScons (Some 9)
                                              (Ssequence
                                                (Slabel _http_msg_rpbefore_cr
                                                  Sskip)
                                                (Ssequence
                                                  (Sloop
                                                    (Ssequence
                                                      (Sset _t'342
                                                        (Ederef
                                                          (Etempvar _ptr (tptr tschar))
                                                          tschar))
                                                      (Sifthenelse (Ebinop One
                                                                    (Etempvar _t'342 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 9) tint))
                                                          (Sgoto _http_msg_invalid))
                                                        Sskip))
                                                    Sbreak)
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'36
                                                          (Ecast
                                                            (Ebinop Oadd
                                                              (Etempvar _ptr (tptr tschar))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar))
                                                            (tptr tschar)))
                                                        (Sset _ptr
                                                          (Etempvar _t'36 (tptr tschar))))
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _t'36 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                        (Sgoto _http_msg_rpbefore)
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 8) tint))
                                                          (Sgoto _http_msg_ood))))
                                                    Sbreak)))
                                              (LScons (Some 10)
                                                (Ssequence
                                                  (Slabel _http_msg_rpver
                                                    Sskip)
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'340
                                                        (Ederef
                                                          (Etempvar _ptr (tptr tschar))
                                                          tschar))
                                                      (Ssequence
                                                        (Sset _t'341
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _http_char_classes (tarray tuchar 256))
                                                              (Ecast
                                                                (Etempvar _t'340 tschar)
                                                                tuchar)
                                                              (tptr tuchar))
                                                            tuchar))
                                                        (Sifthenelse 
                                                          (Ebinop Oand
                                                            (Etempvar _t'341 tuchar)
                                                            (Econst_int (Int.repr 64) tint)
                                                            tint)
                                                          (Sloop
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'37
                                                                  (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                (Sset _ptr
                                                                  (Etempvar _t'37 (tptr tschar))))
                                                              (Sifthenelse 
                                                                (Ebinop Olt
                                                                  (Etempvar _t'37 (tptr tschar))
                                                                  (Etempvar _end (tptr tschar))
                                                                  tint)
                                                                (Sgoto _http_msg_rpver)
                                                                (Ssequence
                                                                  (Sset _state
                                                                    (Econst_int (Int.repr 10) tint))
                                                                  (Sgoto _http_msg_ood))))
                                                            Sbreak)
                                                          Sskip)))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'329
                                                          (Ederef
                                                            (Etempvar _ptr (tptr tschar))
                                                            tschar))
                                                        (Ssequence
                                                          (Sset _t'330
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _http_char_classes (tarray tuchar 256))
                                                                (Ecast
                                                                  (Etempvar _t'329 tschar)
                                                                  tuchar)
                                                                (tptr tuchar))
                                                              tuchar))
                                                          (Sifthenelse 
                                                            (Ebinop Oand
                                                              (Etempvar _t'330 tuchar)
                                                              (Econst_int (Int.repr 8) tint)
                                                              tint)
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'339
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                (Sassign
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong)
                                                                  (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _t'339 (tptr tschar))
                                                                    tlong)))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _restarting tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'338
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sset _t'38
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'338 tulong)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'38
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                    (Sifthenelse (Etempvar _t'38 tint)
                                                                    (Ssequence
                                                                    (Sset _t'332
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'333
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'332 (tptr tschar))
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _t'333 tschar)
                                                                    (Econst_int (Int.repr 49) tint)
                                                                    tint)
                                                                    (Sset _t'39
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Ssequence
                                                                    (Sset _t'334
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'335
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'334 (tptr tschar))
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'335 tschar)
                                                                    (Econst_int (Int.repr 49) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'336
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'337
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'336 (tptr tschar))
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'39
                                                                    (Ecast
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'337 tschar)
                                                                    (Econst_int (Int.repr 49) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'39
                                                                    (Ecast
                                                                    (Etempvar _t'39 tint)
                                                                    tbool)))
                                                                    (Sset _t'39
                                                                    (Ecast
                                                                    (Etempvar _t'39 tint)
                                                                    tbool)))
                                                                    (Ssequence
                                                                    (Sset _t'39
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))
                                                                    (Sset _t'39
                                                                    (Ecast
                                                                    (Etempvar _t'39 tint)
                                                                    tbool)))))))))
                                                                    (Sset _t'39
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                  (Sifthenelse (Etempvar _t'39 tint)
                                                                    (Ssequence
                                                                    (Sset _t'331
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Etempvar _t'331 tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)))
                                                                    Sskip))
                                                                (Sloop
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'40
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'40 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'40 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpver_sp)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 11) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                  Sbreak)))
                                                            Sskip)))
                                                      (Ssequence
                                                        (Sset _state
                                                          (Econst_int (Int.repr 10) tint))
                                                        (Sgoto _http_msg_invalid)))))
                                                (LScons (Some 11)
                                                  (Ssequence
                                                    (Slabel _http_msg_rpver_sp
                                                      Sskip)
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'327
                                                          (Ederef
                                                            (Etempvar _ptr (tptr tschar))
                                                            tschar))
                                                        (Ssequence
                                                          (Sset _t'328
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _http_char_classes (tarray tuchar 256))
                                                                (Ecast
                                                                  (Etempvar _t'327 tschar)
                                                                  tuchar)
                                                                (tptr tuchar))
                                                              tuchar))
                                                          (Sifthenelse 
                                                            (Eunop Onotbool
                                                              (Ebinop Oand
                                                                (Etempvar _t'328 tuchar)
                                                                (Econst_int (Int.repr 4) tint)
                                                                tint) tint)
                                                            (Ssequence
                                                              (Sassign
                                                                (Efield
                                                                  (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                  _status
                                                                  tushort)
                                                                (Econst_int (Int.repr 0) tint))
                                                              (Ssequence
                                                                (Sassign
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar))
                                                                  (Etempvar _ptr (tptr tschar)))
                                                                (Sgoto _http_msg_rpcode)))
                                                            Sskip)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'325
                                                            (Ederef
                                                              (Etempvar _ptr (tptr tschar))
                                                              tschar))
                                                          (Ssequence
                                                            (Sset _t'326
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _http_char_classes (tarray tuchar 256))
                                                                  (Ecast
                                                                    (Etempvar _t'325 tschar)
                                                                    tuchar)
                                                                  (tptr tuchar))
                                                                tuchar))
                                                            (Sifthenelse 
                                                              (Ebinop Oand
                                                                (Etempvar _t'326 tuchar)
                                                                (Econst_int (Int.repr 8) tint)
                                                                tint)
                                                              (Sloop
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'41
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'41 (tptr tschar))))
                                                                  (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'41 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpver_sp)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 11) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                Sbreak)
                                                              Sskip)))
                                                        (Ssequence
                                                          (Sset _state
                                                            (Econst_int (Int.repr 11) tint))
                                                          (Sgoto _http_msg_invalid)))))
                                                  (LScons (Some 12)
                                                    (Ssequence
                                                      (Slabel _http_msg_rpcode
                                                        Sskip)
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'316
                                                            (Ederef
                                                              (Etempvar _ptr (tptr tschar))
                                                              tschar))
                                                          (Ssequence
                                                            (Sset _t'317
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _http_char_classes (tarray tuchar 256))
                                                                  (Ecast
                                                                    (Etempvar _t'316 tschar)
                                                                    tuchar)
                                                                  (tptr tuchar))
                                                                tuchar))
                                                            (Sifthenelse 
                                                              (Ebinop Oand
                                                                (Etempvar _t'317 tuchar)
                                                                (Econst_int (Int.repr 128) tint)
                                                                tint)
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _restarting tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'324
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sset _t'44
                                                                    (Ecast
                                                                    (Ebinop Oge
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _t'324 (tptr tschar))
                                                                    tlong)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'44
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                  (Sifthenelse (Etempvar _t'44 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'322
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _status
                                                                    tushort))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'322 tushort)
                                                                    (Ebinop Odiv
                                                                    (Ebinop Osub
                                                                    (Ecast
                                                                    (Eunop Onotint
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    tushort)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'42
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'323
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sset _t'42
                                                                    (Ecast
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'323 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'42 tint)
                                                                    (Sset _t'43
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'321
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hres_vio
                                                                    tuint))
                                                                    (Sset _t'43
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'321 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'43 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 12) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    (Ssequence
                                                                    (Sset _t'320
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'320 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong))
                                                                    Sskip))))
                                                                    Sskip))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'318
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _status
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sset _t'319
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _status
                                                                    tushort)
                                                                    (Ebinop Osub
                                                                    (Ebinop Oadd
                                                                    (Ebinop Omul
                                                                    (Etempvar _t'318 tushort)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    (Etempvar _t'319 tschar)
                                                                    tint)
                                                                    (Econst_int (Int.repr 48) tint)
                                                                    tint))))
                                                                  (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'45
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'45 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'45 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpcode)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 12) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)))
                                                              Sskip)))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'314
                                                              (Ederef
                                                                (Etempvar _ptr (tptr tschar))
                                                                tschar))
                                                            (Ssequence
                                                              (Sset _t'315
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'314 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                  tuchar))
                                                              (Sifthenelse 
                                                                (Eunop Onotbool
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'315 tuchar)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                  tint)
                                                                (Ssequence
                                                                  (Sset _state
                                                                    (Econst_int (Int.repr 12) tint))
                                                                  (Sgoto _http_msg_invalid))
                                                                Sskip)))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'307
                                                                (Ederef
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  tschar))
                                                              (Ssequence
                                                                (Sset _t'308
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'307 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                (Sifthenelse 
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'308 tuchar)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'313
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong)
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _t'313 (tptr tschar))
                                                                    tlong)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'309
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'309 tulong)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'311
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'311 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'46
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'312
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hres_vio
                                                                    tuint))
                                                                    (Sset _t'46
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'312 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 3) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'46 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 12) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    (Ssequence
                                                                    (Sset _t'310
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'310 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'47
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'47 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'47 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpcode_sp)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 13) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)))
                                                                  Sskip)))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'306
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                (Sassign
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong)
                                                                  (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _t'306 (tptr tschar))
                                                                    tlong)))
                                                              (Ssequence
                                                                (Slabel _http_msg_rsp_reason
                                                                  Sskip)
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__23 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Etempvar _ptr (tptr tschar)) ::
                                                                    (Econst_int (Int.repr 0) tint) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _r
                                                                    (Tstruct _ist noattr))
                                                                    (Evar __res__23 (Tstruct _ist noattr))))
                                                                  (Sgoto _http_msg_rpline_eol))))))))
                                                    (LScons (Some 13)
                                                      (Ssequence
                                                        (Slabel _http_msg_rpcode_sp
                                                          Sskip)
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'304
                                                              (Ederef
                                                                (Etempvar _ptr (tptr tschar))
                                                                tschar))
                                                            (Ssequence
                                                              (Sset _t'305
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'304 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                  tuchar))
                                                              (Sifthenelse 
                                                                (Eunop Onotbool
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'305 tuchar)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                  tint)
                                                                (Ssequence
                                                                  (Sassign
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _r
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar))
                                                                    (Etempvar _ptr (tptr tschar)))
                                                                  (Sgoto _http_msg_rpreason))
                                                                Sskip)))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'302
                                                                (Ederef
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  tschar))
                                                              (Ssequence
                                                                (Sset _t'303
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'302 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                (Sifthenelse 
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'303 tuchar)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                  (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'48
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'48 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'48 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpcode_sp)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 13) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                  Sskip)))
                                                            (Sgoto _http_msg_rsp_reason))))
                                                      (LScons (Some 14)
                                                        (Ssequence
                                                          (Slabel _http_msg_rpreason
                                                            Sskip)
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'300
                                                                (Ederef
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  tschar))
                                                              (Ssequence
                                                                (Sset _t'301
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'300 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                (Sifthenelse 
                                                                  (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'301 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                                    tint)
                                                                  (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'49
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'49 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'49 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpreason)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 14) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                  Sskip)))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'299
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _r
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                (Sassign
                                                                  (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _r
                                                                    (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong)
                                                                  (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _t'299 (tptr tschar))
                                                                    tlong)))
                                                              (Ssequence
                                                                (Slabel _http_msg_rpline_eol
                                                                  Sskip)
                                                                (Ssequence
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Etempvar _hdr_num tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 14) tint))
                                                                    (Sgoto _http_output_full))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _t'298
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'298 tuint)
                                                                    (Econst_int (Int.repr 1024) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'50
                                                                    (Etempvar _hdr_count tuint))
                                                                    (Sset _hdr_count
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'50 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__22 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_26 (tarray tschar 8)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 8) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil)))
                                                                    (Scall None
                                                                    (Evar _http_set_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _t'50 tuint)
                                                                    (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar __res__22 (Tstruct _ist noattr)) ::
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _st
                                                                    (Tstruct __267 noattr))
                                                                    _c
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    Sskip)))
                                                                    Sskip)
                                                                  (Ssequence
                                                                    (Sset _sol
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'297
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'297 tschar)
                                                                    (Econst_int (Int.repr 13) tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'51
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'51 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'51 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_rpline_end)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 15) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                    Sskip))
                                                                    (Sgoto _http_msg_rpline_end))))))))
                                                        (LScons (Some 15)
                                                          (Ssequence
                                                            (Slabel _http_msg_rpline_end
                                                              Sskip)
                                                            (Ssequence
                                                              (Sloop
                                                                (Ssequence
                                                                  (Sset _t'296
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                  (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'296 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 15) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                Sbreak)
                                                              (Sloop
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'52
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'52 (tptr tschar))))
                                                                  (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'52 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_first)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 16) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                Sbreak)))
                                                          (LScons (Some 16)
                                                            (Ssequence
                                                              (Slabel _http_msg_hdr_first
                                                                Sskip)
                                                              (Ssequence
                                                                (Sset _sol
                                                                  (Ecast
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    tuint))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'294
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'295
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'294 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'295 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_name)
                                                                    Sskip)))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'293
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'293 tschar)
                                                                    (Econst_int (Int.repr 13) tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'53
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'53 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'53 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_last_lf)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                    Sskip))
                                                                    (Sgoto _http_msg_last_lf)))))
                                                            (LScons (Some 17)
                                                              (Ssequence
                                                                (Slabel _http_msg_hdr_name
                                                                  Sskip)
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'285
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'286
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'285 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'286 tuchar)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'292
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Scall (Some _t'59)
                                                                    (Evar _isupper 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Ecast
                                                                    (Etempvar _t'292 tschar)
                                                                    tuchar) ::
                                                                    nil)))
                                                                    (Sifthenelse (Etempvar _t'59 tint)
                                                                    (Ssequence
                                                                    (Sset _t'291
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sset _t'60
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'291 tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)
                                                                    tbool)))
                                                                    (Sset _t'60
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'60 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'290
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Scall (Some _t'54)
                                                                    (Evar _tolower 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Ecast
                                                                    (Etempvar _t'290 tschar)
                                                                    tuchar) ::
                                                                    nil)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar)
                                                                    (Etempvar _t'54 tint)))
                                                                    (Ssequence
                                                                    (Sset _t'287
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'287 tschar)
                                                                    (Econst_int (Int.repr 95) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'289
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'289 tint)
                                                                    (Econst_int (Int.repr 29) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'56)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 4) tint) ::
                                                                    nil))
                                                                    (Sset _t'55
                                                                    (Ecast
                                                                    (Etempvar _t'56 tint)
                                                                    tbool)))
                                                                    (Sset _t'55
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'55 tint)
                                                                    (Sset _t'57
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'288
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'288 tint)
                                                                    (Econst_int (Int.repr 29) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'58)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 8) tint) ::
                                                                    nil))
                                                                    (Sset _t'57
                                                                    (Ecast
                                                                    (Etempvar _t'58 tint)
                                                                    tbool)))
                                                                    (Sset _t'57
                                                                    (Ecast
                                                                    (Etempvar _t'57 tint)
                                                                    tbool)))
                                                                    (Sset _t'57
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))))
                                                                    (Sifthenelse (Etempvar _t'57 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 2) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    Sskip))))
                                                                    Sskip)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'61
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'61 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'61 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_name)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 17) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak))
                                                                    Sskip)))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'284
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'284 tschar)
                                                                    (Econst_int (Int.repr 58) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _col
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Ole
                                                                    (Etempvar _col tuint)
                                                                    (Etempvar _sol tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 17) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'62
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'62 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'62 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_l1_sp)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 19) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'282
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'282 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'63
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'283
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'63
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'283 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'63 tint)
                                                                    (Sset _t'64
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'280
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'280 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'281
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                    (Sset _t'64
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'281 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'64
                                                                    (Ecast
                                                                    (Etempvar _t'64 tint)
                                                                    tbool)))
                                                                    (Sset _t'64
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))))
                                                                    (Sifthenelse (Etempvar _t'64 tint)
                                                                    (Sset _t'65
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'278
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'278 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'279
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hres_vio
                                                                    tuint))
                                                                    (Sset _t'65
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'279 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'65
                                                                    (Ecast
                                                                    (Etempvar _t'65 tint)
                                                                    tbool)))
                                                                    (Sset _t'65
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))))
                                                                    (Sifthenelse (Etempvar _t'65 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 17) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'277
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'277 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong))
                                                                    Sskip))
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'66
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'66 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'66 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_name)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 17) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak))))))
                                                              (LScons (Some 19)
                                                                (Ssequence
                                                                  (Slabel _http_msg_hdr_l1_sp
                                                                    Sskip)
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'275
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'276
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'275 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'276 tuchar)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'67
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'67 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'67 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_l1_sp)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 19) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Sset _sov
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'273
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'274
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'273 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'274 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_val)
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'272
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'272 tschar)
                                                                    (Econst_int (Int.repr 13) tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'68
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'68 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'68 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_l1_lf)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 20) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                    Sskip))
                                                                    (Sgoto _http_msg_hdr_l1_lf))))))
                                                                (LScons (Some 20)
                                                                  (Ssequence
                                                                    (Slabel _http_msg_hdr_l1_lf
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sset _t'271
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'271 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 20) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    Sbreak)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'69
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'69 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'69 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_l1_lws)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 21) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)))
                                                                  (LScons (Some 21)
                                                                    (Ssequence
                                                                    (Slabel _http_msg_hdr_l1_lws
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'269
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'270
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'269 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'270 tuchar)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'70)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 512) tint) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'70 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 21) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _sov tuint)
                                                                    (tptr tschar))
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _sov tuint)
                                                                    (tptr tschar))
                                                                    tschar)
                                                                    (Econst_int (Int.repr 32) tint)))
                                                                    (Sset _sov
                                                                    (Ebinop Oadd
                                                                    (Etempvar _sov tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    Sskip)
                                                                    (Sgoto _http_msg_hdr_l1_sp)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Sset _eol
                                                                    (Etempvar _sov tuint))
                                                                    (Sgoto _http_msg_complete_header))))
                                                                    (LScons (Some 22)
                                                                    (Ssequence
                                                                    (Slabel _http_msg_hdr_val
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 22) tint))
                                                                    (Sgoto _http_msg_ood))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Slabel _http_msg_hdr_val2
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'267
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Ecast
                                                                    (Etempvar _t'267 tschar)
                                                                    tuchar)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)
                                                                    (Sset _t'76
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'268
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'76
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'268 tschar)
                                                                    (Econst_int (Int.repr 127) tint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'76 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'260
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'260 tschar)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'264
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'264 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'71
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'265
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'265 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'266
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                    (Sset _t'71
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'266 tuint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'71
                                                                    (Ecast
                                                                    (Etempvar _t'71 tint)
                                                                    tbool)))
                                                                    (Sset _t'71
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))))
                                                                    (Sifthenelse (Etempvar _t'71 tint)
                                                                    (Sset _t'72
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'262
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'262 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'263
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hres_vio
                                                                    tuint))
                                                                    (Sset _t'72
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'263 tuint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'72
                                                                    (Ecast
                                                                    (Etempvar _t'72 tint)
                                                                    tbool)))
                                                                    (Sset _t'72
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))))
                                                                    (Sifthenelse (Etempvar _t'72 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 22) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _t'261
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'261 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong))
                                                                    Sskip)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'257
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'258
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'257 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'258 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _eol
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'259
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'259 tschar)
                                                                    (Econst_int (Int.repr 13) tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'73
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'73 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'73 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_l2_lf)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 23) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                    Sskip))
                                                                    (Sgoto _http_msg_hdr_l2_lf)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'256
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'256 tschar)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'75)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 1024) tint) ::
                                                                    nil))
                                                                    (Sset _t'74
                                                                    (Ecast
                                                                    (Etempvar _t'75 tint)
                                                                    tbool)))
                                                                    (Sset _t'74
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'74 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 22) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'77
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'77 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'77 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_val2)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 22) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)))))
                                                                    (LScons (Some 23)
                                                                    (Ssequence
                                                                    (Slabel _http_msg_hdr_l2_lf
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sset _t'255
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'255 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 23) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    Sbreak)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'78
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'78 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'78 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_l2_lws)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)))
                                                                    (LScons (Some 24)
                                                                    (Ssequence
                                                                    (Slabel _http_msg_hdr_l2_lws
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'253
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'254
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'253 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'254 tuchar)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'79)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 512) tint) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'79 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _eol tuint)
                                                                    (tptr tschar))
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _eol tuint)
                                                                    (tptr tschar))
                                                                    tschar)
                                                                    (Econst_int (Int.repr 32) tint)))
                                                                    (Sset _eol
                                                                    (Ebinop Oadd
                                                                    (Etempvar _eol tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    Sskip)
                                                                    (Sgoto _http_msg_hdr_val)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Slabel _http_msg_complete_header
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _sov tuint)
                                                                    (Etempvar _eol tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'251
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _sov tuint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'252
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'251 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _t'80
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'252 tuchar)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'80
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                    (Sifthenelse (Etempvar _t'80 tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                    (Sset _sov
                                                                    (Ebinop Oadd
                                                                    (Etempvar _sov tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Ebinop Osub
                                                                    (Etempvar _eol tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Etempvar _sov tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'249
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Ebinop Osub
                                                                    (Etempvar _eol tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'250
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'249 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _t'81
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'250 tuchar)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'81
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                    (Sifthenelse (Etempvar _t'81 tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                    (Sset _eol
                                                                    (Ebinop Osub
                                                                    (Etempvar _eol tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__21 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _sol tuint)
                                                                    (tptr tschar)) ::
                                                                    (Ebinop Osub
                                                                    (Etempvar _col tuint)
                                                                    (Etempvar _sol tuint)
                                                                    tuint) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    (Evar __res__21 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__20 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _sov tuint)
                                                                    (tptr tschar)) ::
                                                                    (Ebinop Osub
                                                                    (Etempvar _eol tuint)
                                                                    (Etempvar _sov tuint)
                                                                    tuint) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    (Evar __res__20 (Tstruct _ist noattr))))
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Etempvar _hdr_num tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Sgoto _http_output_full))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'243
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'243 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _i
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tulong))
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'245
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _i tulong)
                                                                    (Etempvar _t'245 tulong)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'246
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'247
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'246 (tptr tschar))
                                                                    (Etempvar _i tulong)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'248
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'247 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _t'82
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'248 tuchar)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sset _t'82
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'82 tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                    (Sset _i
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _t'244
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _i tulong)
                                                                    (Etempvar _t'244 tulong)
                                                                    tint)
                                                                    Sbreak
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'240
                                                                    (Efield
                                                                    (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                                                                    _found
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'240 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'242
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'242 tint)
                                                                    (Econst_int (Int.repr 29) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _istfind 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    tschar ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__19 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar _n (Tstruct _ist noattr)) ::
                                                                    (Econst_int (Int.repr 95) tint) ::
                                                                    nil))
                                                                    (Scall (Some _t'85)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar __res__19 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _t'84
                                                                    (Ecast
                                                                    (Etempvar _t'85 tulong)
                                                                    tbool)))
                                                                    (Sset _t'84
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'84 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'87)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 16) tint) ::
                                                                    nil))
                                                                    (Sset _t'86
                                                                    (Ecast
                                                                    (Etempvar _t'87 tint)
                                                                    tbool)))
                                                                    (Sset _t'86
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'86 tint)
                                                                    (Sset _t'83
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'241
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'241 tint)
                                                                    (Econst_int (Int.repr 29) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _istfind 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    tschar ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__18 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar _n (Tstruct _ist noattr)) ::
                                                                    (Econst_int (Int.repr 95) tint) ::
                                                                    nil))
                                                                    (Scall (Some _t'89)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar __res__18 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _t'88
                                                                    (Ecast
                                                                    (Etempvar _t'89 tulong)
                                                                    tbool)))
                                                                    (Sset _t'88
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'88 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'90)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 32) tint) ::
                                                                    nil))
                                                                    (Sset _t'83
                                                                    (Ecast
                                                                    (Etempvar _t'90 tint)
                                                                    tbool)))
                                                                    (Sset _t'83
                                                                    (Ecast
                                                                    (Etempvar _t'83 tint)
                                                                    tbool)))
                                                                    (Sset _t'83
                                                                    (Ecast
                                                                    (Etempvar _t'83 tint)
                                                                    tbool)))
                                                                    (Ssequence
                                                                    (Sset _t'83
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))
                                                                    (Sset _t'83
                                                                    (Ecast
                                                                    (Etempvar _t'83 tint)
                                                                    tbool)))))))
                                                                    (Sset _t'83
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'83 tint)
                                                                    Sbreak
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'231
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'231 tint)
                                                                    (Econst_int (Int.repr 29) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'232
                                                                    (Efield
                                                                    (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                                                                    _rules
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'232 tuint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'237
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _t'237 tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'238
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'239
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'238 (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'96
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'239 tschar)
                                                                    (Econst_int (Int.repr 45) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'96
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'96 tint)
                                                                    (Ssequence
                                                                    (Sset _t'233
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'234
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'233 (tptr tschar))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'234 tschar)
                                                                    (Econst_int (Int.repr 120) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Etempvar _t'95 tint)
                                                                    tbool)))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Etempvar _t'95 tint)
                                                                    tbool)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'235
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'236
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'235 (tptr tschar))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'236 tschar)
                                                                    (Econst_int (Int.repr 88) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Etempvar _t'95 tint)
                                                                    tbool)))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Etempvar _t'95 tint)
                                                                    tbool)))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Etempvar _t'95 tint)
                                                                    tbool))))))
                                                                    (Ssequence
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Etempvar _t'95 tint)
                                                                    tbool)))))
                                                                    (Sset _t'95
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))
                                                                    (Sset _t'95
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'95 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'98)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 64) tint) ::
                                                                    nil))
                                                                    (Sset _t'97
                                                                    (Ecast
                                                                    (Etempvar _t'98 tint)
                                                                    tbool)))
                                                                    (Sset _t'97
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'97 tint)
                                                                    Sbreak
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'222
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'222 tint)
                                                                    (Econst_int (Int.repr 29) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'223
                                                                    (Efield
                                                                    (Evar _http_hdng_chk (Tstruct _http_hdng_chk__1 noattr))
                                                                    _rules
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'223 tuint)
                                                                    (Econst_int (Int.repr 128) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'228
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _t'228 tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'229
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'230
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'229 (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'92
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'230 tschar)
                                                                    (Econst_int (Int.repr 45) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'92
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'92 tint)
                                                                    (Ssequence
                                                                    (Sset _t'224
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'225
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'224 (tptr tschar))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'225 tschar)
                                                                    (Econst_int (Int.repr 120) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Etempvar _t'91 tint)
                                                                    tbool)))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Etempvar _t'91 tint)
                                                                    tbool)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'226
                                                                    (Efield
                                                                    (Evar _n (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sset _t'227
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'226 (tptr tschar))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'227 tschar)
                                                                    (Econst_int (Int.repr 88) tint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Etempvar _t'91 tint)
                                                                    tbool)))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Etempvar _t'91 tint)
                                                                    tbool)))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Etempvar _t'91 tint)
                                                                    tbool))))))
                                                                    (Ssequence
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Etempvar _t'91 tint)
                                                                    tbool)))))
                                                                    (Sset _t'91
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tbool))))
                                                                    (Sset _t'91
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'91 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'94)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 128) tint) ::
                                                                    nil))
                                                                    (Sset _t'93
                                                                    (Ecast
                                                                    (Etempvar _t'94 tint)
                                                                    tbool)))
                                                                    (Sset _t'93
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'93 tint)
                                                                    Sbreak
                                                                    Sskip))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__17 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_24 (tarray tschar 18)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 18) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'113)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _n (Tstruct _ist noattr)) ::
                                                                    (Evar __res__17 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sifthenelse (Etempvar _t'113 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'99)
                                                                    (Evar _h1_parse_xfer_enc_header 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _h1m noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) ::
                                                                    (Evar _v (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _ret
                                                                    (Etempvar _t'99 tint)))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _ret tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _ret tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'100
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'221
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sset _t'100
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'221 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool))))
                                                                    (Sifthenelse (Etempvar _t'100 tint)
                                                                    (Sset _t'101
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'220
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sset _t'101
                                                                    (Ecast
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'220 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'101 tint)
                                                                    (Sset _t'102
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'219
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hres_vio
                                                                    tuint))
                                                                    (Sset _t'102
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'219 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 6) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'102 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _t'218
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'218 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong))
                                                                    Sskip)))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _ret tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    Sbreak
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__16 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_23 (tarray tschar 15)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 15) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'112)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _n (Tstruct _ist noattr)) ::
                                                                    (Evar __res__16 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sifthenelse (Etempvar _t'112 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'217
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _body_len
                                                                    tulong))
                                                                    (Sassign
                                                                    (Evar _body_len tulong)
                                                                    (Etempvar _t'217 tulong)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'216
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Scall (Some _t'103)
                                                                    (Evar _http_parse_cont_len_header 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tulong) ::
                                                                    tint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Eaddrof
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Eaddrof
                                                                    (Evar _body_len tulong)
                                                                    (tptr tulong)) ::
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'216 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint) ::
                                                                    nil)))
                                                                    (Sset _ret
                                                                    (Etempvar _t'103 tint)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _ret tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _ret tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    Sbreak
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'215
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Etempvar _t'215 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'214
                                                                    (Evar _body_len tulong))
                                                                    (Sset _t'104
                                                                    (Ecast
                                                                    (Etempvar _t'214 tulong)
                                                                    tulong)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _body_len
                                                                    tulong)
                                                                    (Etempvar _t'104 tulong)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _curr_len
                                                                    tulong)
                                                                    (Etempvar _t'104 tulong)))))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__15 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_25 (tarray tschar 11)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 11) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'111)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _n (Tstruct _ist noattr)) ::
                                                                    (Evar __res__15 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sifthenelse (Etempvar _t'111 tint)
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _h1_parse_connection_header 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _h1m noattr)) ::
                                                                    (tptr (Tstruct _ist noattr)) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) ::
                                                                    (Eaddrof
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Sset _t'213
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'213 tulong)
                                                                    tint)
                                                                    Sbreak
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__14 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_16 (tarray tschar 8)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 8) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'110)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _n (Tstruct _ist noattr)) ::
                                                                    (Evar __res__14 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sifthenelse (Etempvar _t'110 tint)
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _h1_parse_upgrade_header 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _h1m noattr)) ::
                                                                    (tptr (Tstruct _ist noattr)) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) ::
                                                                    (Eaddrof
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Sset _t'212
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'212 tulong)
                                                                    tint)
                                                                    Sbreak
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'211
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'211 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__13 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_22 (tarray tschar 5)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 5) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'109)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _n (Tstruct _ist noattr)) ::
                                                                    (Evar __res__13 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _t'108
                                                                    (Ecast
                                                                    (Etempvar _t'109 tint)
                                                                    tbool)))
                                                                    (Sset _t'108
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'108 tint)
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _host_idx tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _host_idx
                                                                    (Etempvar _hdr_count tuint))
                                                                    (Ssequence
                                                                    (Scall (Some _t'105)
                                                                    (Evar _http_authority_has_forbidden_char 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _v (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'105 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'106)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _v (Tstruct _ist noattr)) ::
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _host_idx tint)
                                                                    (tptr (Tstruct _http_hdr noattr)))
                                                                    (Tstruct _http_hdr noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'106 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'107)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 1) tint) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'107 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 24) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Evar _v (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    Sskip))
                                                                    Sbreak)))
                                                                    Sskip))))))))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'114
                                                                    (Etempvar _hdr_count tuint))
                                                                    (Sset _hdr_count
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'114 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    (Scall None
                                                                    (Evar _http_set_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _t'114 tuint)
                                                                    (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar _n (Tstruct _ist noattr)) ::
                                                                    (Evar _v (Tstruct _ist noattr)) ::
                                                                    nil))))))))
                                                                    Sbreak)))))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _sol
                                                                    (Ecast
                                                                    (Ebinop Osub
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'209
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'210
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'209 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'210 tuchar)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sgoto _http_msg_hdr_name)
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'208
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'208 tschar)
                                                                    (Econst_int (Int.repr 13) tint)
                                                                    tint)
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'115
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar))
                                                                    (tptr tschar)))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'115 (tptr tschar))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'115 (tptr tschar))
                                                                    (Etempvar _end (tptr tschar))
                                                                    tint)
                                                                    (Sgoto _http_msg_last_lf)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Sgoto _http_msg_ood))))
                                                                    Sbreak)
                                                                    Sskip))
                                                                    (Sgoto _http_msg_last_lf))))))))
                                                                    (LScons (Some 25)
                                                                    (Ssequence
                                                                    (Slabel _http_msg_last_lf
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sset _t'207
                                                                    (Ederef
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'207 tschar)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    Sbreak)
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tschar))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tschar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Etempvar _hdr_num tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Sgoto _http_output_full))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'116
                                                                    (Etempvar _hdr_count tuint))
                                                                    (Sset _hdr_count
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'116 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__12 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Ebinop Oadd
                                                                    (Etempvar _start (tptr tschar))
                                                                    (Etempvar _sol tuint)
                                                                    (tptr tschar)) ::
                                                                    (Econst_int (Int.repr 0) tint) ::
                                                                    nil)))
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__11 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_21 (tarray tschar 1)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 1) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil)))
                                                                    (Scall None
                                                                    (Evar _http_set_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _t'116 tuint)
                                                                    (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar __res__12 (Tstruct _ist noattr)) ::
                                                                    (Evar __res__11 (Tstruct _ist noattr)) ::
                                                                    nil))))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse (Etempvar _restarting tint)
                                                                    (Sgoto _restart)
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'179
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'179 tuint)
                                                                    (Ebinop Oor
                                                                    (Econst_int (Int.repr 2048) tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _http_uri_parser_init 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_uri_parser noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__10 (Tstruct _http_uri_parser noattr))
                                                                    (tptr (Tstruct _http_uri_parser noattr))) ::
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _parser (Tstruct _http_uri_parser noattr))
                                                                    (Evar __res__10 (Tstruct _http_uri_parser noattr))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__9 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Econst_int (Int.repr 0) tint) ::
                                                                    (Econst_int (Int.repr 0) tint) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _authority (Tstruct _ist noattr))
                                                                    (Evar __res__9 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Sset _ret__1
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sset _bad_authority
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sloop
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Ssequence
                                                                    (Sset _t'180
                                                                    (Efield
                                                                    (Evar _parser (Tstruct _http_uri_parser noattr))
                                                                    _format
                                                                    tint))
                                                                    (Sswitch (Etempvar _t'180 tint)
                                                                    (LScons (Some 1)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'205
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _meth
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'205 tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'206
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _meth
                                                                    tint))
                                                                    (Sset _t'117
                                                                    (Ecast
                                                                    (Ebinop One
                                                                    (Etempvar _t'206 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'117
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'117 tint)
                                                                    (Sset _t'118
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Scall (Some _t'119)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _t'118
                                                                    (Ecast
                                                                    (Ebinop One
                                                                    (Etempvar _t'119 tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'118 tint)
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    Sbreak)
                                                                    (LScons (Some 2)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'204
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _meth
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'204 tint)
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    Sbreak)
                                                                    (LScons (Some 3)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _http_parse_scheme 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr (Tstruct _http_uri_parser noattr)) ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__8 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Eaddrof
                                                                    (Evar _parser (Tstruct _http_uri_parser noattr))
                                                                    (tptr (Tstruct _http_uri_parser noattr))) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _scheme (Tstruct _ist noattr))
                                                                    (Evar __res__8 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _http_parse_authority 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr (Tstruct _http_uri_parser noattr)) ::
                                                                    tint ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__7 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Eaddrof
                                                                    (Evar _parser (Tstruct _http_uri_parser noattr))
                                                                    (tptr (Tstruct _http_uri_parser noattr))) ::
                                                                    (Econst_int (Int.repr 1) tint) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _authority (Tstruct _ist noattr))
                                                                    (Evar __res__7 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'120)
                                                                    (Evar _http_authority_has_forbidden_char 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _authority (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _bad_authority
                                                                    (Etempvar _t'120 tint)))
                                                                    (Ssequence
                                                                    (Sifthenelse (Etempvar _bad_authority tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'202
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'202 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'121
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'203
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                    (Sset _t'121
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'203 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'121 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Ssequence
                                                                    (Sloop
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _t'200
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'200 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'201
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'201 (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong)))
                                                                    Sskip)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'143)
                                                                    (Evar _isttest 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'143 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _host
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tvoid)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'199
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _meth
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'199 tint)
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _host_idx tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _host
                                                                    (Eaddrof
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _host_idx tint)
                                                                    (tptr (Tstruct _http_hdr noattr)))
                                                                    (Tstruct _http_hdr noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'122)
                                                                    (Evar _h1_validate_connect_authority 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (tptr (Tstruct _ist noattr)) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                                                    (Evar _authority (Tstruct _ist noattr)) ::
                                                                    (Etempvar _host (tptr (Tstruct _ist noattr))) ::
                                                                    nil))
                                                                    (Sset _ret__1
                                                                    (Etempvar _t'122 tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _ret__1 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'124)
                                                                    (Evar _istptr 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    (tptr tschar)
                                                                    cc_default))
                                                                    ((Evar _authority (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Scall (Some _t'125)
                                                                    (Evar _istptr 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    (tptr tschar)
                                                                    cc_default))
                                                                    ((Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _t'124 (tptr tschar))
                                                                    (Etempvar _t'125 (tptr tschar))
                                                                    tint)
                                                                    (Sset _t'123
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'126)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar _authority (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Scall (Some _t'127)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _t'123
                                                                    (Ecast
                                                                    (Ebinop One
                                                                    (Etempvar _t'126 tulong)
                                                                    (Etempvar _t'127 tulong)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'123
                                                                    (Ecast
                                                                    (Etempvar _t'123 tint)
                                                                    tbool)))))
                                                                    (Sset _t'123
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                    (Sifthenelse (Etempvar _t'123 tint)
                                                                    (Sset _ret__1
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    Sskip))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _ret__1 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'197
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'197 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'129
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'198
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                    (Sset _t'129
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'198 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'129 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Ssequence
                                                                    (Sloop
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _ret__1 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'196
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sset _t'128
                                                                    (Ecast
                                                                    (Etempvar _t'196 (tptr tschar))
                                                                    (tptr tschar))))
                                                                    (Ssequence
                                                                    (Sset _t'195
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _host (tptr (Tstruct _ist noattr)))
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sset _t'128
                                                                    (Ecast
                                                                    (Etempvar _t'195 (tptr tschar))
                                                                    (tptr tschar)))))
                                                                    (Sset _ptr
                                                                    (Etempvar _t'128 (tptr tschar))))
                                                                    (Sgoto _http_msg_invalid))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _t'192
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'192 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _ret__1 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'194
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sset _t'130
                                                                    (Ecast
                                                                    (Etempvar _t'194 (tptr tschar))
                                                                    (tptr tschar))))
                                                                    (Ssequence
                                                                    (Sset _t'193
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _host (tptr (Tstruct _ist noattr)))
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sset _t'130
                                                                    (Ecast
                                                                    (Etempvar _t'193 (tptr tschar))
                                                                    (tptr tschar)))))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'130 (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong)))
                                                                    Sskip)))
                                                                    Sskip))))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__6 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Econst_int (Int.repr 0) tint) ::
                                                                    (Econst_int (Int.repr 0) tint) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _host__1 (Tstruct _ist noattr))
                                                                    (Evar __res__6 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Evar _uri_host (Tstruct _ist noattr))
                                                                    (Evar _authority (Tstruct _ist noattr)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _http_get_host_port 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__5 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar _authority (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _uri_port (Tstruct _ist noattr))
                                                                    (Evar __res__5 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'191
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _meth
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'191 tint)
                                                                    (Econst_int (Int.repr 7) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'132)
                                                                    (Evar _isttest 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _uri_port (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'132 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'131)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar _uri_port (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Sset _t'190
                                                                    (Efield
                                                                    (Evar _uri_host (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Evar _uri_host (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'190 tulong)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'131 tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong)
                                                                    tulong))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'134)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar _uri_host (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'134 tulong)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__4 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_9 (tarray tschar 8)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 8) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'136)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                                                    (Evar __res__4 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sifthenelse (Etempvar _t'136 tint)
                                                                    (Sset _t'135
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tbool))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__3 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_11 (tarray tschar 9)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 9) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'137)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                                                    (Evar __res__3 (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _t'135
                                                                    (Ecast
                                                                    (Etempvar _t'137 tint)
                                                                    tbool)))
                                                                    (Sset _t'135
                                                                    (Ecast
                                                                    (Etempvar _t'135 tint)
                                                                    tbool)))))
                                                                    (Sset _t'135
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'135 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'188
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'188 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'133
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'189
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                    (Sset _t'133
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'189 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 9) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'133 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _t'186
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'186 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'187
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'187 (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong)))
                                                                    Sskip)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _host_idx tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Evar _host__1 (Tstruct _ist noattr))
                                                                    (Efield
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _host_idx tint)
                                                                    (tptr (Tstruct _http_hdr noattr)))
                                                                    (Tstruct _http_hdr noattr))
                                                                    _v
                                                                    (Tstruct _ist noattr)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'140)
                                                                    (Evar _isttest 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _host__1 (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'140 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'142)
                                                                    (Evar _isteqi 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _authority (Tstruct _ist noattr)) ::
                                                                    (Evar _host__1 (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _t'141
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'142 tint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'141
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'141 tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'138)
                                                                    (Evar _h1_validate_mismatch_authority 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                                                    (Evar _authority (Tstruct _ist noattr)) ::
                                                                    (Evar _host__1 (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _ret__1
                                                                    (Etempvar _t'138 tint)))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _ret__1 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'184
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'184 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'139
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'185
                                                                    (Efield
                                                                    (Evar _global (Tstruct _global__1 noattr))
                                                                    _acc_hreq_vio
                                                                    tuint))
                                                                    (Sset _t'139
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'185 tuint)
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    (Econst_int (Int.repr 10) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    tbool)))))
                                                                    (Sifthenelse (Etempvar _t'139 tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Evar _host__1 (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _t'182
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'182 tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'183
                                                                    (Efield
                                                                    (Evar _host__1 (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _err_pos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'183 (tptr tschar))
                                                                    (Etempvar _start (tptr tschar))
                                                                    tlong)
                                                                    (Etempvar _skip tuint)
                                                                    tlong)))
                                                                    Sskip)))
                                                                    Sskip))
                                                                    Sskip)))))))))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _ret__1 tint)
                                                                    tint)
                                                                    (Sset _t'148
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _host_idx tint)
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    tbool))
                                                                    (Sset _t'148
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                    (Sifthenelse (Etempvar _t'148 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'150)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar _authority (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _t'149
                                                                    (Ecast
                                                                    (Etempvar _t'150 tulong)
                                                                    tbool)))
                                                                    (Sset _t'149
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'149 tint)
                                                                    (Sset _t'151
                                                                    (Ecast
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    tbool))
                                                                    (Sset _t'151
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'151 tint)
                                                                    (Sset _t'152
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Etempvar _skip_update tint)
                                                                    tint)
                                                                    tbool))
                                                                    (Sset _t'152
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'152 tint)
                                                                    (Sset _t'153
                                                                    (Ecast
                                                                    (Eunop Onotbool
                                                                    (Etempvar _bad_authority tint)
                                                                    tint)
                                                                    tbool))
                                                                    (Sset _t'153
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'153 tint)
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Evar _new_host (Tstruct _ist noattr))
                                                                    (Evar _authority (Tstruct _ist noattr)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _http_get_host_port 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__2 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar _authority (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sassign
                                                                    (Evar _port (Tstruct _ist noattr))
                                                                    (Evar __res__2 (Tstruct _ist noattr))))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Etempvar _hdr_num tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 25) tint))
                                                                    (Sgoto _http_output_full))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'145)
                                                                    (Evar _isttest 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _port (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'145 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'147)
                                                                    (Evar _http_is_default_port 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Evar _scheme (Tstruct _ist noattr)) ::
                                                                    (Evar _port (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Sset _t'146
                                                                    (Ecast
                                                                    (Etempvar _t'147 tint)
                                                                    tbool)))
                                                                    (Sset _t'146
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                    (Sifthenelse (Etempvar _t'146 tint)
                                                                    (Ssequence
                                                                    (Scall (Some _t'144)
                                                                    (Evar _istlen 
                                                                    (Tfunction
                                                                    ((Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tulong
                                                                    cc_default))
                                                                    ((Evar _port (Tstruct _ist noattr)) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Sset _t'181
                                                                    (Efield
                                                                    (Evar _new_host (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Evar _new_host (Tstruct _ist noattr))
                                                                    _len
                                                                    tulong)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'181 tulong)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'144 tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong)
                                                                    tulong))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Etempvar _hdr_count tuint)
                                                                    (tptr (Tstruct _http_hdr noattr)))
                                                                    (Tstruct _http_hdr noattr))
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Ebinop Osub
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr (Tstruct _http_hdr noattr)))
                                                                    (Tstruct _http_hdr noattr)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res__1 (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_22 (tarray tschar 5)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 5) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall None
                                                                    (Evar _http_set_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
                                                                    (Ebinop Osub
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar __res__1 (Tstruct _ist noattr)) ::
                                                                    (Evar _new_host (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _hdr_count
                                                                    (Ebinop Oadd
                                                                    (Etempvar _hdr_count tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))))))))
                                                                    Sskip))
                                                                    Sbreak))))))
                                                                    (LScons None
                                                                    (Ssequence
                                                                    (Sset _ptr
                                                                    (Efield
                                                                    (Efield
                                                                    (Efield
                                                                    (Evar _sl (Tunion _h1_sl noattr))
                                                                    _rq
                                                                    (Tstruct __266 noattr))
                                                                    _u
                                                                    (Tstruct _ist noattr))
                                                                    _ptr
                                                                    (tptr tschar)))
                                                                    (Sgoto _http_msg_invalid))
                                                                    LSnil)))))))))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 27) tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'170
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'170 tuint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'173
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'173 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall (Some _t'154)
                                                                    (Evar _http_harden_fn 
                                                                    (Tfunction
                                                                    (tuint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 2048) tint) ::
                                                                    nil))
                                                                    (Sifthenelse (Etempvar _t'154 tint)
                                                                    (Sgoto _http_msg_invalid)
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'177
                                                                    (Evar _h1_do_not_close_on_insecure_t_e tint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'177 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'178
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Etempvar _t'178 tuint)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tuint)))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'176
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'176 tuint)
                                                                    (Eunop Onotint
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tuint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'155
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tulong))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _body_len
                                                                    tulong)
                                                                    (Etempvar _t'155 tulong)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _curr_len
                                                                    tulong)
                                                                    (Etempvar _t'155 tulong)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _ist2 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _ist noattr)) ::
                                                                    (tptr tvoid) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|}))
                                                                    ((Eaddrof
                                                                    (Evar __res (Tstruct _ist noattr))
                                                                    (tptr (Tstruct _ist noattr))) ::
                                                                    (Evar ___stringlit_23 (tarray tschar 15)) ::
                                                                    (Ebinop Osub
                                                                    (Esizeof (tarray tschar 15) tulong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tulong) ::
                                                                    nil))
                                                                    (Scall (Some _t'156)
                                                                    (Evar _http_del_hdr 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct _http_hdr noattr)) ::
                                                                    (Tstruct _ist noattr) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) ::
                                                                    (Evar __res (Tstruct _ist noattr)) ::
                                                                    nil)))
                                                                    (Sset _hdr_count
                                                                    (Etempvar _t'156 tint)))))))
                                                                    (Ssequence
                                                                    (Sset _t'174
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'174 tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'175
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Etempvar _t'175 tuint)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tuint)))
                                                                    Sskip))))
                                                                    (Ssequence
                                                                    (Sset _t'171
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'171 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Sset _state
                                                                    (Econst_int (Int.repr 26) tint))
                                                                    (Ssequence
                                                                    (Sset _t'172
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'172 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sgoto _http_msg_invalid)
                                                                    Sskip)))))
                                                                    Sskip))
                                                                    Sbreak))))))))
                                                                    (LScons None
                                                                    (Sgoto _http_msg_invalid)
                                                                    LSnil)))))))))))))))))))))))))))
                        (Ssequence
                          (Ssequence
                            (Sifthenelse (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                              (Sset _t'157
                                (Ecast
                                  (Eunop Onotbool
                                    (Etempvar _skip_update tint) tint) tbool))
                              (Sset _t'157 (Econst_int (Int.repr 0) tint)))
                            (Sifthenelse (Etempvar _t'157 tint)
                              (Sassign
                                (Ederef
                                  (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                  (Tunion _h1_sl noattr))
                                (Evar _sl (Tunion _h1_sl noattr)))
                              Sskip))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _state tint)
                              (Etempvar _state tint))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                    (Tstruct _h1m noattr)) _next tuint)
                                (Ebinop Oadd
                                  (Ebinop Osub (Etempvar _ptr (tptr tschar))
                                    (Etempvar _start (tptr tschar)) tlong)
                                  (Etempvar _skip tuint) tlong))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'169
                                    (Efield
                                      (Ederef
                                        (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                        (Tstruct _h1m noattr)) _next tuint))
                                  (Sreturn (Some (Etempvar _t'169 tuint))))
                                (Ssequence
                                  (Slabel _http_msg_ood
                                    (Ssequence
                                      (Sifthenelse (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                        (Sset _t'158
                                          (Ecast
                                            (Eunop Onotbool
                                              (Etempvar _skip_update tint)
                                              tint) tbool))
                                        (Sset _t'158
                                          (Econst_int (Int.repr 0) tint)))
                                      (Sifthenelse (Etempvar _t'158 tint)
                                        (Sassign
                                          (Ederef
                                            (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                            (Tunion _h1_sl noattr))
                                          (Evar _sl (Tunion _h1_sl noattr)))
                                        Sskip)))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _state tint)
                                      (Etempvar _state tint))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                            (Tstruct _h1m noattr)) _next
                                          tuint)
                                        (Ebinop Oadd
                                          (Ebinop Osub
                                            (Etempvar _ptr (tptr tschar))
                                            (Etempvar _start (tptr tschar))
                                            tlong) (Etempvar _skip tuint)
                                          tlong))
                                      (Ssequence
                                        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                        (Ssequence
                                          (Slabel _http_msg_invalid
                                            (Ssequence
                                              (Sifthenelse (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                                (Sset _t'159
                                                  (Ecast
                                                    (Eunop Onotbool
                                                      (Etempvar _skip_update tint)
                                                      tint) tbool))
                                                (Sset _t'159
                                                  (Econst_int (Int.repr 0) tint)))
                                              (Sifthenelse (Etempvar _t'159 tint)
                                                (Sassign
                                                  (Ederef
                                                    (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                                    (Tunion _h1_sl noattr))
                                                  (Evar _sl (Tunion _h1_sl noattr)))
                                                Sskip)))
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'160
                                                  (Ecast
                                                    (Etempvar _state tint)
                                                    tint))
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                      (Tstruct _h1m noattr))
                                                    _state tint)
                                                  (Etempvar _t'160 tint)))
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                    (Tstruct _h1m noattr))
                                                  _err_state tint)
                                                (Etempvar _t'160 tint)))
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'161
                                                    (Ecast
                                                      (Ebinop Oadd
                                                        (Ebinop Osub
                                                          (Etempvar _ptr (tptr tschar))
                                                          (Etempvar _start (tptr tschar))
                                                          tlong)
                                                        (Etempvar _skip tuint)
                                                        tlong) tuint))
                                                  (Sassign
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                        (Tstruct _h1m noattr))
                                                      _next tuint)
                                                    (Etempvar _t'161 tuint)))
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                      (Tstruct _h1m noattr))
                                                    _err_pos tint)
                                                  (Etempvar _t'161 tuint)))
                                              (Ssequence
                                                (Sreturn (Some (Eunop Oneg
                                                                 (Econst_int (Int.repr 1) tint)
                                                                 tint)))
                                                (Ssequence
                                                  (Slabel _http_output_full
                                                    (Ssequence
                                                      (Sifthenelse (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                                        (Sset _t'162
                                                          (Ecast
                                                            (Eunop Onotbool
                                                              (Etempvar _skip_update tint)
                                                              tint) tbool))
                                                        (Sset _t'162
                                                          (Econst_int (Int.repr 0) tint)))
                                                      (Sifthenelse (Etempvar _t'162 tint)
                                                        (Sassign
                                                          (Ederef
                                                            (Etempvar _slp (tptr (Tunion _h1_sl noattr)))
                                                            (Tunion _h1_sl noattr))
                                                          (Evar _sl (Tunion _h1_sl noattr)))
                                                        Sskip)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'163
                                                          (Ecast
                                                            (Etempvar _state tint)
                                                            tint))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                              (Tstruct _h1m noattr))
                                                            _state tint)
                                                          (Etempvar _t'163 tint)))
                                                      (Sassign
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                            (Tstruct _h1m noattr))
                                                          _err_state tint)
                                                        (Etempvar _t'163 tint)))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'164
                                                            (Ecast
                                                              (Ebinop Oadd
                                                                (Ebinop Osub
                                                                  (Etempvar _ptr (tptr tschar))
                                                                  (Etempvar _start (tptr tschar))
                                                                  tlong)
                                                                (Etempvar _skip tuint)
                                                                tlong) tuint))
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                (Tstruct _h1m noattr))
                                                              _next tuint)
                                                            (Etempvar _t'164 tuint)))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                              (Tstruct _h1m noattr))
                                                            _err_pos tint)
                                                          (Etempvar _t'164 tuint)))
                                                      (Ssequence
                                                        (Sreturn (Some 
                                                          (Eunop Oneg
                                                            (Econst_int (Int.repr 2) tint)
                                                            tint)))
                                                        (Ssequence
                                                          (Slabel _restart
                                                            (Ssequence
                                                              (Sset _t'168
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                  _flags
                                                                  tuint))
                                                              (Sassign
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                  _flags
                                                                  tuint)
                                                                (Ebinop Oand
                                                                  (Etempvar _t'168 tuint)
                                                                  (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Ebinop Oor
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1024) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2048) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 4096) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8192) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 16384) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 64) tint)
                                                                    tint)
                                                                  tuint))))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'165
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _next
                                                                    tuint)
                                                                    (Etempvar _t'165 tuint)))
                                                                  (Sset _t'166
                                                                    (Ecast
                                                                    (Etempvar _t'165 tuint)
                                                                    tulong)))
                                                                (Sassign
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _body_len
                                                                    tulong)
                                                                  (Etempvar _t'166 tulong)))
                                                              (Sassign
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                  _curr_len
                                                                  tulong)
                                                                (Etempvar _t'166 tulong)))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'167
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _flags
                                                                    tuint))
                                                                (Sifthenelse 
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'167 tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                  (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint))
                                                                  (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                                    (Tstruct _h1m noattr))
                                                                    _state
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))))
                                                              (Sgoto _try_again))))))))))))))))))))))))))))))))
|}.

Definition v_keep_h1_headers_to_hdr_list := {|
  gvar_info := (tptr (Tfunction
                       ((tptr tschar) :: (tptr tschar) ::
                        (tptr (Tstruct _http_hdr noattr)) :: tuint ::
                        (tptr (Tstruct _h1m noattr)) ::
                        (tptr (Tunion _h1_sl noattr)) :: nil) tint
                       cc_default));
  gvar_init := (Init_addrof _h1_headers_to_hdr_list (Ptrofs.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition composites : list composite_definition :=
(Composite _global__1 Struct
   (Member_plain _acc_hreq_vio tuint :: Member_plain _acc_hres_vio tuint ::
    nil)
   noattr ::
 Composite _ist Struct
   (Member_plain _ptr (tptr tschar) :: Member_plain _len tulong :: nil)
   noattr ::
 Composite _h1m Struct
   (Member_plain _state tint :: Member_plain _flags tuint ::
    Member_plain _curr_len tulong :: Member_plain _body_len tulong ::
    Member_plain _next tuint :: Member_plain _err_code tuint ::
    Member_plain _err_pos tint :: Member_plain _err_state tint :: nil)
   noattr ::
 Composite __266 Struct
   (Member_plain _m (Tstruct _ist noattr) ::
    Member_plain _u (Tstruct _ist noattr) ::
    Member_plain _v (Tstruct _ist noattr) :: Member_plain _meth tint :: nil)
   noattr ::
 Composite __267 Struct
   (Member_plain _v (Tstruct _ist noattr) ::
    Member_plain _c (Tstruct _ist noattr) ::
    Member_plain _r (Tstruct _ist noattr) :: Member_plain _status tushort ::
    nil)
   noattr ::
 Composite _h1_sl Union
   (Member_plain _rq (Tstruct __266 noattr) ::
    Member_plain _st (Tstruct __267 noattr) :: nil)
   noattr ::
 Composite _http_hdr Struct
   (Member_plain _n (Tstruct _ist noattr) ::
    Member_plain _v (Tstruct _ist noattr) :: nil)
   noattr ::
 Composite _http_uri_parser Struct
   (Member_plain _uri (Tstruct _ist noattr) :: Member_plain _state tint ::
    Member_plain _format tint :: nil)
   noattr ::
 Composite _http_hdng_chk__1 Struct
   (Member_plain _rules tuint :: Member_plain _found tuint ::
    Member_plain _fixed tuint :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) :: (___stringlit_8, Gvar v___stringlit_8) ::
 (___stringlit_20, Gvar v___stringlit_20) ::
 (___stringlit_23, Gvar v___stringlit_23) ::
 (___stringlit_3, Gvar v___stringlit_3) ::
 (___stringlit_14, Gvar v___stringlit_14) ::
 (___stringlit_16, Gvar v___stringlit_16) ::
 (___stringlit_22, Gvar v___stringlit_22) ::
 (___stringlit_6, Gvar v___stringlit_6) ::
 (___stringlit_28, Gvar v___stringlit_28) ::
 (___stringlit_5, Gvar v___stringlit_5) ::
 (___stringlit_9, Gvar v___stringlit_9) ::
 (___stringlit_13, Gvar v___stringlit_13) ::
 (___stringlit_4, Gvar v___stringlit_4) ::
 (___stringlit_26, Gvar v___stringlit_26) ::
 (___stringlit_18, Gvar v___stringlit_18) ::
 (___stringlit_24, Gvar v___stringlit_24) ::
 (___stringlit_7, Gvar v___stringlit_7) ::
 (___stringlit_11, Gvar v___stringlit_11) ::
 (___stringlit_15, Gvar v___stringlit_15) ::
 (___stringlit_1, Gvar v___stringlit_1) ::
 (___stringlit_25, Gvar v___stringlit_25) ::
 (___stringlit_2, Gvar v___stringlit_2) ::
 (___stringlit_19, Gvar v___stringlit_19) ::
 (___stringlit_27, Gvar v___stringlit_27) ::
 (___stringlit_10, Gvar v___stringlit_10) ::
 (___stringlit_17, Gvar v___stringlit_17) ::
 (___stringlit_12, Gvar v___stringlit_12) ::
 (___stringlit_21, Gvar v___stringlit_21) ::
 (___builtin_ais_annot,
   Gfun(External (EF_builtin "__builtin_ais_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_read16_reversed,
   Gfun(External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tushort) :: nil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun(External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuint) :: nil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun(External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr tushort) :: tushort :: nil) tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun(External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuint) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_islower, Gfun(Internal f_islower)) ::
 (_isupper, Gfun(Internal f_isupper)) ::
 (_tolower, Gfun(Internal f_tolower)) ::
 (_isdigit, Gfun(Internal f_isdigit)) ::
 (_isalpha, Gfun(Internal f_isalpha)) ::
 (_isalnum, Gfun(Internal f_isalnum)) ::
 (_memset, Gfun(Internal f_memset)) :: (_global, Gvar v_global) ::
 (_ist_lc, Gvar v_ist_lc) ::
 (_http_char_classes, Gvar v_http_char_classes) ::
 (_http_known_methods, Gvar v_http_known_methods) ::
 (_h1_do_not_close_on_insecure_t_e, Gvar v_h1_do_not_close_on_insecure_t_e) ::
 (_http_hdng_chk, Gvar v_http_hdng_chk) ::
 (_http_harden_fn, Gfun(Internal f_http_harden_fn)) ::
 (_ist2, Gfun(Internal f_ist2)) :: (_isttest, Gfun(Internal f_isttest)) ::
 (_istptr, Gfun(Internal f_istptr)) :: (_istlen, Gfun(Internal f_istlen)) ::
 (_istend, Gfun(Internal f_istend)) ::
 (_istnext, Gfun(Internal f_istnext)) ::
 (_isttrim, Gfun(Internal f_isttrim)) :: (_isteq, Gfun(Internal f_isteq)) ::
 (_isteqi, Gfun(Internal f_isteqi)) :: (_istcat, Gfun(Internal f_istcat)) ::
 (_istfind, Gfun(Internal f_istfind)) ::
 (_http_set_hdr, Gfun(Internal f_http_set_hdr)) ::
 (_http_del_hdr, Gfun(Internal f_http_del_hdr)) ::
 (_http_uri_parser_init, Gfun(Internal f_http_uri_parser_init)) ::
 (_http_authority_has_forbidden_char, Gfun(Internal f_http_authority_has_forbidden_char)) ::
 (_find_http_meth, Gfun(Internal f_find_http_meth)) ::
 (_http_get_host_port, Gfun(Internal f_http_get_host_port)) ::
 (_http_is_default_port, Gfun(Internal f_http_is_default_port)) ::
 (_http_parse_scheme, Gfun(Internal f_http_parse_scheme)) ::
 (_http_parse_authority, Gfun(Internal f_http_parse_authority)) ::
 (_http_parse_cont_len_header, Gfun(Internal f_http_parse_cont_len_header)) ::
 (_http_find_hdr_value_end, Gfun(Internal f_http_find_hdr_value_end)) ::
 (_h1_parse_xfer_enc_header, Gfun(Internal f_h1_parse_xfer_enc_header)) ::
 (_h1_validate_connect_authority, Gfun(Internal f_h1_validate_connect_authority)) ::
 (_h1_validate_mismatch_authority, Gfun(Internal f_h1_validate_mismatch_authority)) ::
 (_h1_parse_connection_header, Gfun(Internal f_h1_parse_connection_header)) ::
 (_h1_parse_upgrade_header, Gfun(Internal f_h1_parse_upgrade_header)) ::
 (_h1_headers_to_hdr_list, Gfun(Internal f_h1_headers_to_hdr_list)) ::
 (_keep_h1_headers_to_hdr_list, Gvar v_keep_h1_headers_to_hdr_list) :: nil).

Definition public_idents : list ident :=
(_keep_h1_headers_to_hdr_list :: _h1_headers_to_hdr_list ::
 _h1_parse_upgrade_header :: _h1_parse_connection_header ::
 _h1_parse_xfer_enc_header :: _http_find_hdr_value_end ::
 _http_parse_cont_len_header :: _http_parse_authority ::
 _http_parse_scheme :: _http_is_default_port :: _http_get_host_port ::
 _find_http_meth :: _http_hdng_chk :: _h1_do_not_close_on_insecure_t_e ::
 _http_known_methods :: _http_char_classes :: _ist_lc :: _global ::
 ___builtin_debug :: ___builtin_write32_reversed ::
 ___builtin_write16_reversed :: ___builtin_read32_reversed ::
 ___builtin_read16_reversed :: ___builtin_fnmsub :: ___builtin_fnmadd ::
 ___builtin_fmsub :: ___builtin_fmadd :: ___builtin_fmin ::
 ___builtin_fmax :: ___builtin_expect :: ___builtin_unreachable ::
 ___builtin_va_end :: ___builtin_va_copy :: ___builtin_va_arg ::
 ___builtin_va_start :: ___builtin_membar :: ___builtin_annot_intval ::
 ___builtin_annot :: ___builtin_sel :: ___builtin_memcpy_aligned ::
 ___builtin_sqrt :: ___builtin_fsqrt :: ___builtin_fabsf ::
 ___builtin_fabs :: ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz ::
 ___builtin_clzll :: ___builtin_clzl :: ___builtin_clz ::
 ___builtin_bswap16 :: ___builtin_bswap32 :: ___builtin_bswap ::
 ___builtin_bswap64 :: ___builtin_ais_annot :: ___compcert_i64_umulh ::
 ___compcert_i64_smulh :: ___compcert_i64_sar :: ___compcert_i64_shr ::
 ___compcert_i64_shl :: ___compcert_i64_umod :: ___compcert_i64_smod ::
 ___compcert_i64_udiv :: ___compcert_i64_sdiv :: ___compcert_i64_utof ::
 ___compcert_i64_stof :: ___compcert_i64_utod :: ___compcert_i64_stod ::
 ___compcert_i64_dtou :: ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


