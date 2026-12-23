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
  Definition source_file := "c/hap_chunk_nogoto.c".
  Definition normalized := true.
End Info.

Definition ___b_peek : ident := $"__b_peek".
Definition ___b_peek_ofs : ident := $"__b_peek_ofs".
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
Definition _area : ident := $"area".
Definition _avail : ident := $"avail".
Definition _b : ident := $"b".
Definition _b_data : ident := $"b_data".
Definition _b_orig : ident := $"b_orig".
Definition _b_peek : ident := $"b_peek".
Definition _b_peek_ofs : ident := $"b_peek_ofs".
Definition _b_slow_realign_ofs : ident := $"b_slow_realign_ofs".
Definition _b_wrap : ident := $"b_wrap".
Definition _backslash : ident := $"backslash".
Definition _body_len : ident := $"body_len".
Definition _buf : ident := $"buf".
Definition _buf_room_for_htx_data : ident := $"buf_room_for_htx_data".
Definition _buffer : ident := $"buffer".
Definition _bws : ident := $"bws".
Definition _bytes : ident := $"bytes".
Definition _c : ident := $"c".
Definition _chksz : ident := $"chksz".
Definition _chunk : ident := $"chunk".
Definition _curr_len : ident := $"curr_len".
Definition _data : ident := $"data".
Definition _dsthtx : ident := $"dsthtx".
Definition _end : ident := $"end".
Definition _end_addr : ident := $"end_addr".
Definition _equal : ident := $"equal".
Definition _err_code : ident := $"err_code".
Definition _err_pos : ident := $"err_pos".
Definition _err_state : ident := $"err_state".
Definition _ext : ident := $"ext".
Definition _first : ident := $"first".
Definition _flags : ident := $"flags".
Definition _flags_addr : ident := $"flags_addr".
Definition _h1_chunk_size_line : ident := $"h1_chunk_size_line".
Definition _h1_copy_msg_data : ident := $"h1_copy_msg_data".
Definition _h1_parse_chunk : ident := $"h1_parse_chunk".
Definition _h1_parse_chunk_ext : ident := $"h1_parse_chunk_ext".
Definition _h1_parse_chunk_size : ident := $"h1_parse_chunk_size".
Definition _h1_parse_full_contig_chunks : ident := $"h1_parse_full_contig_chunks".
Definition _h1_parse_msg_chunks : ident := $"h1_parse_msg_chunks".
Definition _h1_parse_msg_data : ident := $"h1_parse_msg_data".
Definition _h1_skip_chunk_crlf : ident := $"h1_skip_chunk_crlf".
Definition _h1m : ident := $"h1m".
Definition _h1m__1 : ident := $"h1m__1".
Definition _hap_keep_parse_chunk_ext : ident := $"hap_keep_parse_chunk_ext".
Definition _hap_keep_parse_chunk_size : ident := $"hap_keep_parse_chunk_size".
Definition _hap_keep_skip_chunk_crlf : ident := $"hap_keep_skip_chunk_crlf".
Definition _hdrs_data : ident := $"hdrs_data".
Definition _head : ident := $"head".
Definition _head_addr : ident := $"head_addr".
Definition _hex2i : ident := $"hex2i".
Definition _http_char_classes : ident := $"http_char_classes".
Definition _htx : ident := $"htx".
Definition _htx_blk : ident := $"htx_blk".
Definition _htx_set_eom : ident := $"htx_set_eom".
Definition _htx_used_space : ident := $"htx_used_space".
Definition _htxbuf : ident := $"htxbuf".
Definition _info : ident := $"info".
Definition _lmax : ident := $"lmax".
Definition _main : ident := $"main".
Definition _max : ident := $"max".
Definition _next : ident := $"next".
Definition _ofs : ident := $"ofs".
Definition _pchunk : ident := $"pchunk".
Definition _pridx : ident := $"pridx".
Definition _ptr : ident := $"ptr".
Definition _quote : ident := $"quote".
Definition _res : ident := $"res".
Definition _ret : ident := $"ret".
Definition _ridx : ident := $"ridx".
Definition _size : ident := $"size".
Definition _srcbuf : ident := $"srcbuf".
Definition _st : ident := $"st".
Definition _start : ident := $"start".
Definition _state : ident := $"state".
Definition _step : ident := $"step".
Definition _stop : ident := $"stop".
Definition _sz : ident := $"sz".
Definition _tail : ident := $"tail".
Definition _tail_addr : ident := $"tail_addr".
Definition _token : ident := $"token".
Definition _total : ident := $"total".
Definition _trash : ident := $"trash".
Definition _used : ident := $"used".
Definition _wraps : ident := $"wraps".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'20 : ident := 147%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'25 : ident := 152%positive.
Definition _t'26 : ident := 153%positive.
Definition _t'27 : ident := 154%positive.
Definition _t'28 : ident := 155%positive.
Definition _t'29 : ident := 156%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'30 : ident := 157%positive.
Definition _t'31 : ident := 158%positive.
Definition _t'32 : ident := 159%positive.
Definition _t'33 : ident := 160%positive.
Definition _t'34 : ident := 161%positive.
Definition _t'35 : ident := 162%positive.
Definition _t'36 : ident := 163%positive.
Definition _t'37 : ident := 164%positive.
Definition _t'38 : ident := 165%positive.
Definition _t'39 : ident := 166%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'40 : ident := 167%positive.
Definition _t'41 : ident := 168%positive.
Definition _t'42 : ident := 169%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v_trash := {|
  gvar_info := (Tstruct _buffer noattr);
  gvar_init := nil;
  gvar_readonly := false;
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

Definition f_hex2i := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_c, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Sset _t'4
        (Ecast
          (Ebinop Osub (Etempvar _c tint) (Econst_int (Int.repr 48) tint)
            tint) tint))
      (Sset _c (Etempvar _t'4 tint)))
    (Sifthenelse (Ebinop Ogt (Ecast (Etempvar _t'4 tint) tuchar)
                   (Econst_int (Int.repr 9) tint) tint)
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'1
                (Ecast
                  (Ebinop Osub (Etempvar _c tint)
                    (Ebinop Osub (Econst_int (Int.repr 65) tint)
                      (Econst_int (Int.repr 48) tint) tint) tint) tint))
              (Sset _c (Etempvar _t'1 tint)))
            (Sifthenelse (Ebinop Ogt (Ecast (Etempvar _t'1 tint) tuchar)
                           (Econst_int (Int.repr 5) tint) tint)
              (Ssequence
                (Ssequence
                  (Sset _t'3
                    (Ecast
                      (Ebinop Osub (Etempvar _c tint)
                        (Ebinop Osub (Econst_int (Int.repr 97) tint)
                          (Econst_int (Int.repr 65) tint) tint) tint) tint))
                  (Sset _c (Etempvar _t'3 tint)))
                (Sset _t'2
                  (Ecast
                    (Ebinop Ogt (Ecast (Etempvar _t'3 tint) tuchar)
                      (Econst_int (Int.repr 5) tint) tint) tbool)))
              (Sset _t'2 (Econst_int (Int.repr 0) tint))))
          (Sifthenelse (Etempvar _t'2 tint)
            (Sset _c (Eunop Oneg (Econst_int (Int.repr 11) tint) tint))
            Sskip))
        (Sset _c
          (Ebinop Oadd (Etempvar _c tint) (Econst_int (Int.repr 10) tint)
            tint)))
      Sskip))
  (Sreturn (Some (Etempvar _c tint))))
|}.

Definition f_b_orig := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Efield
      (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
        (Tstruct _buffer noattr)) _area (tptr tschar)))
  (Sreturn (Some (Etempvar _t'1 (tptr tschar)))))
|}.

Definition f_b_wrap := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tulong) :: (_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Efield
      (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
        (Tstruct _buffer noattr)) _area (tptr tschar)))
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
          (Tstruct _buffer noattr)) _size tulong))
    (Sreturn (Some (Ebinop Oadd (Etempvar _t'1 (tptr tschar))
                     (Etempvar _t'2 tulong) (tptr tschar))))))
|}.

Definition f_b_data := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Efield
      (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
        (Tstruct _buffer noattr)) _data tulong))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition f___b_peek_ofs := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: (_ofs, tulong) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Efield
      (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
        (Tstruct _buffer noattr)) _head tulong))
  (Sreturn (Some (Ebinop Oadd (Etempvar _t'1 tulong) (Etempvar _ofs tulong)
                   tulong))))
|}.

Definition f___b_peek := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: (_ofs, tulong) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tulong) :: (_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _b_orig (Tfunction ((tptr (Tstruct _buffer noattr)) :: nil)
                      (tptr tschar) cc_default))
      ((Etempvar _b (tptr (Tstruct _buffer noattr))) :: nil))
    (Scall (Some _t'2)
      (Evar ___b_peek_ofs (Tfunction
                            ((tptr (Tstruct _buffer noattr)) :: tulong ::
                             nil) tulong cc_default))
      ((Etempvar _b (tptr (Tstruct _buffer noattr))) ::
       (Etempvar _ofs tulong) :: nil)))
  (Sreturn (Some (Ebinop Oadd (Etempvar _t'1 (tptr tschar))
                   (Etempvar _t'2 tulong) (tptr tschar)))))
|}.

Definition f_b_peek_ofs := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: (_ofs, tulong) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_ret, tulong) :: (_t'2, tint) :: (_t'1, tulong) ::
               (_t'4, tulong) :: (_t'3, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar ___b_peek_ofs (Tfunction
                            ((tptr (Tstruct _buffer noattr)) :: tulong ::
                             nil) tulong cc_default))
      ((Etempvar _b (tptr (Tstruct _buffer noattr))) ::
       (Etempvar _ofs tulong) :: nil))
    (Sset _ret (Etempvar _t'1 tulong)))
  (Ssequence
    (Ssequence
      (Sifthenelse (Eunop Onotbool (Econst_int (Int.repr 0) tint) tint)
        (Sset _t'2 (Econst_int (Int.repr 1) tint))
        (Sset _t'2 (Ecast (Etempvar _ofs tulong) tbool)))
      (Sifthenelse (Etempvar _t'2 tint)
        (Ssequence
          (Sset _t'3
            (Efield
              (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
                (Tstruct _buffer noattr)) _size tulong))
          (Sifthenelse (Ebinop Oge (Etempvar _ret tulong)
                         (Etempvar _t'3 tulong) tint)
            (Ssequence
              (Sset _t'4
                (Efield
                  (Ederef (Etempvar _b (tptr (Tstruct _buffer noattr)))
                    (Tstruct _buffer noattr)) _size tulong))
              (Sset _ret
                (Ebinop Osub (Etempvar _ret tulong) (Etempvar _t'4 tulong)
                  tulong)))
            Sskip))
        Sskip))
    (Sreturn (Some (Etempvar _ret tulong)))))
|}.

Definition f_b_peek := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr (Tstruct _buffer noattr))) :: (_ofs, tulong) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tulong) :: (_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _b_orig (Tfunction ((tptr (Tstruct _buffer noattr)) :: nil)
                      (tptr tschar) cc_default))
      ((Etempvar _b (tptr (Tstruct _buffer noattr))) :: nil))
    (Scall (Some _t'2)
      (Evar _b_peek_ofs (Tfunction
                          ((tptr (Tstruct _buffer noattr)) :: tulong :: nil)
                          tulong cc_default))
      ((Etempvar _b (tptr (Tstruct _buffer noattr))) ::
       (Etempvar _ofs tulong) :: nil)))
  (Sreturn (Some (Ebinop Oadd (Etempvar _t'1 (tptr tschar))
                   (Etempvar _t'2 tulong) (tptr tschar)))))
|}.

Definition f_h1_skip_chunk_crlf := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_buf, (tptr (Tstruct _buffer noattr))) :: (_start, tint) ::
                (_stop, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_ptr, (tptr tschar)) :: (_bytes, tint) ::
               (_t'5, (tptr tschar)) :: (_t'4, (tptr tschar)) ::
               (_t'3, (tptr tschar)) :: (_t'2, (tptr tschar)) ::
               (_t'1, (tptr tschar)) :: (_t'7, tschar) :: (_t'6, tschar) ::
               nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _b_peek (Tfunction
                      ((tptr (Tstruct _buffer noattr)) :: tulong :: nil)
                      (tptr tschar) cc_default))
      ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
       (Etempvar _start tint) :: nil))
    (Sset _ptr (Etempvar _t'1 (tptr tschar))))
  (Ssequence
    (Sset _bytes (Econst_int (Int.repr 1) tint))
    (Ssequence
      (Sifthenelse (Ebinop Ole (Etempvar _stop tint) (Etempvar _start tint)
                     tint)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'7 (Ederef (Etempvar _ptr (tptr tschar)) tschar))
          (Sifthenelse (Ebinop One (Etempvar _t'7 tschar)
                         (Econst_int (Int.repr 13) tint) tint)
            (Ssequence
              (Scall (Some _t'2)
                (Evar ___b_peek (Tfunction
                                  ((tptr (Tstruct _buffer noattr)) ::
                                   tulong :: nil) (tptr tschar) cc_default))
                ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
                 (Etempvar _stop tint) :: nil))
              (Sreturn (Some (Ebinop Osub (Etempvar _ptr (tptr tschar))
                               (Etempvar _t'2 (tptr tschar)) tlong))))
            Sskip))
        (Ssequence
          (Sset _bytes
            (Ebinop Oadd (Etempvar _bytes tint)
              (Econst_int (Int.repr 1) tint) tint))
          (Ssequence
            (Sset _ptr
              (Ebinop Oadd (Etempvar _ptr (tptr tschar))
                (Econst_int (Int.repr 1) tint) (tptr tschar)))
            (Ssequence
              (Ssequence
                (Scall (Some _t'4)
                  (Evar _b_wrap (Tfunction
                                  ((tptr (Tstruct _buffer noattr)) :: nil)
                                  (tptr tschar) cc_default))
                  ((Etempvar _buf (tptr (Tstruct _buffer noattr))) :: nil))
                (Sifthenelse (Ebinop Oge (Etempvar _ptr (tptr tschar))
                               (Etempvar _t'4 (tptr tschar)) tint)
                  (Ssequence
                    (Scall (Some _t'3)
                      (Evar _b_orig (Tfunction
                                      ((tptr (Tstruct _buffer noattr)) ::
                                       nil) (tptr tschar) cc_default))
                      ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
                       nil))
                    (Sset _ptr (Etempvar _t'3 (tptr tschar))))
                  Sskip))
              (Ssequence
                (Sifthenelse (Ebinop Ogt (Etempvar _bytes tint)
                               (Ebinop Osub (Etempvar _stop tint)
                                 (Etempvar _start tint) tint) tint)
                  (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                  Sskip)
                (Ssequence
                  (Ssequence
                    (Sset _t'6 (Ederef (Etempvar _ptr (tptr tschar)) tschar))
                    (Sifthenelse (Ebinop One (Etempvar _t'6 tschar)
                                   (Econst_int (Int.repr 10) tint) tint)
                      (Ssequence
                        (Scall (Some _t'5)
                          (Evar ___b_peek (Tfunction
                                            ((tptr (Tstruct _buffer noattr)) ::
                                             tulong :: nil) (tptr tschar)
                                            cc_default))
                          ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
                           (Etempvar _stop tint) :: nil))
                        (Sreturn (Some (Ebinop Osub
                                         (Etempvar _ptr (tptr tschar))
                                         (Etempvar _t'5 (tptr tschar)) tlong))))
                      Sskip))
                  (Sreturn (Some (Etempvar _bytes tint))))))))))))
|}.

Definition f_h1_parse_chunk_ext := {|
  fn_return := tlong;
  fn_callconv := cc_default;
  fn_params := ((_end, (tptr tschar)) :: (_ridx, tlong) :: nil);
  fn_vars := nil;
  fn_temps := ((_quote, tint) :: (_equal, tint) :: (_bws, tint) ::
               (_backslash, tint) :: (_token, tint) :: (_t'16, tlong) ::
               (_t'15, tlong) :: (_t'14, tint) :: (_t'13, tlong) ::
               (_t'12, tint) :: (_t'11, tlong) :: (_t'10, tlong) ::
               (_t'9, tint) :: (_t'8, tlong) :: (_t'7, tlong) ::
               (_t'6, tlong) :: (_t'5, tlong) :: (_t'4, tlong) ::
               (_t'3, tlong) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'42, tuchar) :: (_t'41, tschar) :: (_t'40, tuchar) ::
               (_t'39, tschar) :: (_t'38, tuchar) :: (_t'37, tschar) ::
               (_t'36, tschar) :: (_t'35, tuchar) :: (_t'34, tschar) ::
               (_t'33, tuchar) :: (_t'32, tschar) :: (_t'31, tuchar) ::
               (_t'30, tschar) :: (_t'29, tschar) :: (_t'28, tuchar) ::
               (_t'27, tschar) :: (_t'26, tuchar) :: (_t'25, tschar) ::
               (_t'24, tschar) :: (_t'23, tschar) :: (_t'22, tuchar) ::
               (_t'21, tschar) :: (_t'20, tuchar) :: (_t'19, tschar) ::
               (_t'18, tschar) :: (_t'17, tschar) :: nil);
  fn_body :=
(Ssequence
  (Sset _quote (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Sset _equal (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sset _bws (Econst_int (Int.repr 0) tint))
      (Sloop
        (Ssequence
          Sskip
          (Ssequence
            (Sset _t'17
              (Ederef
                (Ebinop Oadd (Etempvar _end (tptr tschar))
                  (Etempvar _ridx tlong) (tptr tschar)) tschar))
            (Sifthenelse (Ebinop Oeq (Etempvar _t'17 tschar)
                           (Econst_int (Int.repr 13) tint) tint)
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sifthenelse (Etempvar _bws tint)
                      (Sset _t'1 (Econst_int (Int.repr 1) tint))
                      (Sset _t'1 (Ecast (Etempvar _equal tint) tbool)))
                    (Sifthenelse (Etempvar _t'1 tint)
                      (Sset _t'2 (Econst_int (Int.repr 1) tint))
                      (Sset _t'2 (Ecast (Etempvar _quote tint) tbool))))
                  (Sifthenelse (Etempvar _t'2 tint)
                    (Sreturn (Some (Eunop Oneg (Etempvar _ridx tlong) tlong)))
                    Sskip))
                (Sreturn (Some (Etempvar _ridx tlong))))
              (Ssequence
                (Sset _t'18
                  (Ederef
                    (Ebinop Oadd (Etempvar _end (tptr tschar))
                      (Etempvar _ridx tlong) (tptr tschar)) tschar))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'18 tschar)
                               (Econst_int (Int.repr 59) tint) tint)
                  (Ssequence
                    (Sset _backslash (Econst_int (Int.repr 0) tint))
                    (Ssequence
                      (Sset _token (Econst_int (Int.repr 0) tint))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'3
                              (Ecast
                                (Ebinop Oadd (Etempvar _ridx tlong)
                                  (Econst_int (Int.repr 1) tint) tlong)
                                tlong))
                            (Sset _ridx (Etempvar _t'3 tlong)))
                          (Sifthenelse (Eunop Onotbool (Etempvar _t'3 tlong)
                                         tint)
                            (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                            Sskip))
                        (Ssequence
                          (Sset _bws (Econst_int (Int.repr 0) tint))
                          (Ssequence
                            (Sloop
                              (Ssequence
                                (Ssequence
                                  (Sset _t'41
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _end (tptr tschar))
                                        (Etempvar _ridx tlong) (tptr tschar))
                                      tschar))
                                  (Ssequence
                                    (Sset _t'42
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _http_char_classes (tarray tuchar 256))
                                          (Ecast (Etempvar _t'41 tschar)
                                            tuchar) (tptr tuchar)) tuchar))
                                    (Sifthenelse (Ebinop Oand
                                                   (Etempvar _t'42 tuchar)
                                                   (Econst_int (Int.repr 8) tint)
                                                   tint)
                                      Sskip
                                      Sbreak)))
                                (Ssequence
                                  (Sset _bws (Econst_int (Int.repr 1) tint))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'4
                                        (Ecast
                                          (Ebinop Oadd (Etempvar _ridx tlong)
                                            (Econst_int (Int.repr 1) tint)
                                            tlong) tlong))
                                      (Sset _ridx (Etempvar _t'4 tlong)))
                                    (Sifthenelse (Eunop Onotbool
                                                   (Etempvar _t'4 tlong)
                                                   tint)
                                      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                      Sskip))))
                              Sskip)
                            (Ssequence
                              (Sset _token (Econst_int (Int.repr 0) tint))
                              (Ssequence
                                (Sloop
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'39
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _end (tptr tschar))
                                            (Etempvar _ridx tlong)
                                            (tptr tschar)) tschar))
                                      (Ssequence
                                        (Sset _t'40
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _http_char_classes (tarray tuchar 256))
                                              (Ecast (Etempvar _t'39 tschar)
                                                tuchar) (tptr tuchar))
                                            tuchar))
                                        (Sifthenelse (Ebinop Oand
                                                       (Etempvar _t'40 tuchar)
                                                       (Econst_int (Int.repr 32) tint)
                                                       tint)
                                          Sskip
                                          Sbreak)))
                                    (Ssequence
                                      (Sset _token
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'5
                                            (Ecast
                                              (Ebinop Oadd
                                                (Etempvar _ridx tlong)
                                                (Econst_int (Int.repr 1) tint)
                                                tlong) tlong))
                                          (Sset _ridx (Etempvar _t'5 tlong)))
                                        (Sifthenelse (Eunop Onotbool
                                                       (Etempvar _t'5 tlong)
                                                       tint)
                                          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                          Sskip))))
                                  Sskip)
                                (Ssequence
                                  (Sifthenelse (Eunop Onotbool
                                                 (Etempvar _token tint) tint)
                                    (Sreturn (Some (Eunop Oneg
                                                     (Etempvar _ridx tlong)
                                                     tlong)))
                                    Sskip)
                                  (Ssequence
                                    (Sset _bws
                                      (Econst_int (Int.repr 0) tint))
                                    (Ssequence
                                      (Sloop
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'37
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _end (tptr tschar))
                                                  (Etempvar _ridx tlong)
                                                  (tptr tschar)) tschar))
                                            (Ssequence
                                              (Sset _t'38
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                    (Ecast
                                                      (Etempvar _t'37 tschar)
                                                      tuchar) (tptr tuchar))
                                                  tuchar))
                                              (Sifthenelse (Ebinop Oand
                                                             (Etempvar _t'38 tuchar)
                                                             (Econst_int (Int.repr 8) tint)
                                                             tint)
                                                Sskip
                                                Sbreak)))
                                          (Ssequence
                                            (Sset _bws
                                              (Econst_int (Int.repr 1) tint))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'6
                                                  (Ecast
                                                    (Ebinop Oadd
                                                      (Etempvar _ridx tlong)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tlong) tlong))
                                                (Sset _ridx
                                                  (Etempvar _t'6 tlong)))
                                              (Sifthenelse (Eunop Onotbool
                                                             (Etempvar _t'6 tlong)
                                                             tint)
                                                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                                Sskip))))
                                        Sskip)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'36
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _end (tptr tschar))
                                                (Etempvar _ridx tlong)
                                                (tptr tschar)) tschar))
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar _t'36 tschar)
                                                         (Econst_int (Int.repr 61) tint)
                                                         tint)
                                            Scontinue
                                            Sskip))
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'7
                                                (Ecast
                                                  (Ebinop Oadd
                                                    (Etempvar _ridx tlong)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tlong) tlong))
                                              (Sset _ridx
                                                (Etempvar _t'7 tlong)))
                                            (Sifthenelse (Eunop Onotbool
                                                           (Etempvar _t'7 tlong)
                                                           tint)
                                              (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                              Sskip))
                                          (Ssequence
                                            (Sset _equal
                                              (Econst_int (Int.repr 1) tint))
                                            (Ssequence
                                              (Sset _bws
                                                (Econst_int (Int.repr 0) tint))
                                              (Ssequence
                                                (Sloop
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'34
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Etempvar _end (tptr tschar))
                                                            (Etempvar _ridx tlong)
                                                            (tptr tschar))
                                                          tschar))
                                                      (Ssequence
                                                        (Sset _t'35
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _http_char_classes (tarray tuchar 256))
                                                              (Ecast
                                                                (Etempvar _t'34 tschar)
                                                                tuchar)
                                                              (tptr tuchar))
                                                            tuchar))
                                                        (Sifthenelse 
                                                          (Ebinop Oand
                                                            (Etempvar _t'35 tuchar)
                                                            (Econst_int (Int.repr 8) tint)
                                                            tint)
                                                          Sskip
                                                          Sbreak)))
                                                    (Ssequence
                                                      (Sset _bws
                                                        (Econst_int (Int.repr 1) tint))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'8
                                                            (Ecast
                                                              (Ebinop Oadd
                                                                (Etempvar _ridx tlong)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tlong) tlong))
                                                          (Sset _ridx
                                                            (Etempvar _t'8 tlong)))
                                                        (Sifthenelse 
                                                          (Eunop Onotbool
                                                            (Etempvar _t'8 tlong)
                                                            tint)
                                                          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                                          Sskip))))
                                                  Sskip)
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'30
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _end (tptr tschar))
                                                          (Etempvar _ridx tlong)
                                                          (tptr tschar))
                                                        tschar))
                                                    (Ssequence
                                                      (Sset _t'31
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _http_char_classes (tarray tuchar 256))
                                                            (Ecast
                                                              (Etempvar _t'30 tschar)
                                                              tuchar)
                                                            (tptr tuchar))
                                                          tuchar))
                                                      (Sifthenelse (Ebinop Oand
                                                                    (Etempvar _t'31 tuchar)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Sset _token
                                                            (Econst_int (Int.repr 1) tint))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'9
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))
                                                                (Sset _equal
                                                                  (Etempvar _t'9 tint)))
                                                              (Sset _bws
                                                                (Etempvar _t'9 tint)))
                                                            (Ssequence
                                                              (Sloop
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'10
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ridx tlong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tlong)
                                                                    tlong))
                                                                    (Sset _ridx
                                                                    (Etempvar _t'10 tlong)))
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'10 tlong)
                                                                    tint)
                                                                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                                                    Sskip))
                                                                (Ssequence
                                                                  (Sset _t'32
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _end (tptr tschar))
                                                                    (Etempvar _ridx tlong)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                  (Ssequence
                                                                    (Sset _t'33
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'32 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'33 tuchar)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak))))
                                                              (Ssequence
                                                                (Sset _equal
                                                                  (Econst_int (Int.repr 0) tint))
                                                                Scontinue))))
                                                        Sskip)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'29
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Etempvar _end (tptr tschar))
                                                            (Etempvar _ridx tlong)
                                                            (tptr tschar))
                                                          tschar))
                                                      (Sifthenelse (Ebinop One
                                                                    (Etempvar _t'29 tschar)
                                                                    (Econst_int (Int.repr 34) tint)
                                                                    tint)
                                                        (Sreturn (Some 
                                                          (Eunop Oneg
                                                            (Etempvar _ridx tlong)
                                                            tlong)))
                                                        Sskip))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'11
                                                            (Ecast
                                                              (Ebinop Oadd
                                                                (Etempvar _ridx tlong)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tlong) tlong))
                                                          (Sset _ridx
                                                            (Etempvar _t'11 tlong)))
                                                        (Sifthenelse 
                                                          (Eunop Onotbool
                                                            (Etempvar _t'11 tlong)
                                                            tint)
                                                          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                                          Sskip))
                                                      (Ssequence
                                                        (Sset _quote
                                                          (Econst_int (Int.repr 1) tint))
                                                        (Ssequence
                                                          (Sset _bws
                                                            (Econst_int (Int.repr 0) tint))
                                                          (Ssequence
                                                            (Sloop
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'25
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _end (tptr tschar))
                                                                    (Etempvar _ridx tlong)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'26
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'25 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'26 tuchar)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sset _t'12
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    (Ssequence
                                                                    (Sset _t'27
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _end (tptr tschar))
                                                                    (Etempvar _ridx tlong)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Ssequence
                                                                    (Sset _t'28
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _http_char_classes (tarray tuchar 256))
                                                                    (Ecast
                                                                    (Etempvar _t'27 tschar)
                                                                    tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _t'12
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'28 tuchar)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    tbool)))))))
                                                                  (Sifthenelse (Etempvar _t'12 tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                (Ssequence
                                                                  (Sifthenelse (Etempvar _backslash tint)
                                                                    (Sset _backslash
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Sset _t'23
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _end (tptr tschar))
                                                                    (Etempvar _ridx tlong)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'23 tschar)
                                                                    (Econst_int (Int.repr 34) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _quote
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'13
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ridx tlong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tlong)
                                                                    tlong))
                                                                    (Sset _ridx
                                                                    (Etempvar _t'13 tlong)))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'13 tlong)
                                                                    tint)
                                                                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                                                    Sskip))
                                                                    Sbreak))
                                                                    (Ssequence
                                                                    (Sifthenelse (Etempvar _quote tint)
                                                                    (Ssequence
                                                                    (Sset _t'24
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _end (tptr tschar))
                                                                    (Etempvar _ridx tlong)
                                                                    (tptr tschar))
                                                                    tschar))
                                                                    (Sset _t'14
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'24 tschar)
                                                                    (Econst_int (Int.repr 92) tint)
                                                                    tint)
                                                                    tbool)))
                                                                    (Sset _t'14
                                                                    (Econst_int (Int.repr 0) tint)))
                                                                    (Sifthenelse (Etempvar _t'14 tint)
                                                                    (Sset _backslash
                                                                    (Econst_int (Int.repr 1) tint))
                                                                    Sskip)))))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'15
                                                                    (Ecast
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ridx tlong)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tlong)
                                                                    tlong))
                                                                    (Sset _ridx
                                                                    (Etempvar _t'15 tlong)))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'15 tlong)
                                                                    tint)
                                                                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                                                    Sskip))))
                                                              Sskip)
                                                            (Ssequence
                                                              (Sset _equal
                                                                (Econst_int (Int.repr 0) tint))
                                                              Scontinue))))))))))))))))))))))
                  (Ssequence
                    (Sset _t'19
                      (Ederef
                        (Ebinop Oadd (Etempvar _end (tptr tschar))
                          (Etempvar _ridx tlong) (tptr tschar)) tschar))
                    (Ssequence
                      (Sset _t'20
                        (Ederef
                          (Ebinop Oadd
                            (Evar _http_char_classes (tarray tuchar 256))
                            (Ecast (Etempvar _t'19 tschar) tuchar)
                            (tptr tuchar)) tuchar))
                      (Sifthenelse (Ebinop Oand (Etempvar _t'20 tuchar)
                                     (Econst_int (Int.repr 8) tint) tint)
                        (Ssequence
                          (Sset _bws (Econst_int (Int.repr 1) tint))
                          (Sloop
                            (Ssequence
                              (Ssequence
                                (Sset _t'16
                                  (Ecast
                                    (Ebinop Oadd (Etempvar _ridx tlong)
                                      (Econst_int (Int.repr 1) tint) tlong)
                                    tlong))
                                (Sset _ridx (Etempvar _t'16 tlong)))
                              (Sifthenelse (Eunop Onotbool
                                             (Etempvar _t'16 tlong) tint)
                                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                Sskip))
                            (Ssequence
                              (Sset _t'21
                                (Ederef
                                  (Ebinop Oadd (Etempvar _end (tptr tschar))
                                    (Etempvar _ridx tlong) (tptr tschar))
                                  tschar))
                              (Ssequence
                                (Sset _t'22
                                  (Ederef
                                    (Ebinop Oadd
                                      (Evar _http_char_classes (tarray tuchar 256))
                                      (Ecast (Etempvar _t'21 tschar) tuchar)
                                      (tptr tuchar)) tuchar))
                                (Sifthenelse (Ebinop Oand
                                               (Etempvar _t'22 tuchar)
                                               (Econst_int (Int.repr 8) tint)
                                               tint)
                                  Sskip
                                  Sbreak)))))
                        (Sreturn (Some (Eunop Oneg (Etempvar _ridx tlong)
                                         tlong)))))))))))
        Sskip))))
|}.

Definition f_h1_chunk_size_line := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_end, (tptr tschar)) :: (_avail, tlong) ::
                (_pridx, (tptr tlong)) :: (_pchunk, (tptr tulong)) :: nil);
  fn_vars := nil;
  fn_temps := ((_ridx, tlong) :: (_chunk, tulong) :: (_c, tint) ::
               (_ext, tlong) :: (_t'3, tlong) :: (_t'2, tlong) ::
               (_t'1, tint) :: (_t'6, tschar) :: (_t'5, tschar) ::
               (_t'4, tschar) :: nil);
  fn_body :=
(Ssequence
  (Sset _ridx (Eunop Oneg (Etempvar _avail tlong) tlong))
  (Ssequence
    (Sset _chunk (Ecast (Econst_int (Int.repr 0) tint) tulong))
    (Ssequence
      (Sloop
        (Ssequence
          Sskip
          (Ssequence
            (Sifthenelse (Eunop Onotbool (Etempvar _ridx tlong) tint)
              (Sreturn (Some (Econst_int (Int.repr 0) tint)))
              Sskip)
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'6
                    (Ederef
                      (Ebinop Oadd (Etempvar _end (tptr tschar))
                        (Etempvar _ridx tlong) (tptr tschar)) tschar))
                  (Scall (Some _t'1)
                    (Evar _hex2i (Tfunction (tint :: nil) tint cc_default))
                    ((Etempvar _t'6 tschar) :: nil)))
                (Sset _c (Etempvar _t'1 tint)))
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _c tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  Sbreak
                  Sskip)
                (Ssequence
                  (Sset _chunk
                    (Ebinop Oadd
                      (Ebinop Oshl (Etempvar _chunk tulong)
                        (Econst_int (Int.repr 4) tint) tulong)
                      (Etempvar _c tint) tulong))
                  (Ssequence
                    (Sifthenelse (Ebinop Oand (Etempvar _chunk tulong)
                                   (Econst_long (Int64.repr 67553994410557440) tulong)
                                   tulong)
                      (Ssequence
                        (Sassign
                          (Ederef (Etempvar _pridx (tptr tlong)) tlong)
                          (Etempvar _ridx tlong))
                        (Sreturn (Some (Eunop Oneg
                                         (Econst_int (Int.repr 1) tint) tint))))
                      Sskip)
                    (Sset _ridx
                      (Ebinop Oadd (Etempvar _ridx tlong)
                        (Econst_int (Int.repr 1) tint) tlong))))))))
        Sskip)
      (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar _ridx tlong)
                       (Eunop Oneg (Etempvar _avail tlong) tlong) tint)
          (Ssequence
            (Sassign (Ederef (Etempvar _pridx (tptr tlong)) tlong)
              (Etempvar _ridx tlong))
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))))
          Sskip)
        (Ssequence
          (Ssequence
            (Sset _t'5
              (Ederef
                (Ebinop Oadd (Etempvar _end (tptr tschar))
                  (Etempvar _ridx tlong) (tptr tschar)) tschar))
            (Sifthenelse (Ebinop One (Etempvar _t'5 tschar)
                           (Econst_int (Int.repr 13) tint) tint)
              (Ssequence
                (Ssequence
                  (Scall (Some _t'2)
                    (Evar _h1_parse_chunk_ext (Tfunction
                                                ((tptr tschar) :: tlong ::
                                                 nil) tlong cc_default))
                    ((Etempvar _end (tptr tschar)) ::
                     (Etempvar _ridx tlong) :: nil))
                  (Sset _ext (Etempvar _t'2 tlong)))
                (Ssequence
                  (Sifthenelse (Eunop Onotbool (Etempvar _ext tlong) tint)
                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                    Sskip)
                  (Ssequence
                    (Sifthenelse (Ebinop Ogt (Etempvar _ext tlong)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Ssequence
                        (Sset _ridx (Eunop Oneg (Etempvar _ext tlong) tlong))
                        (Ssequence
                          (Sassign
                            (Ederef (Etempvar _pridx (tptr tlong)) tlong)
                            (Etempvar _ridx tlong))
                          (Sreturn (Some (Eunop Oneg
                                           (Econst_int (Int.repr 1) tint)
                                           tint)))))
                      Sskip)
                    (Sset _ridx (Etempvar _ext tlong)))))
              Sskip))
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'3
                  (Ecast
                    (Ebinop Oadd (Etempvar _ridx tlong)
                      (Econst_int (Int.repr 1) tint) tlong) tlong))
                (Sset _ridx (Etempvar _t'3 tlong)))
              (Sifthenelse (Eunop Onotbool (Etempvar _t'3 tlong) tint)
                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                Sskip))
            (Ssequence
              (Ssequence
                (Sset _t'4
                  (Ederef
                    (Ebinop Oadd (Etempvar _end (tptr tschar))
                      (Etempvar _ridx tlong) (tptr tschar)) tschar))
                (Sifthenelse (Ebinop One (Etempvar _t'4 tschar)
                               (Econst_int (Int.repr 10) tint) tint)
                  (Ssequence
                    (Sassign (Ederef (Etempvar _pridx (tptr tlong)) tlong)
                      (Etempvar _ridx tlong))
                    (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint)
                                     tint))))
                  Sskip))
              (Ssequence
                (Sset _ridx
                  (Ebinop Oadd (Etempvar _ridx tlong)
                    (Econst_int (Int.repr 1) tint) tlong))
                (Ssequence
                  (Sassign (Ederef (Etempvar _pridx (tptr tlong)) tlong)
                    (Etempvar _ridx tlong))
                  (Ssequence
                    (Sassign (Ederef (Etempvar _pchunk (tptr tulong)) tulong)
                      (Etempvar _chunk tulong))
                    (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))))))))
|}.

Definition f_h1_parse_chunk_size := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_buf, (tptr (Tstruct _buffer noattr))) :: (_start, tint) ::
                (_stop, tint) :: (_res, (tptr tulong)) :: nil);
  fn_vars := ((_ridx, tlong) :: (_chunk, tulong) :: nil);
  fn_temps := ((_end, (tptr tschar)) :: (_avail, tlong) :: (_wraps, tint) ::
               (_st, tint) :: (_t'6, tint) :: (_t'5, (tptr tschar)) ::
               (_t'4, (tptr tschar)) :: (_t'3, (tptr tschar)) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr tschar)) ::
               (_t'10, tulong) :: (_t'9, tlong) :: (_t'8, tlong) ::
               (_t'7, (tptr tschar)) :: nil);
  fn_body :=
(Sloop
  (Ssequence
    Sskip
    (Ssequence
      (Sset _avail
        (Ecast
          (Ebinop Osub (Etempvar _stop tint) (Etempvar _start tint) tint)
          tlong))
      (Ssequence
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _b_wrap (Tfunction
                              ((tptr (Tstruct _buffer noattr)) :: nil)
                              (tptr tschar) cc_default))
              ((Etempvar _buf (tptr (Tstruct _buffer noattr))) :: nil))
            (Scall (Some _t'2)
              (Evar _b_peek (Tfunction
                              ((tptr (Tstruct _buffer noattr)) :: tulong ::
                               nil) (tptr tschar) cc_default))
              ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
               (Etempvar _start tint) :: nil)))
          (Sset _wraps
            (Ebinop Ogt (Etempvar _avail tlong)
              (Ebinop Osub (Etempvar _t'1 (tptr tschar))
                (Etempvar _t'2 (tptr tschar)) tlong) tint)))
        (Ssequence
          (Sifthenelse (Etempvar _wraps tint)
            (Ssequence
              (Ssequence
                (Scall (Some _t'3)
                  (Evar _b_wrap (Tfunction
                                  ((tptr (Tstruct _buffer noattr)) :: nil)
                                  (tptr tschar) cc_default))
                  ((Etempvar _buf (tptr (Tstruct _buffer noattr))) :: nil))
                (Scall (Some _t'4)
                  (Evar _b_peek (Tfunction
                                  ((tptr (Tstruct _buffer noattr)) ::
                                   tulong :: nil) (tptr tschar) cc_default))
                  ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
                   (Etempvar _start tint) :: nil)))
              (Sset _avail
                (Ebinop Osub (Etempvar _t'3 (tptr tschar))
                  (Etempvar _t'4 (tptr tschar)) tlong)))
            Sskip)
          (Ssequence
            (Ssequence
              (Scall (Some _t'5)
                (Evar _b_peek (Tfunction
                                ((tptr (Tstruct _buffer noattr)) :: tulong ::
                                 nil) (tptr tschar) cc_default))
                ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
                 (Etempvar _start tint) :: nil))
              (Sset _end
                (Ebinop Oadd (Etempvar _t'5 (tptr tschar))
                  (Etempvar _avail tlong) (tptr tschar))))
            (Ssequence
              (Ssequence
                (Scall (Some _t'6)
                  (Evar _h1_chunk_size_line (Tfunction
                                              ((tptr tschar) :: tlong ::
                                               (tptr tlong) ::
                                               (tptr tulong) :: nil) tint
                                              cc_default))
                  ((Etempvar _end (tptr tschar)) ::
                   (Etempvar _avail tlong) ::
                   (Eaddrof (Evar _ridx tlong) (tptr tlong)) ::
                   (Eaddrof (Evar _chunk tulong) (tptr tulong)) :: nil))
                (Sset _st (Etempvar _t'6 tint)))
              (Ssequence
                (Sifthenelse (Ebinop Ogt (Etempvar _st tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Ssequence
                    (Ssequence
                      (Sset _t'10 (Evar _chunk tulong))
                      (Sassign (Ederef (Etempvar _res (tptr tulong)) tulong)
                        (Etempvar _t'10 tulong)))
                    (Ssequence
                      (Sset _t'9 (Evar _ridx tlong))
                      (Sreturn (Some (Ebinop Oadd (Etempvar _avail tlong)
                                       (Etempvar _t'9 tlong) tlong)))))
                  Sskip)
                (Ssequence
                  (Sifthenelse (Ebinop Olt (Etempvar _st tint)
                                 (Econst_int (Int.repr 0) tint) tint)
                    (Ssequence
                      (Sassign (Ederef (Etempvar _res (tptr tulong)) tulong)
                        (Econst_int (Int.repr 0) tint))
                      (Ssequence
                        (Sset _t'8 (Evar _ridx tlong))
                        (Sreturn (Some (Ebinop Osub (Etempvar _t'8 tlong)
                                         (Ebinop Osub
                                           (Ebinop Osub (Etempvar _stop tint)
                                             (Etempvar _start tint) tint)
                                           (Etempvar _avail tlong) tlong)
                                         tlong)))))
                    Sskip)
                  (Ssequence
                    (Sifthenelse (Eunop Onotbool (Etempvar _wraps tint) tint)
                      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                      Sskip)
                    (Ssequence
                      (Sset _t'7
                        (Efield (Evar _trash (Tstruct _buffer noattr)) _area
                          (tptr tschar)))
                      (Scall None
                        (Evar _b_slow_realign_ofs (Tfunction
                                                    ((tptr (Tstruct _buffer noattr)) ::
                                                     (tptr tschar) ::
                                                     tulong :: nil) tvoid
                                                    cc_default))
                        ((Etempvar _buf (tptr (Tstruct _buffer noattr))) ::
                         (Etempvar _t'7 (tptr tschar)) ::
                         (Econst_int (Int.repr 0) tint) :: nil))))))))))))
  Sskip)
|}.

Definition f_h1_parse_chunk := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_dsthtx, (tptr (tptr (Tstruct _htx noattr)))) ::
                (_srcbuf, (tptr (Tstruct _buffer noattr))) ::
                (_ofs, tulong) :: (_max, (tptr tulong)) ::
                (_htxbuf, (tptr (Tstruct _buffer noattr))) :: nil);
  fn_vars := ((_chksz, tulong) :: nil);
  fn_temps := ((_sz, tulong) :: (_used, tulong) :: (_lmax, tulong) ::
               (_total, tulong) :: (_ret, tint) :: (_step, tint) ::
               (_t'11, tint) :: (_t'10, tulong) :: (_t'9, tint) ::
               (_t'8, tulong) :: (_t'7, tuint) :: (_t'6, tulong) ::
               (_t'5, tulong) :: (_t'4, tuint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tulong) :: (_t'28, tulong) ::
               (_t'27, tulong) :: (_t'26, tulong) :: (_t'25, tulong) ::
               (_t'24, tulong) :: (_t'23, tuchar) :: (_t'22, tuchar) ::
               (_t'21, tuchar) :: (_t'20, (tptr (Tstruct _htx noattr))) ::
               (_t'19, tulong) :: (_t'18, (tptr (Tstruct _htx noattr))) ::
               (_t'17, tulong) :: (_t'16, tulong) :: (_t'15, tuint) ::
               (_t'14, (tptr (Tstruct _htx noattr))) ::
               (_t'13, (tptr (Tstruct _htx noattr))) :: (_t'12, tuchar) ::
               nil);
  fn_body :=
(Ssequence
  (Sset _total (Ecast (Econst_int (Int.repr 0) tint) tulong))
  (Ssequence
    (Sset _ret (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sset _lmax (Ederef (Etempvar _max (tptr tulong)) tulong))
      (Ssequence
        (Ssequence
          (Sset _t'21
            (Efield
              (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                (Tstruct _h1m noattr)) _state tuchar))
          (Sifthenelse (Ebinop Oeq (Etempvar _t'21 tuchar)
                         (Econst_int (Int.repr 27) tint) tint)
            (Sset _step (Econst_int (Int.repr 2) tint))
            (Ssequence
              (Sset _t'22
                (Efield
                  (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                    (Tstruct _h1m noattr)) _state tuchar))
              (Sifthenelse (Ebinop Oeq (Etempvar _t'22 tuchar)
                             (Econst_int (Int.repr 28) tint) tint)
                (Sset _step (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Sset _t'23
                    (Efield
                      (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                        (Tstruct _h1m noattr)) _state tuchar))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'23 tuchar)
                                 (Econst_int (Int.repr 26) tint) tint)
                    (Ssequence
                      (Sset _step (Econst_int (Int.repr 0) tint))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'1)
                              (Evar _b_data (Tfunction
                                              ((tptr (Tstruct _buffer noattr)) ::
                                               nil) tulong cc_default))
                              ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                               nil))
                            (Scall (Some _t'2)
                              (Evar _h1_parse_chunk_size (Tfunction
                                                           ((tptr (Tstruct _buffer noattr)) ::
                                                            tint :: tint ::
                                                            (tptr tulong) ::
                                                            nil) tint
                                                           cc_default))
                              ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                               (Etempvar _ofs tulong) ::
                               (Etempvar _t'1 tulong) ::
                               (Eaddrof (Evar _chksz tulong) (tptr tulong)) ::
                               nil)))
                          (Sset _ret (Etempvar _t'2 tint)))
                        (Sifthenelse (Ebinop Ogt (Etempvar _ret tint)
                                       (Econst_int (Int.repr 0) tint) tint)
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'28 (Evar _chksz tulong))
                                (Sifthenelse (Eunop Onotbool
                                               (Etempvar _t'28 tulong) tint)
                                  (Sset _t'3
                                    (Ecast (Econst_int (Int.repr 29) tint)
                                      tint))
                                  (Sset _t'3
                                    (Ecast (Econst_int (Int.repr 27) tint)
                                      tint))))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                    (Tstruct _h1m noattr)) _state tuchar)
                                (Etempvar _t'3 tint)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'27 (Evar _chksz tulong))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                      (Tstruct _h1m noattr)) _curr_len
                                    tulong) (Etempvar _t'27 tulong)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'25
                                    (Efield
                                      (Ederef
                                        (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                        (Tstruct _h1m noattr)) _body_len
                                      tulong))
                                  (Ssequence
                                    (Sset _t'26 (Evar _chksz tulong))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _body_len
                                        tulong)
                                      (Ebinop Oadd (Etempvar _t'25 tulong)
                                        (Etempvar _t'26 tulong) tulong))))
                                (Ssequence
                                  (Sset _ofs
                                    (Ebinop Oadd (Etempvar _ofs tulong)
                                      (Etempvar _ret tint) tulong))
                                  (Ssequence
                                    (Sset _total
                                      (Ebinop Oadd (Etempvar _total tulong)
                                        (Etempvar _ret tint) tulong))
                                    (Ssequence
                                      (Sset _t'24
                                        (Efield
                                          (Ederef
                                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                            (Tstruct _h1m noattr)) _curr_len
                                          tulong))
                                      (Sifthenelse (Etempvar _t'24 tulong)
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                                (Tstruct _h1m noattr)) _state
                                              tuchar)
                                            (Econst_int (Int.repr 27) tint))
                                          (Sset _step
                                            (Econst_int (Int.repr 2) tint)))
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                              (Tstruct _h1m noattr)) _state
                                            tuchar)
                                          (Econst_int (Int.repr 29) tint)))))))))
                          Sskip)))
                    (Ssequence
                      (Sset _step (Econst_int (Int.repr 0) tint))
                      (Sset _ret
                        (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))))))))
        (Ssequence
          (Sifthenelse (Ebinop Oeq (Etempvar _step tint)
                         (Econst_int (Int.repr 2) tint) tint)
            (Ssequence
              (Sset _step (Econst_int (Int.repr 0) tint))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'20
                      (Ederef
                        (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                        (tptr (Tstruct _htx noattr))))
                    (Scall (Some _t'4)
                      (Evar _htx_used_space (Tfunction
                                              ((tptr (Tstruct _htx noattr)) ::
                                               nil) tuint cc_default))
                      ((Etempvar _t'20 (tptr (Tstruct _htx noattr))) :: nil)))
                  (Sset _used (Ecast (Etempvar _t'4 tuint) tulong)))
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'8)
                      (Evar _b_data (Tfunction
                                      ((tptr (Tstruct _buffer noattr)) ::
                                       nil) tulong cc_default))
                      ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                       nil))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'8 tulong)
                                   (Etempvar _ofs tulong) tint)
                      (Sset _t'9 (Econst_int (Int.repr 1) tint))
                      (Sset _t'9
                        (Ecast
                          (Ebinop Ole (Etempvar _lmax tulong)
                            (Esizeof (Tstruct _htx_blk noattr) tulong) tint)
                          tbool))))
                  (Sifthenelse (Eunop Onotbool (Etempvar _t'9 tint) tint)
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'5)
                          (Evar _b_data (Tfunction
                                          ((tptr (Tstruct _buffer noattr)) ::
                                           nil) tulong cc_default))
                          ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                           nil))
                        (Sset _sz
                          (Ebinop Osub (Etempvar _t'5 tulong)
                            (Etempvar _ofs tulong) tulong)))
                      (Ssequence
                        (Ssequence
                          (Sset _t'19
                            (Efield
                              (Ederef
                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                (Tstruct _h1m noattr)) _curr_len tulong))
                          (Sifthenelse (Ebinop Ogt (Etempvar _sz tulong)
                                         (Etempvar _t'19 tulong) tint)
                            (Sset _sz
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _curr_len tulong))
                            Sskip))
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'6)
                              (Evar _h1_copy_msg_data (Tfunction
                                                        ((tptr (tptr (Tstruct _htx noattr))) ::
                                                         (tptr (Tstruct _buffer noattr)) ::
                                                         tulong :: tulong ::
                                                         tulong ::
                                                         (tptr (Tstruct _buffer noattr)) ::
                                                         tint :: nil) tulong
                                                        cc_default))
                              ((Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr)))) ::
                               (Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                               (Etempvar _ofs tulong) ::
                               (Etempvar _sz tulong) ::
                               (Etempvar _lmax tulong) ::
                               (Etempvar _htxbuf (tptr (Tstruct _buffer noattr))) ::
                               (Econst_int (Int.repr 4) tint) :: nil))
                            (Sset _sz (Etempvar _t'6 tulong)))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'18
                                  (Ederef
                                    (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                                    (tptr (Tstruct _htx noattr))))
                                (Scall (Some _t'7)
                                  (Evar _htx_used_space (Tfunction
                                                          ((tptr (Tstruct _htx noattr)) ::
                                                           nil) tuint
                                                          cc_default))
                                  ((Etempvar _t'18 (tptr (Tstruct _htx noattr))) ::
                                   nil)))
                              (Sset _lmax
                                (Ebinop Osub (Etempvar _lmax tulong)
                                  (Ebinop Osub (Etempvar _t'7 tuint)
                                    (Etempvar _used tulong) tulong) tulong)))
                            (Ssequence
                              (Sset _ofs
                                (Ebinop Oadd (Etempvar _ofs tulong)
                                  (Etempvar _sz tulong) tulong))
                              (Ssequence
                                (Sset _total
                                  (Ebinop Oadd (Etempvar _total tulong)
                                    (Etempvar _sz tulong) tulong))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'17
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _curr_len
                                        tulong))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _curr_len
                                        tulong)
                                      (Ebinop Osub (Etempvar _t'17 tulong)
                                        (Etempvar _sz tulong) tulong)))
                                  (Ssequence
                                    (Sset _t'16
                                      (Efield
                                        (Ederef
                                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                          (Tstruct _h1m noattr)) _curr_len
                                        tulong))
                                    (Sifthenelse (Eunop Onotbool
                                                   (Etempvar _t'16 tulong)
                                                   tint)
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                              (Tstruct _h1m noattr)) _state
                                            tuchar)
                                          (Econst_int (Int.repr 28) tint))
                                        (Sset _step
                                          (Econst_int (Int.repr 1) tint)))
                                      Sskip)))))))))
                    Sskip))))
            Sskip)
          (Ssequence
            (Sifthenelse (Ebinop Oeq (Etempvar _step tint)
                           (Econst_int (Int.repr 1) tint) tint)
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'10)
                      (Evar _b_data (Tfunction
                                      ((tptr (Tstruct _buffer noattr)) ::
                                       nil) tulong cc_default))
                      ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                       nil))
                    (Scall (Some _t'11)
                      (Evar _h1_skip_chunk_crlf (Tfunction
                                                  ((tptr (Tstruct _buffer noattr)) ::
                                                   tint :: tint :: nil) tint
                                                  cc_default))
                      ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                       (Etempvar _ofs tulong) :: (Etempvar _t'10 tulong) ::
                       nil)))
                  (Sset _ret (Etempvar _t'11 tint)))
                (Sifthenelse (Ebinop Ogt (Etempvar _ret tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Ssequence
                    (Sset _ofs
                      (Ebinop Oadd (Etempvar _ofs tulong)
                        (Etempvar _ret tint) tulong))
                    (Ssequence
                      (Sset _total
                        (Ebinop Oadd (Etempvar _total tulong)
                          (Etempvar _ret tint) tulong))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _state tuchar)
                        (Econst_int (Int.repr 26) tint))))
                  Sskip))
              Sskip)
            (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar _ret tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Ssequence
                  (Ssequence
                    (Sset _t'13
                      (Ederef
                        (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                        (tptr (Tstruct _htx noattr))))
                    (Ssequence
                      (Sset _t'14
                        (Ederef
                          (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                          (tptr (Tstruct _htx noattr))))
                      (Ssequence
                        (Sset _t'15
                          (Efield
                            (Ederef
                              (Etempvar _t'14 (tptr (Tstruct _htx noattr)))
                              (Tstruct _htx noattr)) _flags tuint))
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _t'13 (tptr (Tstruct _htx noattr)))
                              (Tstruct _htx noattr)) _flags tuint)
                          (Ebinop Oor (Etempvar _t'15 tuint)
                            (Econst_int (Int.repr 1) tint) tuint)))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'12
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _state tuchar))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _err_state tint)
                        (Etempvar _t'12 tuchar)))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _err_pos tint)
                        (Etempvar _ofs tulong))
                      (Sset _total
                        (Ecast (Econst_int (Int.repr 0) tint) tulong)))))
                Sskip)
              (Ssequence
                (Sassign (Ederef (Etempvar _max (tptr tulong)) tulong)
                  (Etempvar _lmax tulong))
                (Sreturn (Some (Etempvar _total tulong)))))))))))
|}.

Definition f_h1_parse_msg_chunks := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_dsthtx, (tptr (tptr (Tstruct _htx noattr)))) ::
                (_srcbuf, (tptr (Tstruct _buffer noattr))) ::
                (_ofs, tulong) :: (_max, tulong) ::
                (_htxbuf, (tptr (Tstruct _buffer noattr))) :: nil);
  fn_vars := ((_max, tulong) :: nil);
  fn_temps := ((_ret, tulong) :: (_total, tulong) :: (_t'7, tint) ::
               (_t'6, tulong) :: (_t'5, tint) :: (_t'4, tulong) ::
               (_t'3, tint) :: (_t'2, tulong) :: (_t'1, tulong) ::
               (_t'14, tuint) :: (_t'13, (tptr (Tstruct _htx noattr))) ::
               (_t'12, tuchar) :: (_t'11, tuchar) :: (_t'10, tuchar) ::
               (_t'9, tuint) :: (_t'8, (tptr (Tstruct _htx noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _max tulong) (Etempvar _max tulong))
  (Ssequence
    (Sset _total (Ecast (Econst_int (Int.repr 0) tint) tulong))
    (Ssequence
      (Sloop
        (Ssequence
          (Ssequence
            (Scall (Some _t'1)
              (Evar _b_data (Tfunction
                              ((tptr (Tstruct _buffer noattr)) :: nil) tulong
                              cc_default))
              ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) :: nil))
            (Sifthenelse (Ebinop Olt (Etempvar _ofs tulong)
                           (Etempvar _t'1 tulong) tint)
              Sskip
              Sbreak))
          (Ssequence
            (Sset _ret (Ecast (Econst_int (Int.repr 0) tint) tulong))
            (Ssequence
              (Ssequence
                (Sset _t'12
                  (Efield
                    (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                      (Tstruct _h1m noattr)) _state tuchar))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'12 tuchar)
                               (Econst_int (Int.repr 26) tint) tint)
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'2)
                        (Evar _h1_parse_full_contig_chunks (Tfunction
                                                             ((tptr (Tstruct _h1m noattr)) ::
                                                              (tptr (tptr (Tstruct _htx noattr))) ::
                                                              (tptr (Tstruct _buffer noattr)) ::
                                                              tulong ::
                                                              (tptr tulong) ::
                                                              (tptr (Tstruct _buffer noattr)) ::
                                                              nil) tulong
                                                             cc_default))
                        ((Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) ::
                         (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr)))) ::
                         (Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                         (Etempvar _ofs tulong) ::
                         (Eaddrof (Evar _max tulong) (tptr tulong)) ::
                         (Etempvar _htxbuf (tptr (Tstruct _buffer noattr))) ::
                         nil))
                      (Sset _ret (Etempvar _t'2 tulong)))
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Eunop Onotbool (Etempvar _ret tulong)
                                       tint)
                          (Ssequence
                            (Sset _t'13
                              (Ederef
                                (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                                (tptr (Tstruct _htx noattr))))
                            (Ssequence
                              (Sset _t'14
                                (Efield
                                  (Ederef
                                    (Etempvar _t'13 (tptr (Tstruct _htx noattr)))
                                    (Tstruct _htx noattr)) _flags tuint))
                              (Sset _t'3
                                (Ecast
                                  (Ebinop Oand (Etempvar _t'14 tuint)
                                    (Econst_int (Int.repr 1) tint) tuint)
                                  tbool))))
                          (Sset _t'3 (Econst_int (Int.repr 0) tint)))
                        (Sifthenelse (Etempvar _t'3 tint)
                          (Ssequence
                            (Sset _total
                              (Ecast (Econst_int (Int.repr 0) tint) tulong))
                            Sbreak)
                          Sskip))
                      (Ssequence
                        (Sset _total
                          (Ebinop Oadd (Etempvar _total tulong)
                            (Etempvar _ret tulong) tulong))
                        (Ssequence
                          (Sset _ofs
                            (Ebinop Oadd (Etempvar _ofs tulong)
                              (Etempvar _ret tulong) tulong))
                          (Sset _ret
                            (Ecast (Econst_int (Int.repr 0) tint) tulong))))))
                  Sskip))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'11
                      (Efield
                        (Ederef
                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                          (Tstruct _h1m noattr)) _state tuchar))
                    (Sifthenelse (Ebinop Olt (Etempvar _t'11 tuchar)
                                   (Econst_int (Int.repr 29) tint) tint)
                      (Ssequence
                        (Scall (Some _t'6)
                          (Evar _b_data (Tfunction
                                          ((tptr (Tstruct _buffer noattr)) ::
                                           nil) tulong cc_default))
                          ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                           nil))
                        (Sset _t'5
                          (Ecast
                            (Ebinop Olt (Etempvar _ofs tulong)
                              (Etempvar _t'6 tulong) tint) tbool)))
                      (Sset _t'5 (Econst_int (Int.repr 0) tint))))
                  (Sifthenelse (Etempvar _t'5 tint)
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'4)
                          (Evar _h1_parse_chunk (Tfunction
                                                  ((tptr (Tstruct _h1m noattr)) ::
                                                   (tptr (tptr (Tstruct _htx noattr))) ::
                                                   (tptr (Tstruct _buffer noattr)) ::
                                                   tulong :: (tptr tulong) ::
                                                   (tptr (Tstruct _buffer noattr)) ::
                                                   nil) tulong cc_default))
                          ((Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) ::
                           (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr)))) ::
                           (Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                           (Etempvar _ofs tulong) ::
                           (Eaddrof (Evar _max tulong) (tptr tulong)) ::
                           (Etempvar _htxbuf (tptr (Tstruct _buffer noattr))) ::
                           nil))
                        (Sset _ret (Etempvar _t'4 tulong)))
                      (Ssequence
                        (Sset _total
                          (Ebinop Oadd (Etempvar _total tulong)
                            (Etempvar _ret tulong) tulong))
                        (Sset _ofs
                          (Ebinop Oadd (Etempvar _ofs tulong)
                            (Etempvar _ret tulong) tulong))))
                    Sskip))
                (Ssequence
                  (Sifthenelse (Eunop Onotbool (Etempvar _ret tulong) tint)
                    (Sset _t'7 (Econst_int (Int.repr 1) tint))
                    (Ssequence
                      (Sset _t'10
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _state tuchar))
                      (Sset _t'7
                        (Ecast
                          (Ebinop One (Etempvar _t'10 tuchar)
                            (Econst_int (Int.repr 26) tint) tint) tbool))))
                  (Sifthenelse (Etempvar _t'7 tint)
                    (Ssequence
                      (Ssequence
                        (Sset _t'8
                          (Ederef
                            (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                            (tptr (Tstruct _htx noattr))))
                        (Ssequence
                          (Sset _t'9
                            (Efield
                              (Ederef
                                (Etempvar _t'8 (tptr (Tstruct _htx noattr)))
                                (Tstruct _htx noattr)) _flags tuint))
                          (Sifthenelse (Ebinop Oand (Etempvar _t'9 tuint)
                                         (Econst_int (Int.repr 1) tint)
                                         tuint)
                            (Sset _total
                              (Ecast (Econst_int (Int.repr 0) tint) tulong))
                            Sskip)))
                      Sbreak)
                    Sskip))))))
        Sskip)
      (Sreturn (Some (Etempvar _total tulong))))))
|}.

Definition f_h1_parse_msg_data := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_h1m__1, (tptr (Tstruct _h1m noattr))) ::
                (_dsthtx, (tptr (tptr (Tstruct _htx noattr)))) ::
                (_srcbuf, (tptr (Tstruct _buffer noattr))) ::
                (_ofs, tulong) :: (_max, tulong) ::
                (_htxbuf, (tptr (Tstruct _buffer noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_sz, tulong) :: (_total, tulong) :: (_t'11, tulong) ::
               (_t'10, tint) :: (_t'9, tulong) :: (_t'8, tulong) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tulong) :: (_t'3, tulong) :: (_t'2, tulong) ::
               (_t'1, tulong) :: (_t'26, tulong) :: (_t'25, tulong) ::
               (_t'24, (tptr (Tstruct _htx noattr))) :: (_t'23, tulong) ::
               (_t'22, tuchar) :: (_t'21, tuint) ::
               (_t'20, (tptr (Tstruct _htx noattr))) ::
               (_t'19, (tptr (Tstruct _htx noattr))) :: (_t'18, tuchar) ::
               (_t'17, (tptr (Tstruct _htx noattr))) :: (_t'16, tuchar) ::
               (_t'15, tulong) :: (_t'14, tuint) :: (_t'13, tuint) ::
               (_t'12, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _total (Ecast (Econst_int (Int.repr 0) tint) tulong))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _b_data (Tfunction ((tptr (Tstruct _buffer noattr)) :: nil)
                        tulong cc_default))
        ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) :: nil))
      (Sifthenelse (Ebinop Oeq (Etempvar _t'1 tulong) (Etempvar _ofs tulong)
                     tint)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
        Sskip))
    (Ssequence
      (Ssequence
        (Sset _t'12
          (Efield
            (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
              (Tstruct _h1m noattr)) _flags tuint))
        (Sifthenelse (Ebinop Oand (Etempvar _t'12 tuint)
                       (Econst_int (Int.repr 1) tint) tuint)
          (Ssequence
            (Ssequence
              (Scall (Some _t'2)
                (Evar _b_data (Tfunction
                                ((tptr (Tstruct _buffer noattr)) :: nil)
                                tulong cc_default))
                ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) :: nil))
              (Sset _sz
                (Ebinop Osub (Etempvar _t'2 tulong) (Etempvar _ofs tulong)
                  tulong)))
            (Ssequence
              (Ssequence
                (Sset _t'26
                  (Efield
                    (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                      (Tstruct _h1m noattr)) _curr_len tulong))
                (Sifthenelse (Ebinop Ogt (Etempvar _sz tulong)
                               (Etempvar _t'26 tulong) tint)
                  (Sset _sz
                    (Efield
                      (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                        (Tstruct _h1m noattr)) _curr_len tulong))
                  Sskip))
              (Ssequence
                (Ssequence
                  (Scall (Some _t'3)
                    (Evar _h1_copy_msg_data (Tfunction
                                              ((tptr (tptr (Tstruct _htx noattr))) ::
                                               (tptr (Tstruct _buffer noattr)) ::
                                               tulong :: tulong :: tulong ::
                                               (tptr (Tstruct _buffer noattr)) ::
                                               tint :: nil) tulong
                                              cc_default))
                    ((Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr)))) ::
                     (Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                     (Etempvar _ofs tulong) :: (Etempvar _sz tulong) ::
                     (Etempvar _max tulong) ::
                     (Etempvar _htxbuf (tptr (Tstruct _buffer noattr))) ::
                     (Econst_int (Int.repr 4) tint) :: nil))
                  (Sset _sz (Etempvar _t'3 tulong)))
                (Ssequence
                  (Ssequence
                    (Sset _t'25
                      (Efield
                        (Ederef
                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                          (Tstruct _h1m noattr)) _curr_len tulong))
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                          (Tstruct _h1m noattr)) _curr_len tulong)
                      (Ebinop Osub (Etempvar _t'25 tulong)
                        (Etempvar _sz tulong) tulong)))
                  (Ssequence
                    (Sset _total
                      (Ebinop Oadd (Etempvar _total tulong)
                        (Etempvar _sz tulong) tulong))
                    (Ssequence
                      (Sset _t'23
                        (Efield
                          (Ederef
                            (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                            (Tstruct _h1m noattr)) _curr_len tulong))
                      (Sifthenelse (Eunop Onotbool (Etempvar _t'23 tulong)
                                     tint)
                        (Ssequence
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                (Tstruct _h1m noattr)) _state tuchar)
                            (Econst_int (Int.repr 30) tint))
                          (Ssequence
                            (Sset _t'24
                              (Ederef
                                (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                                (tptr (Tstruct _htx noattr))))
                            (Scall None
                              (Evar _htx_set_eom (Tfunction
                                                   ((tptr (Tstruct _htx noattr)) ::
                                                    nil) tint cc_default))
                              ((Etempvar _t'24 (tptr (Tstruct _htx noattr))) ::
                               nil))))
                        Sskip)))))))
          (Ssequence
            (Sset _t'13
              (Efield
                (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                  (Tstruct _h1m noattr)) _flags tuint))
            (Sifthenelse (Ebinop Oand (Etempvar _t'13 tuint)
                           (Econst_int (Int.repr 2) tint) tuint)
              (Ssequence
                (Ssequence
                  (Scall (Some _t'4)
                    (Evar _h1_parse_msg_chunks (Tfunction
                                                 ((tptr (Tstruct _h1m noattr)) ::
                                                  (tptr (tptr (Tstruct _htx noattr))) ::
                                                  (tptr (Tstruct _buffer noattr)) ::
                                                  tulong :: tulong ::
                                                  (tptr (Tstruct _buffer noattr)) ::
                                                  nil) tulong cc_default))
                    ((Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) ::
                     (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr)))) ::
                     (Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                     (Etempvar _ofs tulong) :: (Etempvar _max tulong) ::
                     (Etempvar _htxbuf (tptr (Tstruct _buffer noattr))) ::
                     nil))
                  (Sset _sz (Etempvar _t'4 tulong)))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Eunop Onotbool (Etempvar _sz tulong)
                                       tint)
                          (Sset _t'5
                            (Ecast
                              (Eunop Onotbool (Etempvar _ofs tulong) tint)
                              tbool))
                          (Sset _t'5 (Econst_int (Int.repr 0) tint)))
                        (Sifthenelse (Etempvar _t'5 tint)
                          (Ssequence
                            (Sset _t'22
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _state tuchar))
                            (Sset _t'6
                              (Ecast
                                (Ebinop Oeq (Etempvar _t'22 tuchar)
                                  (Econst_int (Int.repr 26) tint) tint)
                                tbool)))
                          (Sset _t'6 (Econst_int (Int.repr 0) tint))))
                      (Sifthenelse (Etempvar _t'6 tint)
                        (Ssequence
                          (Scall (Some _t'8)
                            (Evar _buf_room_for_htx_data (Tfunction
                                                           ((tptr (Tstruct _buffer noattr)) ::
                                                            nil) tulong
                                                           cc_default))
                            ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                             nil))
                          (Sset _t'7
                            (Ecast
                              (Eunop Onotbool (Etempvar _t'8 tulong) tint)
                              tbool)))
                        (Sset _t'7 (Econst_int (Int.repr 0) tint))))
                    (Sifthenelse (Etempvar _t'7 tint)
                      (Ssequence
                        (Ssequence
                          (Sset _t'19
                            (Ederef
                              (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                              (tptr (Tstruct _htx noattr))))
                          (Ssequence
                            (Sset _t'20
                              (Ederef
                                (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                                (tptr (Tstruct _htx noattr))))
                            (Ssequence
                              (Sset _t'21
                                (Efield
                                  (Ederef
                                    (Etempvar _t'20 (tptr (Tstruct _htx noattr)))
                                    (Tstruct _htx noattr)) _flags tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _t'19 (tptr (Tstruct _htx noattr)))
                                    (Tstruct _htx noattr)) _flags tuint)
                                (Ebinop Oor (Etempvar _t'21 tuint)
                                  (Econst_int (Int.repr 1) tint) tuint)))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'18
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _state tuchar))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _err_state tint)
                              (Etempvar _t'18 tuchar)))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _err_pos tint)
                              (Etempvar _ofs tulong))
                            (Sreturn (Some (Econst_int (Int.repr 0) tint))))))
                      Sskip))
                  (Sset _total
                    (Ebinop Oadd (Etempvar _total tulong)
                      (Etempvar _sz tulong) tulong))))
              (Ssequence
                (Sset _t'14
                  (Efield
                    (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                      (Tstruct _h1m noattr)) _flags tuint))
                (Sifthenelse (Ebinop Oand (Etempvar _t'14 tuint)
                               (Econst_int (Int.repr 256) tint) tuint)
                  (Ssequence
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                          (Tstruct _h1m noattr)) _state tuchar)
                      (Econst_int (Int.repr 30) tint))
                    (Ssequence
                      (Sset _t'17
                        (Ederef
                          (Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr))))
                          (tptr (Tstruct _htx noattr))))
                      (Scall None
                        (Evar _htx_set_eom (Tfunction
                                             ((tptr (Tstruct _htx noattr)) ::
                                              nil) tint cc_default))
                        ((Etempvar _t'17 (tptr (Tstruct _htx noattr))) ::
                         nil))))
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'9)
                        (Evar _b_data (Tfunction
                                        ((tptr (Tstruct _buffer noattr)) ::
                                         nil) tulong cc_default))
                        ((Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                         nil))
                      (Sset _sz
                        (Ebinop Osub (Etempvar _t'9 tulong)
                          (Etempvar _ofs tulong) tulong)))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'16
                              (Efield
                                (Ederef
                                  (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                  (Tstruct _h1m noattr)) _state tuchar))
                            (Sifthenelse (Ebinop Oeq (Etempvar _t'16 tuchar)
                                           (Econst_int (Int.repr 31) tint)
                                           tint)
                              (Sset _t'10
                                (Ecast (Econst_int (Int.repr 7) tint) tint))
                              (Sset _t'10
                                (Ecast (Econst_int (Int.repr 4) tint) tint))))
                          (Scall (Some _t'11)
                            (Evar _h1_copy_msg_data (Tfunction
                                                      ((tptr (tptr (Tstruct _htx noattr))) ::
                                                       (tptr (Tstruct _buffer noattr)) ::
                                                       tulong :: tulong ::
                                                       tulong ::
                                                       (tptr (Tstruct _buffer noattr)) ::
                                                       tint :: nil) tulong
                                                      cc_default))
                            ((Etempvar _dsthtx (tptr (tptr (Tstruct _htx noattr)))) ::
                             (Etempvar _srcbuf (tptr (Tstruct _buffer noattr))) ::
                             (Etempvar _ofs tulong) ::
                             (Etempvar _sz tulong) ::
                             (Etempvar _max tulong) ::
                             (Etempvar _htxbuf (tptr (Tstruct _buffer noattr))) ::
                             (Etempvar _t'10 tint) :: nil)))
                        (Sset _sz (Etempvar _t'11 tulong)))
                      (Ssequence
                        (Sset _total
                          (Ebinop Oadd (Etempvar _total tulong)
                            (Etempvar _sz tulong) tulong))
                        (Ssequence
                          (Sset _t'15
                            (Efield
                              (Ederef
                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                (Tstruct _h1m noattr)) _body_len tulong))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr)))
                                (Tstruct _h1m noattr)) _body_len tulong)
                            (Ebinop Oadd (Etempvar _t'15 tulong)
                              (Etempvar _sz tulong) tulong))))))))))))
      (Sreturn (Some (Etempvar _total tulong))))))
|}.

Definition v_hap_keep_parse_chunk_size := {|
  gvar_info := (tptr (Tfunction
                       ((tptr (Tstruct _buffer noattr)) :: tint :: tint ::
                        (tptr tulong) :: nil) tint cc_default));
  gvar_init := (Init_addrof _h1_parse_chunk_size (Ptrofs.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_hap_keep_skip_chunk_crlf := {|
  gvar_info := (tptr (Tfunction
                       ((tptr (Tstruct _buffer noattr)) :: tint :: tint ::
                        nil) tint cc_default));
  gvar_init := (Init_addrof _h1_skip_chunk_crlf (Ptrofs.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_hap_keep_parse_chunk_ext := {|
  gvar_info := (tptr (Tfunction ((tptr tschar) :: tlong :: nil) tlong
                       cc_default));
  gvar_init := (Init_addrof _h1_parse_chunk_ext (Ptrofs.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition composites : list composite_definition :=
(Composite _buffer Struct
   (Member_plain _size tulong :: Member_plain _area (tptr tschar) ::
    Member_plain _data tulong :: Member_plain _head tulong :: nil)
   noattr ::
 Composite _h1m Struct
   (Member_plain _state tuchar :: Member_plain _flags tuint ::
    Member_plain _curr_len tulong :: Member_plain _body_len tulong ::
    Member_plain _next tuint :: Member_plain _err_code tuint ::
    Member_plain _err_pos tint :: Member_plain _err_state tint :: nil)
   noattr ::
 Composite _htx_blk Struct
   (Member_plain _flags_addr tuint :: Member_plain _info tuint :: nil)
   noattr ::
 Composite _htx Struct
   (Member_plain _size tuint :: Member_plain _data tuint ::
    Member_plain _hdrs_data tuint :: Member_plain _tail tint ::
    Member_plain _head tint :: Member_plain _first tint ::
    Member_plain _tail_addr tuint :: Member_plain _head_addr tuint ::
    Member_plain _end_addr tuint :: Member_plain _flags tuint :: nil)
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
     cc_default)) ::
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
 (_trash, Gvar v_trash) ::
 (_b_slow_realign_ofs,
   Gfun(External (EF_external "b_slow_realign_ofs"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr (Tstruct _buffer noattr)) :: (tptr tschar) :: tulong :: nil)
     tvoid cc_default)) ::
 (_htx_used_space,
   Gfun(External (EF_external "htx_used_space"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct _htx noattr)) :: nil) tuint cc_default)) ::
 (_htx_set_eom,
   Gfun(External (EF_external "htx_set_eom"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct _htx noattr)) :: nil) tint cc_default)) ::
 (_buf_room_for_htx_data,
   Gfun(External (EF_external "buf_room_for_htx_data"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr (Tstruct _buffer noattr)) :: nil) tulong cc_default)) ::
 (_h1_copy_msg_data,
   Gfun(External (EF_external "h1_copy_msg_data"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong ::
                      AST.Xlong :: AST.Xptr :: AST.Xint :: nil) AST.Xlong
                     cc_default))
     ((tptr (tptr (Tstruct _htx noattr))) ::
      (tptr (Tstruct _buffer noattr)) :: tulong :: tulong :: tulong ::
      (tptr (Tstruct _buffer noattr)) :: tint :: nil) tulong cc_default)) ::
 (_h1_parse_full_contig_chunks,
   Gfun(External (EF_external "h1_parse_full_contig_chunks"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xptr :: AST.Xlong ::
                      AST.Xptr :: AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr (Tstruct _h1m noattr)) :: (tptr (tptr (Tstruct _htx noattr))) ::
      (tptr (Tstruct _buffer noattr)) :: tulong :: (tptr tulong) ::
      (tptr (Tstruct _buffer noattr)) :: nil) tulong cc_default)) ::
 (_http_char_classes, Gvar v_http_char_classes) ::
 (_hex2i, Gfun(Internal f_hex2i)) :: (_b_orig, Gfun(Internal f_b_orig)) ::
 (_b_wrap, Gfun(Internal f_b_wrap)) :: (_b_data, Gfun(Internal f_b_data)) ::
 (___b_peek_ofs, Gfun(Internal f___b_peek_ofs)) ::
 (___b_peek, Gfun(Internal f___b_peek)) ::
 (_b_peek_ofs, Gfun(Internal f_b_peek_ofs)) ::
 (_b_peek, Gfun(Internal f_b_peek)) ::
 (_h1_skip_chunk_crlf, Gfun(Internal f_h1_skip_chunk_crlf)) ::
 (_h1_parse_chunk_ext, Gfun(Internal f_h1_parse_chunk_ext)) ::
 (_h1_chunk_size_line, Gfun(Internal f_h1_chunk_size_line)) ::
 (_h1_parse_chunk_size, Gfun(Internal f_h1_parse_chunk_size)) ::
 (_h1_parse_chunk, Gfun(Internal f_h1_parse_chunk)) ::
 (_h1_parse_msg_chunks, Gfun(Internal f_h1_parse_msg_chunks)) ::
 (_h1_parse_msg_data, Gfun(Internal f_h1_parse_msg_data)) ::
 (_hap_keep_parse_chunk_size, Gvar v_hap_keep_parse_chunk_size) ::
 (_hap_keep_skip_chunk_crlf, Gvar v_hap_keep_skip_chunk_crlf) ::
 (_hap_keep_parse_chunk_ext, Gvar v_hap_keep_parse_chunk_ext) :: nil).

Definition public_idents : list ident :=
(_hap_keep_parse_chunk_ext :: _hap_keep_skip_chunk_crlf ::
 _hap_keep_parse_chunk_size :: _h1_parse_msg_data :: _http_char_classes ::
 _h1_parse_full_contig_chunks :: _h1_copy_msg_data ::
 _buf_room_for_htx_data :: _htx_set_eom :: _htx_used_space ::
 _b_slow_realign_ofs :: _trash :: ___builtin_debug ::
 ___builtin_write32_reversed :: ___builtin_write16_reversed ::
 ___builtin_read32_reversed :: ___builtin_read16_reversed ::
 ___builtin_fnmsub :: ___builtin_fnmadd :: ___builtin_fmsub ::
 ___builtin_fmadd :: ___builtin_fmin :: ___builtin_fmax ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___builtin_ais_annot :: ___compcert_i64_umulh :: ___compcert_i64_smulh ::
 ___compcert_i64_sar :: ___compcert_i64_shr :: ___compcert_i64_shl ::
 ___compcert_i64_umod :: ___compcert_i64_smod :: ___compcert_i64_udiv ::
 ___compcert_i64_sdiv :: ___compcert_i64_utof :: ___compcert_i64_stof ::
 ___compcert_i64_utod :: ___compcert_i64_stod :: ___compcert_i64_dtou ::
 ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


