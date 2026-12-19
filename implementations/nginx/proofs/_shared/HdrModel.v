(** * The request header handlers (nginx-1.31.10 src/http/ngx_http_request.c):
      what they compute

    [ngx_http_process_connection] (:1919) sets [r->headers_in.connection_type]
    from the substring tests of [ngx_strcasestrn] on the value of the line
    it is called on ([conn_type]); [ngx_http_process_user_agent] (:1953)
    sets the browser flags from the tests of [ngx_strstrn] ([ua_flags]).
    Both are the code's tests, written as functions of the value: the
    search is [findsub] of [SpecStrn], on the string [cstr] of the value
    array (its bytes before the NUL the caller wrote at [value.len]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn.

Definition str (l : list Z) : list byte := map Byte.repr l.

(** The needles, as the literals of the code spell them (without their NUL). *)
Definition s_close := str [99; 108; 111; 115; 101].                         (* "close" *)
Definition s_keep_alive := str [107; 101; 101; 112; 45; 97; 108; 105; 118; 101]. (* "keep-alive" *)
Definition s_msie := str [77; 83; 73; 69; 32].                              (* "MSIE " *)
Definition s_sv1 := str [83; 86; 49].                                       (* "SV1" *)
Definition s_opera := str [79; 112; 101; 114; 97].                          (* "Opera" *)
Definition s_gecko := str [71; 101; 99; 107; 111; 47].                      (* "Gecko/" *)
Definition s_chrome := str [67; 104; 114; 111; 109; 101; 47].               (* "Chrome/" *)
Definition s_safari := str [83; 97; 102; 97; 114; 105; 47].                 (* "Safari/" *)
Definition s_macosx := str [77; 97; 99; 32; 79; 83; 32; 88].                (* "Mac OS X" *)
Definition s_konqueror := str [75; 111; 110; 113; 117; 101; 114; 111; 114]. (* "Konqueror" *)

Definition has (ci : bool) (t : list byte) (s : list byte) : bool :=
  match findsub ci t s with Some _ => true | None => false end.

(** ** ngx_http_process_connection *)

Definition CONNECTION_CLOSE := 1.
Definition CONNECTION_KEEP_ALIVE := 2.

(** The connection type after a Connection line whose value array is [vb]
    (code :1925-1931): CLOSE if "close" occurs in the value, ignoring case;
    else KEEP_ALIVE if "keep-alive" occurs; else unchanged. *)
Definition conn_type (vb : list byte) (ct : val) : val :=
  if has true s_close (cstr vb) then Vint (Int.repr CONNECTION_CLOSE)
  else if has true s_keep_alive (cstr vb) then Vint (Int.repr CONNECTION_KEEP_ALIVE)
  else ct.

(** ** ngx_http_process_user_agent *)

(** [r->headers_in.msie], [msie6], [opera], [gecko], [chrome], [safari],
    [konqueror], in this order. *)
Record fl := FL { f_msie : int; f_msie6 : int; f_opera : int; f_gecko : int;
                  f_chrome : int; f_safari : int; f_konqueror : int }.

Definition set_msie v F := FL v (f_msie6 F) (f_opera F) (f_gecko F) (f_chrome F) (f_safari F) (f_konqueror F).
Definition set_msie6 v F := FL (f_msie F) v (f_opera F) (f_gecko F) (f_chrome F) (f_safari F) (f_konqueror F).
Definition set_opera v F := FL (f_msie F) (f_msie6 F) v (f_gecko F) (f_chrome F) (f_safari F) (f_konqueror F).
Definition set_gecko v F := FL (f_msie F) (f_msie6 F) (f_opera F) v (f_chrome F) (f_safari F) (f_konqueror F).
Definition set_chrome v F := FL (f_msie F) (f_msie6 F) (f_opera F) (f_gecko F) v (f_safari F) (f_konqueror F).
Definition set_safari v F := FL (f_msie F) (f_msie6 F) (f_opera F) (f_gecko F) (f_chrome F) v (f_konqueror F).
Definition set_konqueror v F := FL (f_msie F) (f_msie6 F) (f_opera F) (f_gecko F) (f_chrome F) (f_safari F) v.

(** "MSIE " at [i], with at least eight bytes from [i] before [value.len]
    (code :1966): msie; then "MSIE 4." and "MSIE 5." set msie6, and
    "MSIE 6." does unless "SV1" follows after [i + 8] (:1970-1981). *)
Definition ua_msie (vb : list byte) (vn : Z) (F : fl) : fl :=
  match findsub false s_msie (cstr vb) with
  | Some i =>
      if i + 7 <? vn then
        let F1 := set_msie Int.one F in
        if ub (Znth (i + 6) vb) =? 46 then
          if orb (ub (Znth (i + 5) vb) =? 52) (ub (Znth (i + 5) vb) =? 53) then set_msie6 Int.one F1
          else if ub (Znth (i + 5) vb) =? 54 then
            (if has false s_sv1 (cstr (sublist (i + 8) (vn + 1) vb)) then F1 else set_msie6 Int.one F1)
          else F1
        else F1
      else F
  | None => F
  end.

(** "Opera" (:1990-1994). *)
Definition ua_opera (vb : list byte) (F : fl) : fl :=
  if has false s_opera (cstr vb) then set_msie6 Int.zero (set_msie Int.zero (set_opera Int.one F)) else F.

(** Neither msie nor opera (:1996-2016). *)
Definition ua_rest (vb : list byte) (F : fl) : fl :=
  if andb (Int.eq (f_msie F) Int.zero) (Int.eq (f_opera F) Int.zero) then
    if has false s_gecko (cstr vb) then set_gecko Int.one F
    else if has false s_chrome (cstr vb) then set_chrome Int.one F
    else if andb (has false s_safari (cstr vb)) (has false s_macosx (cstr vb)) then set_safari Int.one F
    else if has false s_konqueror (cstr vb) then set_konqueror Int.one F
    else F
  else F.

Definition ua_flags (vb : list byte) (vn : Z) (F : fl) : fl :=
  ua_rest vb (ua_opera vb (ua_msie vb vn F)).
