(** * The hash lookups of the server names with a name that may be
    [{0, NULL}] (nginx-1.31.10), over the layout of c/ngx_http_vserver.c

    [VsHash.ngx_hash_find_spec] and [VsHash.ngx_hash_find_combined_spec]
    with the name bytes as [str_at]: [name] may be NULL when [len] is 0
    ([nginx/ngx_hash_find-ideal], [nginx/ngx_hash_find_combined-ideal]).
    [ngx_http_find_virtual_server] passes [host->data], which is NULL for
    the empty [r->headers_in.server] of a request without Host
    ([ngx_http_process_request_header]).  The wildcard lookups are only
    called with [len > 0] and keep their contracts. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib StrAt.
From NginxFV Require Verif_hash_find.
From NginxFV Require Import ngx_http_vserver VsHash.

(** [ngx_hash_find] ([nginx/ngx_hash_find-ideal]; proved for the unit of
    c/ngx_hash_find.c as [Verif_hash_find0.ngx_hash_find_spec0]). *)
Definition ngx_hash_find_spec0 :=
 DECLARE _ngx_hash_find
  WITH sh : share, h : val, bp : val, tbl : list cbucket, key : Z,
       shn : share, nm : val, s : list byte
  PRE [ tptr thash, tulong, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; 0 < Zlength tbl;
          0 <= key <= Int64.max_unsigned; table_ok tbl)
    PARAMS (h; Vlong (Int64.repr key); nm; Vlong (Int64.repr (Zlength s)))
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         iter_sepcon (bucket_opt sh) tbl;
         str_at shn s nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (find_val tbl key s)
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         iter_sepcon (bucket_opt sh) tbl;
         str_at shn s nm).

(** [ngx_hash_find_combined] ([nginx/ngx_hash_find_combined-ideal]). *)
Definition ngx_hash_find_combined_spec0 :=
 DECLARE _ngx_hash_find_combined
  WITH sh : share, h : val, C : comb, key : Z, shn : share, nm : val, s : list byte
  PRE [ tptr tcomb, tulong, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; comb_ok C; 0 <= key <= Int64.max_unsigned)
    PARAMS (h; Vlong (Int64.repr key); nm; vl (Zlength s))
    SEP (comb_rep sh C h; str_at shn s nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (comb_m C key s)
    SEP (comb_rep sh C h; str_at shn s nm).
