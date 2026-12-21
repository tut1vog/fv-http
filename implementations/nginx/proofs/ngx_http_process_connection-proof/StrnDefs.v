(** * The unit of ngx_strstrn and ngx_strcasestrn (c/ngx_string_strn.c):
      its compspecs and the contracts of its functions and callees *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn ngx_string_strn.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(** [strncmp], the expansion of [ngx_strncmp] (ngx_string.h:53): the libc
    ideal libc/strncmp-ideal-general as rendered in [LibcGeneral]. *)
Definition strncmp_spec := DECLARE _strncmp strncmp_general.

(** [ngx_strncasecmp] (assumed, nginx/ngx_strncasecmp-ideal-strcasestrn). *)
Definition ngx_strncasecmp_spec := DECLARE _ngx_strncasecmp strncasecmp_fs.

Definition ngx_strstrn_spec := DECLARE _ngx_strstrn (strstrn_fs false).
Definition ngx_strcasestrn_spec := DECLARE _ngx_strcasestrn (strstrn_fs true).

Definition Gprog : funspecs :=
  [strncmp_spec; ngx_strncasecmp_spec; ngx_strstrn_spec; ngx_strcasestrn_spec].
