(** * The unit of ngx_strncasecmp (c/ngx_strncasecmp.c): its compspecs and
      contract.  The contract is [strncasecmp_fs] of [SpecStrn], the one
      [ngx_strcasestrn]'s proof assumes (nginx/ngx_strncasecmp-ideal-strcasestrn). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn ngx_strncasecmp.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition ngx_strncasecmp_spec := DECLARE _ngx_strncasecmp strncasecmp_fs.

Definition Gprog : funspecs := [ngx_strncasecmp_spec].
