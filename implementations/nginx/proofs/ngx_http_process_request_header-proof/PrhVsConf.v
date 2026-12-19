(** * The configuration ngx_http_set_virtual_server reads, as one
    predicate (in the layout of c/ngx_http_vserver.c) *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib ngx_http_vserver VsHash VsDefs VsSetDefs.

Section Conf.
Variable REG : val -> mpred.

(** The SEP items of [ngx_http_set_virtual_server_spec] other than the
    request and the host: addr_conf, the virtual names, the servers, their
    error logs and the two modules' ctx_index. *)
Definition vconf (gv : globals) (sh : share) (ac ds vn : val) (VNo : option vnames)
    (srvs : list srec) (lgs : list (val * logr)) (si ci : Z) : mpred :=
  (data_at sh tac (ds, vn) ac * vn_rep REG sh VNo vn *
   iter_sepcon (srv_rep sh si ci) srvs * iter_sepcon (log_rep sh) lgs *
   data_at sh tmod (vl si) (gv _ngx_http_ssl_module) *
   data_at sh tmod (vl ci) (gv _ngx_http_core_module))%logic.

End Conf.
