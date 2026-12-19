(** * ngx_http_process_request_line, post-absolute-host: the statements and
    assertions shared by its files *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2.

(** The body of [if (r->host_end)], and its part after the call of
    ngx_http_validate_host. *)
Definition s_hthen := Eval cbv beta iota delta [sub s_host] in sub [Rgt; Thn] s_host.
Definition s_htail := Eval cbv beta iota delta [sub s_hthen] in sub [Rgt; Rgt; Rgt] s_hthen.

Section HostDefs.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (F : fx) (gv : globals) (tr : list ev) (hp pp : val).

(** After [if (r->host_end) { ... }] when it did not leave the loop; [lv]
    is the log level ngx_http_set_virtual_server left. *)
Definition host_post (S : xs) (hs he : Z) (sh : list byte) (Eacc : list ev)
  (X : list (val * Z)) : environ -> mpred :=
  exp (fun q : val => exp (fun rcv : Z => exp (fun lv : Z =>
      PROPx [vh_ret (host_model (bytes sh)) 0 q = NGX_OK; rcv <> NGX_ERROR]
      (LOCALx [temp _r (f_r F); temp _c (f_c F); temp _rev (f_rev F);
             lvar _port tushort pp; lvar _host t_str hp; gvars gv]
      (SEPx [rec (tr ++ Eacc ++ [EvVS (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q) rcv]);
           REQ (with_lvl F lv) (srv_set S (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q) (vh_port (host_model (bytes sh)) 0 q Vundef));
           junk (X ++ vh_junk (host_model (bytes sh)) q);
           dat Tsh t_str (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q) hp;
           dat Tsh tushort (vh_port (host_model (bytes sh)) 0 q Vundef) pp; func_ptr' (recv_spec rec) (f_fp F); CONF (f_sc F) gv;
           fold_right_sepcon (GLOB gv)]))))).

(** After [rc = ngx_http_validate_host(&host, &port, r->pool, 0)], with
    [q] what ngx_pnalloc returned in it. *)
Definition htail_pre (S : xs) (hs he : Z) (sh : list byte) (q : val) (Eacc : list ev)
  (X : list (val * Z)) : environ -> mpred :=
  PROPx [] (LOCALx (temp _rc (vl (vh_ret (host_model (bytes sh)) 0 q)) :: LOCS F gv hp pp)
    (SEPx (rec (tr ++ Eacc) :: REQ F S :: junk (X ++ vh_junk (host_model (bytes sh)) q) ::
           dat Tsh t_str (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q) hp ::
           dat Tsh tushort (vh_port (host_model (bytes sh)) 0 q Vundef) pp :: FR rec CONF F gv))).

End HostDefs.
