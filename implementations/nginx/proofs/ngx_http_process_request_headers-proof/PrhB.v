(** * ngx_http_process_request_headers: the parts of [partB] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv.
Local Open Scope logic.

(** [if (rc == NGX_OK) { okblock }] and what follows it. *)
Definition okblock : statement :=
  Eval cbv beta iota delta [partB] in match partB with
              | Ssequence _ (Ssequence _ (Ssequence (Sifthenelse _ x _) _)) => x
              | _ => Sskip end.

(** The tests of the parser's result. *)
Definition ifs : statement :=
  Eval cbv beta iota delta [partB] in match partB with
              | Ssequence _ (Ssequence _ x) => x
              | _ => Sskip end.

Section B.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).

(** Before [okblock]: the parser returned NGX_OK. *)
Definition PRE_OK (its : list itr) (S2 : rs) (k : Z) (m1 : pm) (e1 : list ev) (k' : Z)
  : environ -> mpred :=
  PROP ()
  LOCAL (temp _rc (vl NGX_OK); temp _r (g_r G); temp _c (g_c G); temp _cmcf (g_cmcf G);
         gvars (g_gv G); temp _cscf (c_cscf (s_cf S2)))
  SEP (data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
       req_mem P G (parsed S2 k m1) k'; srv_rep G (s_cf S2);
       ghost_var gsh1 (l ++ evs_of its ++ e1) g; RW P g).

(** After the parser: its result [o] in [rc]. *)
Definition PRE_R (its : list itr) (S2 : rs) (e1 : list ev) (o : out) (k : Z) : environ -> mpred :=
  PROP ()
  LOCAL (temp _rc (vl (ret_code o)); temp _r (g_r G); temp _c (g_c G); temp _cmcf (g_cmcf G);
         gvars (g_gv G); temp _cscf (c_cscf (s_cf S2)))
  SEP (data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
       req_mem P G (after S2 o) k; srv_rep G (s_cf S2);
       ghost_var gsh1 (l ++ evs_of its ++ e1) g; RW P g).

End B.
