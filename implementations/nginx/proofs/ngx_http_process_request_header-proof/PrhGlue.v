(** * Glue between the call of ngx_http_set_virtual_server and the rest of
    ngx_http_process_request_header *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash VsFindLemmas ngx_http_vserver.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest.

Lemma post_req_ok shw shq r V xs :
  scode xs = VsDefs.NGX_OK -> post_req shw shq r V xs = reqb shw shq r (final_view V xs).
Proof. destruct xs; simpl; intros; auto; discriminate. Qed.

Lemma post_req_err shw shq r V xs :
  scode xs <> VsDefs.NGX_OK -> post_req shw shq r V xs = emp.
Proof. destruct xs; simpl; intros; auto; contradiction. Qed.

Lemma clog_final V xs : rv_clog (final_view V xs) = rv_clog V.
Proof. destruct xs; reflexivity. Qed.

Lemma installed_in VNo V ds srvs lgs evs xs :
  In (rv_sc V) (map sv_sc srvs) ->
  (xs = RSame \/ svs_ok VNo [] V ds srvs lgs evs xs) -> scode xs = VsDefs.NGX_OK ->
  exists S, In S srvs /\ sv_sc S = rv_sc (final_view V xs).
Proof.
  intros IN [-> | OK] SC.
  - apply in_map_iff in IN. destruct IN as [S [E I]]. exists S; auto.
  - destruct (site_ok_installed _ _ _ _ _ _ _ OK SC) as [-> | [-> | [Sv [E [-> [I _]]]]]].
    + apply in_map_iff in IN. destruct IN as [S [E I]]. exists S; auto.
    + apply in_map_iff in IN. destruct IN as [S [E I]]. exists S; auto.
    + exists Sv; auto.
Qed.

Lemma prh_x_valid x V xs acs : prh_in_valid x -> prh_in_valid (prh_x x V xs acs).
Proof. intro H. exact H. Qed.

(** The model's events: the call's record where the model marks the call. *)
Lemma prh_events_split evs x :
  prh_events evs (out_events (spec_process_request_header x)) =
  (if in_server_len x =? 0 then evs else []) ++ fin_evs (out_events (spec_process_request_header x)).
Proof.
  unfold spec_process_request_header.
  destruct (in_server_len x =? 0); cbv zeta;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
         end; simpl; rewrite ?app_nil_r; reflexivity.
Qed.

(** The servers' configuration with one server's srv_conf array, its core
    srv conf's allow_connect and the core module's ctx_index taken out. *)
Section Pick.
Variable REG : val -> mpred.

Definition srv_others (sh : share) (si ci : Z) (Sv : srec) : mpred :=
  (@data_at VsHash.CompSpecs sh VsDefs.tcscf (sv_ctx Sv) (sv_a Sv) *
   @data_at VsHash.CompSpecs sh VsDefs.tctx (sv_sc Sv, sv_lc Sv) (sv_ctx Sv) *
   @data_at VsHash.CompSpecs sh (tarray (tptr tvoid) (Zlength (sv_lcl Sv))) (sv_lcl Sv) (sv_lc Sv) *
   @data_at VsHash.CompSpecs sh VsDefs.tsscf (vl (sv_verify Sv)) (Znth si (sv_scl Sv)) *
   @data_at VsHash.CompSpecs sh VsDefs.tclcf (sv_log Sv) (Znth ci (sv_lcl Sv)))%logic.

Definition vrest (gv : globals) (sh : share) (ac ds vn : val) (VNo : option vnames)
    (srvs : list srec) (lgs : list (val * logr)) (si ci : Z) (acs : val -> Z) (i : Z) : mpred :=
  (@data_at VsHash.CompSpecs sh VsDefs.tac (ds, vn) ac * vn_rep REG sh VNo vn *
   iter_sepcon (srv_rep sh si ci) (sublist 0 i srvs) *
   iter_sepcon (srv_rep sh si ci) (sublist (i + 1) (Zlength srvs) srvs) *
   srv_others sh si ci (Znth i srvs) *
   iter_sepcon (log_rep sh) lgs *
   @data_at VsHash.CompSpecs sh tmod (vl si) (gv ngx_http_vserver._ngx_http_ssl_module) *
   iter_sepcon (ac_rep sh acs) (sublist 0 i srvs) *
   iter_sepcon (ac_rep sh acs) (sublist (i + 1) (Zlength srvs) srvs))%logic.

Lemma vconf_pick gv sh ac ds vn VNo srvs lgs si ci acs i :
  0 <= i < Zlength srvs ->
  (vconf REG gv sh ac ds vn VNo srvs lgs si ci * iter_sepcon (ac_rep sh acs) srvs)%logic =
  (data_at sh tmod (vl ci) (gv _ngx_http_core_module) *
   data_at sh (tarray (tptr tvoid) (Zlength (sv_scl (Znth i srvs)))) (sv_scl (Znth i srvs))
     (sv_sc (Znth i srvs)) *
   ac_rep sh acs (Znth i srvs) *
   vrest gv sh ac ds vn VNo srvs lgs si ci acs i)%logic.
Proof.
  intros R.
  unfold vconf, vrest.
  rewrite (VsFindLemmas.iter_sepcon_split3 (srv_rep sh si ci) srvs i R).
  rewrite (VsFindLemmas.iter_sepcon_split3 (ac_rep sh acs) srvs i R).
  unfold srv_rep at 2, srv_others.
  rewrite tmod_change, ptrarr_change.
  apply pred_ext; cancel.
  all: rewrite <- (tmod_change sh (vl ci)); cancel.
  all: first [apply derives_refl | rewrite tmod_change; apply derives_refl | rewrite <- tmod_change; apply derives_refl].
Qed.

End Pick.

(** A function body's postcondition, framed, is monotone in its assertion. *)
Lemma frame_body_mono t (A B F : environ -> mpred) :
  A |-- B ->
  (forall vl, RA_return (frame_ret_assert (function_body_ret_assert t A) F) vl |--
              RA_return (frame_ret_assert (function_body_ret_assert t B) F) vl) /\
  RA_normal (frame_ret_assert (function_body_ret_assert t A) F) |--
  RA_normal (frame_ret_assert (function_body_ret_assert t B) F).
Proof.
  intros AB. split.
  - intros vl rho. simpl. apply sepcon_derives; auto.
    destruct vl, t; simpl; auto; try apply andp_derives; auto; try apply AB.
  - intros rho. simpl. apply sepcon_derives; auto.
    destruct t; simpl; auto; apply AB.
Qed.
