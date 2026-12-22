(** * IV61, IV65: the structs of the three handler units are the same

    The VST proofs of the header handlers are in three units: [Conn]
    (process_header_line, process_connection, process_user_agent), [Uniq]
    (process_unique_header_line, process_proxy_connection) and [PHost]
    (process_host).  Each has its own copy of nginx's structs.  The copies
    agree on the four structs that the contracts speak of
    ([same_structs]), so a memory predicate of one unit is that of
    another.  StateMem2.v uses it to state all six contracts on one [St]. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
Require Import VST.concurrency.ghosts.
From Stdlib Require Import List String.
From NginxFV Require SpecHeadersIn SpecHost SpecProcessHost.
From NginxFV.Conn Require Import LibcGeneral HdrModel HdrDefs ngx_http_header_handlers.
From NginxFV.Uniq Require HdrDefs Verif_unique Verif_proxy ngx_http_header_handlers.
From NginxFV.PHost Require HostDefs Verif_process_host ngx_http_process_host.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope logic.

Module UD := NginxFV.Uniq.HdrDefs.
Module UH := NginxFV.Uniq.ngx_http_header_handlers.
Module PD := NginxFV.PHost.HostDefs.
Module PH := NginxFV.PHost.ngx_http_process_host.

(** ** The copies of the structs agree *)

#[local] Instance CCEu : change_composite_env UD.CompSpecs CompSpecs.
Proof. make_cs_preserve UD.CompSpecs CompSpecs. Defined.
#[local] Instance CCEp : change_composite_env PD.CompSpecs CompSpecs.
Proof. make_cs_preserve PD.CompSpecs CompSpecs. Defined.

Theorem same_structs :
  (forall t, In t [treq; telt; tconn; tstr] -> cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) t = true) /\
  (forall t, In t [treq; telt; tconn; tstr] -> cs_preserve_type PD.CompSpecs CompSpecs (coeq _ _) t = true).
Proof. split; intros t H; repeat (destruct H as [<-|H]; [reflexivity|]); destruct H. Qed.

Lemma fc_change {cs1 cs2 : compspecs} {CCE : change_composite_env cs1 cs2} t gfs p : cs_preserve_type cs1 cs2 (coeq _ _) t = true ->
  @field_compatible cs1 t gfs p <-> @field_compatible cs2 t gfs p.
Proof. intros H. exact (field_compatible_change_composite t H gfs p). Qed.

Lemma fa_change {cs1 cs2 : compspecs} {CCE : change_composite_env cs1 cs2} t gfs p : cs_preserve_type cs1 cs2 (coeq _ _) t = true ->
  @field_address cs1 t gfs p = @field_address cs2 t gfs p.
Proof.
  intros H. unfold field_address.
  destruct (@field_compatible_dec cs1 t gfs p) as [A|A], (@field_compatible_dec cs2 t gfs p) as [B|B].
  - f_equal. apply nested_field_offset_change_composite; [exact H|apply A|apply B].
  - exfalso. apply B, (fc_change t gfs p H), A.
  - exfalso. apply A, (fc_change t gfs p H), B.
  - reflexivity.
Qed.

Lemma elt_u : cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) telt = true. Proof. reflexivity. Qed.
Lemma req_u : cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) treq = true. Proof. reflexivity. Qed.
Lemma con_u : cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) tconn = true. Proof. reflexivity. Qed.
Lemma elt_p : cs_preserve_type PD.CompSpecs CompSpecs (coeq _ _) telt = true. Proof. reflexivity. Qed.
Lemma req_p : cs_preserve_type PD.CompSpecs CompSpecs (coeq _ _) treq = true. Proof. reflexivity. Qed.
Lemma con_p : cs_preserve_type PD.CompSpecs CompSpecs (coeq _ _) tconn = true. Proof. reflexivity. Qed.

Lemma nx_u p : UD.nx p = nx p.
Proof. exact (fa_change telt (DOT _next) p elt_u). Qed.
Lemma slot_u r off : UD.slot r off = slot r off.
Proof. exact (f_equal (offset_val off) (fa_change treq (DOT _headers_in) r req_u)). Qed.

Definition jm (v : val) : @JMeq val v val v := JMeq_refl v.
Lemma dat_u sh t (v1 : @reptype UD.CompSpecs t) (v2 : @reptype CompSpecs t) p : JMeq v1 v2 -> cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) t = true ->
  @data_at UD.CompSpecs sh t v1 p = @data_at CompSpecs sh t v2 p.
Proof. intros J H. exact (equal_f (data_at_change_composite sh t v1 v2 J H) p). Qed.
Lemma fld_u sh t gfs v1 v2 p : JMeq v1 v2 -> cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) t = true ->
  @field_at UD.CompSpecs sh t gfs v1 p = @field_at CompSpecs sh t gfs v2 p.
Proof. intros J H. exact (equal_f (field_at_change_composite sh t gfs v1 v2 J H) p). Qed.

Lemma vrep_u sh p d b (V : UD.vs) : V = UD.VS sh p d b -> UD.vrep V = vrep (VS sh p d b).
Proof.
  intros ->. unfold UD.vrep, vrep. cbn [UD.v_sh UD.v_p UD.v_d UD.v_b v_sh v_p v_d v_b].
  apply (f_equal2 sepcon); (apply dat_u; [apply JMeq_refl|reflexivity]).
Qed.
Lemma key_u sh p kd b : UD.vrep (UD.key_vs sh p kd b) = vrep (key_vs sh p kd b).
Proof. apply vrep_u. unfold UD.key_vs. exact (f_equal (fun q => UD.VS sh q kd b) (fa_change telt (DOT _key) p elt_u)). Qed.
Lemma val_u sh p vd b : UD.vrep (UD.val_vs sh p vd b) = vrep (val_vs sh p vd b).
Proof. apply vrep_u. unfold UD.val_vs. exact (f_equal (fun q => UD.VS sh q vd b) (fa_change telt (DOT _value) p elt_u)). Qed.

(** ** The contracts' memory in the terms of [StateMem] *)

(** The left sides are written with the names of the unit [Uniq], to
    rewrite in its contracts. *)
Lemma ptr_ok_u : cs_preserve_type UD.CompSpecs CompSpecs (coeq _ _) (tptr telt) = true. Proof. reflexivity. Qed.
Lemma ptr_u v p : @data_at UD.CompSpecs Tsh (tptr UD.telt) v p = data_at Tsh (tptr telt) v p.
Proof. simple refine (dat_u Tsh (tptr telt) _ _ p _ ptr_ok_u). exact (jm _). Qed.
Lemma ptr__u p : @data_at_ UD.CompSpecs Tsh (tptr UD.telt) p = data_at_ Tsh (tptr telt) p.
Proof. simple refine (dat_u Tsh (tptr telt) _ _ p _ ptr_ok_u). exact (jm _). Qed.
Lemma connf_u c r : @field_at UD.CompSpecs Tsh UD.treq (DOT UH._connection) c r = field_at Tsh treq (DOT _connection) c r.
Proof. simple refine (fld_u _ _ _ _ _ _ _ req_u). exact (jm _). Qed.
Lemma verf_u v r : @field_at UD.CompSpecs Tsh UD.treq (DOT UH._http_version) v r = field_at Tsh treq (DOT _http_version) v r.
Proof. simple refine (fld_u _ _ _ _ _ _ _ req_u). exact (jm _). Qed.
Lemma logf_u v c : @field_at UD.CompSpecs Tsh UD.tconn (DOT UH._log) v c = field_at Tsh tconn (DOT _log) v c.
Proof. simple refine (fld_u _ _ _ _ _ _ _ con_u). exact (jm _). Qed.
Lemma hashf_u v p : @field_at UD.CompSpecs Tsh UD.telt (DOT UH._hash) v p = field_at Tsh telt (DOT _hash) v p.
Proof. simple refine (fld_u _ _ _ _ _ _ _ elt_u). exact (jm _). Qed.

(** The same for the unit of the Host handler. *)
Lemma dat_p sh t (v1 : @reptype PD.CompSpecs t) (v2 : @reptype CompSpecs t) p : JMeq v1 v2 -> cs_preserve_type PD.CompSpecs CompSpecs (coeq _ _) t = true ->
  @data_at PD.CompSpecs sh t v1 p = @data_at CompSpecs sh t v2 p.
Proof. intros J H. exact (equal_f (data_at_change_composite sh t v1 v2 J H) p). Qed.
Lemma fld_p sh t gfs v1 v2 p : JMeq v1 v2 -> cs_preserve_type PD.CompSpecs CompSpecs (coeq _ _) t = true ->
  @field_at PD.CompSpecs sh t gfs v1 p = @field_at CompSpecs sh t gfs v2 p.
Proof. intros J H. exact (equal_f (field_at_change_composite sh t gfs v1 v2 J H) p). Qed.

Definition vrep_c (V : PD.vs) : mpred := vrep (VS (PD.v_sh V) (PD.v_p V) (PD.v_d V) (PD.v_b V)).
Lemma vrep_p V : PD.vrep V = vrep_c V.
Proof.
  destruct V as [sh p d b]. unfold PD.vrep, vrep_c, vrep. cbn [PD.v_sh PD.v_p PD.v_d PD.v_b v_sh v_p v_d v_b].
  apply (f_equal2 sepcon); (apply dat_p; [apply JMeq_refl|reflexivity]).
Qed.
Lemma key_p sh p kd b : PD.vrep (PD.key_vs sh p kd b) = vrep (key_vs sh p kd b).
Proof. rewrite vrep_p. unfold vrep_c, PD.key_vs, key_vs. cbn [PD.v_sh PD.v_p PD.v_d PD.v_b]. exact (f_equal (fun q => vrep (VS sh q kd b)) (fa_change telt (DOT _key) p elt_p)). Qed.
Lemma val_p sh p vd b : PD.vrep (PD.val_vs sh p vd b) = vrep (val_vs sh p vd b).
Proof. rewrite vrep_p. unfold vrep_c, PD.val_vs, val_vs. cbn [PD.v_sh PD.v_p PD.v_d PD.v_b]. exact (f_equal (fun q => vrep (VS sh q vd b)) (fa_change telt (DOT _value) p elt_p)). Qed.

(** What [ngx_http_process_host] holds of the request, over the structs
    of [StateMem], all shares full. *)
Definition host_mem_c (r h c lg pool hkd : val) (hkb : list byte) (hvd : val) (hvb : list byte) (q qh qkd : val) (qkb : list byte)
    (qvd : val) (qvb : list byte) (hf nv : val) (sv : val * val) (pv : val) : mpred :=
  field_at Tsh treq (DOT _headers_in DOT _host) hf r * field_at Tsh telt (DOT _next) nv h *
  field_at Tsh treq (DOT _connection) c r * field_at Tsh tconn (DOT _log) lg c * field_at Tsh treq (DOT _pool) pool r *
  vrep (key_vs Tsh h hkd hkb) * vrep (val_vs Tsh h hvd hvb) *
  field_at Tsh treq (DOT _headers_in DOT _server) sv r * field_at Tsh treq (DOT _port) pv r *
  (if eq_dec q nullval then emp
   else field_at Tsh telt (DOT _hash) qh q * vrep (key_vs Tsh q qkd qkb) * vrep (val_vs Tsh q qvd qvb)).

Lemma host_mem_p r h c lg pool hkd hkb hvd hvb q qh qkd qkb qvd qvb sl sd pv0 hf nv sv pv :
  PD.host_mem (PD.HA r h Tsh c lg pool Tsh hkd hkb Tsh hvd hvb q Tsh qh qkd qkb Tsh qvd qvb sl sd pv0) hf nv sv pv =
  host_mem_c r h c lg pool hkd hkb hvd hvb q qh qkd qkb qvd qvb hf nv sv pv.
Proof.
  unfold PD.host_mem, host_mem_c.
  cbn [PD.a_r PD.a_h PD.a_shc PD.a_c PD.a_lg PD.a_pool PD.a_shk PD.a_hkd PD.a_hkb PD.a_shv PD.a_hvd PD.a_hvb PD.a_q PD.a_shq PD.a_qh PD.a_qkd PD.a_qkb PD.a_shqv PD.a_qvd PD.a_qvb].
  rewrite !key_p, !val_p.
  assert (P : forall A B C D : mpred, A = B -> C = D -> A * C = B * D) by (intros; subst; reflexivity).
  apply P; [apply P; [apply P; [apply P; [apply P; [apply P; [apply P; [apply P; [apply P|]|]|]|]|]|]|]|].
  1,3,5,8,9: apply fld_p; [apply JMeq_refl|exact req_p].
  1: apply fld_p; [apply JMeq_refl|exact elt_p].
  1: apply fld_p; [apply JMeq_refl|exact con_p].
  1,2: exact eq_refl.
  destruct (eq_dec q nullval); [exact eq_refl|]. apply P; [|exact eq_refl]. apply P; [|exact eq_refl].
  apply fld_p; [apply JMeq_refl|exact elt_p].
Qed.
