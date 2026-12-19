(** * SR2: the boundary-and-content contract

    SR (ImplSR.v) showed that the reader contract can drop half of its
    connection condition.  SR2 drops all of it: [BoundaryContentOn]
    (ImplRR.v) asks the RFC reader to read the same responses up to
    [rsp_sim] and stop at the same byte, and says nothing about the
    connection state.  The invariant behind every response theorem,
    [ImplRR.ciy_read], never used the connection state; the sections of
    ImplRR, ImplSD and ImplEA now assume [BoundaryContentOn], and their
    theorems under [ExchangeRefinesOn] are kept, with the same
    statements, as instances ([ci_reach], [int_secure], [int_safe], ...).

    - SR2-02 [bc_iff]: [BoundaryContentOn] is [XBoundaryOn /\ XContentOn].
    - SR2-07 [bc_xsafe], [bc_xsafe_err]: it suffices for [XSafe], with
      and without nginx's error close.
    - SR2-09 [safe_bc], [bc_not_safe]: [SafeRefinesOn] implies it, and it
      is strictly weaker; [ngx_min], nginx's reader refusing only 1xx and
      CONNECT, meets it ([min_bc]) and gets [XSafe] ([min_xsafe]).
    - SR2-01/SR2-08 [Sufficient], [Indispensable], [boundary_indispensable],
      [content_indispensable], [ReachRead], [reach_read_dom]. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require NgxResp Grammar ExpectResp.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplRaw ImplPool ImplRR ImplSD
  ImplEA ImplEA2 ImplEA3 ImplBi ImplExact ImplRRWit ImplRC ImplRI ImplSR ImplSRWit.
Import ListNotations.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3 FvNgxBridge.ImplBi FvNgxBridge.ImplExact.

Module D := FvNgxBridge.ImplDecide.
Module S := FvNgxBridge.ImplScope.
Module SR := FvNgxBridge.ImplSR.
Module RI := FvNgxBridge.ImplRI.
Module NR := FvHttp.NgxResp.

(** ** SR2-02 *)

Theorem bc_iff D xr rp : BoundaryContentOn D xr rp <-> SR.XBoundaryOn D xr rp /\ SR.XContentOn D xr rp.
Proof.
  split.
  - intros H. split; intros eof up m x rs c x' Dx X; destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & c' & E & Sm).
    + exists rs', c'. exact E.
    + exists rs', c', x'. split; [exact E|exact Sm].
  - intros (Hb & Hc) eof up m x rs c x' Dx X.
    destruct (Hb _ _ _ _ _ _ _ Dx X) as (rs1 & c1 & E1).
    destruct (Hc _ _ _ _ _ _ _ Dx X) as (rs2 & c2 & x2 & E2 & Sm).
    rewrite E1 in E2. injection E2 as <- <- <-. exists rs1, c1. split; [exact E1|exact Sm].
Qed.

Theorem safe_bc D xr rp : SR.SafeRefinesOn D xr rp -> BoundaryContentOn D xr rp.
Proof. intros (Hb & Hc & _). apply bc_iff. split; assumption. Qed.

(** ** SR2-07: the model and the [ImplBi] instance under [BoundaryContentOn] *)

Section Model.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Variables (rp : RProfile) (xr : xreader).
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Hypothesis Hx : BoundaryContentOn ResponseDomain xr rp.
  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RSt := (RRStep early hostv part mr xr).

  Theorem rr_model_secure_bc u0 :
    ModelSecure rrs BObs (MR rrs rinit RSt) (fun s => bo s u0) (BSafe early hostv part prof) (DepRR u0).
  Proof.
    intros s Rs ((Bd & Sc) & Hu). apply rrreach_mr in Rs.
    exact (proj1 (int_safe_decomp early hostv part prof s) (int_safe_bc early hostv part prof Hc Hp rp xr Hx s Rs Bd Sc) u0 Hu).
  Qed.

  Theorem rr_model_xsafe_bc u0 : ModelSecure rrs XObs (MR rrs rinit RSt) (fun s => xo s u0) (XSafe early hostv part prof) (DepRR u0).
  Proof.
    intros s Rs D0.
    pose proof (rr_model_secure_bc u0 s Rs D0) as Bs.
    destruct D0 as ((Bd & Sc) & Hu). apply rrreach_mr in Rs.
    split; [split; [exact Bs|]|split].
    - destruct (pu_reach early hostv part mr Hc Hp (r_p s) (rr_pool early hostv part mr xr s Rs) Bd Sc u0 Hu)
        as (Ho & _).
      unfold OutExact. cbn [xo x_b bo v_out v_fq]. rewrite Ho, D.bs_zs. reflexivity.
    - intros j e He. cbn [xo x_b x_ids bo v_ev] in *.
      destruct (rr_queue early hostv part mr xr s u0 Rs Hu) as (Q & _).
      rewrite Q. exact (ids_exact_app _ _ _ _ He).
    - cbn [xo x_ids]. apply ids_on_nodup.
  Qed.

  Theorem bc_xsafe x : IR bst binit (BStep early hostv part mr xr) x -> DepB x -> XSafe early hostv part prof (boix x).
  Proof.
    intros Rx Dx.
    exact (ea3_transfer bst rrs XObs BEmb boix (fun s => xo s 0) (XSafe early hostv part prof) DepB (DepRR 0)
             binit (BStep early hostv part mr xr) rinit RSt
             (bi_fsim early hostv part mr xr) (bi_xobs_preserved early hostv part prof xr)
             (rr_model_xsafe_bc 0) (bi_deploy_transfer early hostv part prof xr) x Rx Dx).
  Qed.

  (** With nginx's error close: the run is simulated by a run of the same
      reader without it (ImplSR.drel_reach with [xr] for both readers). *)
  Theorem bc_xsafe_err x : IR bst binit (SR.BStepE early hostv part mr xr) x -> DepB x -> XSafe early hostv part prof (boix x).
  Proof.
    intros Rx Dx.
    assert (K : SR.XKeepSim xr xr) by (intros eof up m y rs c y' X; exists c; split; [exact X|exact (fun K => K)]).
    destruct (SR.drel_reach early hostv part mr xr xr K x Rx) as (x' & Rx' & Dr).
    apply (SR.drel_xsafe early hostv part prof x x' Dr). apply bc_xsafe; [exact Rx'|].
    destruct Dr as (Ec & _). unfold DepB in *. rewrite Ec. exact Dx.
  Qed.
End Model.

(** ** SR2-09: nginx's reader with no connection guard *)

Definition ngx_min : xreader := fun eof up m x =>
  if bytes_eqb m Grammar.s_CONNECT then Err 502 else
  match NR.srun NR.SStart x with
  | NR.SOk _ _ code _ => if (100 <=? code) && (code <? 200) then Err 502 else RI.ngx_exchange eof up m x
  | _ => RI.ngx_exchange eof up m x
  end.

Theorem min_bc rp : BoundaryContentOn ResponseDomain ngx_min rp.
Proof.
  intros eof up m x rs c x' Dx X. unfold ngx_min in X.
  destruct (bytes_eqb m Grammar.s_CONNECT) eqn:Ecn; [discriminate|].
  destruct Dx as [a ans y Ok Eu Em Ty|a cur Eu Em Fi|].
  - subst m. pose proof Ok as Ok'. unfold server_ok in Ok'. rewrite !andb_true_iff in Ok'.
    destruct Ok' as [[Hsh Hall] _].
    destruct ans as [|r0 rest]; [discriminate|].
    assert (Or : rser_ok (req_method a) r0 = true).
    { apply one_ok_rser. cbn [forallb] in Hall. apply andb_true_iff in Hall. tauto. }
    replace (concat (map rser (r0 :: rest)) ++ y) with (rser r0 ++ (concat (map rser rest) ++ y)) in X
      by (cbn [map concat]; rewrite app_assoc; reflexivity).
    rewrite (RI.srun_rser_r _ _ _ Or) in X.
    destruct (RI.rser_ok_facts _ _ Or) as (Hv & Hs & _).
    destruct ((100 <=? rsp_status r0) && (rsp_status r0 <? 200)) eqn:E1; [discriminate|].
    assert (Hst : 200 <= rsp_status r0).
    { apply andb_false_iff in E1 as [E1|E1]; [apply Nat.leb_gt in E1; lia|apply Nat.ltb_ge in E1; lia]. }
    assert (Er : rest = []).
    { destruct rest as [|r1 rest]; [reflexivity|]. exfalso. cbn [shape_ok] in Hsh.
      unfold interim in Hsh. replace (rsp_status r0 <? 200) with false in Hsh by (symmetry; apply Nat.ltb_ge; lia).
      rewrite andb_false_r in Hsh. discriminate Hsh. }
    subst rest. cbn [map concat app] in X.
    rewrite (RI.ngx_exchange_rser eof up (req_method a) r0 y Or Hst Ecn) in X.
    destruct (NR.uhandle_all NR.uix0 (rsp_fields r0)); [|discriminate]. injection X as <- <- <-.
    destruct (RI.spec_exchange_rser rp eof up (req_method a) r0 y Or Hst Ecn) as (r' & E & Sm).
    exists [r'], (if persistent 1 (rsp_fields r0) then Response.CKeep else Response.CClose).
    split; [|constructor; [exact Sm|constructor]].
    replace (concat (map rser [r0]) ++ y) with (rser r0 ++ y) by (cbn; rewrite List.app_nil_r; reflexivity). exact E.
  - exfalso. destruct cur as [|r0 cur]; cbn [map concat] in X.
    + cbn [NR.srun] in X. destruct eof; discriminate X.
    + inversion Fi as [|? ? [Hi Ho] _]; subst.
      rewrite (RI.srun_rser_r _ _ _ (one_ok_rser _ _ Ho)) in X.
      unfold interim in Hi. apply andb_true_iff in Hi as [Hi _]. rewrite Hi in X. discriminate.
  - exfalso. cbn [NR.srun] in X. destruct eof; discriminate X.
Qed.

Theorem min_xsafe early hostv part prof x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  IR bst binit (SR.BStepE early hostv part (spec_full_mr prof) ngx_min) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof. intros Hc Hp. exact (bc_xsafe_err early hostv part prof rstrict ngx_min Hc Hp (min_bc rstrict) x). Qed.

(** It reads every exchange the relaxed reader reads, the same way. *)
Lemma relaxed_min eof up m x rs c x' : SR.ngx_relaxed eof up m x = Ok (rs, c) x' -> ngx_min eof up m x = Ok (rs, c) x'.
Proof.
  unfold SR.ngx_relaxed, ngx_min. destruct (bytes_eqb m Grammar.s_CONNECT); [discriminate|]. cbv zeta.
  destruct (RI.ngx_exchange eof up m x) as [[[|r [|r1 l]] c0] rest| | |];
    [ | destruct (SR.keep_ok r) | | | | ];
    destruct (NR.srun NR.SStart x); try (destruct (_ && _)); intros H; try discriminate H; exact H.
Qed.

(** A response that asks to close: the RFC reader closes.  A reader that
    keeps the connection open meets [BoundaryContentOn] but not
    [SafeRefinesOn]. *)
Definition rC : response :=
  mkResponse (1, 1) 200 (NR.s2b "OK") [ExpectResp.fCL1; (NR.s2b "Connection", NR.s2b "close")] (NR.s2b "B") [].

Lemma okC : server_ok RI.a1 [rC] = true.
Proof. vm_compute. reflexivity. Qed.

Definition xkeep : xreader := fun eof up m x =>
  match spec_exchange rstrict eof up m x with
  | Ok (rs, _) x' => Ok (rs, Response.CKeep) x'
  | o => o
  end.

Lemma f2_refl rs : Forall2 rsp_sim rs rs.
Proof. induction rs; constructor; [apply rsp_sim_refl|assumption]. Qed.

Theorem xkeep_bc D : BoundaryContentOn D xkeep rstrict.
Proof.
  intros eof up m x rs c x' _ X. unfold xkeep in X.
  destruct (spec_exchange rstrict eof up m x) as [[rs0 c0] x0| | |] eqn:E; try discriminate.
  injection X as Er _ Ex. subst rs0 x0. exists rs, c0. split; [reflexivity|apply f2_refl].
Qed.

Theorem bc_not_safe : exists xr, BoundaryContentOn ResponseDomain xr rstrict /\ ~ SR.SafeRefinesOn ResponseDomain xr rstrict.
Proof.
  exists xkeep. split; [apply xkeep_bc|]. intros (_ & _ & Hk).
  assert (Dx : ResponseDomain false (offers_upgrade RI.a1) (req_method RI.a1) (concat (map rser [rC]) ++ []))
    by exact (RDAns _ _ _ RI.a1 [rC] [] okC eq_refl eq_refl ImplRC.btail_nil).
  assert (X : exists rs x', xkeep false (offers_upgrade RI.a1) (req_method RI.a1) (concat (map rser [rC]) ++ []) =
                            Ok (rs, Response.CKeep) x') by (do 2 eexists; vm_compute; reflexivity).
  destruct X as (rs & x' & X). destruct (Hk _ _ _ _ _ _ _ Dx X) as (rs' & c' & x'' & E & K).
  specialize (K eq_refl). revert E K. vm_compute. intros E. injection E as _ <- _. discriminate.
Qed.

(** ** SR2-01, SR2-08: sufficiency, indispensability, necessity *)

(** A reader's safety: [XSafe] on every reachable implementation state
    in its deployment. *)
Definition ReaderSafe (xr : xreader) : Prop :=
  forall early hostv part prof x, S.HostCfg hostv -> (forall b, concat (part b) = b) ->
    IR bst binit (BStep early hostv part (spec_full_mr prof) xr) x -> DepB x -> XSafe early hostv part prof (boix x).

(** A contract on readers is sufficient if every reader meeting it is
    safe; a part of a contract is indispensable if dropping it while
    keeping the rest admits an unsafe reader; it is necessary if every
    safe reader meets it.  Necessity is stronger than indispensability. *)
Definition Sufficient (P : xreader -> Prop) : Prop := forall xr, P xr -> ReaderSafe xr.

Theorem bc_sufficient rp : Sufficient (fun xr => BoundaryContentOn ResponseDomain xr rp).
Proof. intros xr H early hostv part prof x Hc Hp. exact (bc_xsafe early hostv part prof rp xr Hc Hp H x). Qed.

(** Indispensability is stated on the RR model, where the witnesses run
    (ImplSRWit): a reader keeping the other parts, run to a reachable
    state where the back end wrote only conforming answers, breaks
    [XSafe] there. *)
Definition RRUnsafe (xr : xreader) : Prop :=
  exists s, RRReach ImplRRWit.never ImplRRWit.hv ImplRRWit.pt ImplRRWit.mr xr s /\ r_bad (r_u s 0) = false /\
            ~ XSafe ImplRRWit.never ImplRRWit.hv ImplRRWit.pt strict (FvNgxBridge.ImplExact.xo s 0).

Definition Indispensable (Keep Drop : xreader -> Prop) : Prop := exists xr, Keep xr /\ ~ Drop xr /\ RRUnsafe xr.

Theorem boundary_indispensable :
  Indispensable (fun xr => forall D, SR.XContentOn D xr rstrict /\ SR.XConnOn D xr rstrict)
                (fun xr => SR.XBoundaryOn ResponseDomain xr rstrict).
Proof.
  exists ImplSRWit.xshort. split; [intros D; destruct (ImplSRWit.xshort_parts D) as (A & B & _); split; assumption|].
  split; [exact (proj2 (proj2 (ImplSRWit.xshort_parts ResponseDomain)))|].
  destruct ImplSRWit.short_unsafe as (R & B & N). exists ImplSRWit.sh15. split; [exact R|split; assumption].
Qed.

Theorem content_indispensable :
  Indispensable (fun xr => forall D, SR.XBoundaryOn D xr rstrict /\ SR.XConnOn D xr rstrict)
                (fun xr => SR.XContentOn ResponseDomain xr rstrict).
Proof.
  exists ImplSRWit.xdrop. split; [intros D; destruct (ImplSRWit.xdrop_parts D) as (A & B & _); split; assumption|].
  split; [exact (proj2 (proj2 (ImplSRWit.xdrop_parts ResponseDomain)))|].
  destruct ImplSRWit.drop_unsafe as (R & B & N). exists ImplSRWit.dr15. split; [exact R|split; assumption].
Qed.

(** SR2-08: the inputs the reader is given on a reachable state of its
    own runs.  They depend on the reader, and lie in [ResponseDomain]
    whenever the reader meets [BoundaryContentOn]; a reader may differ
    from the RFC reader outside them without any run noticing. *)
Definition ReachRead early hostv part prof (xr : xreader) (eof up : bool) (m x : bytes) : Prop :=
  exists s u k ks, RRReach early hostv part (spec_full_mr prof) xr s /\ Bound (r_p s) /\ Scope (r_p s) /\
    u < p_nu (r_p s) /\ r_bad (r_u s u) = false /\ r_pend (r_u s u) = k :: ks /\
    eof = r_fin (r_u s u) /\ up = offers_upgrade (fr hostv part (r_p s) k) /\
    m = req_method (fr hostv part (r_p s) k) /\ x = skipn (r_pos (r_u s u)) (r_in (r_u s u)).

Theorem reach_read_dom early hostv part prof rp xr eof up m x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> BoundaryContentOn ResponseDomain xr rp ->
  ReachRead early hostv part prof xr eof up m x -> ResponseDomain eof up m x.
Proof.
  intros Hc Hp Hx (s & u & k & ks & Rs & Bd & Sc & Hu & Hb & Pe & -> & -> & -> & ->).
  pose proof (ci_reach_bc early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu) as C.
  apply (ciy_dom _ _ _ _ _ _ C Hb).
  intros Lt. pose proof (ctx_head early hostv part prof xr Hc Hp s u k ks Rs Bd Sc Hu Pe Lt) as Sim.
  split; [symmetry; exact (offers_upgrade_sim _ _ Sim)|symmetry; exact (proj1 Sim)].
Qed.
