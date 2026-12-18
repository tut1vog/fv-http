(** * SR08: which parts of the reader contract [XSafe] needs

    Runs of [ImplRR] on the RR09 clients and back end (ImplRRWit): client
    0 sends a POST, the back end answers it with a 100 and a 200, and
    nginx reads that answer with a reader that breaks one part of the
    contract and keeps the others.

    - Boundary: [xshort] reads the RFC reader's responses and connection
      state, but stops one byte early.  [XSafe] fails at the read.
    - Content: [xdrop] reads the RFC reader's exchange and boundary and
      connection state, but drops the interim responses (as nginx drops
      a 103).  [XSafe] fails at the read.

    The connection state is the third part; SR07 (ImplSR.safe_xsafe)
    shows [XSafe] needs it only in one direction.  Whether that direction
    is needed is open: no witness here. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require ChainRun ClosePolicy ExpectResp.
From FvNgxBridge Require ImplPool ImplRR ImplEA3 ImplExact ImplRRWit ImplSR.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplEA3 FvNgxBridge.ImplExact FvNgxBridge.ImplRRWit.

Module SR := FvNgxBridge.ImplSR.

(** One byte short of the RFC reader's boundary. *)
Definition xshort : xreader := fun eof up m x =>
  match spec_exchange rstrict eof up m x with
  | Ok (rs, c) x' => Ok (rs, c) (skipn (length x - length x' - 1) x)
  | o => o
  end.

(** The RFC reader's exchange without its interim responses. *)
Definition xdrop : xreader := fun eof up m x =>
  match spec_exchange rstrict eof up m x with
  | Ok (rs, c) x' => Ok (filter (fun r => negb (interim (rsp_status r))) rs, c) x'
  | o => o
  end.

Lemma f2_refl rs : Forall2 rsp_sim rs rs.
Proof. induction rs; constructor; [apply rsp_sim_refl|assumption]. Qed.

(** The answer to the POST: a 100 then a 200, in [ResponseDomain]. *)
Abbreviation a0 := (got t12 0 0).
Definition x0 : bytes := concat (map rser [r100; rA]) ++ [].

Lemma dom0 eof : ResponseDomain eof (offers_upgrade a0) (req_method a0) x0.
Proof. exact (RDAns _ _ _ a0 [r100; rA] [] ok0 eq_refl eq_refl FvNgxBridge.ImplRC.btail_nil). Qed.

Theorem xshort_parts D : SR.XContentOn D xshort rstrict /\ SR.XConnOn D xshort rstrict /\
  ~ SR.XBoundaryOn ResponseDomain xshort rstrict.
Proof.
  split; [|split].
  - intros eof up m x rs c x' _ X. unfold xshort in X.
    destruct (spec_exchange rstrict eof up m x) as [[rs0 c0] x1| | |] eqn:E; try discriminate. injection X as Er Ec _. subst rs0 c0.
    exists rs, c, x1. split; [reflexivity|apply f2_refl].
  - intros eof up m x rs c x' _ X. unfold xshort in X.
    destruct (spec_exchange rstrict eof up m x) as [[rs0 c0] x1| | |] eqn:E; try discriminate. injection X as Er Ec _. subst rs0 c0.
    exists rs, x1. reflexivity.
  - intros H.
    assert (X : exists rs c x', xshort false (offers_upgrade a0) (req_method a0) x0 = Ok (rs, c) x') by (do 3 eexists; vm_compute; reflexivity).
    destruct X as (rs & c & x' & X). destruct (H _ _ _ _ _ _ _ (dom0 false) X) as (rs' & c' & E).
    revert X E. vm_compute. intros X E. injection X as _ _ <-. discriminate E.
Qed.

Theorem xdrop_parts D : SR.XBoundaryOn D xdrop rstrict /\ SR.XConnOn D xdrop rstrict /\
  ~ SR.XContentOn ResponseDomain xdrop rstrict.
Proof.
  split; [|split].
  - intros eof up m x rs c x' _ X. unfold xdrop in X.
    destruct (spec_exchange rstrict eof up m x) as [[rs0 c0] x1| | |] eqn:E; try discriminate. injection X as _ Ec Ex. subst c x'.
    do 2 eexists; reflexivity.
  - intros eof up m x rs c x' _ X. unfold xdrop in X.
    destruct (spec_exchange rstrict eof up m x) as [[rs0 c0] x1| | |] eqn:E; try discriminate. injection X as _ Ec Ex. subst c x'.
    do 2 eexists; reflexivity.
  - intros H.
    assert (X : exists rs c x', xdrop false (offers_upgrade a0) (req_method a0) x0 = Ok (rs, c) x') by (do 3 eexists; vm_compute; reflexivity).
    destruct X as (rs & c & x' & X). destruct (H _ _ _ _ _ _ _ (dom0 false) X) as (rs' & c' & x'' & E & Sm).
    apply Forall2_length in Sm. revert X E Sm. vm_compute. intros X E Sm. injection X as <- _ _. injection E as <- _ _.
    discriminate Sm.
Qed.

(** ** The runs *)

Lemma reach14 xr : RRReach never hv pt mr xr w14.
Proof.
  pose proof (reach12 xr) as R12.
  assert (R13 : RRReach never hv pt mr xr w13) by (apply ansi_rr; [exact R12|side..]).
  apply ansf_rr; [exact R13|side..].
Qed.

Definition sh15 := rd xshort w14 0 0 0.
Definition dr15 := rd xdrop w14 0 0 0.

Lemma reach_sh15 : RRReach never hv pt mr xshort sh15.
Proof. apply rd_rr; [exact (reach14 xshort)|side..]. Qed.

Lemma reach_dr15 : RRReach never hv pt mr xdrop dr15.
Proof. apply rd_rr; [exact (reach14 xdrop)|side..]. Qed.

Ltac one_event s :=
  let e := fresh "e" in let Ev := fresh "Ev" in
  assert (Ex : exists e, v_ev (x_b (FvNgxBridge.ImplExact.xo s 0)) = [e]) by (eexists; vm_compute; reflexivity);
  destruct Ex as (e & Ev).

Theorem short_unsafe :
  RRReach never hv pt mr xshort sh15 /\ r_bad (r_u sh15 0) = false /\
  ~ XSafe never hv pt strict (FvNgxBridge.ImplExact.xo sh15 0).
Proof.
  split; [exact reach_sh15|]. split; [vm_compute; reflexivity|].
  intros (((es & _ & Hresp) & _) & _ & _).
  destruct (Hresp ltac:(vm_compute; reflexivity)) as (_ & He).
  one_event sh15.
  destruct (He e ltac:(rewrite Ev; left; reflexivity))
    as (j & q & w & rq & a & ans & E1 & _ & _ & _ & _ & _ & _ & _ & E9 & E10 & _ & _).
  rewrite Ev in E1. destruct j as [|[|j]]; try discriminate E1.
  revert Ev E9 E10. vm_compute. intros Ev E9 E10. injection Ev as <-. injection E9 as <-. discriminate E10.
Qed.

Theorem drop_unsafe :
  RRReach never hv pt mr xdrop dr15 /\ r_bad (r_u dr15 0) = false /\
  ~ XSafe never hv pt strict (FvNgxBridge.ImplExact.xo dr15 0).
Proof.
  split; [exact reach_dr15|]. split; [vm_compute; reflexivity|].
  intros (((es & _ & Hresp) & _) & _ & _).
  destruct (Hresp ltac:(vm_compute; reflexivity)) as (_ & He).
  one_event dr15.
  destruct (He e ltac:(rewrite Ev; left; reflexivity))
    as (j & q & w & rq & a & ans & E1 & _ & _ & _ & _ & _ & _ & _ & E9 & _ & _ & E12).
  rewrite Ev in E1. destruct j as [|[|j]]; try discriminate E1.
  apply Forall2_length in E12. revert Ev E9 E12. vm_compute. intros Ev E9 E12. injection Ev as <-. injection E9 as <-.
  discriminate E12.
Qed.
