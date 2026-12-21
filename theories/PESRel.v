(** * PES149: relations between the PES safety properties

    The properties live on two objects:

    - an ordered observation [h : list (X + Vw)] with a writer model [W]:
      [PESSys.GuarE], [PESSys.CausalE], [PESSys.AttrE];
    - a two-sided execution [j :: t] ([PESJoint.JExec]):
      [PESJoint.Attr] on its last state, [PESState.SDSafeSt] on its trace.

    The two are linked by [PESSys.pes113]: the ordered observations of
    [JSys W B] are exactly the [oseq (ohist (j :: t))] of the two-sided
    executions.  This file proves the implications that hold across that
    link without any contract, and gives machine counterexamples for the
    implications that fail between the observation properties.

    - [rel_sd_attr]: on a two-sided execution, [SDSafeSt] implies [Attr].
    - [rel_attr_guar], [rel_sd_guar]: on a two-sided execution, [Attr]
      (hence [SDSafeSt]) implies [GuarE] of its ordered observation.
    - [rel_guar_not_causal], [rel_causal_not_guar], [rel_attr_not_guar],
      [rel_attr_not_causal], [rel_causal_not_attr]: counterexamples over
      ordered observations and writer models ([PESSys.pes117_nondet] is
      the one for [GuarE] to [AttrE]).  They are not observations of a
      [JSys] under [SysC]: there [GuarE] and [CausalE] both hold
      ([PESSys.jsys_safe]), and [AttrE] under [WDet].

    No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec CompSpec CompTrace ReqFwd ImplContract INVCore P3Core P3Embed P3Ord.
From FvHttp Require Import PESState PESJoint PESJointInstance PESObs PESSys.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

(** Pointwise agreement on every index of [l] gives a prefix. *)
Lemma prefix_nth_all {A} (l m : list A) :
  (forall n v, nth_error l n = Some v -> nth_error m n = Some v) -> prefix_by eq l m.
Proof.
  revert m. induction l as [|a l IH]; intros m H.
  - exists 0. split; [lia|constructor].
  - destruct m as [|b m]; [specialize (H 0 a eq_refl); discriminate|].
    pose proof (H 0 a eq_refl) as E0. cbn in E0. injection E0 as <-.
    destruct (IH m (fun n v E => H (S n) v E)) as (k & Lk & F).
    exists (S k). split; [cbn; lia|]. cbn. constructor; [reflexivity|exact F].
Qed.

Section Rel.
  Context {X : Type}.
  Variables (W : @SP X qwrite) (B : HP3).

  (** [SDSafeSt] contains the view prefix that [attr_of] needs. *)
  Theorem rel_sd_attr j t hh : JExec W B (j :: t) -> SDSafeSt (j_es W B j) hh -> Attr W B j.
  Proof. intros Xe S. exact (attr_of W B j t Xe (proj1 S)). Qed.

  Theorem rel_attr_guar j t : JExec W B (j :: t) -> Attr W B j -> GuarE W (oseq (ohist W B (j :: t))).
  Proof.
    intros Xe A. apply (proj1 (pes114_guar W _)). unfold Guar.
    destruct (pes54 W B _ Xe j t eq_refl) as (I1 & C1 & _). rewrite I1, C1.
    exists (j_outs W B j). split; [exact (pes44_sobs W B j t Xe)|].
    apply prefix_nth_all. intros n v E.
    destruct (A n v E) as (w0 & s & x & w & s' & _ & _ & _ & _ & Eo & _ & Ev).
    rewrite nth_error_map, Eo. cbn. rewrite Ev. reflexivity.
  Qed.

  Corollary rel_sd_guar j t hh : JExec W B (j :: t) -> SDSafeSt (j_es W B j) hh ->
    GuarE W (oseq (ohist W B (j :: t))).
  Proof. intros Xe S. exact (rel_attr_guar j t Xe (rel_sd_attr j t hh Xe S)). Qed.
End Rel.

(** ** Counterexamples over ordered observations *)

Theorem rel_guar_not_causal :
  GuarE wnd [inr (qw_view w_ok); inl tt] /\ ~ CausalE [@inr unit Vw (qw_view w_ok); inl tt].
Proof.
  split.
  - apply (pes114_guar_vobs wnd [inl tt; inr (qw_view w_ok)]); [reflexivity|reflexivity|exact (proj1 pes117_nondet)].
  - exact (proj1 (proj2 (pes114_causal_order tt (qw_view w_ok)))).
Qed.

Theorem rel_causal_not_guar : CausalE (@nil (unit + Vw)) /\ ~ GuarE wnone [].
Proof.
  split; [intros k; rewrite firstn_nil; cbn; lia|].
  exact (proj2 (proj2 pes115_writer_needed)).
Qed.

Lemma attr_wnone h : AttrE wnone h.
Proof. intros os (s & [] & _). Qed.

Theorem rel_attr_not_guar : AttrE wnone [] /\ ~ GuarE wnone [].
Proof. split; [exact (attr_wnone [])|exact (proj2 (proj2 pes115_writer_needed))]. Qed.

Theorem rel_attr_not_causal v : AttrE wnone [inr v; inl tt] /\ ~ CausalE [@inr unit Vw v; inl tt].
Proof. split; [exact (attr_wnone _)|exact (proj1 (proj2 (pes114_causal_order tt v)))]. Qed.

Theorem rel_causal_not_attr :
  CausalE [@inl unit Vw tt; inr (qw_view w_ok)] /\ ~ AttrE wnd [inl tt; inr (qw_view w_ok)].
Proof. split; [exact (proj1 (pes114_causal_order tt (qw_view w_ok)))|exact (proj2 pes117_nondet)]. Qed.
