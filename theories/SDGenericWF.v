(** * SD65: well-formedness layers beneath [SDGeneric.StructIntegrity]

    [StructIntegrity] is unchanged.  This file states, separately, what a
    carrier instance owes (SD-R26) and the three uniqueness notions that
    [WellAnchored] alone does not give (SD-R27):

    - carrier well-formedness [CarrierWF]: writer and reader footprints
      are nonempty, distinct writer messages have disjoint footprints.
      [AnchorInFootW]/[AnchorInFootR] are listed but not required: a
      protocol may use a logical anchor (an HTTP/2 stream id) that is no
      unit of any payload;
    - identity: [UniqueEventId] (distinct writer messages have distinct
      ids), [UniqueAnchor] (= [WellAnchored]), [UniqueOccurrence] (no
      writer message listed twice); each is independent of the other
      two ([anchor_occ_not_id], [id_occ_not_anchor], [id_anchor_not_occ]);
      [owner_unique_disjoint]: with disjoint writer footprints a
      nonempty reader message has one owner even without unique anchors;
    - SD-R28: [complete_not_si] (the missing direction);
      [h1_si_formula_incr]: the H1 instance equals the K3 formula as soon
      as the writer ends increase, with no condition on the reader, so
      [SDGenericH1.h1_offdomain] (whose writer ends [5; 3] decrease)
      shows that the writer's well-formedness is needed, not [DWF];
    - [h1_wf]: the H1 instance meets every obligation above under
      [UWF] and [DWF].

    Projection adequacy (that the footprints describe the execution) is
    per instance: for HTTP/1.1 it is [SDSpec.exec_smuggling_free]'s
    premises; for HTTP/2 see [SDGenericH2]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDCorrespondence SDSyntax SDGeneric SDGenericH1.
Import ListNotations.

Section WF.
  Variable U : Type.

  Definition NonEmptyW (W : list (wmsg U)) : Prop := forall w, In w W -> exists u, w_foot U w u.
  Definition NonEmptyR (M : list (rmsg U)) : Prop := forall m, In m M -> exists u, r_foot U m u.
  Definition DisjointW (W : list (wmsg U)) : Prop :=
    forall w w' u, In w W -> In w' W -> w_foot U w u -> w_foot U w' u -> w = w'.
  Definition AnchorInFootW (W : list (wmsg U)) : Prop := forall w, In w W -> w_foot U w (w_anchor U w).
  Definition AnchorInFootR (M : list (rmsg U)) : Prop := forall m, In m M -> r_foot U m (r_anchor U m).

  Definition CarrierWF (W : list (wmsg U)) (M : list (rmsg U)) : Prop :=
    NonEmptyW W /\ DisjointW W /\ NonEmptyR M.

  Definition UniqueEventId (W : list (wmsg U)) : Prop :=
    forall w w', In w W -> In w' W -> w_id U w = w_id U w' -> w = w'.
  Definition UniqueAnchor (W : list (wmsg U)) : Prop := WellAnchored U W.
  Definition UniqueOccurrence (W : list (wmsg U)) : Prop := NoDup W.

  Theorem owner_unique_disjoint W m w w' : DisjointW W -> In w W -> In w' W ->
    (exists u, r_foot U m u) -> Owns m w -> Owns m w' -> w = w'.
  Proof. intros D I I' (u & Hu) [_ F] [_ F']. exact (D w w' u I I' (F u Hu) (F' u Hu)). Qed.
End WF.

Arguments NonEmptyW {U}. Arguments NonEmptyR {U}. Arguments DisjointW {U}.
Arguments AnchorInFootW {U}. Arguments AnchorInFootR {U}. Arguments CarrierWF {U}.
Arguments UniqueEventId {U}. Arguments UniqueAnchor {U}. Arguments UniqueOccurrence {U}.

(** ** The three identities are independent *)
Definition fz (u : nat) : Prop := u = 0.

Theorem anchor_occ_not_id :
  UniqueAnchor [WM 0 0 fz; WM 0 1 fz] /\ UniqueOccurrence [WM 0 0 fz; WM 0 1 fz] /\
  ~ UniqueEventId [WM 0 0 fz; WM 0 1 fz].
Proof.
  split; [|split].
  - intros w w' [<-|[<-|[]]] [<-|[<-|[]]] E; cbn in E; congruence.
  - constructor; [intros [E|[]]; discriminate E|constructor; [intros []|constructor]].
  - intros H. specialize (H _ _ (or_introl eq_refl) (or_intror (or_introl eq_refl)) eq_refl). discriminate H.
Qed.

Theorem id_occ_not_anchor :
  UniqueEventId [WM 0 0 fz; WM 1 0 fz] /\ UniqueOccurrence [WM 0 0 fz; WM 1 0 fz] /\
  ~ UniqueAnchor [WM 0 0 fz; WM 1 0 fz].
Proof.
  split; [|split].
  - intros w w' [<-|[<-|[]]] [<-|[<-|[]]] E; cbn in E; congruence.
  - constructor; [intros [E|[]]; discriminate E|constructor; [intros []|constructor]].
  - intros H. specialize (H _ _ (or_introl eq_refl) (or_intror (or_introl eq_refl)) eq_refl). discriminate H.
Qed.

Theorem id_anchor_not_occ :
  UniqueEventId [WM 0 0 fz; WM 0 0 fz] /\ UniqueAnchor [WM 0 0 fz; WM 0 0 fz] /\
  ~ UniqueOccurrence [WM 0 0 fz; WM 0 0 fz].
Proof.
  split; [|split].
  - intros w w' [<-|[<-|[]]] [<-|[<-|[]]] _; reflexivity.
  - intros w w' [<-|[<-|[]]] [<-|[<-|[]]] _; reflexivity.
  - intros H. inversion H as [|? ? N _]. apply N. left. reflexivity.
Qed.

(** ** SD-R28 *)
Theorem complete_not_si : Complete [w0] [RM 0 (iv 0 5); RM 3 (iv 3 5)] /\
  ~ StructIntegrity [w0] [RM 0 (iv 0 5); RM 3 (iv 3 5)].
Proof.
  split.
  - intros w [<-|[]]. exists (RM 0 (iv 0 5)). split; [left; reflexivity|apply owns_refl].
  - intros H. destruct (H _ (or_intror (or_introl eq_refl))) as (w & [<-|[]] & E & _). discriminate E.
Qed.

Theorem h1_si_formula_incr cs ce me : Incr cs ->
  StructIntegrity (h1_w cs) (h1_r ce me) <-> K3Formula cs ce me.
Proof.
  intros Inc. unfold StructIntegrity, h1_w, h1_r. split.
  - intros H j Lj.
    destruct (H (RM (ms ce j) (iv (ms ce j) (nth j me 0)))) as (w & Iw & E & F).
    { apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia. }
    apply in_map_iff in Iw as (i & <- & Ii). apply in_seq in Ii. cbn in E, F.
    exists i. split; [lia|]. split; [exact E|].
    destruct (Nat.lt_ge_cases (ms ce j) (nth j me 0)) as [Lt|Ge].
    + destruct (F (pred (nth j me 0))) as [_ L]; unfold iv; lia.
    + pose proof (Inc i ltac:(lia)). lia.
  - intros H m Hm. apply in_map_iff in Hm as (j & <- & Ij). apply in_seq in Ij.
    destruct (H j ltac:(lia)) as (i & Li & E & L).
    exists (WM i (prev cs i) (iv (prev cs i) (nth i cs 0))). split.
    + apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
    + split; [exact E|]. cbn. unfold iv. intros u Hu. lia.
Qed.

(** ** The H1 instance meets the obligations *)
Lemma in_h1_w cs w : In w (h1_w cs) -> exists i, i < length cs /\ w = WM i (prev cs i) (iv (prev cs i) (nth i cs 0)).
Proof. unfold h1_w. intros H. apply in_map_iff in H as (i & <- & I). apply in_seq in I. exists i. split; [lia|reflexivity]. Qed.

Theorem h1_wf cs hs ce me gs : UWF cs hs -> DWF ce me gs ->
  CarrierWF (h1_w cs) (h1_r ce me) /\ AnchorInFootW (h1_w cs) /\ AnchorInFootR (h1_r ce me) /\
  UniqueEventId (h1_w cs) /\ UniqueAnchor (h1_w cs) /\ UniqueOccurrence (h1_w cs).
Proof.
  intros [Inc _] (_ & _ & D).
  assert (Rn : forall m, In m (h1_r ce me) -> r_foot nat m (r_anchor nat m)).
  { intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij). apply in_seq in Ij.
    destruct (D j ltac:(lia)) as (A & B & _). cbn. unfold iv. lia. }
  split; [split; [|split]|split; [|split; [exact Rn|split; [|split]]]].
  - intros w Hw. apply in_h1_w in Hw as (i & Li & ->). exists (prev cs i). cbn. unfold iv. pose proof (Inc i Li). lia.
  - intros w w' u Hw Hw' F F'. apply in_h1_w in Hw as (i & Li & ->). apply in_h1_w in Hw' as (i' & Li' & ->).
    cbn in F, F'. unfold iv in F, F'.
    destruct (Nat.lt_trichotomy i i') as [Lt|[<-|Gt]]; [|reflexivity|].
    + pose proof (incr_mono cs Inc i i' Lt Li'). lia.
    + pose proof (incr_mono cs Inc i' i Gt Li). lia.
  - intros m Hm. exists (r_anchor nat m). exact (Rn m Hm).
  - intros w Hw. apply in_h1_w in Hw as (i & Li & ->). cbn. unfold iv. pose proof (Inc i Li). lia.
  - intros w w' Hw Hw' E. apply in_h1_w in Hw as (i & Li & ->). apply in_h1_w in Hw' as (i' & Li' & ->).
    cbn in E. subst. reflexivity.
  - intros w w' Hw Hw' E. apply in_h1_w in Hw as (i & Li & ->). apply in_h1_w in Hw' as (i' & Li' & ->).
    cbn in E. rewrite (prev_inj cs i i' Inc Li Li' E). reflexivity.
  - apply (NoDup_map_inv (w_id nat)). unfold h1_w. rewrite map_map. cbn. rewrite map_id. apply seq_NoDup.
Qed.
