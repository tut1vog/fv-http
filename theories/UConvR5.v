(** * SD-II-VI, F313 (file UConvR5): V-C13 in the two-hop judge

    The user approved V-C13 (12:01) as a response conversion that HCC-X
    accepts within the standard field semantics of the current model:
    Host, Max-Forwards and Proxy-Authorization are request fields (RFC
    9110), so a response relayed without one of them says the same.  This
    is not a claim of general RFC conformance (RFC 9110 has its own
    forwarding rules for fields a proxy does not recognise), and it does
    not endorse passing credentials to a client: confidentiality of
    credentials is a different property, not judged here.

    - [jdq3], [J21r]: [UV02U.J21u] with responses judged by
      [UConvR4.fwd1r3] instead of [UConvR.fwd1r]; nothing else changes.
    - [convr_r]: a [ConvR] under [J21r] is one under [J21u]; [conf_r]:
      every other two-hop clause is the same clause.
    - Regressions, for each of the three names ([kept_*], [dropped_*],
      [changed_*], [added_*]): an upstream response with the field relayed
      unchanged or without it is accepted; with the value changed, or a
      field added that the upstream response did not have, is a conflict.
      Only the drop moves ([dropped_*]: a conflict under [fwd1r]). *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec XOne XOneView XOneH1B XTwo RHop4.
From FvHttp Require SFinal SNField RField5 UConvR UConvR4 TRVerdict UV02T UV02U UCand2 H2Trans Proxy HFProxy HFField.
Import ListNotations.

Set Default Goal Selector "!".

Definition jdq3 {HA HB VA VB} (A : proto HA VA) (B : proto HB VB) (pa : VA -> option view1) (pb : VB -> option view1) : judge HA HB VA VB :=
  Judge A B (lift pa pb fwd1) (lift pa pb fwd1x) (lift pb pa UConvR4.fwd1r3)
        (fun v => is_continue (pa v)) (fun v => is_final (pa v)) (fun v => is_final (pb v)).

Definition J21r := jdq3 x1p UV02U.h1qu p1 v1of.

Theorem convr_r t : ConvR J21r t -> ConvR UV02U.J21u t.
Proof.
  intros (y & i & x & Iy & If & Ix & Rs & N). exists y, i, x. split; [exact Iy|split; [exact If|split; [exact Ix|split; [exact Rs|]]]].
  intros (a & b & Ea & Eb & F). apply N. exists a, b. split; [exact Ea|split; [exact Eb|exact (UConvR4.fwd1r_r3 _ _ F)]].
Qed.

Theorem conf_r t : UCand2.TConflictV J21r t <->
  HopConf UV02U.J21u t \/ ConvQ UV02U.J21u t \/ ConvR J21r t \/ Assoc UV02U.J21u t \/ Orphan UV02U.J21u t \/ DupRelay UV02U.J21u t.
Proof. reflexivity. Qed.

Theorem conf_r_u t : UCand2.TConflictV J21r t -> UCand2.TConflictV UV02U.J21u t.
Proof. intros [C|[C|[C|C]]]; [left; exact C|right; left; exact C|right; right; left; exact (convr_r _ C)|right; right; right; exact C]. Qed.

Theorem wfv_r t : UCand2.TWFV J21r t <-> UCand2.TWFV UV02U.J21u t.
Proof. reflexivity. Qed.

(** ** Regressions *)
Lemma fkeep_refl n f : SNField.FKeep n f f.
Proof. unfold SNField.FKeep. destruct (SNField.memb n HFField.std_lists); [split; [reflexivity|intros _; reflexivity]|reflexivity]. Qed.

Lemma fwd1r3_refl a : vt a = None -> UConvR4.fwd1r3 a a.
Proof.
  intros T. split; [reflexivity|split; [intros ? ? E1 E2; congruence|split; [intros ? ? E1; congruence|split; [|split; [intros ? ? E1 E2; congruence|]]]]].
  - intros f g Ef Eg. rewrite Ef in Eg. injection Eg as <-. intros n _. right. apply fkeep_refl.
  - intros f g Ef Eg. rewrite Ef in Eg. injection Eg as <-. right. intros n _. right. apply fkeep_refl.
Qed.

Definition with_f (n v : bytes) : view1 := fnview [(n, v)] [] [].
Definition none_f : view1 := fnview [] [] [].
Definition va : bytes := [Byte.x61].
Definition vb : bytes := [Byte.x62].

Section Name.
  Variable n : bytes.
  Hypothesis R : UConvR4.reqonly n = true.
  Hypothesis Ea : UConvR.e2e_r (RField5.opts_of (regular [(n, va)])) n = true.
  Hypothesis Ez : UConvR.e2e_r (RField5.opts_of (regular [])) n = true.
  Hypothesis Fa : forall f g, vf (with_f n va) = Some f -> vf none_f = Some g -> ~ SNField.FKeep n f g.
  Hypothesis Fc : forall f g, vf (with_f n va) = Some f -> vf (with_f n vb) = Some g -> ~ SNField.FKeep n f g /\ field_values n g <> [].
  Hypothesis Fn : forall f g, vf none_f = Some f -> vf (with_f n va) = Some g -> ~ SNField.FKeep n f g /\ field_values n g <> [].
  Hypothesis Sa : vf (with_f n va) = Some (regular [(n, va)]).
  Hypothesis Sz : vf none_f = Some (regular []).
  Hypothesis Sb : vf (with_f n vb) = Some (regular [(n, vb)]).
  Hypothesis Ga : field_values n (regular []) = [].
  Hypothesis Rg : regular [(n, va)] = [(n, va)].
  Hypothesis Rz : regular [] = [].
  Hypothesis Ln : lower n = n.

  Lemma K0 m : UConvR4.reqonly m = false -> SNField.FKeep m (regular [(n, va)]) (regular []).
  Proof.
    intros Rm. rewrite Rg, Rz. unfold SNField.FKeep. rewrite UConvR4.fv_one. destruct (bytes_eqb (lower n) m) eqn:Q.
    - apply bytes_eqb_eq in Q. rewrite Ln in Q. subst m. congruence.
    - destruct (SNField.memb m HFField.std_lists); [split; [reflexivity|intros _; reflexivity]|reflexivity].
  Qed.

  Theorem n_kept : UConvR4.fwd1r3 (with_f n va) (with_f n va).
  Proof. apply fwd1r3_refl. reflexivity. Qed.

  Theorem n_dropped : ~ UConvR.fwd1r (with_f n va) none_f /\ UConvR4.fwd1r3 (with_f n va) none_f.
  Proof.
    split.
    - intros (_ & _ & _ & H & _). exact (Fa _ _ Sa Sz (H _ _ Sa Sz n Ea)).
    - split; [reflexivity|split; [intros ? ? E1 E2; vm_compute in E1, E2; congruence|split; [intros ? ? E1; discriminate E1|split; [|split; [intros ? ? E1 E2; vm_compute in E1, E2; congruence|]]]]].
      + intros f g Ef Eg. rewrite Sa in Ef. rewrite Sz in Eg. injection Ef as <-. injection Eg as <-. intros m Em. destruct (UConvR4.reqonly m) eqn:Rm.
        * left. split; [reflexivity|]. first [rewrite Rz; reflexivity|reflexivity].
        * right. exact (K0 m Rm).
      + intros f g Ef Eg. vm_compute in Eg. injection Eg as <-. left. reflexivity.
  Qed.

  Theorem n_changed : ~ UConvR4.fwd1r3 (with_f n va) (with_f n vb).
  Proof.
    intros (_ & _ & _ & H & _). destruct (Fc _ _ Sa Sb) as [N Z]. destruct (H _ _ Sa Sb n Ea) as [(_ & E)|K]; [exact (Z E)|exact (N K)].
  Qed.

  Theorem n_added : ~ UConvR4.fwd1r3 none_f (with_f n va).
  Proof.
    intros (_ & _ & _ & H & _). destruct (Fn _ _ Sz Sa) as [N Z]. destruct (H _ _ Sz Sa n Ez) as [(_ & E)|K]; [exact (Z E)|exact (N K)].
  Qed.
End Name.

Ltac name_facts := first [reflexivity | (intros f g E1 E2; vm_compute in E1, E2; injection E1 as <-; injection E2 as <-; vm_compute; first [discriminate | split; [discriminate|discriminate] | intros Z; discriminate Z | split; [intros Z; discriminate Z|discriminate]])].

Local Notation host := H2Trans.s_host.
Local Notation maxf := Proxy.s_max_forwards.
Local Notation pauth := HFProxy.s_proxy_authorization.

Theorem host_cases : UConvR4.fwd1r3 (with_f host va) (with_f host va) /\
  (~ UConvR.fwd1r (with_f host va) none_f /\ UConvR4.fwd1r3 (with_f host va) none_f) /\
  ~ UConvR4.fwd1r3 (with_f host va) (with_f host vb) /\ ~ UConvR4.fwd1r3 none_f (with_f host va).
Proof. split; [apply n_kept|split; [apply n_dropped|split; [apply n_changed|apply n_added]]]; name_facts. Qed.
Theorem maxf_cases : UConvR4.fwd1r3 (with_f maxf va) (with_f maxf va) /\
  (~ UConvR.fwd1r (with_f maxf va) none_f /\ UConvR4.fwd1r3 (with_f maxf va) none_f) /\
  ~ UConvR4.fwd1r3 (with_f maxf va) (with_f maxf vb) /\ ~ UConvR4.fwd1r3 none_f (with_f maxf va).
Proof. split; [apply n_kept|split; [apply n_dropped|split; [apply n_changed|apply n_added]]]; name_facts. Qed.
Theorem pauth_cases : UConvR4.fwd1r3 (with_f pauth va) (with_f pauth va) /\
  (~ UConvR.fwd1r (with_f pauth va) none_f /\ UConvR4.fwd1r3 (with_f pauth va) none_f) /\
  ~ UConvR4.fwd1r3 (with_f pauth va) (with_f pauth vb) /\ ~ UConvR4.fwd1r3 none_f (with_f pauth va).
Proof. split; [apply n_kept|split; [apply n_dropped|split; [apply n_changed|apply n_added]]]; name_facts. Qed.
