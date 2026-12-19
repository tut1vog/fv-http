(** * ES76, ES79 (file ESObsDecWitness): where the simple tests stop

    On the toy carrier of [ESRetryWitness2] (request [1; 2; 3]):
    - ES76 ([kd_o2_incomplete]): with the reader [mr_ok] under its
      contract, a run where the back end closed its read side after two
      of three bytes, and the third was delivered after the close.  [KS
      O2] allows the retry (by [ESObsDec.kd2_ks']: the close came before
      a whole delivery), but [KD O2], which reads only the final delivery
      count, does not.  So [KD O2] is not complete; [ESObsDec.KD2] is.
    - ES79 ([amo_not_safe]): with a reader that never accepts ([mrn]),
      nothing is ever committed, so every policy, even one that allows
      every retry ([AnyPol]), is AMO-sound at every level; yet [KS O3]
      refuses a retry on a reachable history (a written attempt whose
      read side is open).  Without [ESObsDec.AccAll], the largest
      [SafeRetry]-sound policy is not the largest AMO-sound one.
    - ES76 ([kd2_needs_acc]): with the same reader, a request delivered
      whole and then closed.  It can never commit, so [KS O2] allows the
      retry, but [KD2] does not: the completeness of [KD2]
      ([ESObsDec.es_kd2_complete]) cannot drop [ESObsDec.AccAll]
      unconditionally.  Whether [AccAll] is the weakest such condition
      is left open.
    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace ESClose ESRetry ESRetryConc ESRetryWitness2 ESObs ESObsDec.
Import ListNotations.

Local Abbreviation BV := (list nat).
Local Abbreviation ZRunT := (ZRun nat BV BV nat wid Preq mr_ok fwdt).
Local Abbreviation OH lv h z := (ohist nat BV BV nat wid lv h z).
Local Abbreviation KST lv := (KS nat BV BV nat wid Preq mr_ok fwdt lv).
Local Abbreviation IdleT z := (Idle nat BV BV (za nat BV BV nat z)).
Local Abbreviation znT z := (zn nat BV BV nat z).

Ltac idle_tac := let x := fresh in let Ix := fresh in
  intros x Ix; cbn in Ix; repeat (destruct Ix as [<-|Ix]; [reflexivity|]); destruct Ix.

(** ** ES76 *)
Theorem kd_o2_incomplete : exists z h, ZRunT z h /\ IdleT z /\ 0 < znT z /\
  KST O2 (OH O2 h z) 0 /\ ~ KDP O2 (OH O2 h z) 0 /\ KDP2 (OH O2 h z) 0.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 2. zbclose R 0. zdeliver R 0 3. zend R 0.
  assert (K2 : forall z h, ZRunT z h -> KDb2 (OH O2 h z) 0 = true -> KDP2 (OH O2 h z) 0) by (intros z h _ K; apply kdb2_spec; exact K).
  eexists; eexists. split; [exact R|]. split; [idle_tac|]. split; [cbn; lia|]. split; [|split].
  - apply (kd2_ks' _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) _ _ 0 R). apply kdb2_spec. vm_compute. reflexivity.
  - intros K. apply kdb_spec in K. vm_compute in K. discriminate K.
  - apply kdb2_spec. vm_compute. reflexivity.
Qed.

(** ** ES79 *)
Definition mrn : mreader BV nat := fun _ => MRej.

Lemma mrn_faithful : faithful_tr wid wid eq Preq mrn.
Proof. split; [intros q r c E; discriminate E|intros w y q r c _ E; discriminate E]. Qed.

Lemma mrn_stable : accept_stable mrn.
Proof. intros x z q r c E. discriminate E. Qed.

Local Abbreviation ZRunN := (ZRun nat BV BV nat wid Preq mrn fwdt).

Lemma mrn_nocommit z h : ZRunN z h -> zk nat BV BV nat z = [].
Proof.
  induction 1 as [|z z' h e Zr IH St]; [reflexivity|].
  destruct St; cbn [zk] in *; try exact IH.
  exfalso. inversion H0; subst; cbn in *.
  - discriminate.
  - apply (f_equal (@length _)) in H1. rewrite length_app in H1. cbn in H1. lia.
  - apply (f_equal (@length _)) in H1. rewrite length_app in H1. cbn in H1. lia.
Qed.

Definition AnyPol : OPol := fun _ _ => True.

Theorem amo_not_safe : (forall lv, AMOSound nat BV BV nat wid Preq mrn fwdt lv AnyPol) /\
  exists z h, ZRunN z h /\ IdleT z /\ 0 < znT z /\ ~ KS nat BV BV nat wid Preq mrn fwdt O3 (OH O3 h z) 0.
Proof.
  split.
  - intros lv z h Zr _ c c' i i' q q' x x' E. rewrite (mrn_nocommit z h Zr) in E. destruct c; discriminate E.
  - pose proof (ZR0 nat BV BV nat wid Preq mrn fwdt) as R.
    zfront R 0. zfirst R. zwrite R 0. zend R 0.
    eexists; eexists. split; [exact R|]. split; [idle_tac|]. split; [cbn; lia|].
    intros K. specialize (K _ _ R eq_refl ltac:(idle_tac) ltac:(cbn; lia)). cbn in K.
    specialize (K _ (or_introl eq_refl) eq_refl). discriminate K.
Qed.

Lemma mrn_nogot z h : ZRunN z h -> forall x, In x (za nat BV BV nat z) -> s_got nat BV BV (z_s nat BV BV x) = [].
Proof.
  induction 1 as [|z z' h e Zr IH St]; [intros x []|].
  destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k i x r s' E Cu F0 Er Sw
                 |c n a k i x r k0 s' E Cu F0 Er Sa|c n a k i x e s' E B Sb Eg|c n a k i x q s' E Sr Eg
                 |c n a k i x E Cu]; cbn [za] in *; intros y Iy.
  - exact (IH y Iy).
  - apply in_app_or in Iy as [Iy|[<-|[]]]; [exact (IH y Iy)|reflexivity].
  - apply in_app_or in Iy as [Iy|[<-|[]]]; [exact (IH y Iy)|reflexivity].
  - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy)]. cbn.
    destruct (stp_write _ _ _ _ _ _ _ _ _ Sw) as (_ & G & _). rewrite G. exact (IH x (nth_error_In _ _ E)).
  - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy)]. cbn.
    destruct (stp_abort _ _ _ _ _ _ _ _ _ _ Sa) as (_ & G & _). rewrite G. exact (IH x (nth_error_In _ _ E)).
  - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy)]. cbn. rewrite Eg. exact (IH x (nth_error_In _ _ E)).
  - exfalso. inversion Sr; subst; cbn in *.
    + discriminate.
    + apply (f_equal (@length _)) in Eg. rewrite length_app in Eg. cbn in Eg. lia.
    + apply (f_equal (@length _)) in Eg. rewrite length_app in Eg. cbn in Eg. lia.
  - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy)]. exact (IH x (nth_error_In _ _ E)).
Qed.

Theorem kd2_needs_acc : exists z h, ZRunN z h /\ IdleT z /\ 0 < znT z /\
  KS nat BV BV nat wid Preq mrn fwdt O2 (OH O2 h z) 0 /\ ~ KDP2 (OH O2 h z) 0.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mrn fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zbclose R 0. zend R 0.
  match type of R with ZRun _ _ _ _ _ _ _ _ ?z ?h =>
    assert (Vc : recon (OH O2 h z) = (1, [VW 0 AFirst false (Some 3) false 3 true false])) by (vm_compute; reflexivity) end.
  eexists; eexists. split; [exact R|]. split; [idle_tac|]. split; [cbn; lia|]. split.
  - intros z' h' R' E I' L'. pose proof (es_recon nat BV BV nat wid Preq mrn fwdt O2 z' h' R') as V.
    rewrite E, Vc in V. unfold vst in V. injection V as Hn Ha.
    intros a Ia El. cbn [abs ra] in Ia. apply in_map_iff in Ia as (x & <- & Ix).
    assert (Iv : In (zview nat BV BV wid O2 x) [VW 0 AFirst false (Some 3) false 3 true false]) by (rewrite Ha; apply in_map; exact Ix).
    destruct Iv as [Ev|[]]. pose proof (f_equal v_wl Ev) as Ewl. pose proof (f_equal v_bcl Ev) as Eb. cbn in Ewl, Eb.
    unfold babs, deadb, cst. cbn [a_st a_rcl]. rewrite (mrn_nogot z' h' R' x Ix). cbn [length Nat.ltb Nat.leb].
    unfold wl in Ewl. destruct (s_fwd nat BV BV (z_s nat BV BV x)); [discriminate Ewl|]. destruct (Nat.leb _ _); rewrite <- Eb; reflexivity.
  - intros K. apply kdb2_spec in K. vm_compute in K. discriminate K.
Qed.
