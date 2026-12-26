(** Detect the mandatory Host and body-length failures for the
    particular header grammar that was used. No classical oracle. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Exec Sound Complete Mono Dead
  SpRun Response HFContext HFOctets HFServerRead HFSeq HFProxy HFRequestFields HFGiven HFH1Detail HFIngress
  HFIngressRun HFIngressDecision HFIngressDecisionRun HFIngressReview.
Import ListNotations.

Definition good xs :=
  exists n, xs <> [] /\ Forall (matches content_length) xs /\
    Forall (fun e => decimal_value e = n) xs.
Definition numbers (xs : list bytes) :=
  match xs with
  | [] => false
  | a::_ => forallb (fun b => matchb content_length b &&
                             (decimal_value b =? decimal_value a)) xs
  end.
Lemma numbers_ok xs : numbers xs = true <-> good xs.
Proof.
  destruct xs as [|a xs]; [split; [discriminate|intros (?&N&_); contradiction]|].
  unfold numbers. rewrite forallb_forall. split.
  - intros H. exists (decimal_value a). split; [discriminate|].
    split; apply Forall_forall; intros b I; specialize (H b I);
    apply andb_true_iff in H as [M E]; [now apply matchb_spec|now apply Nat.eqb_eq].
  - intros (n&N&M&E) b I. apply andb_true_iff. split.
    + apply matchb_spec. now apply (proj1 (Forall_forall _ _) M).
    + apply Nat.eqb_eq. rewrite (proj1 (Forall_forall _ _) E b I).
      symmetry. apply (proj1 (Forall_forall _ _) E a). now left.
Qed.

Lemma same_good xs ys : map sq xs = map sq ys -> good xs -> good ys.
Proof.
  intros W (n&N&M&E).
  assert (F : ys = xs).
  { apply (map_sq_nosp xs); [exact W|]. eapply Forall_impl; [|exact M].
    intros u H. apply nsp_not_In. exact (alpha_ok_sound nsp content_length u nsp_content_length H). }
  subst ys. exists n. auto.
Qed.

Lemma same_fault n fs gs :
  fs_sim fs gs -> (bad_header n fs <-> bad_header n gs).
Proof.
  intros R. unfold bad_header,bad_frame,TeNotFinal,InvalidCL.
  rewrite (host_ok_sim _ _ _ R), (te_sim _ _ R), (none_sim _ _ _ R),
    (none_sim s_content_length _ _ R).
  pose proof (cl_elems_sim _ _ R) as E.
  pose proof (same_good _ _ E) as A. pose proof (same_good _ _ (eq_sym E)) as B.
  unfold good in A,B. tauto.
Qed.

Definition fault n fs :=
  let te := field_values s_transfer_encoding fs in
  let cl := field_values s_content_length fs in
  negb (host_ok n fs) ||
    if is_nil_list te then negb (is_nil_list cl) && negb (numbers (cl_elems cl))
    else negb (bytes_eqb (last (map coding_name (list_elems te)) []) s_chunked).

Lemma nil_test {A} (xs : list A) : is_nil_list xs = true <-> xs = [].
Proof. destruct xs; intuition discriminate. Qed.
Lemma fault_ok n fs : fault n fs = true <-> bad_header n fs.
Proof.
  unfold fault, bad_header, bad_frame, TeNotFinal, InvalidCL.
  rewrite orb_true_iff, negb_true_iff. destruct (is_nil_list (field_values s_transfer_encoding fs)) eqn:T.
  - apply nil_test in T. rewrite andb_true_iff, !negb_true_iff,
      <- !not_true_iff_false, nil_test, numbers_ok. unfold good. tauto.
  - apply not_true_iff_false in T. rewrite nil_test in T.
    rewrite negb_true_iff, <- (not_true_iff_false (bytes_eqb _ _)), bytes_eqb_eq. tauto.
Qed.

Definition detect p x :=
  match head_loop p (S (length x)) x with
  | Ok ((_,_,(1,n)),fs) _ => fault n fs
  | _ => false
  end.
Theorem detects p x : detect p x = true <-> recognized_bad p x.
Proof.
  unfold detect. split.
  - destruct (head_loop p _ x) as [[[[m t] [v n]] fs] d| | |] eqn:E; try discriminate.
    destruct v as [|[|v]]; try discriminate.
    intros F. exists m,t,n,fs,d. split; [eapply head_loop_sound; exact E|now apply fault_ok].
  - intros (m&t&n&fs&d&H&B).
    destruct (head_loop_complete _ _ _ _ _ H (S (length x)) ltac:(lia)) as (gs&E&R).
    rewrite E. apply fault_ok. now apply (same_fault _ _ _ R).
Qed.

Theorem total p declines lim lv e x :
  exists v, checked p declines lim lv e x v.
Proof.
  apply checked_progress. rewrite <- detects. destruct (detect p x); intuition discriminate.
Qed.

(** At the cursor there is no need to reject a successful read twice.
    This equivalence is also used by the log replay. *)
Theorem read declines lim lv e x q r c :
  checked lenient_req declines lim lv e x (SRead q r c) <->
  FramedRequest lenient_req x q r c.
Proof.
  split.
  - intro H. inversion H; subst. match goal with D : decision _ _ _ _ _ |- _ =>
      inversion D; assumption end.
  - intro F. apply Other; [apply valid_excludes_bad; eapply complete_head; eauto|now apply Read].
Qed.

Theorem recognized p declines lim lv e x v :
  detect p x = true -> checked p declines lim lv e x v ->
  v = SRefuse (Some 400).
Proof. rewrite detects. apply priority. Qed.

Theorem fault_decision p declines lim lv e x :
  detect p x = true -> disposition p declines lim lv e x (SRefuse (Some 400)) Ended.
Proof. rewrite detects. intros H. split; [apply Required; auto|auto]. Qed.

Theorem waiting_header declines lim lv e x :
  decision lim lv e x SWait -> checked lenient_req declines lim lv e x SWait.
Proof.
  intro D. apply Other; [|exact D].
  inversion D as [| |E [_ [V _]]| |]; subst.
  intros B. refine (valid_excludes_bad _ (V _) B).
  destruct B as (m&t&n&fs&d&H&_). exact (Head_ended _ _ _ _ _ H).
Qed.

(** First action on a newly recognized head. In particular, NeedMore
    in the byte reader does not authorize silence at this point.
    Later actions are governed by the actual response history. *)
Inductive action :=
| Verdict (v : sverdict) (m : mode)
| Respond (q : request) (a : act).

Section Receiver.
Variable declines : nat -> Prop.
Variable lim : limits.
Variable lv : level.
Variable who : option proxy.
Variable old : bool.
Variable by_head : request -> resp -> Prop.

Definition first_action e x a :=
  match a with
  | Verdict v m =>
      disposition lenient_req declines lim lv e x v m /\
      (v = SWait -> silent_wait lim lv x)
  | Respond q a =>
      e = EOpen /\ due x q /\ immediate lv who old by_head x q a
  end.
Theorem mandatory e x a :
  detect lenient_req x = true -> first_action e x a ->
  exists m, a = Verdict (SRefuse (Some 400)) m.
Proof.
  intros B. destruct a as [v m|q a]; cbn [first_action].
  - intros [[C _] _]. rewrite (recognized _ _ _ _ _ _ _ B C). eauto.
  - intros [_ [(d&H&_) _]]. exfalso. apply detects in B.
    destruct q as [k u [v n] fs body tr]. unfold header in H.
    cbn in H. destruct H as [G [-> [T [O [K [f F]]]]]].
    refine (valid_excludes_bad _ _ B). exists k,u,n,fs,d,f. auto 10.
Qed.
Theorem no_delay x q m : due x q -> ~ first_action EOpen x (Verdict SWait m).
Proof. intros O [_ W]. exact (cannot_delay _ _ _ _ O (W eq_refl)). Qed.
End Receiver.
