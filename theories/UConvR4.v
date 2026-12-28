(** * SD-II-VI (file UConvR4): V-C13, request-only fields in a response
      (item 2 of the v0.2 freeze list).  Approved by the user (12:01) as a
      response conversion HCC-X accepts within the standard field
      semantics of the current model, not as general RFC conformance, and
      not as endorsing credentials sent to a client; in the two-hop judge
      through [UConvR5.J21r]

    [UConvR.fwd1r] asks a gateway to keep Host, Max-Forwards and
    Proxy-Authorization in a response; RT's gateway drops them, so SD-TR
    needs [TRVerdict.Plain_names] (no response has them) to show a right
    gateway is not in conflict.  The three are request fields (RFC 9110
    7.2, 7.6.2, 11.7.2): in a response they have no meaning, and removing
    one does not change what the response says.

    V-C13 ([fwd1r3]): for those three names a response may drop the field
    (the converted response has none); any other change is still a
    conflict.  Every other name is judged as by [fwd1r].  This changes the
    conflict relation, so it is registered for the user's ruling; it is
    not a completeness fix: the only executions it moves are ones whose
    converted response lacks a field with no meaning in a response.

    - [fwd1r_r3]: [fwd1r] implies [fwd1r3] (only the three are relaxed);
    - [kept_mono]: by construction, the only new case is a name of the
      three absent from the converted response;
    - [kept_r3], [fwd_r3]: a conversion kept by [fwd1] whose converted
      response has none of the three is kept by [fwd1r3], with no
      condition on the upstream response: the downstream half of
      [Plain_names] is gone, the upstream half is not needed. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec XOne XOneView XTwo RHop4.
From FvHttp Require SFinal.
From FvHttp Require SNField RField5 UConvR TRVerdict.
Import ListNotations.

Set Default Goal Selector "!".

Definition reqonly (n : bytes) : bool := SNField.memb n TRVerdict.three.

Definition fkept_r3 (opts : list bytes) (fs fs' : list field) : Prop :=
  forall n, UConvR.e2e_r opts n = true -> (reqonly n = true /\ field_values n fs' = []) \/ SNField.FKeep n fs fs'.

Definition fwd1r3 (a b : view1) : Prop :=
  vrole a = vrole b /\ agree eq (vm a) (vm b) /\ agree SFinal.tok_u (vt a) (vt b) /\
  agree (fun f g => fkept_r3 (RField5.opts_of f) f g) (vf a) (vf b) /\ agree eq (vc a) (vc b) /\
  agree (fun f g => g = [] \/ fkept_r3 [] f g) (vtr a) (vtr b).

Lemma kept_mono opts f g : UConvR.fkept_r opts f g -> fkept_r3 opts f g.
Proof. intros K n E. right. exact (K n E). Qed.

Theorem fwd1r_r3 a b : UConvR.fwd1r a b -> fwd1r3 a b.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6). split; [exact H1|split; [exact H2|split; [exact H3|split; [|split; [exact H5|]]]]].
  - intros f g Ef Eg. exact (kept_mono _ _ _ (H4 _ _ Ef Eg)).
  - intros f g Ef Eg. destruct (H6 _ _ Ef Eg) as [E|K]; [left; exact E|right; exact (kept_mono _ _ _ K)].
Qed.

Lemma kept_r3 opts f g : (forall n, In n TRVerdict.three -> field_values n g = []) -> RField5.fkept opts f g -> fkept_r3 opts f g.
Proof.
  intros Ng K n E. destruct (reqonly n) eqn:M.
  - left. split; [reflexivity|]. apply SNField.memb_in in M. exact (Ng _ M).
  - right. apply K. unfold UConvR.e2e_r in E. unfold SNField.e2e. rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3]. rewrite E1, E2. cbn [andb].
    rewrite negb_true_iff in *. exact (TRVerdict.listed _ M E3).
Qed.

Theorem fwd_r3 a b : TRVerdict.no_three b -> fwd1 a b -> fwd1r3 a b.
Proof.
  intros Nb (H1 & H2 & H3 & H4 & H5 & H6). split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|split; [exact H5|]].
  - intros f g Ef Eg. apply kept_r3; [intros n I; exact (proj1 (Nb n I) _ Eg)|exact (H4 _ _ Ef Eg)].
  - intros f g Ef Eg. destruct (H6 _ _ Ef Eg) as [E|K]; [now left|right]. apply kept_r3; [intros n I; exact (proj2 (Nb n I) _ Eg)|exact K].
Qed.

(** ** Regressions (F310)
    A final response with [Host: a] relayed as one without: a conflict
    under [fwd1r], none under [fwd1r3].  Relayed with [Host: b]: a conflict
    under both.  Relayed unchanged: none under either. *)
Definition with_host (v : bytes) : view1 := fnview [(H2Trans.s_host, v)] [] [].
Definition no_host : view1 := fnview [] [] [].

Lemma fv_one n k v : field_values n [(k, v)] = if bytes_eqb (lower k) n then [v] else [].
Proof. unfold field_values. cbn [filter fst]. destruct (bytes_eqb (lower k) n); reflexivity. Qed.

Lemma fkeep_host_drop : ~ SNField.FKeep H2Trans.s_host [(H2Trans.s_host, [Byte.x61])] [].
Proof. vm_compute. discriminate. Qed.
Lemma fkeep_host_change : ~ SNField.FKeep H2Trans.s_host [(H2Trans.s_host, [Byte.x61])] [(H2Trans.s_host, [Byte.x62])].
Proof. vm_compute. discriminate. Qed.

Theorem r_host_dropped : ~ UConvR.fwd1r (with_host [Byte.x61]) no_host /\ fwd1r3 (with_host [Byte.x61]) no_host.
Proof.
  split.
  - intros (_ & _ & _ & H & _). apply fkeep_host_drop. exact (H _ _ eq_refl eq_refl H2Trans.s_host eq_refl).
  - split; [reflexivity|split; [intros ? ? E1 E2; vm_compute in E1, E2; congruence|split; [intros ? ? E1; discriminate E1|split; [|split; [intros ? ? E1 E2; vm_compute in E1, E2; congruence|]]]]].
    + intros f g Ef Eg n En. vm_compute in Ef, Eg. injection Ef as <-. injection Eg as <-. destruct (reqonly n) eqn:R; [left; split; reflexivity|right].
      unfold SNField.FKeep. rewrite fv_one. destruct (bytes_eqb (lower _) n) eqn:Q.
      { exfalso. apply bytes_eqb_eq in Q. subst n. vm_compute in R. discriminate R. } destruct (SNField.memb n HFField.std_lists); [split; [reflexivity|intros _; reflexivity]|reflexivity].
    + intros f g Ef Eg. injection Eg as <-. left. reflexivity.
Qed.

Theorem r_host_changed : ~ UConvR.fwd1r (with_host [Byte.x61]) (with_host [Byte.x62]) /\ ~ fwd1r3 (with_host [Byte.x61]) (with_host [Byte.x62]).
Proof.
  split.
  - intros (_ & _ & _ & H & _). apply fkeep_host_change. exact (H _ _ eq_refl eq_refl H2Trans.s_host eq_refl).
  - intros (_ & _ & _ & H & _). destruct (H _ _ eq_refl eq_refl H2Trans.s_host eq_refl) as [(_ & Z)|K]; [vm_compute in Z; discriminate Z|exact (fkeep_host_change K)].
Qed.
