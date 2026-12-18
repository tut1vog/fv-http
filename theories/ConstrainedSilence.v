(** * Non-identifiability inside the structured implementation space (BH06).

    BG03 builds its pairs from [plus_one z] and [minus_one z], which change
    one input and so break prefix stability: they live in the unrestricted
    parser space.  Here both members of every pair satisfy all the
    structural constraints the inference uses together:
    [Structured I] = [WellFormedPlus I] (suffix, progress, stability,
    consumed-prefix sufficiency) and [SemanticCloseCoverage I lenient] and
    [PointwiseRep I] (every accepted output is the output of some profile
    on the same input).  [structured_iff]: the middle conjunct follows
    from the last.

    - [umsg n]: a complete request with an http target carrying userinfo
      ([userinfo_ok], one of the 24 fields) and [n] extra field lines,
      written by H1Ser.v's [ser].  [umsg_lenient]:
      [lenient] reads it whole (nothing left); [umsg_strict]: [strict]
      does not accept it; [umsg_length]: it is longer than [n].
    - [up u], for such a [u]: [lenient] on inputs that start with [u],
      [ONeedMore] on proper prefixes of [u], [strict] elsewhere;
      [up_structured]; [up_agree]: it accepts exactly what [strict] accepts
      on every input that does not start with [u]; [up_not_upper].
    - [down u]: [OReject 400] on inputs that start with [u], [lenient]
      elsewhere; [down_structured], [down_agree], [down_not_lower].
    - [upper_rep_structured_finite_silent],
      [lower_rep_structured_finite_silent]: for every finite set of
      inputs, and [upper_rep_structured_adaptive_silent],
      [lower_rep_structured_adaptive_silent]: for every adaptive strategy
      and number of queries, two structured implementations give the same
      observations while one is upper (lower) represented and the other is
      not.  So the BG03 results do not depend on leaving the structured
      space: no finite observation budget fixed in advance decides upper
      or lower representation over it either. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Main Mono SpRun Complete H1Infer H1Ser Candidates
  ObsEquiv InferenceValidation InferResult Coverage ProfileEquiv CloseCoverage ParserSpace PrefixSufficient CoverDecomp BehaviourOrder
  Approximation BestApprox AcceptFilter.
Import ListNotations.

Definition Structured (I : parser) : Prop :=
  WellFormedPlus I /\ SemanticCloseCoverage I lenient /\ PointwiseRep I.

Lemma spec_structured q : Structured (spec q).
Proof.
  split; [apply spec_wellformed_plus|split].
  - apply (proj1 (proj2 (proj2 (profile_cover_iff q lenient)))).
    intros x. apply (facc_mono q lenient x (profile_le_lenient q)).
  - intros x r rest c E. exists q. exact E.
Qed.

(** [SemanticCloseCoverage I lenient] follows from [PointwiseRep I]
    ([CoverDecomp.pointwise_close_lenient]): the constraints are really
    [WellFormedPlus] and [PointwiseRep]. *)
Theorem structured_iff I : Structured I <-> WellFormedPlus I /\ PointwiseRep I.
Proof.
  split; [intros (W & _ & P); split; assumption|].
  intros (W & P). split; [exact W|split; [apply pointwise_close_lenient, P|exact P]].
Qed.

(** ** Prefixes *)

Definition pre (u x : bytes) : bool := bytes_eqb u (firstn (length u) x).

Lemma pre_spec u x : pre u x = true <-> exists d, x = u ++ d.
Proof.
  unfold pre. rewrite bytes_eqb_eq. split.
  - intros E. exists (skipn (length u) x). rewrite E at 1. symmetry. apply firstn_skipn.
  - intros (d & ->). rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
Qed.

Lemma pre_app u d : pre u (u ++ d) = true.
Proof. apply pre_spec. eauto. Qed.

Lemma pre_len u x : pre u x = true -> length u <= length x.
Proof. intros H. apply pre_spec in H as (d & ->). rewrite length_app. lia. Qed.

(** Two prefixes of one input are comparable. *)
Lemma pre_cmp u x y : pre u (x ++ y) = true -> pre u x = false -> exists e, u = x ++ e /\ e <> [].
Proof.
  intros H N. apply pre_spec in H as (d & E). destruct (app_eq_app _ _ _ _ E) as (l & [[E1 E2]|[E1 E2]]).
  - rewrite E1, pre_app in N. discriminate.
  - exists l. split; [exact E1|]. intros ->. rewrite app_nil_r in E1. rewrite <- E1 in N.
    rewrite <- (app_nil_r u) in N at 2. rewrite pre_app in N. discriminate.
Qed.

(** ** BH06: an unbounded family of messages *)

Definition t_user : bytes :=
  [x68; x74; x74; x70; COLON; x2f; x2f; x75; x40; x61; x2f].   (** http://u@a/ *)
Definition s_GET : bytes := [x47; x45; x54].
Definition f_host : field := (s_host, [x61]).
Definition f_fill : field := ([x61], [x61]).

Definition ufields (n : nat) : list field := f_host :: repeat f_fill n.
Definition ureq (n : nat) : request := mkRequest s_GET t_user (1, 1) (ufields n) [] [].
Definition umsg (n : nat) : bytes := ser (ureq n).

Lemma target_lenient : target_ok lenient s_GET t_user = true.
Proof. vm_compute. reflexivity. Qed.

Lemma target_strict : target_ok strict s_GET t_user = false.
Proof. vm_compute. reflexivity. Qed.

Lemma ufields_ok n : forallb field_ok (ufields n) = true.
Proof.
  unfold ufields. change (field_ok f_host && forallb field_ok (repeat f_fill n) = true).
  replace (field_ok f_host) with true by (vm_compute; reflexivity). cbn [andb].
  induction n as [|n IH]; [reflexivity|]. cbn [repeat forallb]. rewrite IH, andb_true_r. vm_compute. reflexivity.
Qed.

Lemma fv_fill nm : bytes_eqb (lower (fst f_fill)) nm = false -> forall n, field_values nm (repeat f_fill n) = [].
Proof.
  intros H n. unfold field_values. induction n as [|n IH]; [reflexivity|]. cbn [repeat filter]. rewrite H. exact IH.
Qed.

Lemma fv_host n : field_values s_host (ufields n) = [[x61]].
Proof.
  change (field_values s_host (ufields n)) with ([x61] :: field_values s_host (repeat f_fill n)).
  rewrite fv_fill by reflexivity. reflexivity.
Qed.

Lemma fv_te n : field_values s_transfer_encoding (ufields n) = [].
Proof.
  change (field_values s_transfer_encoding (ufields n)) with (field_values s_transfer_encoding (repeat f_fill n)).
  apply fv_fill. reflexivity.
Qed.

Lemma fv_cl n : field_values s_content_length (ufields n) = [].
Proof.
  change (field_values s_content_length (ufields n)) with (field_values s_content_length (repeat f_fill n)).
  apply fv_fill. reflexivity.
Qed.

Lemma uhost n : host_ok 1 (ufields n) = true.
Proof. unfold host_ok. rewrite fv_host. vm_compute. reflexivity. Qed.

Lemma lff_all (u : bytes) : forallb lff u = true -> Forall (fun b => lff b = true) u.
Proof. intros H. apply Forall_forall. intros b Hb. exact (proj1 (forallb_forall _ _) H b Hb). Qed.

Lemma umsg_head n y : Head strict (umsg n ++ y) (s_GET, t_user, (1, 1)) (ufields n) y.
Proof.
  assert (E : umsg n ++ y =
              (s_GET ++ SP :: t_user ++ SP :: s_HTTP11) ++ CR :: LF :: (flat_map ser_field (ufields n) ++ CRLF_b ++ y)).
  { unfold umsg, ser, ureq. cbn [req_method req_target req_fields req_body].
    repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply H_start.
  - apply pline_strict. apply lff_all. vm_compute. reflexivity.
  - apply (RL_strict strict s_GET t_user s_HTTP11); apply matchb_spec; vm_compute; reflexivity.
  - exact (ser_fields_ok (ufields n) None [] true y eq_refl (ufields_ok n)).
Qed.

Lemma umsg_body n y : ReqBody strict s_GET 1 (ufields n) y [] [] y false.
Proof.
  unfold ReqBody. replace (bytes_eqb s_GET s_CONNECT) with false by reflexivity.
  apply B_none; [apply fv_te|apply fv_cl].
Qed.

Lemma umsg_req n y : Req lenient (umsg n ++ y) (ureq n) y (negb (persistent 1 (ufields n))).
Proof.
  unfold ureq. eapply R_intro.
  - exact (Head_mono strict lenient (profile_le_lenient strict) _ _ _ _ (umsg_head n y)).
  - reflexivity.
  - exact target_lenient.
  - exact (uhost n).
  - exact (conn_noctl_fields _ (ufields_ok n)).
  - exact (ReqBody_mono strict lenient (profile_le_lenient strict) _ _ _ _ _ _ _ _ (umsg_body n y)).
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 (ufields n)); [reflexivity|discriminate].
Qed.

Theorem umsg_lenient n : exists r c, spec lenient (umsg n) = OAccept r [] c.
Proof.
  destruct (spec_complete lenient _ _ _ _ (umsg_req n [])) as (r & c & E & _).
  rewrite app_nil_r in E. eauto.
Qed.

Theorem umsg_strict n : facc strict (umsg n) = false.
Proof.
  destruct (head_loop_complete strict _ _ _ _ (umsg_head n []) (S (length (umsg n)))) as (fs' & Eh & _);
    [rewrite app_nil_r; lia|].
  rewrite app_nil_r in Eh. unfold facc, spec, exec_fuel.
  destruct (early strict (S (length (umsg n))) (umsg n)); [reflexivity|].
  unfold exec_core. rewrite Eh. rewrite target_strict. reflexivity.
Qed.

Theorem umsg_length n : n < length (umsg n).
Proof.
  unfold umsg, ser, ureq. cbn [req_method req_target req_fields req_body].
  assert (H : n <= length (flat_map ser_field (ufields n))).
  { unfold ufields. cbn [flat_map]. rewrite length_app.
    induction n as [|n IH]; [lia|]. cbn [repeat flat_map]. rewrite length_app.
    change (length (ser_field f_fill)) with 5. lia. }
  repeat (first [rewrite length_app | progress cbn [length]]). lia.
Qed.

(** ** Consequences of a complete message that [strict] does not accept *)

Section Family.
  Variable u : bytes.
  Variables (ru : request) (cu : bool).
  Hypothesis Lu : spec lenient u = OAccept ru [] cu.

  (** [lenient] neither accepts nor rejects a proper prefix of [u]. *)
  Lemma lenient_prefix x e r rest c : u = x ++ e -> e <> [] -> spec lenient x = OAccept r rest c -> False.
  Proof.
    intros -> N E. destruct (spec_wellformed_plus lenient) as [(_ & _ & SA & _) _]. rewrite (SA _ e _ _ _ E) in Lu.
    injection Lu as _ He _. apply app_eq_nil in He as [_ He]. exact (N He).
  Qed.

  Lemma lenient_prefix_rej x e s : u = x ++ e -> spec lenient x = OReject s -> False.
  Proof. intros -> E. destruct (spec_wellformed_plus lenient) as [(_ & _ & _ & SR) _]. rewrite (SR _ e _ E) in Lu. discriminate. Qed.

  Lemma pre_self : pre u u = true.
  Proof. apply pre_spec. exists []. rewrite app_nil_r. reflexivity. Qed.

  (** *** Lower side *)

  Definition down : parser := fun x => if pre u x then OReject 400 else spec lenient x.

  Lemma down_agree x : pre u x = false -> down x = spec lenient x.
  Proof. intros N. unfold down. rewrite N. reflexivity. Qed.

  Theorem down_structured : Structured down.
  Proof.
    destruct (spec_wellformed_plus lenient) as [(Hs & Hp & SA & SR) Hc].
    split; [split; [split; [|split; [|split]]|]|split].
    - intros x r rest c H. unfold down in H. destruct (pre u x); [discriminate|exact (Hs _ _ _ _ H)].
    - intros x r rest c H. unfold down in H. destruct (pre u x); [discriminate|exact (Hp _ _ _ _ H)].
    - intros x y r rest c H. unfold down in H |- *. destruct (pre u x) eqn:P1; [discriminate|].
      destruct (pre u (x ++ y)) eqn:P3; [|exact (SA _ y _ _ _ H)]. exfalso.
      destruct (pre_cmp u x y P3 P1) as (e & E & N). exact (lenient_prefix x e r rest c E N H).
    - intros x y s H. unfold down in H |- *. destruct (pre u x) eqn:P1.
      + apply pre_spec in P1 as (d & ->). rewrite <- app_assoc, pre_app. exact H.
      + destruct (pre u (x ++ y)) eqn:P3; [|exact (SR _ y _ H)]. exfalso.
        destruct (pre_cmp u x y P3 P1) as (e & E & _). exact (lenient_prefix_rej x e s E H).
    - intros x r rest c w H Ex. unfold down in H |- *. destruct (pre u x) eqn:P1; [discriminate|].
      pose proof (Hc _ _ _ _ w H Ex) as Ew. destruct (pre u w) eqn:P2; [|exact Ew]. exfalso.
      apply pre_spec in P2 as (d & ->). rewrite Ex, <- app_assoc, pre_app in P1. discriminate.
    - intros x r rest c H. unfold down in H. destruct (pre u x); [discriminate|].
      exists r, c. split; [exact H|split; [apply req_sim_refl|auto]].
    - intros x r rest c H. unfold down in H. destruct (pre u x); [discriminate|exists lenient; exact H].
  Qed.

  Theorem down_not_lower : (forall x, In x probes -> pre u x = false) -> ~ LowerRepresented down.
  Proof.
    intros Np (p & Hc & Hl).
    assert (Hs : Cand semA Hall (E_box (oracle_of down)) lenient).
    { apply (cand_transfer (spec lenient)); [|apply profile_cand].
      intros x Hx. unfold oracle_of. rewrite (down_agree x (Np x Hx)). reflexivity. }
    assert (Fu : facc lenient u = true) by (unfold facc; rewrite Lu; reflexivity).
    pose proof (Hl u (candidates_equiv _ lenient p Hs Hc u Fu)) as E.
    unfold down in E. rewrite pre_self in E. discriminate.
  Qed.
  Hypothesis Su : facc strict u = false.

  Lemma strict_prefix x e : u = x ++ e -> facc strict x = false.
  Proof.
    intros -> . unfold facc. destruct (spec strict x) as [r rest c| |] eqn:E; [|reflexivity..].
    destruct (spec_wellformed_plus strict) as [(_ & _ & SA & _) _]. unfold facc in Su. rewrite (SA _ e _ _ _ E) in Su. discriminate.
  Qed.

  (** *** Upper side *)

  Definition up : parser := fun x =>
    if pre u x then spec lenient x else if pre x u then ONeedMore else spec strict x.

  Lemma up_agree x : pre u x = false -> acc (up x) = facc strict x.
  Proof.
    intros N. unfold up. rewrite N. destruct (pre x u) eqn:P; [|reflexivity].
    apply pre_spec in P as (e & E). symmetry. exact (strict_prefix x e E).
  Qed.

  Lemma up_accepts_u : acc (up u) = true.
  Proof. unfold up. rewrite pre_self, Lu. reflexivity. Qed.

  Theorem up_structured : Structured up.
  Proof.
    destruct (spec_wellformed_plus lenient) as [(Hs & Hp & SA & SR) Hc]. destruct (spec_wellformed_plus strict) as [(Hs' & Hp' & SA' & SR') Hc'].
    destruct (spec_structured strict) as (_ & Cs & _).
    split; [split; [split; [|split; [|split]]|]|split].
    - intros x r rest c H. unfold up in H. destruct (pre u x); [exact (Hs _ _ _ _ H)|].
      destruct (pre x u); [discriminate|exact (Hs' _ _ _ _ H)].
    - intros x r rest c H. unfold up in H. destruct (pre u x); [exact (Hp _ _ _ _ H)|].
      destruct (pre x u); [discriminate|exact (Hp' _ _ _ _ H)].
    - intros x y r rest c H. unfold up in H |- *. destruct (pre u x) eqn:P1.
      + apply pre_spec in P1 as (d & ->). rewrite <- app_assoc, pre_app, app_assoc. exact (SA _ y _ _ _ H).
      + destruct (pre x u) eqn:P2; [discriminate|].
        destruct (pre u (x ++ y)) eqn:P3.
        * destruct (pre_cmp u x y P3 P1) as (e & E & _). rewrite E, pre_app in P2. discriminate.
        * destruct (pre (x ++ y) u) eqn:P4; [|exact (SA' _ y _ _ _ H)].
          apply pre_spec in P4 as (e & E). rewrite <- app_assoc in E. rewrite E, pre_app in P2. discriminate.
    - intros x y s H. unfold up in H |- *. destruct (pre u x) eqn:P1.
      + apply pre_spec in P1 as (d & ->). rewrite <- app_assoc, pre_app, app_assoc. exact (SR _ y _ H).
      + destruct (pre x u) eqn:P2; [discriminate|].
        destruct (pre u (x ++ y)) eqn:P3.
        * destruct (pre_cmp u x y P3 P1) as (e & E & _). rewrite E, pre_app in P2. discriminate.
        * destruct (pre (x ++ y) u) eqn:P4; [|exact (SR' _ y _ H)].
          apply pre_spec in P4 as (e & E). rewrite <- app_assoc in E. rewrite E, pre_app in P2. discriminate.
    - intros x r rest c w H Ex. unfold up in H |- *. destruct (pre u x) eqn:P1.
      + pose proof (Hc _ _ _ _ w H Ex) as Ew. destruct (pre u w) eqn:P2; [exact Ew|]. exfalso.
        assert (P : pre u (w ++ rest) = true) by (rewrite <- Ex; exact P1).
        destruct (pre_cmp u w rest P P2) as (e & E & N). exact (lenient_prefix w e r [] c E N Ew).
      + destruct (pre x u) eqn:P2; [discriminate|].
        pose proof (Hc' _ _ _ _ w H Ex) as Ew.
        destruct (pre u w) eqn:P3.
        { exfalso. apply pre_spec in P3 as (d & ->). rewrite Ex, <- app_assoc, pre_app in P1. discriminate. }
        destruct (pre w u) eqn:P4; [|exact Ew]. exfalso.
        apply pre_spec in P4 as (e & E). pose proof (strict_prefix w e E) as F. unfold facc in F.
        rewrite Ew in F. discriminate.
    - intros x r rest c H. unfold up in H. destruct (pre u x).
      + exists r, c. split; [exact H|split; [apply req_sim_refl|auto]].
      + destruct (pre x u); [discriminate|exact (Cs x r rest c H)].
    - intros x r rest c H. unfold up in H. destruct (pre u x); [exists lenient; exact H|].
      destruct (pre x u); [discriminate|exists strict; exact H].
  Qed.

  Theorem up_not_upper : (forall x, In x probes -> pre u x = false) -> ~ UpperRepresented up.
  Proof.
    intros Np (p & Hc & Hu).
    assert (Hs : Cand semA Hall (E_box (oracle_of up)) strict).
    { apply (cand_transfer (spec strict)); [|apply profile_cand].
      intros x Hx. unfold oracle_of. symmetry. exact (up_agree x (Np x Hx)). }
    pose proof (candidates_equiv _ p strict Hc Hs u (Hu u up_accepts_u)) as E. rewrite Su in E. discriminate.
  Qed.

End Family.

(** ** The theorems *)

Lemma pre_long u T : (forall x, In x T -> length x < length u) -> forall x, In x T -> pre u x = false.
Proof.
  intros H x Hx. destruct (pre u x) eqn:P; [|reflexivity]. apply pre_len in P. specialize (H x Hx). lia.
Qed.

Lemma umsg_fresh T : forall x, In x (T ++ probes) -> pre (umsg (list_len_sum (T ++ probes))) x = false.
Proof.
  apply pre_long. intros x Hx. pose proof (len_le_sum _ _ Hx). pose proof (umsg_length (list_len_sum (T ++ probes))). lia.
Qed.

Theorem upper_rep_structured_finite_silent (T : list bytes) :
  exists I1 I2, Structured I1 /\ Structured I2 /\ (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\
                UpperRepresented I1 /\ ~ UpperRepresented I2.
Proof.
  set (u := umsg (list_len_sum (T ++ probes))). pose proof (umsg_fresh T) as F. fold u in F.
  destruct (umsg_lenient (list_len_sum (T ++ probes))) as (r & c & Lu). fold u in Lu.
  pose proof (umsg_strict (list_len_sum (T ++ probes))) as Su. fold u in Su.
  exists (spec strict), (up u). split; [apply spec_structured|]. split; [exact (up_structured u r c Lu Su)|].
  split; [|split; [apply profile_upper_rep|]].
  - intros x Hx. unfold oracle_of. rewrite (up_agree u r c Lu Su x (F x (in_or_app _ _ _ (or_introl Hx)))). reflexivity.
  - apply (up_not_upper u r c Lu Su). intros x Hx. apply F, in_or_app. right. exact Hx.
Qed.

Theorem lower_rep_structured_finite_silent (T : list bytes) :
  exists I1 I2, Structured I1 /\ Structured I2 /\ (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\
                LowerRepresented I1 /\ ~ LowerRepresented I2.
Proof.
  set (u := umsg (list_len_sum (T ++ probes))). pose proof (umsg_fresh T) as F. fold u in F.
  destruct (umsg_lenient (list_len_sum (T ++ probes))) as (r & c & Lu). fold u in Lu.
  exists (spec lenient), (down u). split; [apply spec_structured|]. split; [exact (down_structured u r c Lu)|].
  split; [|split; [apply profile_lower_rep|]].
  - intros x Hx. unfold oracle_of. rewrite (down_agree u x (F x (in_or_app _ _ _ (or_introl Hx)))). reflexivity.
  - apply (down_not_lower u r c Lu). intros x Hx. apply F, in_or_app. right. exact Hx.
Qed.

Theorem upper_rep_structured_adaptive_silent (s : strategy) (n : nat) :
  exists I1 I2, Structured I1 /\ Structured I2 /\ run s (oracle_of I1) n = run s (oracle_of I2) n /\
                UpperRepresented I1 /\ ~ UpperRepresented I2.
Proof.
  set (T := map fst (run s (oracle_of (spec strict)) n)).
  set (u := umsg (list_len_sum (T ++ probes))). pose proof (umsg_fresh T) as F. fold u in F.
  destruct (umsg_lenient (list_len_sum (T ++ probes))) as (r & c & Lu). fold u in Lu.
  pose proof (umsg_strict (list_len_sum (T ++ probes))) as Su. fold u in Su.
  exists (spec strict), (up u). split; [apply spec_structured|]. split; [exact (up_structured u r c Lu Su)|].
  split; [|split; [apply profile_upper_rep|]].
  - symmetry. apply run_agree. intros x Hx. unfold oracle_of.
    rewrite (up_agree u r c Lu Su x (F x (in_or_app _ _ _ (or_introl Hx)))). reflexivity.
  - apply (up_not_upper u r c Lu Su). intros x Hx. apply F, in_or_app. right. exact Hx.
Qed.

Theorem lower_rep_structured_adaptive_silent (s : strategy) (n : nat) :
  exists I1 I2, Structured I1 /\ Structured I2 /\ run s (oracle_of I1) n = run s (oracle_of I2) n /\
                LowerRepresented I1 /\ ~ LowerRepresented I2.
Proof.
  set (T := map fst (run s (oracle_of (spec lenient)) n)).
  set (u := umsg (list_len_sum (T ++ probes))). pose proof (umsg_fresh T) as F. fold u in F.
  destruct (umsg_lenient (list_len_sum (T ++ probes))) as (r & c & Lu). fold u in Lu.
  exists (spec lenient), (down u). split; [apply spec_structured|]. split; [exact (down_structured u r c Lu)|].
  split; [|split; [apply profile_lower_rep|]].
  - symmetry. apply run_agree. intros x Hx. unfold oracle_of.
    rewrite (down_agree u x (F x (in_or_app _ _ _ (or_introl Hx)))). reflexivity.
  - apply (down_not_lower u r c Lu). intros x Hx. apply F, in_or_app. right. exact Hx.
Qed.
