(** * SD331-SD340 (file SMCore): what a violation of [DCore] means

    SD-II-M (docs/sd-ii-m-v1.md).  Per clause of
    [SKHist.DCore] = [R1o] /\ [Authorized] /\ [R3sem] /\ [R7j] /\ [Bind]:
    proposition A (a legitimate execution fails it) and proposition B
    (a failure, in a well-formed execution, gives an independent fact).

    - [R1o] (SD332, SD333).  [R1Exact] asks every back-end read to be
      exactly a front-end write.  [R1p] (commit source) asks only that the
      [j]-th read starts where the [j]-th write starts, stays inside it,
      and that only the last read may stop early.  [R1Exact] implies it
      ([r1x_r1p]).  An early final response followed by a close (RFC 9110
      section 10.1.1, RFC 9112 section 9.6) meets [R1p] and fails [R1Exact]
      and [R7j] ([early_legit]); this is an abstract record that separates
      the two candidates, not a machine-checked legitimate protocol run.
      [R1t] (SDII-F76) also asks every read to be nonempty and a last read
      to stop early only when the reader closed ([early_close]).  A failure of [R1p] is one of four
      boundary facts: an extra request, a request that starts away from a
      front-end boundary, one that runs into the next message, or a
      non-final one that stops early ([r1p_violation]).
    - [R7j] (SD338).  [R7j] traces a response to a request through exact
      span matches, so it fails on the early response above although the
      response goes to the request it answers.  [R7p] traces it by
      position ([req_srcp], [resp_srcp]).  Under [R1p], a failure of [R7p]
      is a response that answers no read or that the front end gives to a
      request it does not answer ([r7p_violation]).
    - [Authorized] (SD334) is about the policy alone: a policy that is not
      framed fails [DCore] on every execution ([unauth_core]), the
      pipelined joint run [SKHist.u2] included ([u2_unauth]).
    - [R3sem] (SD335) is, for a framed policy with decidable grants,
      [R3keep] (no aspect that no one may change differs) and [AsDeclared]
      (a granted aspect is changed exactly as declared) ([r3sem_char]).
      A gateway that may change the path and changes it otherwise than
      declared fails [R3sem] and meets [R3keep] ([gw_misdeclared]).
    - [Bind] (SD336, SD337): when the view record is read off the event
      record, its object part holds by construction ([bindp_faithful]).

    [DCore02] = [R1p] /\ [R1p] /\ [R3keep] /\ [R7p] (structural) and
    [DCore02t] with [R1t] (tightened), with [HIAdmit.Admissible] and [Bindp]
    as premises of the domain [Dom02]; the domain excludes no event record
    ([dom02_any], [facts_in_dom]) and holds on every joint run
    ([dom02_h1]).  Positional attribution rests on RFC 9112 section 9.3.2:
    responses are sent in the order the requests were received.  [DCore] implies it under the
    domain premises ([core_02]); it holds on every joint run ([core02_h1]);
    the four accepted historical correspondences of SD-II-L still fail it
    ([ph01_02], [ph09_02], [ph40_02], [ph42_02]) (SD339).

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes ReqFwd TwoHop HIHttp HISem SJJoint SKHist SLHist.
From FvHttp Require H1Joint HSDomain HIAdmit ParserSpace FwdSer RPair Exec.
Import ListNotations.
Import H1Joint.

(** ** Commit source *)

Definition Aligned (w r : list (nat * nat)) (j : nat) : Prop :=
  fst (nth j r (0, 0)) = fst (nth j w (0, 0)) /\ snd (nth j r (0, 0)) <= snd (nth j w (0, 0)) /\
  (S j < length r -> snd (nth j r (0, 0)) = snd (nth j w (0, 0))).

Definition R1p (w r : list (nat * nat)) : Prop :=
  NoDup w /\ Excl w /\ length r <= length w /\ forall j, j < length r -> Aligned w r j.

Theorem r1x_r1p w r : R1Exact w r -> R1p w r.
Proof.
  intros R. pose proof R as (N & X & k & L & E). split; [exact N|]. split; [exact X|].
  split; [subst; rewrite length_firstn; lia|]. intros j Lj.
  destruct (r1x_nth w r j R Lj) as [Ej _]. unfold Aligned. rewrite Ej. lia.
Qed.

Lemma r1p_shape w r j : R1p w r -> j < length r ->
  j < length w /\ fst (nth j r (0, 0)) = fst (nth j w (0, 0)) /\ snd (nth j r (0, 0)) <= snd (nth j w (0, 0)) /\
  (S j < length r -> nth j r (0, 0) = nth j w (0, 0)).
Proof.
  intros (_ & _ & L & A) Lj. destruct (A j Lj) as (F & S & T). split; [lia|]. split; [exact F|]. split; [exact S|].
  intros Lt. specialize (T Lt). destruct (nth j r (0, 0)), (nth j w (0, 0)). cbn in *. congruence.
Qed.

Theorem start_inside_p w r : StartInside w r -> ~ R1p w r.
Proof.
  intros (j & k & Lj & Lk & N & A & B) R. pose proof R as (_ & X & _).
  destruct (r1p_shape w r j R Lj) as (Lw & F & S & _). rewrite F in A, B.
  destruct (Nat.lt_trichotomy j k) as [H|[H|H]].
  - pose proof (X j k H Lk). lia.
  - subst. lia.
  - pose proof (X k j H Lw). lia.
Qed.

Theorem two_in_one_p w r : TwoInOne w r -> ~ R1p w r.
Proof.
  intros (k & j0 & j1 & L & Lk & I0 & I1) R. pose proof R as (_ & X & _).
  destruct (r1p_shape w r j0 R ltac:(lia)) as (L0 & _ & _ & E0). rewrite (E0 ltac:(lia)) in I0.
  destruct (r1p_shape w r j1 R ltac:(lia)) as (L1 & F1 & S1 & _). unfold inside in I0, I1.
  assert (j0 = k) by (apply (excl_one w j0 k X); lia). assert (j1 = k) by (apply (excl_one w j1 k X); lia). lia.
Qed.

Theorem one_over_two_p w r : OneOverTwo w r -> ~ R1p w r.
Proof.
  intros (j & k0 & k1 & L & Lj & I0 & I1) R. pose proof R as (_ & X & _).
  destruct (r1p_shape w r j R Lj) as (Lw & F & S & _). unfold inside in I0, I1.
  assert (k0 = j) by (apply (excl_one w k0 j X); lia). assert (k1 = j) by (apply (excl_one w k1 j X); lia). lia.
Qed.

(** Bounded quantifiers over decidable predicates, without classical logic. *)
Lemma bounded_dec (P : nat -> Prop) (d : forall n, {P n} + {~ P n}) n :
  (forall j, j < n -> P j) \/ exists j, j < n /\ ~ P j.
Proof.
  induction n as [|n IH]; [left; lia|]. destruct IH as [H|(j & L & N)].
  - destruct (d n) as [Y|N]; [left; intros j L; destruct (Nat.eq_dec j n); [subst; exact Y|apply H; lia]|].
    right. exists n. split; [lia|exact N].
  - right. exists j. split; [lia|exact N].
Qed.

Lemma aligned_dec w r j : {Aligned w r j} + {~ Aligned w r j}.
Proof.
  unfold Aligned.
  destruct (Nat.eq_dec (fst (nth j r (0, 0))) (fst (nth j w (0, 0)))) as [F|F]; [|right; tauto].
  destruct (le_dec (snd (nth j r (0, 0))) (snd (nth j w (0, 0)))) as [Sx|Sx]; [|right; tauto].
  destruct (lt_dec (S j) (length r)) as [L|L].
  - destruct (Nat.eq_dec (snd (nth j r (0, 0))) (snd (nth j w (0, 0)))) as [E|E]; [left; auto|right; intros (_ & _ & T); auto].
  - left. split; [exact F|]. split; [exact Sx|]. intros L'. lia.
Qed.

(** Proposition B for [R1p]: one of four boundary facts. *)
Theorem r1p_violation w r : NoDup w -> Excl w -> ~ R1p w r ->
  length w < length r \/
  exists j, j < length r /\
    (fst (nth j r (0, 0)) <> fst (nth j w (0, 0)) \/ snd (nth j w (0, 0)) < snd (nth j r (0, 0)) \/
     (S j < length r /\ snd (nth j r (0, 0)) < snd (nth j w (0, 0)))).
Proof.
  intros N X R. destruct (le_dec (length r) (length w)) as [L|L]; [|left; lia]. right.
  destruct (bounded_dec (Aligned w r) (aligned_dec w r) (length r)) as [A|(j & Lj & A)].
  - exfalso. apply R. split; [exact N|split; [exact X|split; [exact L|exact A]]].
  - exists j. split; [exact Lj|]. unfold Aligned in A.
    destruct (Nat.eq_dec (fst (nth j r (0, 0))) (fst (nth j w (0, 0)))) as [F|F]; [|left; exact F]. right.
    destruct (le_dec (snd (nth j r (0, 0))) (snd (nth j w (0, 0)))) as [Sx|Sx]; [|left; lia]. right.
    destruct (lt_dec (S j) (length r)) as [Lt|Lt]; [|exfalso; apply A; split; [exact F|split; [exact Sx|lia]]].
    split; [exact Lt|]. destruct (Nat.eq_dec (snd (nth j r (0, 0))) (snd (nth j w (0, 0)))) as [E|E]; [|lia].
    exfalso. apply A. auto.
Qed.

(** ** Attribution by position *)

Definition at_pos (w r : list (nat * nat)) (j : nat) : option nat :=
  if ((j <? length w) && (fst (nth j r (0, 0)) =? fst (nth j w (0, 0))) && (snd (nth j r (0, 0)) <=? snd (nth j w (0, 0))))%bool
  then Some j else None.
Definition req_srcp (x : jexec) (j : nat) : option nat := at_pos (x_cw x) (x_sr x) j.
Definition resp_srcp (x : jexec) (r : nat) : option nat := at_pos (x_sw x) (x_cr x) r.
Definition actualp (x : jexec) (r : nat) : option nat :=
  match resp_srcp x r with
  | Some w => match nth_error (x_prod x) w with
              | Some j => if j <? length (x_sr x) then req_srcp x j else None
              | None => None
              end
  | None => None
  end.
Definition R7p (x : jexec) : Prop := forall r, r < length (x_cr x) -> exists i, actualp x r = Some i /\ client x r = Some i.

Lemma at_pos_some w r j i : at_pos w r j = Some i -> i = j.
Proof. unfold at_pos. destruct (_ && _ && _)%bool; congruence. Qed.

Lemma at_pos_r1p w r j : R1p w r -> j < length r -> at_pos w r j = Some j.
Proof.
  intros R L. destruct (r1p_shape w r j R L) as (Lw & F & S & _). unfold at_pos.
  rewrite (proj2 (Nat.ltb_lt _ _) Lw), F, Nat.eqb_refl, (proj2 (Nat.leb_le _ _) S). reflexivity.
Qed.

Lemma actualp_prod x r i : WF x -> actualp x r = Some i -> i = nth r (x_prod x) 0 /\ i < length (x_sr x).
Proof.
  intros (Wp & _ & _) A. unfold actualp in A. destruct (resp_srcp x r) as [w|] eqn:Rs; [|discriminate A].
  apply at_pos_some in Rs. subst w. destruct (nth_error (x_prod x) r) as [j|] eqn:Ej; [|discriminate A].
  destruct (Nat.ltb_spec j (length (x_sr x))) as [Lj|]; [|discriminate A].
  unfold req_srcp in A. apply at_pos_some in A. subst i. split; [|exact Lj].
  symmetry. apply nth_error_nth. exact Ej.
Qed.

(** [R7p] needs no exact transport to reject an inversion. *)
Theorem inversion_r7p x : WF x -> Inversion x -> ~ R7p x.
Proof.
  intros W (r0 & r1 & L & I) R7.
  destruct (R7 r0 ltac:(lia)) as (a & A0 & C0). destruct (R7 r1 ltac:(lia)) as (b & A1 & C1).
  apply (actualp_prod x) in A0; [|exact W]. apply (actualp_prod x) in A1; [|exact W].
  pose proof (client_mono x r0 r1 a b ltac:(lia) C0 C1). lia.
Qed.

Lemma option_dec (a b : option nat) : {a = b} + {a <> b}.
Proof. decide equality. apply Nat.eq_dec. Qed.

(** Proposition B for [R7p]: a response that answers no read, or one the
    front end gives to a request it does not answer. *)
Theorem r7p_violation x : WF x -> R1p (x_cw x) (x_sr x) -> R1p (x_sw x) (x_cr x) -> ~ R7p x ->
  exists r, r < length (x_cr x) /\
    (length (x_sr x) <= nth r (x_prod x) 0 \/ client x r <> Some (nth r (x_prod x) 0)).
Proof.
  intros W Rq Rs N. pose proof W as (Wp & _ & _).
  set (G := fun r => nth r (x_prod x) 0 < length (x_sr x) /\ client x r = Some (nth r (x_prod x) 0)).
  assert (D : forall r, {G r} + {~ G r}).
  { intros r. unfold G. destruct (lt_dec (nth r (x_prod x) 0) (length (x_sr x))) as [L|L]; [|right; tauto].
    destruct (option_dec (client x r) (Some (nth r (x_prod x) 0))); [left|right]; tauto. }
  destruct (bounded_dec G D (length (x_cr x))) as [A|(r & L & Nr)].
  - exfalso. apply N. intros r L. destruct (A r L) as [Lj C]. exists (nth r (x_prod x) 0). split; [|exact C].
    unfold actualp, resp_srcp, req_srcp. rewrite (at_pos_r1p _ _ r Rs L).
    destruct Rs as (_ & _ & Lc & _).
    rewrite (nth_error_nth' (x_prod x) 0 (n := r) ltac:(lia)), (proj2 (Nat.ltb_lt _ _) Lj).
    exact (at_pos_r1p _ _ _ Rq Lj).
  - exists r. split; [exact L|]. unfold G in Nr.
    destruct (lt_dec (nth r (x_prod x) 0) (length (x_sr x))) as [Lj|Lj]; [|left; lia]. right. tauto.
Qed.

Lemma act_eq x r : R1req x -> R1resp x -> r < length (x_cr x) -> actual x r = actualp x r.
Proof.
  intros Rq Rs L. unfold actual, actualp, resp_src, resp_srcp.
  destruct (r1x_nth _ _ r Rs L) as [E Lw]. rewrite E, (idx_nth _ r (proj1 Rs) Lw).
  rewrite (at_pos_r1p _ _ r (r1x_r1p _ _ Rs) L).
  destruct (nth_error (x_prod x) r) as [j|]; [|reflexivity].
  destruct (Nat.ltb_spec j (length (x_sr x))) as [Lj|]; [|reflexivity].
  unfold req_src, req_srcp. destruct (r1x_nth _ _ j Rq Lj) as [E' Lc].
  rewrite E', (idx_nth _ _ (proj1 Rq) Lc), (at_pos_r1p _ _ j (r1x_r1p _ _ Rq) Lj). reflexivity.
Qed.

Theorem r7j_r7p x : R1req x -> R1resp x -> R7j x -> R7p x.
Proof. intros Rq Rs R r L. rewrite <- (act_eq x r Rq Rs L). exact (R r L). Qed.

(** ** Semantics: unchanged aspects and declared changes *)

Section Sem.
  Context {A N Q : Type}.
  Variable P : @policy fview A N Q.

  Definition R3keep (e : @exec fview Q) : Prop :=
    forall k j, k < p_last P -> j < msgs e (S k) ->
      (exists i, i < msgs e k /\ src e k j i) /\
      forall i x, src e k j i -> ~ granted (p_st P k) x -> p_nf P x (view e (S k) j) = p_nf P x (view e k i).
  Definition AsDeclared (e : @exec fview Q) : Prop :=
    forall k j i x, k < p_last P -> j < msgs e (S k) -> src e k j i -> granted (p_st P k) x ->
      p_nf P x (view e (S k) j) = p_nf P x (edit (p_st P k) (view e k i)).

  Theorem r3sem_char e : Authorized P -> (forall k x, k < p_last P -> granted (p_st P k) x \/ ~ granted (p_st P k) x) ->
    (R3sem P e <-> R3keep e /\ AsDeclared e).
  Proof.
    intros Au D. split.
    - intros S. split.
      + intros k j Lk Lj. destruct (S k j Lk Lj) as [Ex Al]. split; [exact Ex|].
        intros i x Si Ng. rewrite (Al i Si x). exact (Au k Lk x _ Ng).
      + intros k j i x Lk Lj Si _. destruct (S k j Lk Lj) as [_ Al]. exact (Al i Si x).
    - intros [K Dc] k j Lk Lj. destruct (K k j Lk Lj) as [Ex Kp]. split; [exact Ex|].
      intros i Si x. destruct (D k x Lk) as [G|G].
      + exact (Dc k j i x Lk Lj Si G).
      + rewrite (Kp i x Si G). symmetry. exact (Au k Lk x _ G).
  Qed.

  Lemma r3sem_keep e : Authorized P -> R3sem P e -> R3keep e.
  Proof.
    intros Au S k j Lk Lj. destruct (S k j Lk Lj) as [Ex Al]. split; [exact Ex|].
    intros i x Si Ng. rewrite (Al i Si x). exact (Au k Lk x _ Ng).
  Qed.

  (** [Authorized] is about [P] alone. *)
  Theorem unauth_core x e : ~ Authorized P -> ~ DCore P x e.
  Proof. intros Nu (_ & Au & _). exact (Nu Au). Qed.

  (** ** Binding, by position *)
  Definition prod_ofp (x : jexec) (r : nat) : option nat :=
    match resp_srcp x r with Some w => nth_error (x_prod x) w | None => None end.
  Definition Bindp (x : jexec) (e : @exec fview Q) : Prop :=
    BindRep P x e /\
    (forall j i, j < msgs e 1 -> (src e 0 j i <-> req_srcp x j = Some i)) /\
    (forall r j, r < length (x_cr x) -> prod_ofp x r = Some j -> j < length (x_sr x) -> used e 1 j).

  (** When the view record takes its sources from the event record and
      marks the reads it acts on, its object part holds by construction. *)
  Theorem bindp_faithful x e : BindRep P x e ->
    (forall j i, src e 0 j i <-> req_srcp x j = Some i) -> (forall j, j < length (x_sr x) -> used e 1 j) ->
    Bindp x e.
  Proof. intros B S U. split; [exact B|]. split; [intros j i _; exact (S j i)|]. intros r j _ _ L. exact (U j L). Qed.

  (** ** The candidate *)
  Definition DCore02 (x : jexec) (e : @exec fview Q) : Prop :=
    R1p (x_cw x) (x_sr x) /\ R1p (x_sw x) (x_cr x) /\ R3keep e /\ R7p x.

  Theorem core_02 x e : DCore P x e -> DCore02 x e.
  Proof.
    intros ((Rq & Rs) & Au & S & R7 & _). split; [exact (r1x_r1p _ _ Rq)|]. split; [exact (r1x_r1p _ _ Rs)|].
    split; [exact (r3sem_keep e Au S)|exact (r7j_r7p x Rq Rs R7)].
  Qed.

  (** SD339: the accepted historical correspondences of SD-II-L. *)
  Theorem ph01_02 x e : StartInside (x_cw x) (x_sr x) -> ~ DCore02 x e.
  Proof. intros F (R & _). exact (start_inside_p _ _ F R). Qed.
  Theorem ph09_02 x e : TwoInOne (x_cw x) (x_sr x) -> ~ DCore02 x e.
  Proof. intros F (R & _). exact (two_in_one_p _ _ F R). Qed.
  Theorem ph40_02 x e : OneOverTwo (x_sw x) (x_cr x) -> ~ DCore02 x e.
  Proof. intros F (_ & R & _). exact (one_over_two_p _ _ F R). Qed.
  Theorem ph42_02 x e : WF x -> Inversion x -> ~ DCore02 x e.
  Proof. intros W F (_ & _ & _ & R7). exact (inversion_r7p x W F R7). Qed.
End Sem.

(** SDII-F78, F79: the domain.  [Admissible] (HIAdmit) is [Authorized]
    and grants only on steps whose role gives a basis; a [Wire] step
    grants nothing. *)
Definition Dom02 {Q} (roles : nat -> HIAdmit.role) (P : @policy fview ha (list bytes) Q) (x : jexec) (e : @exec fview Q) : Prop :=
  HIAdmit.Admissible roles P /\ Bindp P x e.

Theorem core02_h1 {Q} g d rn u (chk : nat -> nat -> fview -> Q -> Prop) : H1Exec u ->
  DCore02 (P1 g d rn) (h1x u) (hxe u chk).
Proof. intros X. exact (core_02 _ _ _ (core_h1 g d rn u chk X)). Qed.

(** ** Proposition A: an early final response, then a close *)

(** One request of four bytes; the back end reads two, answers, and reads
    nothing more (it closes); the front end reads the answer. *)
Definition x_er : jexec := JExec [(0, 4)] [(0, 2)] [0] [true] [(0, 1)] [(0, 1)] [true].
Definition e_er : @exec fview bool := Exec (fun _ => 1) (fun _ j i => j = i) (fun _ _ => fv0) (fun k _ => k = 1) (fun _ _ _ _ => False).

Theorem early_legit g d rn :
  WF x_er /\ ~ R1req x_er /\ ~ R7j x_er /\ ~ DCore (hpol hid g d rn) x_er e_er /\
  DCore02 (hpol hid g d rn) x_er e_er /\ Dom02 (fun _ => HIAdmit.Wire) (hpol hid g d rn) x_er e_er.
Proof.
  assert (Rq : R1p (x_cw x_er) (x_sr x_er)).
  { split; [repeat constructor; cbn; tauto|]. split; [intros i j L1 L2; cbn in *; lia|].
    split; [cbn; lia|]. intros [|j] L; cbn in L; [|lia]. unfold Aligned. cbn. lia. }
  assert (Rs : R1p (x_sw x_er) (x_cr x_er)).
  { split; [repeat constructor; cbn; tauto|]. split; [intros i j L1 L2; cbn in *; lia|].
    split; [cbn; lia|]. intros [|j] L; cbn in L; [|lia]. unfold Aligned. cbn. lia. }
  assert (N1 : ~ R1req x_er).
  { intros (_ & _ & k & L & E). cbn in L. destruct k as [|[|k]]; cbn in E; [discriminate E|injection E; lia|lia]. }
  split; [repeat split|]. split; [exact N1|]. split.
  - intros R. destruct (R 0 ltac:(cbn; lia)) as (i & A & _). vm_compute in A. discriminate A.
  - split; [intros ((R & _) & _); exact (N1 R)|]. split.
    + split; [exact Rq|]. split; [exact Rs|]. split.
      * intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
        split; [exists 0; cbn; split; [lia|reflexivity]|]. intros i x _ _. reflexivity.
      * intros [|r] L; cbn in L; [|lia]. exists 0. vm_compute. split; reflexivity.
    + split; [split; [intros k _ x a _; reflexivity|intros k x _ []]|]. split; [split; [reflexivity|split; reflexivity]|].
      split; [|intros r j _ _ _; reflexivity].
      intros j i Lj. destruct j as [|j]; [|cbn in Lj; lia]. vm_compute.
      split; [intros <-; reflexivity|intros H; injection H; auto].
Qed.

(** ** [Authorized] is about the policy *)

(** A step that grants nothing and declares that every view becomes the
    empty one. *)
Definition t_bad : @step fview ha := Step (fun _ => fv0) (fun _ => False).

Theorem bad_not_framed {Q} (g : Q -> nat -> fview -> Prop) d rn : ~ Authorized (hpol t_bad g d rn).
Proof. intros Au. specialize (Au 0 ltac:(cbn; lia) HMethod (wview HSDomain.w_get) (fun F => F)). vm_compute in Au. discriminate Au. Qed.

Theorem u2_unauth {Q} g d rn (chk : nat -> nat -> fview -> Q -> Prop) :
  (R1req (h1x u2) /\ R1resp (h1x u2) /\ R7j (h1x u2)) /\ ~ DCore (hpol t_bad g d rn) (h1x u2) (hxe u2 chk).
Proof.
  split; [|exact (unauth_core _ _ _ (bad_not_framed g d rn))].
  destruct (core_h1 g d rn u2 chk u2_exec) as ((Rq & Rs) & _ & _ & R7 & _). auto.
Qed.

(** ** A granted change made otherwise than declared *)

(** The gateway may change the path; it declares no change and turns
    [/a] into [/b]. *)
Definition t_path : @step fview ha := Step (fun v => v) (fun x => x = HPath).
Definition gw_a : fview := ([x47; x45; x54], [x2f; x61], [], []).
Definition gw_b : fview := ([x47; x45; x54], [x2f; x62], [], []).
Definition e_gw : @exec fview bool :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => gw_a | _ => gw_b end) (fun k _ => k = 1) (fun _ _ _ _ => False).

Theorem gw_misdeclared g d rn :
  Authorized (hpol t_path g d rn) /\ R3keep (hpol t_path g d rn) e_gw /\
  ~ AsDeclared (hpol t_path g d rn) e_gw /\ ~ R3sem (hpol t_path g d rn) e_gw.
Proof.
  assert (K : R3keep (hpol t_path g d rn) e_gw).
  { intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
    split; [exists 0; cbn; split; [lia|reflexivity]|].
    intros i x _ G. destruct x; cbn in G; try reflexivity; exfalso; apply G; reflexivity. }
  assert (ND : ~ AsDeclared (hpol t_path g d rn) e_gw).
  { intros Dc. specialize (Dc 0 0 0 HPath ltac:(cbn; lia) ltac:(cbn; lia) eq_refl eq_refl). vm_compute in Dc. discriminate Dc. }
  split; [intros k _ x a _; reflexivity|]. split; [exact K|]. split; [exact ND|].
  intros S. apply ND. intros k j i x Lk Lj Si _. destruct (S k j Lk Lj) as [_ Al]. exact (Al i Si x).
Qed.

(** ** SDII-F80: the three cases of a failure of [R7p] *)

Theorem r7p_violation3 x : WF x -> R1p (x_cw x) (x_sr x) -> R1p (x_sw x) (x_cr x) -> ~ R7p x ->
  exists r, r < length (x_cr x) /\
    (length (x_sr x) <= nth r (x_prod x) 0 \/
     client x r = None \/
     exists i, client x r = Some i /\ i <> nth r (x_prod x) 0).
Proof.
  intros W Rq Rs N. destruct (r7p_violation x W Rq Rs N) as (r & L & [O|C]); exists r; split; auto.
  right. destruct (client x r) as [i|] eqn:E; [right; exists i; split; [reflexivity|congruence]|left; reflexivity].
Qed.

(** ** SDII-F76: a last read that stops early, and a close *)

Definition NonEmptyReads (r : list (nat * nat)) : Prop := forall j, j < length r -> fst (nth j r (0, 0)) < snd (nth j r (0, 0)).

(** [R1t w r cl]: commit source, every read takes at least one byte, and
    the last read stops early only if [cl] (the reader closed the
    connection after it; the remaining bytes are abandoned). *)
Definition R1t (w r : list (nat * nat)) (cl : bool) : Prop :=
  R1p w r /\ NonEmptyReads r /\
  forall j, S j = length r -> snd (nth j r (0, 0)) < snd (nth j w (0, 0)) -> cl = true.

Section Term.
  Context {A N Q : Type}.
  Variable P : @policy fview A N Q.

  (** [cs]: the back end closed after its last read; [cc]: the front end
      closed after its last response read. *)
  Definition DCore02t (x : jexec) (cs cc : bool) (e : @exec fview Q) : Prop :=
    R1t (x_cw x) (x_sr x) cs /\ R1t (x_sw x) (x_cr x) cc /\ R3keep P e /\ R7p x.

  Lemma core02t_02 x cs cc e : DCore02t x cs cc e -> DCore02 P x e.
  Proof. intros ((R & _) & (S & _) & K & R7). split; [exact R|]. split; [exact S|]. split; assumption. Qed.

  Lemma r1x_r1t (w r : list (nat * nat)) cl : R1Exact w r -> NonEmptyReads r -> R1t w r cl.
  Proof.
    intros R Ne. split; [exact (r1x_r1p _ _ R)|]. split; [exact Ne|]. intros j E L.
    destruct (r1x_nth w r j R ltac:(lia)) as [Ej _]. rewrite Ej in L. lia.
  Qed.

  Theorem core_02t x cs cc e : DCore P x e -> NonEmptyReads (x_sr x) -> NonEmptyReads (x_cr x) -> DCore02t x cs cc e.
  Proof.
    intros ((Rq & Rs) & Au & S & R7 & _) Nq Ns. split; [exact (r1x_r1t _ _ _ Rq Nq)|]. split; [exact (r1x_r1t _ _ _ Rs Ns)|].
    split; [exact (r3sem_keep P e Au S)|exact (r7j_r7p x Rq Rs R7)].
  Qed.

  Theorem ph01_02t x cs cc e : StartInside (x_cw x) (x_sr x) -> ~ DCore02t x cs cc e.
  Proof. intros F D. exact (ph01_02 P x e F (core02t_02 x cs cc e D)). Qed.
  Theorem ph09_02t x cs cc e : TwoInOne (x_cw x) (x_sr x) -> ~ DCore02t x cs cc e.
  Proof. intros F D. exact (ph09_02 P x e F (core02t_02 x cs cc e D)). Qed.
  Theorem ph40_02t x cs cc e : OneOverTwo (x_sw x) (x_cr x) -> ~ DCore02t x cs cc e.
  Proof. intros F D. exact (ph40_02 P x e F (core02t_02 x cs cc e D)). Qed.
  Theorem ph42_02t x cs cc e : WF x -> Inversion x -> ~ DCore02t x cs cc e.
  Proof. intros W F D. exact (ph42_02 P x e W F (core02t_02 x cs cc e D)). Qed.
End Term.

(** The early response is accepted only with the close: without it, the
    record may be a cut of a longer run. *)
Theorem early_close g d rn :
  DCore02t (hpol hid g d rn) x_er true false e_er /\ ~ DCore02t (hpol hid g d rn) x_er false false e_er.
Proof.
  destruct (early_legit g d rn) as (_ & _ & _ & _ & (Rq & Rs & K & R7) & _).
  assert (Ns : NonEmptyReads (x_cr x_er)) by (intros [|j] L; cbn in *; lia).
  assert (Nq : NonEmptyReads (x_sr x_er)) by (intros [|j] L; cbn in *; lia).
  split.
  - split; [split; [exact Rq|split; [exact Nq|reflexivity]]|]. split; [|split; assumption].
    split; [exact Rs|split; [exact Ns|]]. intros j E L. destruct j; cbn in *; lia.
  - intros ((_ & _ & T) & _). specialize (T 0 eq_refl ltac:(cbn; lia)). discriminate T.
Qed.

(** Reads of the joint run take at least one byte. *)
Lemma fbe_nonempty be (Pg : forall x v r, be x = Some (v, r) -> length r < length x) fuel :
  forall off x, NonEmptyReads (map fst (fbe_spans be fuel off x)).
Proof.
  induction fuel as [|f IH]; intros off x j L; cbn in L |- *; [lia|].
  destruct (be x) as [[v r]|] eqn:E; cbn in L |- *; [|lia].
  destruct j as [|j]; cbn; [pose proof (Pg _ _ _ E); lia|]. apply (IH _ _ j). lia.
Qed.

Lemma spans_nonempty off ls : Forall (fun l => 0 < l) ls -> NonEmptyReads (spans_of off ls).
Proof.
  revert off. induction ls as [|l ls IH]; intros off F j L; cbn in L; [lia|]. inversion F as [|? ? Hl Hs]; subst.
  destruct j as [|j]; cbn; [lia|]. apply (IH _ Hs j). rewrite length_spans_of in L |- *. lia.
Qed.

Lemma ner_firstn r k : NonEmptyReads r -> NonEmptyReads (firstn k r).
Proof. intros N j L. destruct (nth_firstn_lt r k j L) as [E L']. rewrite E. exact (N j L'). Qed.

Lemma h1_nonempty u : H1Exec u -> NonEmptyReads (x_sr (h1x u)) /\ NonEmptyReads (x_cr (h1x u)).
Proof.
  intros X. split.
  - cbn. apply fbe_nonempty. intros x v r E. unfold fbe_spec in E.
    destruct (FvHttp.Exec.spec (h_q u) x) as [rq rest c| |] eqn:S; try discriminate E. injection E as _ <-.
    exact (ParserSpace.spec_progress _ _ _ _ _ S).
  - destruct (core_h1 (Q := bool) (fun _ _ _ => True) (fun _ _ _ => False) (fun _ _ => False) u (fun _ _ _ _ => False) X)
      as ((_ & (_ & _ & k & _ & E)) & _).
    cbn [x_cr h1x] in E |- *. rewrite E. apply ner_firstn. apply spans_nonempty.
    apply Forall_forall. intros l Hl. apply in_map_iff in Hl as (w & <- & _).
    unfold RPair.rw_bytes, FwdSer.oser. rewrite length_app. cbn. lia.
Qed.

Theorem core02t_h1 {Q} g d rn u (chk : nat -> nat -> fview -> Q -> Prop) cs cc : H1Exec u ->
  DCore02t (P1 g d rn) (h1x u) cs cc (hxe u chk).
Proof.
  intros X. destruct (h1_nonempty u X) as [Nq Ns]. exact (core_02t _ _ _ _ _ (core_h1 g d rn u chk X) Nq Ns).
Qed.

(** ** SDII-F78: the domain excludes no execution *)

(** The view record that takes its sources from the event record, with any
    views and checks. *)
Definition e_ind {Q} (x : jexec) (vw : nat -> nat -> fview) (ck : nat -> nat -> fview -> Q -> Prop) : @exec fview Q :=
  Exec (fun k => match k with 0 => length (x_cw x) | _ => length (x_sr x) end) (fun _ j i => req_srcp x j = Some i) vw (fun k _ => k = 1) ck.

Theorem dom02_any {Q} g d rn x vw (ck : nat -> nat -> fview -> Q -> Prop) :
  Dom02 (fun _ => HIAdmit.Wire) (hpol hid g d rn) x (e_ind x vw ck).
Proof.
  split; [split; [intros k _ y a _; reflexivity|intros k y _ []]|].
  apply bindp_faithful; [split; [reflexivity|split; reflexivity]|intros j i; reflexivity|intros j _; reflexivity].
Qed.

Theorem dom02_h1 {Q} g d rn u (chk : nat -> nat -> fview -> Q -> Prop) : H1Exec u ->
  Dom02 (fun _ => HIAdmit.Wire) (P1 g d rn) (h1x u) (hxe u chk).
Proof.
  intros X. split; [exact (wire_admissible g d rn)|].
  destruct (h1_bind g d rn u chk X) as [B _]. pose proof B as (_ & _ & M1).
  destruct (core_h1 g d rn u chk X) as ((Rq & _) & _).
  split; [exact B|]. split; [|intros r j _ _ _; reflexivity].
  intros j i L. rewrite M1 in L. unfold req_srcp. rewrite (at_pos_r1p _ _ j (r1x_r1p _ _ Rq) L). cbn.
  split; [intros ->; reflexivity|intros H; injection H; auto].
Qed.

(** Each accepted historical fact has a member inside the domain. *)
Theorem facts_in_dom {Q} g d rn vw (ck : nat -> nat -> fview -> Q -> Prop) :
  (exists x, WF x /\ StartInside (x_cw x) (x_sr x) /\ Dom02 (fun _ => HIAdmit.Wire) (hpol hid g d rn) x (e_ind x vw ck)) /\
  (exists x, WF x /\ TwoInOne (x_cw x) (x_sr x) /\ Dom02 (fun _ => HIAdmit.Wire) (hpol hid g d rn) x (e_ind x vw ck)) /\
  (exists x, WF x /\ OneOverTwo (x_sw x) (x_cr x) /\ Dom02 (fun _ => HIAdmit.Wire) (hpol hid g d rn) x (e_ind x vw ck)) /\
  (exists x, WF x /\ Inversion x /\ Dom02 (fun _ => HIAdmit.Wire) (hpol hid g d rn) x (e_ind x vw ck)).
Proof.
  destruct ph01_inhabited as [W1 F1]. destruct ph09_inhabited as [W2 F2].
  destruct ph40_inhabited as [W3 F3]. destruct ph42_inhabited as [W4 F4].
  split; [eexists; split; [exact W1|split; [exact F1|apply dom02_any]]|].
  split; [eexists; split; [exact W2|split; [exact F2|apply dom02_any]]|].
  split; [eexists; split; [exact W3|split; [exact F3|apply dom02_any]]|].
  eexists; split; [exact W4|split; [exact F4|apply dom02_any]].
Qed.

(** ** SDII-F79: on [Wire] steps [R3keep] is [R3sem] *)

Theorem r3keep_wire {Q} (P : @policy fview ha (list bytes) Q) e :
  HIAdmit.Admissible (fun _ => HIAdmit.Wire) P -> (R3keep P e <-> R3sem P e).
Proof.
  intros Ad. assert (Ng : forall k x, k < p_last P -> ~ granted (p_st P k) x)
    by (intros k x L; exact (HIAdmit.not_granted _ P k x Ad L eq_refl)).
  rewrite (r3sem_char P e (proj1 Ad) (fun k x L => or_intror (Ng k x L))).
  split; [intros K; split; [exact K|intros k j i x Lk _ _ G; exfalso; exact (Ng k x Lk G)]|intros [K _]; exact K].
Qed.
