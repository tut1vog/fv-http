(** * SD-II-S, second round: more historical facts on the frozen HCC v1

    As in [SHist1], each unit is a predicate on one hop of an
    [HCCv1.Observation], and the theorems derive [HCCv1.Viol] on any
    well-formed observation.  HCC v1 is not changed.

    - PH-05 (F-058, F-210, F-226, F-227) and PH-18 (F-140, F-141, F-143):
      the reader leaves the writer's content unread and starts its next
      request where the writer's content starts: [BodyAsNext],
      [body_next] on the upstream hop, [body_next_client] on a client
      hop.
    - PH-19 (F-017, F-018): the reader ends the writer's request early
      and starts its next request at that point: [EarlyCut], [early_cut].
    - PH-03 (F-148, F-149, F-261) and PH-07 (F-150, F-151): a relevant
      component's division conflicts with the reader's reads:
      [ComponentSplit], [component_split].
    - PH-06, PH-22: a read that runs over the start of the writer's next
      request: [ReadOver], [read_over].
    - PH-10 (F-088; F-200, F-201): the writer's and the reader's field
      lists of one request differ: [FieldSplit], [field_split].
    - PH-54 (F-224, F-225) is [SHist1.TargetSplit] with HCC v1's fixed
      target identity; the derivation is [SHist1.ph13].

    The three request facts first give [ReadInside], the boundary shape of
    PH-01 written directly on the observation; [read_inside] derives the
    violation from it, the 408 exception included. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1 SHist1.
From FvHttp Require SLHist SNSource RHcc RHop3 RHist5.
Import ListNotations.

(** ** Generic: the boundary shapes on one hop *)
Section Gen.
  Context {V : Type} (ok : V -> V -> Prop).

  (** Some read starts strictly inside some written request and is not
      empty (PH-01's shape, [SLHist.StartInside]). *)
  Definition ReadInsideO (o : @iobs V) : Prop :=
    exists w, iw o = Some w /\ SLHist.StartInside (map fst w) (map fst (ir o)).

  (** Some read runs over the start of a written request
      ([SNSource.Straddles]). *)
  Definition ReadOverO (o : @iobs V) : Prop :=
    exists w, iw o = Some w /\ SNSource.Straddles (map fst w) (map fst (ir o)).

  (** The writer's request [j] is [(a, b)] with its content starting at
      [a + n], not empty; a read of the reader starts exactly there and is
      not empty. *)
  Definition BodyAsNextO (qs : V -> option nat) (o : @iobs V) : Prop :=
    exists w j a b v n s' v', iw o = Some w /\ nth_error w j = Some ((a, b), v) /\ qs v = Some n /\ 0 < n /\ a + n < b /\
      In (s', v') (ir o) /\ fst s' = a + n /\ fst s' < snd s'.

  (** The writer's request [j] is [(a, b)]; the reader's request [j] is
      [(a, b')] and ends early, [b' < b]; a read of the reader starts at
      [b'] and is not empty. *)
  Definition EarlyCutO (o : @iobs V) : Prop :=
    exists w j a b v b' v' s'' v'', iw o = Some w /\ nth_error w j = Some ((a, b), v) /\
      nth_error (ir o) j = Some ((a, b'), v') /\ a < b' < b /\ In (s'', v'') (ir o) /\ fst s'' = b' /\ fst s'' < snd s''.

  Lemma inside_of (o : @iobs V) w k a b j c d : iw o = Some w -> nth_error (map fst w) k = Some (a, b) ->
    nth_error (map fst (ir o)) j = Some (c, d) -> c < d -> a < c < b -> ReadInsideO o.
  Proof.
    intros Ew Nw Nr L I. exists w. split; [exact Ew|]. exists j, k.
    split; [apply nth_error_Some; rewrite Nr; discriminate|]. split; [apply nth_error_Some; rewrite Nw; discriminate|].
    rewrite (nth_error_nth _ _ _ Nr), (nth_error_nth _ _ _ Nw). cbn. lia.
  Qed.

  Lemma in_read (o : @iobs V) s v : In (s, v) (ir o) -> exists j, nth_error (map fst (ir o)) j = Some s.
  Proof. intros I. apply In_nth_error in I as (j & N). exists j. rewrite nth_error_map, N. reflexivity. Qed.

  Lemma body_inside qs (o : @iobs V) : BodyAsNextO qs o -> ReadInsideO o.
  Proof.
    intros (w & j & a & b & v & n & [c d] & v' & Ew & Nw & _ & P & L & I & F & Ne). cbn in F, Ne.
    destruct (in_read o _ _ I) as (j' & Nr). apply (inside_of o w j a b j' c d Ew); [rewrite nth_error_map, Nw; reflexivity|exact Nr|exact Ne|lia].
  Qed.

  Lemma cut_inside (o : @iobs V) : EarlyCutO o -> ReadInsideO o.
  Proof.
    intros (w & j & a & b & v & b' & v' & [c d] & v'' & Ew & Nw & _ & L & I & F & Ne). cbn in F, Ne.
    destruct (in_read o _ _ I) as (j' & Nr). apply (inside_of o w j a b j' c d Ew); [rewrite nth_error_map, Nw; reflexivity|exact Nr|exact Ne|lia].
  Qed.

  (** The 408 exception changes only the writer's records, not the reads. *)
  Lemma inside_not_hccixr (o : @iobs V) xs rend rst : ReadInsideO o -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros (w & Ew & S) [X|(c & i & s & _ & X & _)].
    - exact (RHop3.hcci_no_start_inside ok o w Ew (RHist5.hccix_hcci' ok o xs X) S).
    - exact (RHop3.hcci_no_start_inside ok (strip o c) w Ew (RHist5.hccix_hcci' ok _ xs X) S).
  Qed.

  Lemma over_not_hccixr (o : @iobs V) xs rend rst : ReadOverO o -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros (w & Ew & S) [X|(c & i & s & _ & X & _)].
    - exact (RHop3.hcci_no_straddles ok o w Ew (RHist5.hccix_hcci' ok o xs X) S).
    - exact (RHop3.hcci_no_straddles ok (strip o c) w Ew (RHist5.hccix_hcci' ok _ xs X) S).
  Qed.

  (** A relevant component whose division conflicts with the reads: the
      unified verdict of [RHccI.xparse_start_inside] and
      [RHccI.xparse_two_in_one], for a component anywhere in the list. *)
  Definition CompSplitO (o : @iobs V) (xs : list cobs) : Prop :=
    exists c, In c xs /\ Relevant c /\
      (SLHist.StartInside (cdiv c) (map fst (ir o)) \/ SLHist.TwoInOne (cdiv c) (map fst (ir o))).

  Lemma comp_not_hccix (o : @iobs V) xs : CompSplitO o xs -> ~ HCCIx ok o xs.
  Proof.
    intros (c & I & Rc & S) (H & (Ex & Ne) & _ & R & F). rewrite Forall_forall in F. pose proof (F c I Rc) as Ac.
    destruct S as [S|S].
    - exact (RHcc.aligned_no_start_inside _ _ _ Ex Ne Ac (readsI_aligned ok o H R) S).
    - exact (RHcc.aligned_no_two_in_one _ _ _ Ex Ne Ac (readsI_aligned ok o H R) S).
  Qed.

  Lemma comp_not_hccixr (o : @iobs V) xs rend rst : CompSplitO o xs -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros F [X|(c & i & s & _ & X & _)]; [exact (comp_not_hccix o xs F X)|].
    apply (comp_not_hccix (strip o c) xs); [exact F|exact X].
  Qed.
End Gen.

(** ** On the observation *)
Definition ReadInside (e : Observation) : Prop := ReadInsideO (up_of e).
Definition ReadOver (e : Observation) : Prop := ReadOverO (up_of e).

(** PH-05: the front-end forwards the content per Content-Length; the
    back-end ignores it and takes the content as the start of the next
    request (F-058, F-227, F-210).  PH-18: the reader skips the content
    on a cache hit and takes it as the beginning of the next request
    (F-140, F-141, F-143). *)
Definition BodyAsNext (e : Observation) : Prop := BodyAsNextO qs (up_of e).

(** PH-19: the back-end stopped the downgraded request early, the rest
    is the start of another request (F-018). *)
Definition EarlyCut (e : Observation) : Prop := EarlyCutO (up_of e).

(** PH-03, PH-07: the firewall's division of the same input, a relevant
    component of the hop into the web server (F-149, F-151). *)
Definition ComponentSplit (e : Observation) : Prop := CompSplitO (up_of e) (ux (hx e)).

Lemma client_hccixr (e : Observation) c o xs : Consistent e -> nth_error (cs (hx e)) c = Some (o, xs) ->
  HCCIxR qok o xs (fst (crs_at (h5 e) c)) (snd (crs_at (h5 e) c)).
Proof. intros (((Cc & _) & _) & _) N. exact (Cc c o xs N). Qed.

Theorem read_inside e : WF e -> ReadInside e -> Viol e.
Proof. intros W F. split; [exact W|]. intros C. exact (inside_not_hccixr qok _ _ _ _ F (up_hccixr e C)). Qed.

Theorem read_over e : WF e -> ReadOver e -> Viol e.
Proof. intros W F. split; [exact W|]. intros C. exact (over_not_hccixr qok _ _ _ _ F (up_hccixr e C)). Qed.

Theorem body_next e : WF e -> BodyAsNext e -> Viol e.
Proof. intros W F. exact (read_inside e W (body_inside qs _ F)). Qed.

Theorem early_cut e : WF e -> EarlyCut e -> Viol e.
Proof. intros W F. exact (read_inside e W (cut_inside _ F)). Qed.

(** PH-18 when the reader is the proxy: the same fact on a client hop. *)
Theorem body_next_client e c o xs : WF e -> nth_error (cs (hx e)) c = Some (o, xs) -> BodyAsNextO qs o -> Viol e.
Proof.
  intros W N F. split; [exact W|]. intros C. exact (inside_not_hccixr qok _ _ _ _ (body_inside qs _ F) (client_hccixr e c o xs C N)).
Qed.

Theorem component_split e : WF e -> ComponentSplit e -> Viol e.
Proof. intros W F. split; [exact W|]. intros C. exact (comp_not_hccixr qok _ _ _ _ F (up_hccixr e C)). Qed.

(** PH-10: one request, the front-end's fields and the back-end's fields
    differ (F-088: the load balancer does not see the obfuscated Host, the
    back-end does). *)
Definition FieldSplit (e : Observation) : Prop :=
  exists w j sp v sp' v' f f', iw (up_of e) = Some w /\ nth_error w j = Some (sp, v) /\ nth_error (ir (up_of e)) j = Some (sp', v') /\
    qf v = Some f /\ qf v' = Some f' /\ ~ fsame f f'.

Theorem field_split e : WF e -> FieldSplit e -> Viol e.
Proof.
  intros W (w & j & sp & v & sp' & v' & f & f' & Ew & Nw & Nr & F & F' & N). split; [exact W|]. intros C.
  apply (role_not_hccixr qok (up_of e) (ux (hx e)) (fst (urs (h5 e))) (snd (urs (h5 e))) w j sp v sp' v' Ew Nw Nr); [|exact (up_hccixr e C)].
  intros (_ & _ & A & _). exact (N (A f f' F F')).
Qed.

(** PH-54 uses PH-13's fact and derivation. *)
Theorem ph54 e : WF e -> TargetSplit e -> Viol e.
Proof. exact (ph13 e). Qed.

Theorem controls2 e : Safe e -> ~ ReadInside e /\ ~ ReadOver e /\ ~ BodyAsNext e /\ ~ EarlyCut e /\ ~ ComponentSplit e /\ ~ FieldSplit e.
Proof.
  intros S. pose proof (proj1 S) as W.
  assert (N : forall P : Prop, (P -> Viol e) -> ~ P) by (intros P D F; exact (proj1 (verdicts_disjoint e) (conj S (D F)))).
  split; [exact (N _ (read_inside e W))|split; [exact (N _ (read_over e W))|split; [exact (N _ (body_next e W))|]]].
  split; [exact (N _ (early_cut e W))|split; [exact (N _ (component_split e W))|exact (N _ (field_split e W))]].
Qed.
