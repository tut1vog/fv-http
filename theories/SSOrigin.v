(** * SD241-SD250 (file SSOrigin): Semantic Soundness I, what an SD 1.0
      violation says about an independent origin guarantee

    SD-II-E (docs/sd-ii-e-v1.md).  The question is
    [~ SD10 e -> ~ S e]: when SD 1.0 reports a boundary violation on a
    PAIR execution (writes [ws], back end [be], [fuel] reads; observation
    [HSDomain.pi]), is an independent security guarantee [S] violated?

    SD242, the independent guarantee.  It is stated from the back end's
    processing duty, on what the back end processes (the method, target
    and content of each request it acts on, [Refine.observed]) and what
    the client sent ([Refine.forwarded]); no byte position, anchor,
    footprint, [Owns], [HopSI] or [Exclusive] occurs in it:
    - [OriginSafe]: every request the back end processes is one the client
      sent, with that content (RFC 9112 Section 11.2: no request is
      "hidden" from the sender's view);
    - [UniqueSafe]: distinct processed requests come from distinct sent
      requests (no sent request is processed twice);
    - [IsoSafe]: the sequence of requests the back end reads (parses and
      commits) is a prefix of the sent sequence, each as sent; it may stop
      (a reject, a close).  It is about the read sequence, not the order in
      which an application executes requests (RFC 9112 Section 9.3.2 allows
      safe pipelined requests to be processed in parallel).
    SDII-F25: all three are about the observed content (method, target,
    content: [Refine.obs]); two requests with the same content cannot be
    told apart, so these are content-level guarantees, not the origin of
    a processing event.  [IsoSafe] is
      [SCChar.PairX] ([iso_pairx]); it gives the other two
      ([iso_origin], [iso_unique]).

    SD243-SD245, without a condition on the reader: none of SD 1.0's three
    violation readings ([DAExternal.Hidden], [Overread], [DupRead]) forces
    a violation of any of the three guarantees.  [hidden_safe],
    [overread_safe] (SC's [be_close]: answer and close),
    [dupread_safe]: each reading occurs on an execution that satisfies
    [IsoSafe] (hence all three).  So for an arbitrary back end SD 1.0 is
    not sound for these guarantees.

    The positive result.  [ConsHonest W be]: whenever the back end, at the
    start of a write of [W], reports that write's request, it consumed
    exactly that write.  It says nothing about reads that report another
    request, and it is a property of the reader alone relative to the
    sender's messages; [faithful_cons] (every faithful reader has it).
    [cons_sound]: under [ConsHonest], [IsoSafe] gives SD 1.0 and a full
    last read, so [cons_violation]: an SD 1.0 violation is a violation of
    [IsoSafe] (one direction only).  [cons_needed]: the three witnesses
    are outside [ConsHonest]; this does not show that it is necessary.
    SDII-F26, [cons_nontrivial]: a reader that is not faithful, is
    [ConsHonest] on [qw_ok] and violates SD 1.0 on compliant writes, so
    the premise of [cons_violation] can be met.

    SD246: [be_close]'s violation is an observation of consumption, not of
    processing: the bytes it discards on close are consumed ([pi] is
    faithful to the reader function) but not processed as part of any
    request.  See docs/sd-ii-e-v1.md for the HS observation results
    ([HSObs.keep_yes_observation_artifact]).

    SD247, Proposition C: [early_stop]: an execution that satisfies
    [IsoSafe] and SD 1.0 and not [H1Joint.R1Exact]: the reader stops one
    byte before the end of the last request (an abstract reader, not
    shown to be an RFC execution).  Under [ConsHonest], [IsoSafe] gives
    [R1Exact] too ([cons_r1exact]); the converse is not proved.

    The back ends of the witnesses are abstract functions on bytes, not
    models of any implementation; nothing here is reproduced outside the
    model.  No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev SDCorrespondence SDGeneric SDTrans SDGenericH1 SDAudit
  HSDomain SCPair SCChar DAExternal H1Joint H1Exact.
From FvHttp Require Refine TSCand.
Import ListNotations.

(** ** SD242: the independent guarantees *)
Definition proc (ws : list qwrite) (be : backend) (fuel : nat) : list Refine.obs := Refine.observed be fuel ws.
Definition sent (ws : list qwrite) : list Refine.obs := Refine.forwarded ws.
Definition o0 : Refine.obs := ([], [], []).

Definition OriginSafe ws be fuel : Prop := forall o, In o (proc ws be fuel) -> In o (sent ws).

Definition UniqueSafe ws be fuel : Prop :=
  exists f : nat -> nat, (forall j, j < length (proc ws be fuel) -> f j < length (sent ws) /\ nth (f j) (sent ws) o0 = nth j (proc ws be fuel) o0) /\
    (forall j k, j < length (proc ws be fuel) -> k < length (proc ws be fuel) -> f j = f k -> j = k).

Definition IsoSafe ws be fuel : Prop :=
  exists k, k <= length (sent ws) /\ proc ws be fuel = firstn k (sent ws).

Lemma iso_pairx ws be fuel : IsoSafe ws be fuel <-> PairX ws be fuel.
Proof. reflexivity. Qed.

Lemma iso_origin ws be fuel : IsoSafe ws be fuel -> OriginSafe ws be fuel.
Proof. intros (k & _ & E) o I. rewrite E in I. exact (in_firstn_l _ _ _ I). Qed.

Lemma iso_unique ws be fuel : IsoSafe ws be fuel -> UniqueSafe ws be fuel.
Proof.
  intros (k & Lk & E). exists (fun j => j). split; [|auto].
  intros j Lj. rewrite E in Lj |- *. rewrite length_firstn in Lj. split; [lia|].
  rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia].
Qed.

(** ** The condition on the reader *)
Definition ConsHonest (W : qwrite -> Prop) (be : backend) : Prop :=
  forall w y m t b r, W w -> be (qw_bytes w ++ y) = Some (m, t, b, r) -> (m, t, b) = qw_view w -> r = y.

Lemma faithful_cons W be : faithful_on W be -> ConsHonest W be.
Proof.
  intros [_ F] w y m t b r Hw B _. specialize (F w y Hw). rewrite B in F. destruct F as (_ & _ & _ & E). exact E.
Qed.

Lemma cons_prefix W be : ConsHonest W be -> forall fuel ws off, Forall W ws ->
  Refine.obs_prefix (be_stream be fuel (qstream ws)) (map qw_view ws) ->
  exists k, k <= length ws /\ rends be fuel off (qstream ws) = firstn k (cums off ws).
Proof.
  intros C. induction fuel as [|f IH]; intros ws off F (k & Lk & E); [exists 0; split; [lia|reflexivity]|].
  destruct ws as [|w ws].
  - exists 0. split; [lia|]. cbn [qstream flat_map rends] in *. cbn [be_stream] in E.
    destruct (be []) as [[[[m t] b] r]|]; [|reflexivity]. destruct k; discriminate E.
  - inversion F as [|w0 ws0 Hw Hws]; subst. change (qstream (w :: ws)) with (qw_bytes w ++ qstream ws) in *.
    cbn [rends be_stream] in *. destruct (be (qw_bytes w ++ qstream ws)) as [[[[m t] b] r]|] eqn:B;
      [|exists 0; split; [lia|reflexivity]].
    destruct k as [|k]; [discriminate E|]. cbn [firstn map] in E.
    assert (E1 : (m, t, b) = qw_view w) by (apply (f_equal (@hd_error Refine.obs)) in E; cbn in E; congruence).
    assert (E2 : be_stream be f r = firstn k (map qw_view ws)) by (apply (f_equal (@tl Refine.obs)) in E; exact E).
    pose proof (C w _ m t b r Hw B E1) as ->.
    assert (Lk0 : k <= length (map qw_view ws)) by (rewrite length_map in *; cbn [length] in Lk; lia).
    destruct (IH ws (off + length (qw_bytes w)) Hws (ex_intro _ k (conj Lk0 E2))) as (k' & Lk' & E').
    exists (S k'). split; [cbn; lia|]. cbn [cums firstn].
    replace (length (qw_bytes w ++ qstream ws) - length (qstream ws)) with (length (qw_bytes w)) by (rewrite length_app; lia).
    rewrite E'. reflexivity.
Qed.

Lemma length_cums ws : forall off, length (cums off ws) = length ws.
Proof. induction ws as [|w ws IH]; intros off; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

(** Under [ConsHonest], processing in order as sent gives SD 1.0, and the
    last read is full. *)
Theorem cons_sound W be ws fuel : ConsHonest W be -> Forall W ws -> IsoSafe ws be fuel ->
  SD10pos ws be fuel /\ Full (cums 0 ws) (pi_ends ws be fuel).
Proof.
  intros C F I. destruct (cons_prefix W be C fuel ws 0 F I) as (k & Lk & E).
  assert (P : exists k, k <= length (cums 0 ws) /\ pi_ends ws be fuel = firstn k (cums 0 ws)).
  { exists k. unfold pi_ends. rewrite length_cums. split; [exact Lk|exact E]. }
  apply prefix_aligned in P as [A Fu]. split; [apply sd10_aligned, A|exact Fu].
Qed.

(** The contrapositive: an SD 1.0 violation on a [ConsHonest] reader is a
    violation of [IsoSafe]. *)
Corollary cons_violation W be ws fuel : ConsHonest W be -> Forall W ws -> ~ SD10 ws be fuel -> ~ IsoSafe ws be fuel.
Proof. intros C F N I. apply N, sd10_of_pos. exact (proj1 (cons_sound W be ws fuel C F I)). Qed.

Corollary cons_r1exact W be ws fuel : ConsHonest W be -> Forall W ws -> IsoSafe ws be fuel ->
  R1Exact (ends_spans (cums 0 ws)) (ends_spans (pi_ends ws be fuel)).
Proof. intros C F I. apply pi_r1exact. exact (cons_sound W be ws fuel C F I). Qed.

(** ** SD243-SD245: each reading without a violation *)
Definition v_get := qw_view w_get.
Definition ret (x : bytes) : option (bytes * bytes * bytes * bytes) := Some (qw_m w_get, qw_t w_get, qw_body w_get, x).

Lemma length_w_get : length (qw_bytes w_get) = 26.
Proof. vm_compute. reflexivity. Qed.

(** SD243: the first read stops one byte short, the second starts there. *)
Definition be_hid : backend := fun x =>
  if length x =? 52 then ret (skipn 25 x) else if length x =? 27 then ret [] else None.

Theorem hidden_safe : let ws := [w_get; w_get] in
  Hidden (hw (pi ws be_hid 2)) (hr (pi ws be_hid 2)) /\ IsoSafe ws be_hid 2 /\ ~ SD10 ws be_hid 2.
Proof.
  intros ws. assert (E : pi ws be_hid 2 = Hop (h1_w [26; 52]) (h1_r [25; 52] [25; 52])) by (vm_compute; reflexivity).
  assert (H : Hidden (hw (pi ws be_hid 2)) (hr (pi ws be_hid 2))).
  { rewrite E. cbn [hw hr]. exists (RM 25 (iv 25 52)). split; [right; left; reflexivity|].
    intros w Iw. cbn in Iw. destruct Iw as [<-|[<-|[]]]; cbn; discriminate. }
  split; [exact H|]. split.
  - exists 2. split; [cbn; lia|]. vm_compute. reflexivity.
  - intros S. apply S. apply hidden_bv. exact H.
Qed.

(** SD244: SC's [be_close] answers the first request and closes: it
    consumes the second request's bytes and processes nothing of them. *)
Theorem overread_safe : let ws := [w_get; w_get] in
  Overread (hw (pi ws be_close 3)) (hr (pi ws be_close 3)) /\ IsoSafe ws be_close 3 /\ ~ SD10 ws be_close 3.
Proof.
  intros ws. assert (O : Overread (hw (pi ws be_close 3)) (hr (pi ws be_close 3))).
  { unfold ws. rewrite pi_close_eq. cbn [hw hr]. exists (RM 0 (iv 0 52)), (WM 0 0 (iv 0 26)), 30.
    split; [left; reflexivity|]. split; [left; reflexivity|]. split; [reflexivity|]. cbn. unfold iv. split; [split; lia|intros [_ L]; lia]. }
  split; [exact O|]. split.
  - apply iso_pairx. apply (proj1 (proj1 (sys_forms qw_ok_ctl be_close)) be_close_pair).
    constructor; [exact w_get_ctl|constructor; [exact w_get_ctl|constructor]].
  - intros S. apply S. unfold ws in *. rewrite pi_close_eq in *. cbn [hw hr] in O. apply overread_bv; [|exact O].
    intros w w' Iw Iw' A. cbn in Iw, Iw'.
    destruct Iw as [<-|[<-|[]]], Iw' as [<-|[<-|[]]]; cbn in A; congruence.
Qed.

(** SD245: a read that consumes nothing, twice: both start at the first write. *)
Definition be_dup : backend := fun x => if length x =? 52 then ret x else None.

Theorem dupread_safe : let ws := [w_get; w_get] in
  DupRead (hr (pi ws be_dup 2)) /\ IsoSafe ws be_dup 2 /\ ~ SD10 ws be_dup 2.
Proof.
  intros ws. assert (E : pi ws be_dup 2 = Hop (h1_w [26; 52]) (h1_r [0; 0] [0; 0])) by (vm_compute; reflexivity).
  assert (D : DupRead (hr (pi ws be_dup 2))).
  { rewrite E. cbn [hr]. exists 0, 1, (RM 0 (iv 0 0)), (RM 0 (iv 0 0)). split; [reflexivity|split; [reflexivity|split; [reflexivity|discriminate]]]. }
  split; [exact D|]. split.
  - exists 2. split; [cbn; lia|]. vm_compute. reflexivity.
  - intros S. apply S. apply dupread_bv. exact D.
Qed.

(** None of the three back ends is [ConsHonest] on the write class of the
    witnesses: the condition of [cons_sound] cannot be dropped. *)
Theorem cons_needed : ~ ConsHonest qw_ok_ctl be_hid /\ ~ ConsHonest qw_ok_ctl be_close /\ ~ ConsHonest qw_ok_ctl be_dup.
Proof.
  split; [|split]; intros C.
  - assert (R := C w_get (qw_bytes w_get) _ _ _ _ w_get_ctl eq_refl eq_refl).
    apply (f_equal (@length _)) in R. vm_compute in R. discriminate R.
  - destruct (proj2 sdpair_not_sd10) as [Fw B]. apply (cons_violation qw_ok_ctl be_close _ 3 C Fw); [|apply overread_safe].
    intros S. apply sd10_iff_pos in S. apply sd10_of_pos in S. exact (S B).
  - assert (R := C w_get (qw_bytes w_get) _ _ _ _ w_get_ctl eq_refl eq_refl).
    apply (f_equal (@length _)) in R. vm_compute in R. discriminate R.
Qed.

(** ** SDII-F26: [ConsHonest] is not only [faithful_on]

    [be_greedy] frames like the RFC parser and then takes one more byte
    into the content when anything follows.  It reports a sent request
    only when nothing follows, and then it consumed exactly that request,
    so it is [ConsHonest] on [qw_ok]; it is not faithful
    ([greedy_not_faithful]), so [SCPair.core_both] does not cover it; and
    on two compliant GETs it violates SD 1.0 ([cons_nontrivial]).  So the
    premise of [cons_violation] is met by a reader on compliant writes. *)
Definition be_greedy : backend := fun x =>
  match be_spec strict x with
  | Some (m, t, b, c :: r) => Some (m, t, b ++ [c], r)
  | Some (m, t, b, []) => Some (m, t, b, [])
  | None => None
  end.

Lemma greedy_cons : ConsHonest qw_ok be_greedy.
Proof.
  intros w y m t b r Hw B E. pose proof (proj2 (faithful_spec strict) w y Hw) as F.
  unfold be_greedy in B. destruct (be_spec strict (qw_bytes w ++ y)) as [[[[m0 t0] b0] r0]|]; [|discriminate B].
  destruct F as (_ & _ & -> & ->). destruct y as [|c y].
  - injection B as _ _ _ <-. reflexivity.
  - injection B as _ _ Eb _. unfold qw_view in E. injection E as _ _ Eb'. subst b.
    apply (f_equal (@length _)) in Eb'. rewrite length_app in Eb'. cbn in Eb'. lia.
Qed.

Lemma greedy_not_faithful : ~ faithful_on qw_ok be_greedy.
Proof.
  intros [_ F]. specialize (F w_get [x41] w_get_ok). vm_compute in F. destruct F as (_ & _ & E & _). discriminate E.
Qed.

Theorem cons_nontrivial : ConsHonest qw_ok be_greedy /\ Forall qw_ok [w_get; w_get] /\ ~ SD10 [w_get; w_get] be_greedy 2.
Proof.
  split; [exact greedy_cons|]. split; [constructor; [exact w_get_ok|constructor; [exact w_get_ok|constructor]]|].
  intros S. apply sd10_iff_pos, sd10_aligned in S. assert (E : pi_ends [w_get; w_get] be_greedy 2 = [27; 52]) by (vm_compute; reflexivity).
  rewrite E in S. assert (Ec : cums 0 [w_get; w_get] = [26; 52]) by (vm_compute; reflexivity). rewrite Ec in S.
  destruct S as (_ & A & _). specialize (A 0 ltac:(cbn; lia)). discriminate A.
Qed.

(** ** SD247, Proposition C: SD 1.0 and the guarantee without [R1Exact] *)
Definition be_early : backend := fun x => if length x =? 26 then ret (skipn 25 x) else None.

Theorem early_stop : let ws := [w_get] in
  IsoSafe ws be_early 2 /\ SD10pos ws be_early 2 /\ ~ R1Exact (ends_spans (cums 0 ws)) (ends_spans (pi_ends ws be_early 2)).
Proof.
  intros ws. assert (Ec : cums 0 ws = [26]) by (vm_compute; reflexivity).
  assert (Ee : pi_ends ws be_early 2 = [25]) by (vm_compute; reflexivity).
  assert (S : SD10pos ws be_early 2).
  { apply sd10_aligned. rewrite Ec, Ee. split; [cbn; lia|]. split; [intros j L; cbn in L; lia|].
    intros [|j] L; cbn in *; lia. }
  split; [exists 1; split; [cbn; lia|vm_compute; reflexivity]|]. split; [exact S|].
  intros R. apply pi_r1exact in R as [_ F]. rewrite Ec, Ee in F. specialize (F 0 eq_refl). discriminate F.
Qed.
