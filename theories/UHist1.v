(** * SD-II-U-I: communication inconsistency from limited historical facts

    The object is the frozen HCC-X v0.1, here its HTTP/1.1 instance
    [XOneH1B]; nothing of it changes.  Two kinds of result:

    - Violation from few facts, for every observation that has them.  The
      historical sources state which messages each side took, rarely the
      exact positions of every read.  The theorems below need only:
      a complete record of what the writer wrote, and one complete take
      of the reader that is not one of the written messages.  Three ways
      the sources say that, each enough by itself:
      [same_start_viol] (the reader ended a request earlier or later than
      the writer did: "the back end ended the request content early",
      "the back end took the start of the next request as content"),
      [starts_inside_viol] (the reader began a request inside a written
      one: "the rest was treated as a new request"), and
      [more_reads_viol] (the reader took more requests than the writer
      wrote).  Where the next read begins, the content of the remainder,
      and any later consequence are not needed.

    - A safe history that has every confirmed fact of a unit, for the
      units whose facts do not settle the inconsistency
      ([w29_safe], [w30_safe], [w53_safe], [w54_safe], [w04_safe]).  Each
      [Facts*] predicate states, on the observation, what the cited facts
      confirm; the report gives the correspondence fact by fact.  These
      witnesses are the mathematical basis for "the evidence does not
      suffice", not the needs of a proof route. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 RHop4 RField5 RResp5 XOneView XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require H1Joint SMCore HCCv1Ex.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** Violation from few facts *)

(** A complete take that is no written message, with the writer's record
    complete, is a violation of any well-formed observation. *)
Theorem unmatched_viol o x : HWF o -> bwc (hq o) = true -> In x (br (hq o)) -> ~ In (bsp x) (map bsp (bw (hq o))) -> HViol o.
Proof.
  intros W C X N. split; [exact W|]. split.
  - right; left. split; [exact C|left; exists x; auto].
  - intros k _. right; left. split; [exact C|left; exists x; auto].
Qed.

Lemma nth_in_map (l : list (nat * nat * option nat * hv)) i : i < length l -> nth i (map bsp l) (0, 0) = bsp (nth i l ((0, 0), None, vnone)).
Proof. intros L. rewrite <- (map_nth bsp l ((0, 0), None, vnone) i). reflexivity. Qed.

(** In a sequential record, a span is fixed by its start. *)
Lemma seq_same_start (l : list (nat * nat)) a b : Seq l -> In a l -> In b l -> fst a = fst b -> a = b.
Proof.
  intros (E & N) A B F. apply In_nth with (d := (0, 0)) in A as (i & I & <-). apply In_nth with (d := (0, 0)) in B as (j & J & <-).
  destruct (Nat.lt_trichotomy i j) as [L|[<-|L]]; [|reflexivity|].
  - specialize (E i j L J). specialize (N i I). lia.
  - specialize (E j i L I). specialize (N j J). lia.
Qed.

(** A span starting strictly inside a span of a sequential record is not
    in it. *)
Lemma seq_inside (l : list (nat * nat)) a s : Seq l -> In a l -> fst a < fst s < snd a -> ~ In s l.
Proof.
  intros (E & N) A R S. apply In_nth with (d := (0, 0)) in A as (i & I & <-). apply In_nth with (d := (0, 0)) in S as (j & J & <-).
  destruct (Nat.lt_trichotomy i j) as [L|[<-|L]].
  - specialize (E i j L J). lia.
  - lia.
  - specialize (E j i L I). specialize (N j J). lia.
Qed.

(** The reader took a request starting where a written one starts and
    ending elsewhere: early end (content cut short) or late end (the next
    request's start taken as content). *)
Theorem same_start_viol o x y : HWF o -> bwc (hq o) = true -> In y (bw (hq o)) -> In x (br (hq o)) ->
  fst (bsp x) = fst (bsp y) -> snd (bsp x) <> snd (bsp y) -> HViol o.
Proof.
  intros W C Y X F D. apply (unmatched_viol o x W C X). intros M.
  destruct W as (_ & (Sw & _) & _).
  assert (Ey : bsp y = bsp x) by (apply (seq_same_start _ _ _ Sw); [apply in_map; exact Y|exact M|congruence]).
  apply D. rewrite Ey. reflexivity.
Qed.

(** The reader began a request strictly inside a written one: "the rest
    was treated as a new request". *)
Theorem starts_inside_viol o x y : HWF o -> bwc (hq o) = true -> In y (bw (hq o)) -> In x (br (hq o)) ->
  fst (bsp y) < fst (bsp x) < snd (bsp y) -> HViol o.
Proof.
  intros W C Y X R. apply (unmatched_viol o x W C X). destruct W as (_ & (Sw & _) & _).
  exact (seq_inside _ _ _ Sw (in_map _ _ _ Y) R).
Qed.

Lemma seq_nodup (l : list (nat * nat)) : Seq l -> NoDup l.
Proof.
  intros (E & N). apply (proj2 (NoDup_nth l (0, 0))). intros i j I J Q.
  destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [|exact L|].
  - specialize (E i j L J). specialize (N j J). rewrite Q in *. lia.
  - specialize (E j i L I). specialize (N i I). rewrite Q in *. lia.
Qed.

Definition span_dec : forall a b : nat * nat, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma dec_incl (l : list (nat * nat * option nat * hv)) (m : list (nat * nat)) :
  (exists x, In x l /\ ~ In (bsp x) m) \/ incl (map bsp l) m.
Proof.
  induction l as [|a l [(x & X & N)|I]]; cbn.
  - right. intros s [].
  - left. exists x. auto.
  - destruct (in_dec span_dec (bsp a) m) as [M|M].
    + right. intros s [<-|S]; auto.
    + left. exists a. auto.
Qed.

(** The reader took more requests than the writer wrote. *)
Theorem more_reads_viol o : HWF o -> bwc (hq o) = true -> length (bw (hq o)) < length (br (hq o)) -> HViol o.
Proof.
  intros W C L. destruct (dec_incl (br (hq o)) (map bsp (bw (hq o)))) as [(x & X & N)|A].
  - exact (unmatched_viol o x W C X N).
  - exfalso. destruct W as (_ & (_ & Sr & _) & _).
    pose proof (NoDup_incl_length (seq_nodup _ Sr) A) as I. rewrite !length_map in I. lia.
Qed.

(** ** The units' facts as violations *)

(** The writer's record complete and the reader's take of the same
    request ending earlier: PH-20 (F-022, the back end ends the request
    content early after the downgrade), PH-21 (F-062, the back end
    ignores the content length the front end forwarded), PH-32 (F-066,
    F-070, the server ignores the browser's content length). *)
Definition EarlyEnd (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y x, In y (bw (hq o)) /\ In x (br (hq o)) /\ fst (bsp x) = fst (bsp y) /\ snd (bsp x) < snd (bsp y).
(** Ending later: PH-06 (F-095, the back end takes the start of the
    second request as the first request's content). *)
Definition LateEnd (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y x, In y (bw (hq o)) /\ In x (br (hq o)) /\ fst (bsp x) = fst (bsp y) /\ snd (bsp y) < snd (bsp x).
(** Ending elsewhere: PH-03's forwarding instance (F-001, F-002: the
    front end forwards by one Content-Length, the back end reads by the
    other). *)
Definition OtherEnd (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y x, In y (bw (hq o)) /\ In x (br (hq o)) /\ fst (bsp x) = fst (bsp y) /\ snd (bsp x) <> snd (bsp y).
(** Beginning inside: PH-33's Varnish instance (F-073, the half read
    later as a new request). *)
Definition RestAsNew (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y x, In y (bw (hq o)) /\ In x (br (hq o)) /\ fst (bsp y) < fst (bsp x) < snd (bsp y).

Theorem early_end o : HWF o -> EarlyEnd o -> HViol o.
Proof. intros W (C & y & x & Y & X & F & L). apply (same_start_viol o x y W C Y X F). lia. Qed.
Theorem late_end o : HWF o -> LateEnd o -> HViol o.
Proof. intros W (C & y & x & Y & X & F & L). apply (same_start_viol o x y W C Y X F). lia. Qed.
Theorem other_end o : HWF o -> OtherEnd o -> HViol o.
Proof. intros W (C & y & x & Y & X & F & L). exact (same_start_viol o x y W C Y X F L). Qed.
Theorem rest_as_new o : HWF o -> RestAsNew o -> HViol o.
Proof. intros W (C & y & x & Y & X & R). exact (starts_inside_viol o x y W C Y X R). Qed.

(** ** Safe histories with every confirmed fact *)

Definition fin1 := [(0, Ended)].
Definition one (q : hv) (r : hv) : hobs :=
  HObs (BDir [((0, 10), Some 0, q)] [((0, 10), Some 0, q)] None true true)
       (BDir [((0, 5), Some 0, r)] [((0, 5), Some 0, r)] None true true)
       [] fin1 fin1 fin1 fin1 External External false.

(** PH-29 (F-043): the proxy forwards a method containing a space.  The
    condition of F-043 (the back end tolerating extra content at the end
    of the request line) is not a confirmed fact; a back end that reads
    the same request is a safe history. *)
Definition Facts29 (o : hobs) : Prop :=
  exists y m, In y (bw (hq o)) /\ h1m (bval y) = Some m /\ In SP m /\ exists x, In x (br (hq o)) /\ bsp x = bsp y.
Definition m29 : bytes := HFUri.B "GET /admin x".
Definition q29 : hv := HV (h1k qa) (Some m29) (h1t qa) (h1f qa) (h1c qa) (h1tr qa) (h1st qa) None None None.
Definition o29 : hobs := one q29 (resp 200 [] (Some m29) false).

Theorem w29_safe : Facts29 o29 /\ HSafe o29.
Proof.
  split.
  - exists ((0, 10), Some 0, q29), m29. split; [left; reflexivity|split; [reflexivity|split; [vm_compute; tauto|]]].
    exists ((0, 10), Some 0, q29). split; [left; reflexivity|reflexivity].
  - apply hsafe_of_safe.
    + apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
    + meth.
    + reflexivity.
    + reflexivity.
    + excl.
    + excl.
    + nobound.
    + nobound.
    + nocomp.
Qed.

(** PH-30 (F-045): the front end forwards a field whose name begins with
    a space.  The condition (the back end folding it as a continuation
    line) is not a confirmed fact; a back end that reads the same fields
    is a safe history. *)
Definition Facts30 (o : hobs) : Prop :=
  exists y fs n v, In y (bw (hq o)) /\ h1f (bval y) = Some fs /\ In (n, v) fs /\ hd_error n = Some SP /\
    exists x, In x (br (hq o)) /\ bsp x = bsp y.
Definition f30 : list field := [(HFUri.B "Host", HFUri.B "a"); (HFUri.B " X-Internal", HFUri.B "1")].
Definition q30 : hv := HV (h1k qa) (h1m qa) (h1t qa) (Some f30) (h1c qa) (h1tr qa) (h1st qa) None None None.
Definition o30 : hobs := one q30 (r200 false).

Theorem w30_safe : Facts30 o30 /\ HSafe o30.
Proof.
  split.
  - exists ((0, 10), Some 0, q30), f30, (HFUri.B " X-Internal"), (HFUri.B "1").
    split; [left; reflexivity|split; [reflexivity|split; [right; left; reflexivity|split; [reflexivity|]]]].
    exists ((0, 10), Some 0, q30). split; [left; reflexivity|reflexivity].
  - apply hsafe_of_safe.
    + apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
    + meth.
    + reflexivity.
    + reflexivity.
    + excl.
    + excl.
    + nobound.
    + nobound.
    + nocomp.
Qed.

(** PH-04 (F-242): the server takes the rest as a new request.  The
    writer on that connection is not given: a writer that wrote the two
    requests the server took is a safe history. *)
Definition Facts04 (o : hobs) : Prop := 2 <= length (br (hq o)).
Theorem w04_safe : Facts04 pipe /\ HSafe pipe.
Proof. split; [vm_compute; lia|exact h1b_pipeline]. Qed.

(** PH-15 (F-205, F-206), PH-16 (F-192, F-207), PH-53 (F-220 to F-222),
    PH-54 (F-224, F-225): the facts say how each side maps a path or a
    host to a resource, and (PH-15) that the proxy forwards the target
    unchanged; none says that the two sides parsed different targets.
    A history where both sides took the same request with the same
    target identity has every confirmed fact and is safe.  Whether a
    resource mapping that differs on the same target identity is a
    desync is a question of the definition's scope (SD-II-U-III), not of
    the evidence. *)
Definition SameTarget (o : hobs) : Prop :=
  exists y x, In y (bw (hq o)) /\ In x (br (hq o)) /\ bsp x = bsp y /\ h1t (bval x) = h1t (bval y) /\ h1t (bval y) <> None.
Theorem w_same_target : SameTarget pipe /\ HSafe pipe.
Proof.
  split; [|exact h1b_pipeline].
  exists ((0, 10), Some 0, qa), ((0, 10), Some 0, qa). split; [left; reflexivity|split; [left; reflexivity|split; [reflexivity|split; [reflexivity|discriminate]]]].
Qed.

(** ** Every history with the facts is unsafe
    Without assuming well-formedness: an ill-formed observation is not
    safe either. *)
Lemma viol_not_safe o : (HWF o -> HViol o) -> ~ HSafe o.
Proof. intros V (W & N & _). exact (N (proj2 (V W))). Qed.

Corollary early_end_unsafe o : EarlyEnd o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (early_end o W F). Qed.
Corollary late_end_unsafe o : LateEnd o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (late_end o W F). Qed.
Corollary other_end_unsafe o : OtherEnd o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (other_end o W F). Qed.
Corollary rest_as_new_unsafe o : RestAsNew o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (rest_as_new o W F). Qed.
Corollary more_reads_unsafe o : bwc (hq o) = true -> length (bw (hq o)) < length (br (hq o)) -> ~ HSafe o.
Proof. intros C L. apply viol_not_safe. intros W. exact (more_reads_viol o W C L). Qed.

(** ** U-I-D1: HCC-X v0.1 answers Gap where no safe complete history exists
    The front end wrote a request on [0, 10); the back end took a request
    on [0, 6) (the early end of PH-20, PH-21, PH-32).  The writer's record
    is not declared complete.  [early_end] shows that every complete
    well-formed history containing this write and this take is a
    violation, and [early_end_unsafe] that none is safe; yet on the
    partial observation itself HCC-X v0.1 answers Gap, because its
    boundary clause asks for a complete writer record although the write
    already recorded at the same start excludes every other write there
    ([seq_same_start]).  A candidate defect, recorded and not repaired
    (the frozen definition does not change). *)
Definition o_early : hobs :=
  HObs (BDir [((0, 10), Some 0, qa)] [((0, 6), Some 0, qa)] None false true)
       (BDir [((0, 5), Some 0, r200 false)] [((0, 5), Some 0, r200 false)] None true true)
       [] fin1 fin1 fin1 fin1 External External false.

Theorem early_gap : HGap o_early /\
  (exists y x, In y (bw (hq o_early)) /\ In x (br (hq o_early)) /\ fst (bsp x) = fst (bsp y) /\ snd (bsp x) < snd (bsp y)).
Proof.
  split.
  - split; [split; [apply wfb_ok; vm_compute; reflexivity|split; excl]|split].
    + intros (C & _).
      destruct C as [C|[C|[C|[C|[C|C]]]]].
      * revert C. apply (noconf_run hok hfinal);
          [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity
          | |fine_t|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity].
        intros x X; vm_compute in X; destruct X as [<-|[]].
        right; left. split; [reflexivity|]. eexists; split; [vm_compute; left; reflexivity|split; [reflexivity|exact (hok_refl _)]].
      * destruct C as (C & _); discriminate C.
      * revert C; nobound.
      * revert C; nooverlap.
      * revert C; nooverlap.
      * revert C; nocomp.
    + intros ((_ & (R & _) & _) & _). discriminate R.
  - exists ((0, 10), Some 0, qa), ((0, 6), Some 0, qa). split; [left; reflexivity|split; [left; reflexivity|split; cbn; lia]].
Qed.

(** ** The HS 042 witness: the projection's role against HF's own
    HF does not count 042 as interim ([Response.interim]), so its client
    takes the response as final; HCC-X's projection of an HTTP/1.1
    response makes every status below 200 interim.  The role the
    observation records is not the role the parties used. *)
Theorem low_role_split : Response.interim 42 = false /\ forall r, Response.rsp_status r = 42 -> final1 (h1rsp r) = false.
Proof. split; [reflexivity|intros r E; unfold final1, h1rsp; cbn [vrole]; rewrite E; reflexivity]. Qed.
