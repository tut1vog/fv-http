(** * SD-II-T-I, F200: response contents are not response instances

    [XStream.XCons] asks of every attributed response [(k, r)] that some
    response written for [k] agrees with [r].  It compares contents, not
    instances: two responses with the same status, fields and content,
    exchanged between two requests, give the same observation as the
    correct attribution (the problem of SD-II-O F107, F113-F114, which
    HCC v1 settles with response instance intervals).

    Here a history adds what the observation drops: each written response
    is an instance with its own identity [i], and the client's record
    names the instance it took for each key.  [drop] forgets the instance
    identities and gives the HCC-X0 observation.  The four cases of the
    review:

    | contents  | attribution | HCC-X0             | with instances |
    | different | correct     | Safe [diff_ok]     | Safe           |
    | different | wrong       | Viol [diff_bad]    | Viol           |
    | same      | correct     | Safe [same_ok]     | Safe           |
    | same      | wrong       | Safe [same_bad]    | Viol           |

    [x0_instance_gap] is the expressive gap: two histories with the same
    HCC-X0 observation, one attributing correctly, one not.
    [misattributed_ambiguous]: [XStream.Misattributed] (one key, two
    disagreeing views) holds of a history that attributes every instance
    correctly and only changes a content, and of one that exchanges two
    instances; on the observation the two are the same.  So
    [XStream.misattributed_viol] shows a view conflict under one key, not
    a misattribution.  The fix is T-II's (T21-T24). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import XStream.
Import ListNotations.

Section Inst.
  Context {V : Type} (ok : V -> V -> Prop) (full : V -> Prop).

  (** Responses: key, instance identity, view. *)
  Record xhist := XH { hwq : list (nat * V); hrq : list (nat * V); hwr : list (nat * (nat * V)); hrr : list (nat * (nat * V)); hcx : list nat }.

  Definition dr (l : list (nat * (nat * V))) : list (nat * V) := map (fun x => (fst x, snd (snd x))) l.
  Definition drop (h : xhist) : xobs := XObs (hwq h) (hrq h) (dr (hwr h)) (dr (hrr h)) (hcx h).

  (** The client took for [k] an instance the server did not write for [k]. *)
  Definition TrueMis (h : xhist) : Prop :=
    exists k i j r r', In (k, (i, r)) (hrr h) /\ In (k, (j, r')) (hwr h) /\ i <> j.

  (** Consistency with instance evidence: the instance taken for [k] is
      one written for [k], with an agreeing view. *)
  Definition XConsI (h : xhist) : Prop :=
    (forall k v, In (k, v) (hrq h) -> exists v', In (k, v') (hwq h) /\ ok v' v) /\
    (forall k i r, In (k, (i, r)) (hrr h) -> exists r', In (k, (i, r')) (hwr h) /\ ok r' r).

  Theorem consI_cons h : XConsI h -> XCons ok (drop h).
  Proof.
    intros (Q & R). split; [exact Q|]. cbn. intros k r I. unfold dr in I. apply in_map_iff in I as ([k' [i r0]] & E & I). cbn in E. injection E as E1 E2. subst k' r0.
    destruct (R k i r I) as (r' & I' & O). exists r'. split; [|exact O]. apply in_map_iff. exists (k, (i, r')). split; [reflexivity|exact I'].
  Qed.
End Inst.

(** ** The four cases, on views as optional numbers *)
Definition rsame := Some 30.

Definition hist (w a : list (nat * (nat * option nat))) : @xhist (option nat) := XH reqs reqs w a [].

(** Instances 7 (stream 1) and 8 (stream 3). *)
Definition wdiff := [(3, (8, r3)); (1, (7, r1))].
Definition wsame := [(3, (8, rsame)); (1, (7, rsame))].

Definition diff_good := hist wdiff [(3, (8, r3)); (1, (7, r1))].
Definition diff_wrong := hist wdiff [(1, (8, r3)); (3, (7, r1))].
Definition same_good := hist wsame [(3, (8, rsame)); (1, (7, rsame))].
Definition same_wrong := hist wsame [(1, (8, rsame)); (3, (7, rsame))].

Theorem diff_ok : drop diff_good = h2_reverse /\ XSafe vok vfull (drop diff_good) /\ ~ TrueMis diff_good.
Proof.
  split; [reflexivity|split; [exact h2_reverse_safe|]].
  intros (k & i & j & r & r' & I & J & N). cbn in I, J. intuition (try congruence).
Qed.

Theorem diff_bad : drop diff_wrong = h2_swapped /\ XViol vok (drop diff_wrong) /\ TrueMis diff_wrong.
Proof.
  split; [reflexivity|split; [exact h2_swapped_viol|]].
  exists 1, 8, 7, r3, r1. cbn. intuition discriminate.
Qed.

Lemma same_obs_safe rr : rr = [(3, rsame); (1, rsame)] \/ rr = [(1, rsame); (3, rsame)] ->
  XSafe vok vfull (XObs reqs reqs [(3, rsame); (1, rsame)] rr []).
Proof.
  intros [-> | ->]; (split; [xwf|split; [apply complete2; [intros x I; cbn in I; intuition (subst; discriminate)|cbn; auto]|apply cons_of; cbn; intuition]]).
Qed.

Theorem same_ok : XSafe vok vfull (drop same_good) /\ ~ TrueMis same_good.
Proof.
  split; [exact (same_obs_safe _ (or_introl eq_refl))|].
  intros (k & i & j & r & r' & I & J & N). cbn in I, J. intuition (try congruence).
Qed.

(** Same contents, exchanged instances: HCC-X0 accepts it. *)
Theorem same_bad : XSafe vok vfull (drop same_wrong) /\ TrueMis same_wrong.
Proof.
  split; [exact (same_obs_safe _ (or_intror eq_refl))|].
  exists 1, 8, 7, rsame, rsame. cbn. intuition discriminate.
Qed.

(** With the instance identities as evidence, the exchange is a
    violation of [XConsI]; the correct attribution satisfies it. *)
Theorem same_bad_instance : ~ XConsI vok same_wrong /\ XConsI vok same_good.
Proof.
  split.
  - intros (_ & R). destruct (R 1 8 rsame ltac:(cbn; auto)) as (r' & I & _). cbn in I. intuition discriminate.
  - split; [intros k v I; exists v; split; [exact I|apply vok_refl]|].
    intros k i r I. exists r. split; [exact I|apply vok_refl].
Qed.

(** The expressive gap: one observation, two histories. *)
Theorem x0_instance_gap : exists h h' : @xhist (option nat), drop h = drop h' /\ ~ TrueMis h /\ TrueMis h' /\ XSafe vok vfull (drop h').
Proof.
  exists (hist wsame [(1, (7, rsame)); (3, (8, rsame))]), same_wrong. split; [reflexivity|split; [|split; [exact (proj2 same_bad)|exact (proj1 same_bad)]]].
  intros (k & i & j & r & r' & I & J & N). cbn in I, J. intuition (try congruence).
Qed.

(** [Misattributed] does not tell a misattribution from a changed
    content: [content_changed] takes the right instance for each stream
    and sees stream 1's content as [r3]. *)
Definition content_changed := hist wdiff [(1, (7, r3)); (3, (8, r1))].

Theorem misattributed_ambiguous :
  drop content_changed = drop diff_wrong /\ Misattributed vok (drop content_changed) /\ ~ TrueMis content_changed /\ TrueMis diff_wrong.
Proof.
  split; [reflexivity|split; [|split; [|exact (proj2 (proj2 diff_bad))]]].
  - exists 1, r3, r1. cbn. split; [auto|split; [auto|]]. intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E.
  - intros (k & i & j & r & r' & I & J & N). cbn in I, J. intuition (try congruence).
Qed.
