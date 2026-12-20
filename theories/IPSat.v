(** * IP41 (file IPSat): saturation of a realisability constraint; the relative closure depends only on it

    Intent Preservation (IP), phase III-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    IP-III-A stated the relative rectangular closure with an explicit
    realisability predicate [V : I -> Prop] ([IPRelRect.FRelRectV]) and
    remarked, in docs/ip-v4.md §13, that for a [V] that is not saturated
    under the joint observer the condition depends on the choice of
    representatives.  This file corrects that remark.

    [SatV O V i := exists j, V j /\ oeq O i j] is the saturation of [V]
    under [O]: every intent [O]-equivalent to one in [V].
    [sat_incl], [sat_mono], [sat_idem], [sat_sat] ([SatV O V] is
    saturated), [sat_finer] (saturating under a finer observer gives a
    smaller set).

    [relrect_sat_iff]: for every [V], family, interpretation and message,
      [FRelRectV V Os S x <-> FRelRectV (SatV (obs_meets Os) V) Os S x].
    No hypothesis.  The reason is the owner's: [Seen] is saturated under
    every observer ([IPIntent.seen_sat]); an intent [c] of the
    saturation is joint-equivalent to some [j] in [V]; since the joint
    observer is finer than every member, each member's observation of
    [c] in [x] transfers to [j], [FRelRectV V] puts [j] in the joint
    observation, and [seen_sat] brings [c] back.  So:
    - [relrect_sat_eq]: two constraints with the same saturation under
      the joint observer give the same condition (whether a particular
      intent lies in [V] may depend on representatives; the condition
      does not);
    - [fsound_sat_iff], [fsound_sat_eq]: the same for the lifting
      property [IPRelRect.FSoundLiftsV] (through [IPRelRect.fsound_v_iff]);
      for the lifting property this is perhaps less expected, because
      [FSoundLiftsV V] quantifies over targets whose intents lie in [V]
      itself, not in its saturation.
    The saturation must be under the joint observer: saturating under a
    single member can change the condition
    ([IPInstance5.sat_member_changes]). *)
From Stdlib Require Import List Setoid.
From FvHttp Require Import IPIntent IPRefine IPFamily IPAsym IPRelRect.
Import ListNotations.

Section Sat.
  Context {I : Type}.

  Definition SatV (O : Observer I) (V : I -> Prop) : I -> Prop := fun i => exists j, V j /\ oeq O i j.

  Lemma sat_incl (O : Observer I) (V : I -> Prop) i : V i -> SatV O V i.
  Proof. intros H. exists i. split; [exact H|apply o_refl]. Qed.

  Lemma sat_mono (O : Observer I) (V V' : I -> Prop) i : (forall c, V c -> V' c) -> SatV O V i -> SatV O V' i.
  Proof. intros Sub (j & Vj & E). exists j. split; [apply Sub, Vj|exact E]. Qed.

  Lemma sat_sat (O : Observer I) (V : I -> Prop) i i' : SatV O V i -> oeq O i i' -> SatV O V i'.
  Proof. intros (j & Vj & E) E'. exists j. split; [exact Vj|exact (o_trans O _ _ _ (o_sym O _ _ E') E)]. Qed.

  Lemma sat_idem (O : Observer I) (V : I -> Prop) i : SatV O (SatV O V) i <-> SatV O V i.
  Proof.
    split; [intros (j & Sj & E); exact (sat_sat O V j i Sj (o_sym O _ _ E))|apply sat_incl].
  Qed.

  Lemma sat_finer (O1 O2 : Observer I) (V : I -> Prop) i : Finer O1 O2 -> SatV O1 V i -> SatV O2 V i.
  Proof. intros F (j & Vj & E). exists j. split; [exact Vj|apply F, E]. Qed.

  (** ** IP41 *)
  Theorem relrect_sat_iff (V : I -> Prop) Os {M} (S : Sem M I) x :
    FRelRectV V Os S x <-> FRelRectV (SatV (obs_meets Os) V) Os S x.
  Proof.
    split.
    - intros R c (j & Vj & E) D.
      assert (Dj : forall O, In O Os -> Seen S O x j).
      { intros O K. exact (seen_sat _ _ _ _ _ (D O K) (meets_finer Os O K _ _ E)). }
      exact (seen_sat _ _ _ _ _ (R j Vj Dj) (o_sym _ _ _ E)).
    - apply relrect_v_mono. intros c Vc. apply sat_incl, Vc.
  Qed.

  Theorem relrect_sat_eq (V V' : I -> Prop) Os {M} (S : Sem M I) x :
    (forall i, SatV (obs_meets Os) V i <-> SatV (obs_meets Os) V' i) ->
    (FRelRectV V Os S x <-> FRelRectV V' Os S x).
  Proof.
    intros E. rewrite (relrect_sat_iff V), (relrect_sat_iff V').
    split; apply relrect_v_mono; intros c; apply E.
  Qed.

  Theorem fsound_sat_iff (V : I -> Prop) Os {M} (S : Sem M I) x :
    FSoundLiftsV V Os S x <-> FSoundLiftsV (SatV (obs_meets Os) V) Os S x.
  Proof. rewrite !fsound_v_iff. apply relrect_sat_iff. Qed.

  Theorem fsound_sat_eq (V V' : I -> Prop) Os {M} (S : Sem M I) x :
    (forall i, SatV (obs_meets Os) V i <-> SatV (obs_meets Os) V' i) ->
    (FSoundLiftsV V Os S x <-> FSoundLiftsV V' Os S x).
  Proof. intros E. rewrite !fsound_v_iff. apply relrect_sat_eq, E. Qed.

  (** A saturated constraint is its own saturation. *)
  Theorem sat_saturated (O : Observer I) (V : I -> Prop) :
    (forall i i', V i -> oeq O i i' -> V i') -> forall i, SatV O V i <-> V i.
  Proof.
    intros H i. split; [intros (j & Vj & E); exact (H j i Vj (o_sym O _ _ E))|apply sat_incl].
  Qed.

  (** Saturating under the finest observer changes nothing. *)
  Theorem sat_eq_obs (V : I -> Prop) i : SatV (obs_eq I) V i <-> V i.
  Proof. split; [intros (j & Vj & E); cbn in E; subst; exact Vj|apply sat_incl]. Qed.
End Sat.
