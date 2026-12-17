(** * W08: how the five security properties relate

    [Security] states five properties of the chain front end -> nginx ->
    back end: [BoundaryI] (both hops), [RequestI] (end to end, content,
    authority, fields), [OriginI] ([Identity]), [OrderI] ([Order] and
    [Cardinality]) and [ConnI] (nginx's relay stops at a close).  Here,
    on the logical requests of the chain itself ([h1_lreq], end-to-end
    rewrites [W_e2e hostv], scope [N_chain Nb]):

    - implications: [OriginI] gives [OrderI] ([origin_order]); each
      hop's [Boundary] gives its [Cardinality] ([boundary_card]);
      [RequestI] and [OriginI] together are exactly end-to-end
      [Semantic] ([request_origin_semantic]);
    - so four of the five suffice ([four_suffice]): [OrderI] is
      redundant;
    - none of the four can be dropped:
      - [RequestI] is independent of [BoundaryI], [OriginI] and
        [OrderI] ([indep_request]);
      - [OriginI] of [BoundaryI], [RequestI] and [OrderI]
        ([indep_origin]; so [OrderI] does not give [OriginI]);
      - [BoundaryI] of [RequestI], [OriginI] and [OrderI]
        ([indep_boundary]);
      - the connection lifecycle is not a property of the request lists
        at all: a run that forwards a request written after a close,
        faithfully, satisfies every list property ([indep_conn], with the
        list form [CloseL] of the lifecycle).  [ConnI] is stated on
        nginx's relay for that reason, and [ClosePolicy.ngx_close_policy_matters]
        shows the relay's close decision is what makes it hold.

    These are statements on one pair of lists, with the lifecycle as a
    separate list predicate [CloseL] not tied to [ConnI]; [four_suffice]
    leaves Connection out.  The minimal sufficient set of the five
    properties as the chain states them, on one observation with hop 1,
    hop 2 and the lifecycle kept apart, is [SecObs] (X01).  The witnesses are lists of logical requests, not runs:
    they show the definitions do not entail one another; which of them
    a given implementation violates is what the deviation witnesses of
    [security-properties.md] section 2 show. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec CompSpec InstH1 NgxE2E ScopeCompose Security.
Import ListNotations.

Section Lattice.
  Variable O : Type.
  Abbreviation L := (h1_lreq O).

  Theorem origin_order (r s : list L) : OriginI O r s -> OrderI O r s.
  Proof. intros I. split; [apply identity_order, I|apply identity_cardinality, I]. Qed.

  Theorem boundary_card (r s : list L) : Boundary _ _ _ _ _ _ r s -> Cardinality _ _ _ _ _ _ r s.
  Proof. apply boundary_cardinality. Qed.

  Theorem request_origin_semantic W N (r s : list L) :
    RequestI O W N r s /\ OriginI O r s <-> Semantic _ _ _ _ _ _ W N r s.
  Proof.
    rewrite semantic_iff. unfold RequestI, OriginI. split.
    - intros [(C & A & F) I]. auto.
    - intros (C & A & F & I). auto.
  Qed.

  Theorem four_suffice h1r h1s W N (r s : list L) :
    BoundaryI O h1r h1s r s -> RequestI O W N r s -> OriginI O r s ->
    BoundaryI O h1r h1s r s /\ RequestI O W N r s /\ OriginI O r s /\ OrderI O r s.
  Proof. intros B R I. auto using origin_order. Qed.
End Lattice.

(** ** Independence witnesses *)
Section Witness.
  Variables (hostv : bytes) (Nb : bytes -> Prop).

  Definition mk (seq : nat) (org : bool) (e : nat) (m : bytes) : h1_lreq bool :=
    LReq (IdH1 0 seq) org e (m, [], (1, 1), []) [hostv] (fun _ => []).

  Abbreviation Wc := (W_e2e hostv).
  Abbreviation Nc := (N_chain Nb).

  Lemma sm_refl seq org e m : same_meaning _ _ _ _ _ _ Wc Nc (mk seq org e m) (mk seq org e m).
  Proof. repeat split; intros; reflexivity. Qed.

  Lemma pb_one {X Y} (R : X -> Y -> Prop) a b : R a b -> prefix_by R [a] [b].
  Proof. intros H. exists 1. split; [cbn; lia|]. cbn. constructor; [exact H|constructor]. Qed.

  Lemma pb_not_one {X Y} (R : X -> Y -> Prop) a b : ~ R a b -> ~ prefix_by R [a] [b].
  Proof.
    intros N (k & Hk & F). destruct k as [|k]; cbn in F; inversion F; subst. contradiction.
  Qed.

  Lemma sem_one a b : same_meaning _ _ _ _ _ _ Wc Nc a b ->
    RequestI bool Wc Nc [a] [b] /\ OriginI bool [a] [b] /\ OrderI bool [a] [b].
  Proof.
    intros H. pose proof (pb_one _ _ _ H) as S. apply semantic_iff in S as (C & A & F & I).
    split; [repeat split; assumption|]. split; [exact I|]. apply origin_order, I.
  Qed.

  Theorem indep_request : exists hr hs r s,
    BoundaryI bool hr hs r s /\ OriginI bool r s /\ OrderI bool r s /\ ~ RequestI bool Wc Nc r s.
  Proof.
    exists [mk 0 false 10 [x00]], [mk 0 false 10 [x00]], [mk 0 false 10 [x01]], [mk 0 false 10 [x00]].
    assert (I : OriginI bool [mk 0 false 10 [x01]] [mk 0 false 10 [x00]]) by (apply pb_one; split; reflexivity).
    split; [split; apply pb_one; reflexivity|]. split; [exact I|]. split; [apply origin_order, I|].
    intros (C & _). revert C. apply pb_not_one. cbn. discriminate.
  Qed.

  Theorem indep_origin : exists hr hs r s,
    BoundaryI bool hr hs r s /\ RequestI bool Wc Nc r s /\ OrderI bool r s /\ ~ OriginI bool r s.
  Proof.
    exists [mk 0 false 10 [x00]], [mk 0 false 10 [x00]], [mk 0 true 10 [x00]], [mk 0 false 10 [x00]].
    split; [split; apply pb_one; reflexivity|]. split; [repeat split; apply pb_one; try reflexivity; intros; reflexivity|].
    split.
    - split; [constructor; constructor|unfold Cardinality; cbn; lia].
    - apply pb_not_one. cbn. intros [_ E]. discriminate E.
  Qed.

  Theorem indep_boundary : exists hr hs r s,
    RequestI bool Wc Nc r s /\ OriginI bool r s /\ OrderI bool r s /\ ~ BoundaryI bool hr hs r s.
  Proof.
    exists [mk 0 false 10 [x00]], [mk 0 false 10 [x00]], [mk 0 false 11 [x00]], [mk 0 false 10 [x00]].
    destruct (sem_one (mk 0 false 11 [x00]) (mk 0 false 10 [x00])) as (R & I & Or); [repeat split; intros; reflexivity|].
    split; [exact R|]. split; [exact I|]. split; [exact Or|].
    intros [_ B]. revert B. apply pb_not_one. cbn. discriminate.
  Qed.

  (** The lifecycle in list form: once the sender committed a request
      that closes the connection, the receiver commits nothing after it. *)
  Definition CloseL (closes : h1_lreq bool -> bool) (r s : list (h1_lreq bool)) : Prop :=
    forall i d, i < length s -> closes (nth i s d) = true -> length r <= S i.

  Definition closes_ex (q : h1_lreq bool) : bool := match lr_id q with IdH1 _ 0 => true | _ => false end.

  Theorem indep_conn : exists hr hs r s,
    BoundaryI bool hr hs r s /\ RequestI bool Wc Nc r s /\ OriginI bool r s /\ OrderI bool r s /\
    ~ CloseL closes_ex r s.
  Proof.
    set (l := [mk 0 false 10 [x00]; mk 1 false 20 [x00]]).
    assert (P : forall R : h1_lreq bool -> h1_lreq bool -> Prop, R (mk 0 false 10 [x00]) (mk 0 false 10 [x00]) ->
                  R (mk 1 false 20 [x00]) (mk 1 false 20 [x00]) -> prefix_by R l l).
    { intros R H0 H1. exists 2. split; [reflexivity|]. cbn. repeat constructor; assumption. }
    exists l, l, l, l.
    assert (S : Semantic _ _ _ _ _ _ Wc Nc l l) by (apply P; apply sm_refl).
    apply semantic_iff in S as (C & A & F & I).
    split; [split; apply P; reflexivity|]. split; [repeat split; assumption|]. split; [exact I|].
    split; [apply origin_order, I|].
    intros H. specialize (H 0 (mk 0 false 0 [])). cbn in H. specialize (H ltac:(lia) eq_refl). lia.
  Qed.
End Witness.
