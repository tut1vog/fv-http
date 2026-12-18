(** * SD03/SD04: request correspondence, its properties, and the taxonomy

    On the execution model of [SDExecution], the provenance [d_src] of
    each downstream commitment induces a *correspondence* between the
    receiver's commitments and the intermediary's accepted requests.
    This file states, each as its own definition over one trace:

    - [Totality]: every commitment has a source, or is a request the
      intermediary may originate itself ([p_self]);
    - [Purity]: no commitment took the *data* of an upstream request as
      message structure (every provenance role is [KMsg]);
    - [Functionality]: unless the policy declares batching ([p_fanin]),
      a commitment realizes at most one upstream request;
    - [Injectivity]: unless the policy declares retries or mirroring
      ([p_fanout]), no upstream request is realized twice;
    - [SourceAccepted]: every source is an accepted request event;
    - [OriginConsistent]: the origin the receiver records, if any, is the
      origin of the request it realizes;
    - [SemConsistent]: the commitment is a legal transformation
      ([p_rel]) of the request it realizes;
    - [OrderPres]: if the policy requires it, commitments follow
      acceptance order;
    - [Causality]: a request is realized only after it was authorized
      for forwarding, in the same execution.

    Which of these are part of a *generic* definition and which only of a
    restricted forwarding policy is itself a parameter: [Functionality],
    [Injectivity] and [OrderPres] are guarded by the policy's flags, the
    others are not.  One-to-one forwarding ([one_to_one]) is the policy
    with every guard on; [SDSanity.retry_policy_dependent] shows a legal
    retry trace that it misclassifies.

    The candidate definition of the correspondence-and-provenance route
    ([SD05], route C) is [ProvFree]: every policy-independent part plus
    the parts the policy turns on, *without* semantic consistency, which
    is request integrity ([Integrity]) and kept apart.  [CorrLegal] is
    their conjunction.

    The taxonomy of SD04, as definitions:

    - [ParseDisc], [AcceptDisc], [BoundaryDisc]: differences between two
      parsers on one input ([accept_disc_parse], [boundary_disc_parse];
      [parse_disc_not_boundary]: a parsing discrepancy need not move a
      boundary);
    - on a byte carrier ([Carrier] section): commitment provenance
      computed from consumed ranges ([csrc]), [Boundary] (the
      [CompSpec.Boundary] order on end offsets), [Desync] (after the
      j-th commitment the receiver does not stand at the end of the j-th
      write);
      [not_desync_iff_boundary]; [no_desync_provenance]: without
      desynchronization every commitment realizes exactly its own write
      ([csingle]); [desync_without_smuggling]: the converse fails for
      byte-range provenance -- a receiver that stops in the middle of a
      write and closes is desynchronized, and its one commitment has
      [csingle].  Both are about [csingle] only; for the full [ProvFree]
      of the carrier's trace see [SDCarrier.h1_smuggle_desync],
      [SDCarrier.h1_desync_provfree] and [SDCarrier.h1_provfree_iff]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import SDExecution CompSpec.
Import ListNotations.

Section Corr.
  Context {I O S K T : Type}.
  Variable P : policy S T.
  Local Abbreviation Tr := (trace I O S K T).
  Local Abbreviation com tr j d := (nth_error (commits tr) j = Some d).

  (** ** The correspondence properties *)
  Definition Totality (tr : Tr) : Prop :=
    forall j d, com tr j d -> d_src d <> [] \/ p_self P (d_sem d).

  Definition Purity (tr : Tr) : Prop :=
    forall j d i k, com tr j d -> In (i, k) (d_src d) -> k = KMsg.

  Definition Functionality (tr : Tr) : Prop :=
    p_fanin P = false -> forall j d, com tr j d -> length (d_src d) <= 1.

  Definition Injectivity (tr : Tr) : Prop :=
    p_fanout P = false -> forall j j' d d' i k k',
      com tr j d -> com tr j' d' -> In (i, k) (d_src d) -> In (i, k') (d_src d') -> j = j'.

  Definition SourceAccepted (tr : Tr) : Prop :=
    forall j d i k, com tr j d -> In (i, k) (d_src d) -> exists u, In u (accepted tr) /\ u_id u = i.

  Definition OriginConsistent (tr : Tr) : Prop :=
    forall j d i o u, com tr j d -> In (i, KMsg) (d_src d) -> d_org d = Some o ->
      In u (accepted tr) -> u_id u = i -> u_org u = o.

  Definition SemConsistent (tr : Tr) : Prop :=
    forall j d i, com tr j d -> In (i, KMsg) (d_src d) ->
      exists u, In u (accepted tr) /\ u_id u = i /\ p_rel P (u_sem u) (d_sem d).

  Definition OrderPres (tr : Tr) : Prop :=
    p_order P = true -> forall j j' d d' i i' k k' a a',
      j < j' -> com tr j d -> com tr j' d' -> In (i, k) (d_src d) -> In (i', k') (d_src d') ->
      accepted_at tr a i -> accepted_at tr a' i' -> a <= a'.

  Definition Causality (tr : Tr) : Prop :=
    forall c d i, nth_error tr c = Some (ECommit d) -> In (i, KMsg) (d_src d) -> authorized (firstn c tr) i.

  (** ** Candidate definition C: correspondence and provenance *)
  Definition ProvFree (tr : Tr) : Prop :=
    Totality tr /\ Purity tr /\ Functionality tr /\ Injectivity tr /\
    SourceAccepted tr /\ OrderPres tr /\ Causality tr.

  (** Request integrity: the declared transformation, kept apart. *)
  Definition Integrity (tr : Tr) : Prop := SemConsistent tr /\ OriginConsistent tr.

  Definition CorrLegal (tr : Tr) : Prop := ProvFree tr /\ Integrity tr.

  (** ** Candidate definition A: request-sequence prefix

      The shape of [Refine.NoSmuggle] and of [CompSpec]'s properties:
      the receiver's commitments are, position by position and up to the
      declared transformation, a prefix of what was forwarded. *)
  Definition PrefixFree (tr : Tr) : Prop :=
    prefix_by (fun d u => p_rel P (u_sem u) (d_sem d)) (commits tr) (forwarded tr).

  (** ** Every part is prefix-closed: a safety property *)
  Local Ltac pre := match goal with H : nth_error (commits (firstn _ _)) _ = Some _ |- _ =>
    apply flat_map_firstn_prefix in H end.

  Lemma totality_prefix : PrefixClosed Totality.
  Proof. intros tr n H j d E. pre. exact (H j d E). Qed.

  Lemma purity_prefix : PrefixClosed Purity.
  Proof. intros tr n H j d i k E. pre. exact (H j d i k E). Qed.

  Lemma functionality_prefix : PrefixClosed Functionality.
  Proof. intros tr n H F j d E. pre. exact (H F j d E). Qed.

  Lemma injectivity_prefix : PrefixClosed Injectivity.
  Proof.
    intros tr n H F j j' d d' i k k' E E'. apply flat_map_firstn_prefix in E, E'. exact (H F j j' d d' i k k' E E').
  Qed.

  Lemma accepted_firstn (tr : Tr) n u : In u (accepted (firstn n tr)) -> In u (accepted tr).
  Proof. rewrite !accepted_In. apply In_firstn. Qed.

  (** [SourceAccepted] alone is not prefix-closed in this formulation (a
      commitment whose source is accepted later); together with
      [Causality] and [WF] it is, because authorization precedes the
      commit and acceptance precedes authorization.  The prefix-closed
      variant used below quantifies over the whole trace's acceptances
      only through [Causality]. *)
  Lemma source_from_causality (tr : Tr) :
    WF tr -> Causality tr -> Purity tr ->
    forall j d i k, com tr j d -> In (i, k) (d_src d) -> exists u, In u (accepted tr) /\ u_id u = i.
  Proof.
    intros (_ & Hf & _) C Pu j d i k E Hi.
    pose proof (Pu j d i k E Hi) as ->.
    apply nth_error_In, commits_In, In_nth_error in E. destruct E as (c & Ec).
    destruct (C c d i Ec Hi) as (u & Hu & Eu).
    apply In_firstn, In_nth_error in Hu. destruct Hu as (k & Ek).
    destruct (Hf k u Ek) as (a & _ & Ea).
    exists u. split; [apply accepted_In; exact (nth_error_In _ _ Ea)|exact Eu].
  Qed.

  Lemma order_prefix (tr : Tr) n : OrderPres tr -> OrderPres (firstn n tr).
  Proof.
    intros H F j j' d d' i i' k k' a a' L E E' Hi Hi' A A'.
    apply flat_map_firstn_prefix in E, E'. apply accepted_at_firstn in A, A'.
    exact (H F j j' d d' i i' k k' a a' L E E' Hi Hi' A A').
  Qed.

  Lemma causality_prefix : PrefixClosed Causality.
  Proof.
    intros tr n H c d i E Hi.
    pose proof (nth_error_firstn_lt _ _ _ _ E) as L.
    apply nth_error_firstn_some' in E.
    rewrite firstn_firstn. replace (Nat.min c n) with c by lia. exact (H c d i E Hi).
  Qed.

  (** The prefix-closed core of [ProvFree]: [SourceAccepted] is derived
      from the rest on well-formed traces ([source_from_causality]). *)
  Definition ProvFreeCore (tr : Tr) : Prop :=
    Totality tr /\ Purity tr /\ Functionality tr /\ Injectivity tr /\ OrderPres tr /\ Causality tr.

  Theorem provfree_core (tr : Tr) : WF tr -> ProvFree tr <-> ProvFreeCore tr.
  Proof.
    intros Hw. split.
    - intros (A & B & C & D & _ & F & G). repeat split; assumption.
    - intros (A & B & C & D & F & G). repeat split; try assumption.
      exact (source_from_causality tr Hw G B).
  Qed.

  Theorem provfree_core_prefix : PrefixClosed ProvFreeCore.
  Proof.
    intros tr n (A & B & C & D & F & G). repeat split.
    - exact (totality_prefix tr n A).
    - exact (purity_prefix tr n B).
    - exact (functionality_prefix tr n C).
    - exact (injectivity_prefix tr n D).
    - exact (order_prefix tr n F).
    - exact (causality_prefix tr n G).
  Qed.

  Lemma WF_prefix : PrefixClosed (@WF I O S K T).
  Proof.
    intros tr n (A & B & C). split; [|split].
    - unfold accepted in *. rewrite <- (firstn_skipn n tr) in A. rewrite flat_map_app, map_app in A.
      exact (NoDup_app_remove_r _ _ A).
    - intros k u E. pose proof (nth_error_firstn_lt _ _ _ _ E) as L.
      apply nth_error_firstn_some' in E. destruct (B k u E) as (a & La & Ea).
      exists a. split; [exact La|]. rewrite nth_error_firstn. destruct (Nat.ltb_spec a n); [exact Ea|lia].
    - unfold commits in *. rewrite <- (firstn_skipn n tr) in C. rewrite flat_map_app, map_app in C.
      exact (NoDup_app_remove_r _ _ C).
  Qed.

  (** On well-formed traces, [ProvFree] is a safety property. *)
  Theorem provfree_prefix (tr : Tr) n : WF tr -> ProvFree tr -> ProvFree (firstn n tr).
  Proof.
    intros Hw H. apply (provfree_core tr Hw) in H.
    apply (provfree_core _ (WF_prefix tr n Hw)). exact (provfree_core_prefix tr n H).
  Qed.

  (** Upstream events (accept, forward, refuse, closes) appended to a
      run never create a violation of [ProvFree]: the definition is about
      commitments, so early close, refusal and requests not yet read by
      the receiver are never misclassified. *)
  Theorem provfree_upstream (tr : Tr) e : upstream_ev e -> WF (tr ++ [e]) -> ProvFree tr -> ProvFree (tr ++ [e]).
  Proof.
    intros U Hw H. apply (provfree_core _ Hw).
    assert (Ef : firstn (length tr) (tr ++ [e]) = tr) by (rewrite firstn_app, Nat.sub_diag, firstn_all; apply app_nil_r).
    assert (Hw0 : WF tr) by (rewrite <- Ef; exact (WF_prefix _ _ Hw)).
    apply (provfree_core _ Hw0) in H. destruct H as (A & B & C & D & F & G).
    pose proof (commits_upstream tr e U) as Ec.
    repeat split.
    - intros j d E. rewrite Ec in E. exact (A j d E).
    - intros j d i k E. rewrite Ec in E. exact (B j d i k E).
    - intros Fn j d E. rewrite Ec in E. exact (C Fn j d E).
    - intros Fn j j' d d' i k k' E E'. rewrite Ec in E, E'. exact (D Fn j j' d d' i k k' E E').
    - intros Fn j j' d d' i i' k k' a a' L E E' Hi Hi' Aa Aa'. rewrite Ec in E, E'.
      (* acceptance positions in [tr ++ [e]]: a source of a commitment of
         [tr] was accepted in [tr] (causality), and identities are unique *)
      destruct (source_from_causality tr Hw0 G B j d i k E Hi) as (u & Hu & Eu).
      destruct (source_from_causality tr Hw0 G B j' d' i' k' E' Hi') as (u' & Hu' & Eu').
      apply accepted_In, In_nth_error in Hu, Hu'. destruct Hu as (b & Eb). destruct Hu' as (b' & Eb').
      assert (Lb : b < length tr) by (apply nth_error_Some; congruence).
      assert (Lb' : b' < length tr) by (apply nth_error_Some; congruence).
      assert (Ab : accepted_at tr b i) by (exists u; auto).
      assert (Ab' : accepted_at tr b' i') by (exists u'; auto).
      pose proof (F Fn j j' d d' i i' k k' b b' L E E' Hi Hi' Ab Ab') as Le.
      (* uniqueness of acceptance positions for one identity *)
      assert (Uq : forall x p q, accepted_at (tr ++ [e]) p x -> accepted_at (tr ++ [e]) q x -> p = q).
      { intros x p q (v & Ev & Iv) (v' & Ev' & Iv').
        destruct Hw as (Nd & _). unfold accepted in Nd.
        exact (acc_pos_unique (tr ++ [e]) p q v v' Nd Ev Ev' (eq_trans Iv (eq_sym Iv'))). }
      assert (Eab : a = b).
      { apply (Uq i). exact Aa. destruct Ab as (v & Ev & Iv). exists v. split; [|exact Iv].
        rewrite nth_error_app1 by exact Lb. exact Ev. }
      assert (Eab' : a' = b').
      { apply (Uq i'). exact Aa'. destruct Ab' as (v & Ev & Iv). exists v. split; [|exact Iv].
        rewrite nth_error_app1 by exact Lb'. exact Ev. }
      lia.
    - intros c d i E Hi.
      assert (Lc : c < length tr).
      { destruct (Nat.ltb_spec c (length tr)) as [Lc|Lc]; [exact Lc|].
        assert (c < length (tr ++ [e])) by (apply nth_error_Some; congruence).
        rewrite length_app in H; cbn in H. replace c with (length tr) in E by lia.
        rewrite nth_error_app2, Nat.sub_diag in E by lia. cbn in E. injection E as E. subst e. cbn in U. destruct U. }
      rewrite nth_error_app1 in E by exact Lc. rewrite firstn_app. replace (c - length tr) with 0 by lia. rewrite firstn_O, app_nil_r.
      exact (G c d i E Hi).
  Qed.
End Corr.

(** ** Taxonomy: discrepancies between two parsers

    A parser reads a carrier prefix and either rejects ([None]) or
    returns its reading and how much it consumed.  These are properties
    of a *pair of parsers on one input*, not of an execution. *)
Section Disc.
  Context {A Q : Type}.
  Definition parser := list A -> option (Q * nat).

  Definition ParseDisc (p1 p2 : parser) (x : list A) : Prop := p1 x <> p2 x.

  Definition AcceptDisc (p1 p2 : parser) (x : list A) : Prop :=
    (exists r, p1 x = Some r) /\ p2 x = None \/ p1 x = None /\ (exists r, p2 x = Some r).

  Definition BoundaryDisc (p1 p2 : parser) (x : list A) : Prop :=
    exists q1 n1 q2 n2, p1 x = Some (q1, n1) /\ p2 x = Some (q2, n2) /\ n1 <> n2.

  Theorem accept_disc_parse p1 p2 x : AcceptDisc p1 p2 x -> ParseDisc p1 p2 x.
  Proof. intros [((r & E1) & E2)|(E1 & (r & E2))] E; congruence. Qed.

  Theorem boundary_disc_parse p1 p2 x : BoundaryDisc p1 p2 x -> ParseDisc p1 p2 x.
  Proof. intros (q1 & n1 & q2 & n2 & E1 & E2 & N) E. rewrite E1, E2 in E. injection E as _ ->. exact (N eq_refl). Qed.

  Theorem boundary_disc_not_accept p1 p2 x : BoundaryDisc p1 p2 x -> ~ AcceptDisc p1 p2 x.
  Proof. intros (q1 & n1 & q2 & n2 & E1 & E2 & _) [(_ & E)|(E & _)]; congruence. Qed.
End Disc.

(** A parsing discrepancy need not move a boundary: both accept, consume
    the same bytes, and read different requests. *)
Theorem parse_disc_not_boundary :
  exists (p1 p2 : @parser nat nat) x, ParseDisc p1 p2 x /\ ~ BoundaryDisc p1 p2 x /\ ~ AcceptDisc p1 p2 x.
Proof.
  exists (fun _ => Some (0, 1)), (fun _ => Some (1, 1)), [].
  split; [discriminate|]. split.
  - intros (q1 & n1 & q2 & n2 & E1 & E2 & N). injection E1 as _ <-. injection E2 as _ <-. exact (N eq_refl).
  - intros [(_ & E)|(E & _)]; discriminate.
Qed.

(** ** A byte carrier: provenance, boundary and desynchronization

    One hop carries the sender's writes back to back.  [cs] lists the
    end offset of each write (strictly increasing, so no write is empty:
    [Incr]); [es] lists the end offset of each of the receiver's
    commitments, which consume the carrier from offset 0 onward.  The
    commitment [j] consumed [[prev es j, es_j)].

    Provenance is *computed* from the ranges ([csrc]): commitment [j]
    draws on write [i] when their ranges overlap, in role [KMsg] if it
    starts where the write starts, and [KData] otherwise -- it took bytes
    from the middle of write [i] as the start of a message.  This is the
    instance of [SDExecution.d_src] for HTTP/1.1. *)
Section Carrier.
  Definition prev (l : list nat) (j : nat) : nat := match j with 0 => 0 | S j => nth j l 0 end.

  Definition Incr (cs : list nat) : Prop := forall j, j < length cs -> prev cs j < nth j cs 0.

  Definition overlap (a b c d : nat) : Prop := a < d /\ c < b.

  Definition csrc (cs es : list nat) (j i : nat) (k : role) : Prop :=
    i < length cs /\ overlap (prev es j) (nth j es 0) (prev cs i) (nth i cs 0) /\
    k = (if Nat.eqb (prev es j) (prev cs i) then KMsg else KData).

  (** Commitment [j] realizes exactly write [j]. *)
  Definition csingle (cs es : list nat) (j : nat) : Prop := forall i k, csrc cs es j i k <-> i = j /\ k = KMsg.

  (** [CompSpec.Boundary] on end offsets. *)
  Definition CBoundary (cs es : list nat) : Prop := prefix_by eq es cs.

  (** Desynchronization, as a state: after the [j]-th commitment the
      receiver does not stand at the end of the [j]-th write (or there is
      no such write).  [ChainSecure.BoundaryHop] and [CompTrace.Inv]'s
      position clause are the negation of this at one moment. *)
  Definition Desync (cs es : list nat) : Prop := exists j, j < length es /\ nth_error es j <> nth_error cs j.

  Lemma incr_mono cs : Incr cs -> forall i j, i < j -> j < length cs -> nth i cs 0 <= prev cs j.
  Proof.
    intros H i j. revert i. induction j as [|j IH]; intros i L Lj; [lia|].
    cbn. destruct (Nat.eq_dec i j) as [->|N]; [lia|].
    pose proof (IH i ltac:(lia) ltac:(lia)). pose proof (H j ltac:(lia)). lia.
  Qed.

  Lemma prefix_eq_nth (es cs : list nat) : CBoundary cs es -> forall j, j < length es -> nth_error es j = nth_error cs j.
  Proof.
    intros B j L. apply prefix_by_k in B. revert j L. generalize dependent cs. induction es as [|e es IH]; intros cs B j L; [cbn in L; lia|].
    destruct cs as [|c cs]; [inversion B|]. cbn in B. inversion B; subst.
    destruct j as [|j]; [reflexivity|]. cbn. apply IH; [exact H4|cbn in L; lia].
  Qed.

  Theorem not_desync_iff_boundary cs es : ~ Desync cs es <-> CBoundary cs es.
  Proof.
    split.
    - intros N.
      assert (E : forall j, j < length es -> nth_error es j = nth_error cs j).
      { intros j L. assert (D : forall a b : option nat, {a = b} + {a <> b}) by (decide equality; apply Nat.eq_dec).
        destruct (D (nth_error es j) (nth_error cs j)) as [e|e]; [exact e|].
        exfalso. apply N. exists j. auto. }
      assert (Lc : length es <= length cs).
      { destruct (length es) as [|n] eqn:Le; [lia|].
        specialize (E n ltac:(lia)). assert (nth_error es n <> None) by (apply nth_error_Some; lia).
        rewrite E in H. apply nth_error_Some in H. lia. }
      apply prefix_by_intro; [exact Lc|].
      replace es with (firstn (length es) cs) at 1.
      + clear. induction (firstn (length es) cs); constructor; auto.
      + apply nth_error_ext. intros j. rewrite nth_error_firstn.
        destruct (Nat.ltb_spec j (length es)); [symmetry; apply E; lia|].
        symmetry. apply nth_error_None. lia.
    - intros B (j & L & N). exact (N (prefix_eq_nth es cs B j L)).
  Qed.

  (** Without desynchronization, every commitment realizes exactly its
      own write, as a message: no smuggled commitment. *)
  Theorem no_desync_provenance cs es : Incr cs -> ~ Desync cs es -> forall j, j < length es -> csingle cs es j.
  Proof.
    intros H N j L. apply not_desync_iff_boundary in N.
    pose proof (prefix_by_length _ _ _ N) as Lc.
    assert (Ej : nth j es 0 = nth j cs 0).
    { pose proof (prefix_eq_nth es cs N j L) as E. rewrite !(nth_error_nth' _ 0) in E by lia. congruence. }
    assert (Pj : prev es j = prev cs j).
    { destruct j as [|j]; [reflexivity|]. cbn.
      pose proof (prefix_eq_nth es cs N j ltac:(lia)) as E. rewrite !(nth_error_nth' _ 0) in E by lia. congruence. }
    intros i k. unfold csrc, overlap. rewrite Ej, Pj. split.
    - intros (Li & (O1 & O2) & ->).
      assert (i = j).
      { destruct (Nat.lt_trichotomy i j) as [l|[e|l]]; [|exact e|].
        - pose proof (incr_mono cs H i j l ltac:(lia)). lia.
        - pose proof (incr_mono cs H j i l Li). lia. }
      subst. rewrite Nat.eqb_refl. auto.
    - intros (-> & ->). pose proof (H j ltac:(lia)). rewrite Nat.eqb_refl. repeat split; lia.
  Qed.

  (** The converse fails: a receiver that commits the first half of a
      write and then stops (rejects the rest, or closes) is
      desynchronized, yet its one commitment realizes exactly its write. *)
  Theorem desync_without_smuggling : Incr [10] /\ Desync [10] [5] /\ csingle [10] [5] 0.
  Proof.
    split; [intros j L; cbn in L; destruct j; [cbn; lia|lia]|]. split.
    - exists 0. split; [cbn; lia|cbn; congruence].
    - intros i k. unfold csrc, overlap. cbn. split.
      + intros (Li & _ & ->). destruct i; [auto|lia].
      + intros (-> & ->). cbn. repeat split; lia.
  Qed.

  (** And a smuggled commitment, computed: the receiver splits one write
      in two; the second commitment draws on write 0 as data. *)
  Theorem split_write_smuggles : csrc [10] [5; 10] 1 0 KData /\ ~ csingle [10] [5; 10] 1.
  Proof.
    split; [unfold csrc, overlap; cbn; repeat split; lia|].
    intros H. destruct (proj1 (H 0 KData) ltac:(unfold csrc, overlap; cbn; repeat split; lia)) as [E _]. discriminate.
  Qed.
End Carrier.
