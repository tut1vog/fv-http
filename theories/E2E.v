(** * E05: one end-to-end theorem across several components

    End-to-End Composition & Proof Migration, item E05.  An abstract,
    explicitly scoped component model: a first sender, any number of
    intermediaries, a last receiver, all exchanging logical requests
    ([CompSpec.lreq]).  Each intermediary commits a list ([m_recv]) and
    forwards a list ([m_sent]).  The theorem

      WellFormed /\ LocalSafety /\ Compatible /\ IdentityPreserving
        /\ LifecycleSafe  ->  EndToEndSafe

    is [e2e_system] (over event traces; [e2e_safe] is its core over
    lists); each premise is its own definition, stated over one
    hop or one component, never over the pair (first sender, last
    receiver) that the conclusion is about:

    - [WellFormed]: every list is the committed list of its component's
      event trace ([CompSpec.committed]); built into [e2e_system];
    - [LocalSafety]: every hop is a prefix up to the observation [R];
    - [Compatible]: [R] is transitive and every intermediary relays
      (forwards, in order, requests [R]-related to what it committed:
      [RelayAll]); with one observation on all hops this is
      [CompCompose.Compatible] for the identity translation
      ([CompCompose.compatible_id_iff_trans]);
    - [IdentityPreserving]: the first sender's and the last receiver's
      identities are unique ([CompIdent.UniqueIds]) -- on HTTP/1.1 by
      position ([h1_ids_unique]), on H2/H3 by [CompIdent.Gen];
    - [LifecycleSafe]: provisional events (accepted then dropped, reset
      streams, closed connections) do not enter a committed list
      ([CompSpec.committed_ignores_provisional], [LifecycleSafe]).

    [EndToEndSafe]: the last receiver's list is an [R]-prefix of the
    first sender's, and the identity correspondence between them is a
    bijection on what was taken.

    Non-circularity: [e2e_relay_needed] and [e2e_trans_needed] give
    systems where every premise but one holds and the conclusion fails,
    so the conclusion is not hidden in the premises.

    The HTTP/1.1 instance [h1_chain_full]: two RFC hops, the observation
    [H1Eq] (origin, content, and authority and every field up to SP runs:
    all of [InstH1.W_h1] but identity and boundary, which are hop-local).
    Local safety is proved ([InstH1.h1_full_indep]); the relay of the
    intermediary and the agreement of origin records are premises
    ([docs/trusted-base.md]). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec SpRun ReqFwd CompSpec CompIdent CompRefine CompCompose InstH1.
Import ListNotations.

Section Sys.
  Variables (TId TOrg TCont TAuth TName TVal : Type).
  Local Notation L := (lreq TId TOrg TCont TAuth TName TVal).
  Variable R : L -> L -> Prop.

  Record mid := Mid { m_recv : list L; m_sent : list L }.

  Fixpoint LocalSafety (sent0 : list L) (mids : list mid) (rlast : list L) : Prop :=
    match mids with
    | [] => prefix_by R rlast sent0
    | m :: ms => prefix_by R (m_recv m) sent0 /\ LocalSafety (m_sent m) ms rlast
    end.

  Definition RelayAll (mids : list mid) : Prop := Forall (fun m => prefix_by R (m_sent m) (m_recv m)) mids.

  Definition Compatible (mids : list mid) : Prop :=
    (forall a b c, R a b -> R b c -> R a c) /\ RelayAll mids.

  Definition IdentityPreserving (sent0 rlast : list L) : Prop :=
    UniqueIds _ _ _ _ _ _ sent0 /\ UniqueIds _ _ _ _ _ _ rlast.

  Definition IdCorr (rlast sent0 : list L) : Prop :=
    forall i j a b a' b', nth_error rlast i = Some a -> nth_error rlast j = Some b ->
      nth_error sent0 i = Some a' -> nth_error sent0 j = Some b' ->
      (lr_id a = lr_id b <-> lr_id a' = lr_id b').

  Definition EndToEndSafe (sent0 rlast : list L) : Prop := prefix_by R rlast sent0 /\ IdCorr rlast sent0.

  Lemma local_chain (T : forall a b c, R a b -> R b c -> R a c) :
    forall mids sent0 rlast, LocalSafety sent0 mids rlast -> RelayAll mids -> prefix_by R rlast sent0.
  Proof.
    induction mids as [|m ms IH]; intros sent0 rlast H Hr; [exact H|].
    destruct H as [H1 H2]. inversion Hr as [|? ? Hm Hms]; subst.
    pose proof (IH _ _ H2 Hms) as P.
    pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ P Hm) H1) as Q.
    eapply prefix_by_impl; [|exact Q]. intros a c (b & (z & Haz & Hzb) & Hbc). eauto.
  Qed.

  Lemma nodup_nth_eq {X} (l : list X) i j x : NoDup l -> nth_error l i = Some x -> nth_error l j = Some x -> i = j.
  Proof.
    intros N Ei Ej. apply (proj1 (NoDup_nth_error l) N i j); [apply nth_error_Some; congruence|congruence].
  Qed.

  Theorem e2e_safe sent0 mids rlast :
    LocalSafety sent0 mids rlast -> Compatible mids -> IdentityPreserving sent0 rlast ->
    EndToEndSafe sent0 rlast.
  Proof.
    intros Hl [T Hr] [U0 Ul]. pose proof (local_chain T mids sent0 rlast Hl Hr) as P. split; [exact P|].
    intros i j a b a' b' Ea Eb Ea' Eb'.
    split; intros E.
    - assert (i = j) as -> by (apply (nodup_nth_eq (map lr_id rlast) i j (lr_id a) Ul);
        [rewrite nth_error_map, Ea; reflexivity|rewrite nth_error_map, Eb, E; reflexivity]).
      congruence.
    - assert (i = j) as -> by (apply (nodup_nth_eq (map lr_id sent0) i j (lr_id a') U0);
        [rewrite nth_error_map, Ea'; reflexivity|rewrite nth_error_map, Eb', E; reflexivity]).
      congruence.
  Qed.

  (** The system over event traces.  [WellFormed]: every component's list
      is the committed list of its trace (built in: the lists below are
      [committed] of traces).  [LifecycleSafe]: the events the last
      receiver sees after the analysed prefix are provisional (accepted
      then dropped, stream reset, connection closed); they change nothing. *)
  Definition LifecycleSafe {I} (extra : list (cev L I)) : Prop := Forall (@provisional L I) extra.

  Lemma committed_provisional_app {I} (tr extra : list (cev L I)) :
    LifecycleSafe extra -> committed (tr ++ extra) = committed tr.
  Proof.
    revert tr. induction extra as [|e ex IH]; intros tr H; [rewrite app_nil_r; reflexivity|].
    inversion H as [|? ? He Hex]; subst. replace (tr ++ e :: ex) with ((tr ++ [e]) ++ ex) by (rewrite <- app_assoc; reflexivity).
    rewrite IH by exact Hex. rewrite (committed_ignores_provisional tr [] e He). rewrite app_nil_r. reflexivity.
  Qed.

  Theorem e2e_system {I} (tr0 trl extra : list (cev L I)) (trs : list (list (cev L I) * list (cev L I))) :
    let mids := map (fun t => Mid (committed (fst t)) (committed (snd t))) trs in
    LocalSafety (committed tr0) mids (committed trl) -> Compatible mids ->
    IdentityPreserving (committed tr0) (committed trl) -> LifecycleSafe extra ->
    EndToEndSafe (committed tr0) (committed (trl ++ extra)).
  Proof.
    intros mids Hl Hc Hi Hx. rewrite (committed_provisional_app trl extra Hx). exact (e2e_safe _ _ _ Hl Hc Hi).
  Qed.
End Sys.

Arguments Mid {TId TOrg TCont TAuth TName TVal}.
Arguments m_recv {TId TOrg TCont TAuth TName TVal}.
Arguments m_sent {TId TOrg TCont TAuth TName TVal}.

(** ** Each premise is needed

    Over [nat]-valued requests whose only observed part is the content. *)
Definition nreq (c : nat) : lreq nat nat nat nat nat nat := LReq c 0 0 c 0 (fun _ => []).
Definition ceq (a b : lreq nat nat nat nat nat nat) : Prop := lr_content a = lr_content b.

Lemma one_ok a b : ceq a b -> prefix_by ceq [a] [b].
Proof. intros H. exists 1. split; [cbn; lia|]. repeat constructor; exact H. Qed.

Lemma one_bad a b : ~ ceq a b -> ~ prefix_by ceq [a] [b].
Proof. intros H (k & _ & F). destruct k; inversion F; subst. contradiction. Qed.

(** Without the relay (the intermediary forwards something else), both
    hops are safe and the chain is not. *)
Theorem e2e_relay_needed :
  let m := Mid [nreq 0] [nreq 1] in
  LocalSafety _ _ _ _ _ _ ceq [nreq 0] [m] [nreq 1] /\
  (forall a b c, ceq a b -> ceq b c -> ceq a c) /\ ~ RelayAll _ _ _ _ _ _ ceq [m] /\
  ~ prefix_by ceq [nreq 1] [nreq 0].
Proof.
  cbn. split; [split; apply one_ok; reflexivity|]. split; [unfold ceq; congruence|]. split.
  - intros H. inversion H as [|? ? Hm _]. apply (one_bad (nreq 1) (nreq 0)); [discriminate|exact Hm].
  - apply one_bad. discriminate.
Qed.

(** Without transitivity of the observation ("within one"), every hop
    and every relay holds and the chain does not. *)
Definition near1 (a b : lreq nat nat nat nat nat nat) : Prop :=
  lr_content a <= S (lr_content b) /\ lr_content b <= S (lr_content a).

Theorem e2e_trans_needed :
  let m := Mid [nreq 1] [nreq 1] in
  LocalSafety _ _ _ _ _ _ near1 [nreq 0] [m] [nreq 2] /\ RelayAll _ _ _ _ _ _ near1 [m] /\
  ~ prefix_by near1 [nreq 2] [nreq 0].
Proof.
  cbn. unfold near1. cbn.
  split; [split; (exists 1; split; [cbn; lia|repeat constructor; cbn; lia])|].
  split; [repeat constructor; exists 1; split; [cbn; lia|repeat constructor; cbn; lia]|].
  intros (k & _ & F). destruct k; inversion F as [|? ? ? ? H]; subst. cbn in H. lia.
Qed.

(** ** The HTTP/1.1 instance: two RFC hops *)
Section H1Chain.
  Variable O : Type.

  (** Everything [W_h1] compares except identity and boundary, which
      name a position on one connection and cannot survive a hop. *)
  Definition H1Eq (a b : h1_lreq O) : Prop :=
    lr_org a = lr_org b /\ lr_content a = lr_content b /\ map sq (lr_auth a) = map sq (lr_auth b) /\
    forall n, map sq (lr_fields a n) = map sq (lr_fields b n).

  Lemma h1eq_trans a b c : H1Eq a b -> H1Eq b c -> H1Eq a c.
  Proof.
    intros (O1 & C1 & A1 & F1) (O2 & C2 & A2 & F2). split; [congruence|]. split; [congruence|].
    split; [congruence|]. intros n. rewrite F1. apply F2.
  Qed.

  Lemma full_h1eq r s : Full _ _ _ _ _ _ W_h1 (fun _ => True) r s -> prefix_by H1Eq r s.
  Proof.
    apply prefix_by_impl. intros a b (_ & Hc & Ha & Hf & _ & Ho). cbn in Hc, Ha, Hf.
    split; [exact Ho|]. split; [symmetry; exact Hc|]. split; [symmetry; exact Ha|].
    intros n. symmetry. exact (Hf n I).
  Qed.

  Lemma imap_ids_unique {X} conn (f : nat -> X -> h1_lreq O) l n :
    (forall i x, lr_id (f i x) = IdH1 conn i) -> NoDup (map lr_id (imap n f l)).
  Proof.
    intros H. revert n. induction l as [|x l IH]; intros n; cbn; constructor; [|apply IH].
    rewrite H. intros Hin. apply in_map_iff in Hin as (y & Ey & Iy).
    assert (G : forall l m, In y (imap m f l) -> exists i, m <= i /\ lr_id y = IdH1 conn i).
    { induction l0 as [|z l0 IH0]; intros m Im; [destruct Im|]. destruct Im as [<-|Im].
      - exists m. rewrite H. split; [lia|reflexivity].
      - destruct (IH0 _ Im) as (i & Li & Ei). exists i. split; [lia|exact Ei]. }
    destruct (G _ _ Iy) as (i & Li & Ei). rewrite Ei in Ey. injection Ey. lia.
  Qed.

  Theorem h1_ids_unique conn orgs q fuel ws :
    UniqueIds _ _ _ _ _ _ (h1_read O conn orgs q fuel ws) /\ UniqueIds _ _ _ _ _ _ (h1_sent O conn orgs ws).
  Proof. split; apply (imap_ids_unique conn); reflexivity. Qed.

  (** A writes [ws1] to B, B commits [rB] = what an RFC parser at [q1]
      reads, B forwards [ws2] relaying [rB] up to [H1Eq], C (an RFC
      parser at [q2]) reads [ws2].  The origin records of B and C agree
      with those of the hop before at the positions read. *)
  Theorem h1_chain_full conn1 conn2 (orgsA orgsB orgsB' orgsC : nat -> O) q1 q2 fuel ws1 ws2 :
    Forall qw_ok ws1 -> Forall qw_ok ws2 ->
    (forall i, i < length (h1_read O conn1 orgsB q1 fuel ws1) -> orgsB i = orgsA i) ->
    (forall i, i < length (h1_read O conn2 orgsC q2 fuel ws2) -> orgsC i = orgsB' i) ->
    prefix_by H1Eq (h1_sent O conn2 orgsB' ws2) (h1_read O conn1 orgsB q1 fuel ws1) ->
    EndToEndSafe _ _ _ _ _ _ H1Eq (h1_sent O conn1 orgsA ws1) (h1_read O conn2 orgsC q2 fuel ws2).
  Proof.
    intros H1 H2 Ag1 Ag2 Hr.
    apply (e2e_safe _ _ _ _ _ _ H1Eq _ [Mid (h1_read O conn1 orgsB q1 fuel ws1) (h1_sent O conn2 orgsB' ws2)] _).
    - split; [exact (full_h1eq _ _ (h1_full_indep O conn1 orgsA orgsB q1 fuel ws1 H1 Ag1))|].
      exact (full_h1eq _ _ (h1_full_indep O conn2 orgsB' orgsC q2 fuel ws2 H2 Ag2)).
    - split; [exact h1eq_trans|]. constructor; [exact Hr|constructor].
    - split; [exact (proj2 (h1_ids_unique conn1 orgsA q1 fuel ws1))|exact (proj1 (h1_ids_unique conn2 orgsC q2 fuel ws2))].
  Qed.
End H1Chain.
