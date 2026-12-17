(** * E05: one end-to-end theorem across several components

    End-to-End Composition & Proof Migration, item E05.  An abstract,
    explicitly scoped component model: a first sender, any number of
    intermediaries, a last receiver, all exchanging logical requests
    ([CompSpec.lreq]).  Each intermediary commits a list ([m_recv]) and
    forwards a list ([m_sent]).  The theorem

      WellFormed /\ LocalSafety /\ Compatible /\ IdentityPreserving
        /\ ProvisionalSuffix  ->  EndToEndSafe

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
    - [ProvisionalSuffix]: provisional events (accepted then dropped,
      reset streams) after the analysed trace do not enter a committed
      list ([CompSpec.committed_ignores_provisional]).

    Review R02/R04: [IdCorr] follows from the two uniqueness premises
    alone ([idcorr_of_unique]), and [ProvisionalSuffix] only allows a
    suffix.  [e2e_safe_mapped] / [e2e_system_life] are the stronger
    versions: per-hop identity maps and intermediaries' forwarding
    records ([HopM], [chain_map]), conclusion [EndToEndId] (the
    composite map sends each received identity to the one it stands
    for, injectively; [e2e_swap] separates it from [IdCorr]), and
    [LifecycleSafe] (provisional events anywhere, no commit after a
    close).  HTTP/1.1 instance: [h1_chain_mapped].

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
From FvHttp Require CrossId.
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
      [committed] of traces).  [ProvisionalSuffix]: the events the last
      receiver sees after the analysed prefix are provisional (accepted
      then dropped, stream reset, connection closed); they change nothing. *)
  Definition ProvisionalSuffix {I} (extra : list (cev L I)) : Prop := Forall (@provisional L I) extra.

  Lemma committed_provisional_app {I} (tr extra : list (cev L I)) :
    ProvisionalSuffix extra -> committed (tr ++ extra) = committed tr.
  Proof.
    revert tr. induction extra as [|e ex IH]; intros tr H; [rewrite app_nil_r; reflexivity|].
    inversion H as [|? ? He Hex]; subst. replace (tr ++ e :: ex) with ((tr ++ [e]) ++ ex) by (rewrite <- app_assoc; reflexivity).
    rewrite IH by exact Hex. rewrite (committed_ignores_provisional tr [] e He). rewrite app_nil_r. reflexivity.
  Qed.

  Theorem e2e_system {I} (tr0 trl extra : list (cev L I)) (trs : list (list (cev L I) * list (cev L I))) :
    let mids := map (fun t => Mid (committed (fst t)) (committed (snd t))) trs in
    LocalSafety (committed tr0) mids (committed trl) -> Compatible mids ->
    IdentityPreserving (committed tr0) (committed trl) -> ProvisionalSuffix extra ->
    EndToEndSafe (committed tr0) (committed (trl ++ extra)).
  Proof.
    intros mids Hl Hc Hi Hx. rewrite (committed_provisional_app trl extra Hx). exact (e2e_safe _ _ _ Hl Hc Hi).
  Qed.

  (** ** [IdCorr] alone is weak

      With unique identities on both ends, [IdCorr] holds of any two
      lists: equal identities on either side only at equal positions.
      It says the two equality relations have the same shape, not that
      the receiver's i-th identity is the one the sender used for the
      request it stands for ([idcorr_of_unique]; [e2e_swap] in the
      mapped section below shows a swap it does not see). *)
  Theorem idcorr_of_unique sent0 rlast :
    IdentityPreserving sent0 rlast -> IdCorr rlast sent0.
  Proof.
    intros [U0 Ul] i j a b a' b' Ea Eb Ea' Eb'. split; intros E.
    - assert (i = j) as -> by (apply (nodup_nth_eq (map lr_id rlast) i j (lr_id a) Ul);
        [rewrite nth_error_map, Ea; reflexivity|rewrite nth_error_map, Eb, E; reflexivity]).
      congruence.
    - assert (i = j) as -> by (apply (nodup_nth_eq (map lr_id sent0) i j (lr_id a') U0);
        [rewrite nth_error_map, Ea'; reflexivity|rewrite nth_error_map, Eb', E; reflexivity]).
      congruence.
  Qed.

  (** ** Identity maps from the components' records

      Each hop and each intermediary carries its own identity map, read
      off its own execution: a hop map [h] sends the identity a receiver
      gave a request to the identity the sender gave it (on HTTP/1.1 the
      position on the connection, on H2/H3 the stream the downgrade
      position came from: [CrossId], [DownOrder]); an intermediary's
      forwarding record [mm_rec] sends the identity of a request it
      forwarded to the identity under which it committed it.  [HopM h]:
      the hop is an [R]-prefix and, position by position, [h] maps the
      receiver's identity to the sender's. *)
  Definition HopM (h : TId -> TId) (rcv snd : list L) : Prop :=
    prefix_by (fun a b => R a b /\ h (lr_id a) = lr_id b) rcv snd.

  Record mmid := MMid { mm_recv : list L; mm_sent : list L; mm_rec : TId -> TId }.

  (** [sent0 -h0-> m1 ... mn -hn-> rlast]: each entry is an intermediary
      with the map of the hop after it. *)
  Fixpoint LocalSafetyM (sent0 : list L) (h0 : TId -> TId) (ms : list (mmid * (TId -> TId))) (rlast : list L) : Prop :=
    match ms with
    | [] => HopM h0 rlast sent0
    | (m, h) :: ms' => HopM h0 (mm_recv m) sent0 /\ LocalSafetyM (mm_sent m) h ms' rlast
    end.

  Definition RelayAllM (ms : list (mmid * (TId -> TId))) : Prop :=
    Forall (fun mh => HopM (mm_rec (fst mh)) (mm_sent (fst mh)) (mm_recv (fst mh))) ms.

  (** The end-to-end map: hop and record maps composed along the chain. *)
  Fixpoint chain_map (h0 : TId -> TId) (ms : list (mmid * (TId -> TId))) : TId -> TId :=
    match ms with
    | [] => h0
    | (m, h) :: ms' => fun x => h0 (mm_rec m (chain_map h ms' x))
    end.

  (** [EndToEndId mu]: the last receiver's list is an [R]-prefix of the
      first sender's, [mu] maps each received identity to the identity
      of the request it stands for, and [mu] is injective on what was
      received. *)
  Definition EndToEndId (mu : TId -> TId) (sent0 rlast : list L) : Prop :=
    prefix_by (fun a b => R a b /\ mu (lr_id a) = lr_id b) rlast sent0 /\
    forall i j a b, nth_error rlast i = Some a -> nth_error rlast j = Some b ->
      mu (lr_id a) = mu (lr_id b) -> i = j.

  Lemma local_chain_m (T : forall a b c, R a b -> R b c -> R a c) :
    forall ms sent0 h0 rlast, LocalSafetyM sent0 h0 ms rlast -> RelayAllM ms ->
      HopM (chain_map h0 ms) rlast sent0.
  Proof.
    induction ms as [|[m h] ms IH]; intros sent0 h0 rlast H Hr; [exact H|].
    destruct H as [H1 H2]. inversion Hr as [|? ? Hm Hms]; subst. cbn in Hm.
    pose proof (IH _ _ _ H2 Hms) as P.
    pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ P Hm) H1) as Q.
    eapply prefix_by_impl; [|exact Q]. intros a c (b & (z & [Haz Iaz] & [Hzb Izb]) & [Hbc Ibc]).
    split; [eauto|]. cbn. rewrite Iaz, Izb, Ibc. reflexivity.
  Qed.

  Theorem e2e_safe_mapped sent0 h0 ms rlast :
    (forall a b c, R a b -> R b c -> R a c) ->
    LocalSafetyM sent0 h0 ms rlast -> RelayAllM ms -> UniqueIds _ _ _ _ _ _ sent0 ->
    EndToEndId (chain_map h0 ms) sent0 rlast.
  Proof.
    intros T Hl Hr U. pose proof (local_chain_m T ms sent0 h0 rlast Hl Hr) as P. split; [exact P|].
    intros i j a b Ea Eb E. destruct P as (k & Hk & F).
    destruct (Forall2_nth_l _ _ _ F i a Ea) as (a' & Ea' & _ & Ia).
    destruct (Forall2_nth_l _ _ _ F j b Eb) as (b' & Eb' & _ & Ib).
    apply nth_error_firstn_some in Ea', Eb'.
    apply (nodup_nth_eq (map lr_id sent0) i j (lr_id a') U);
      [rewrite nth_error_map, Ea'; reflexivity|rewrite nth_error_map, Eb'; cbn; rewrite <- Ia, <- Ib, E; reflexivity].
  Qed.

  (** Over event traces, as [e2e_system]. *)
  Theorem e2e_system_mapped {I} (tr0 trl extra : list (cev L I)) (trs : list ((list (cev L I) * list (cev L I) * (TId -> TId)) * (TId -> TId))) h0 :
    let ms := map (fun t => (MMid (committed (fst (fst (fst t)))) (committed (snd (fst (fst t)))) (snd (fst t)), snd t)) trs in
    (forall a b c, R a b -> R b c -> R a c) ->
    LocalSafetyM (committed tr0) h0 ms (committed trl) -> RelayAllM ms ->
    UniqueIds _ _ _ _ _ _ (committed tr0) -> ProvisionalSuffix extra ->
    EndToEndId (chain_map h0 ms) (committed tr0) (committed (trl ++ extra)).
  Proof.
    intros ms T Hl Hr U Hx. rewrite (committed_provisional_app trl extra Hx). exact (e2e_safe_mapped _ _ _ _ T Hl Hr U).
  Qed.

  (** ** Lifecycle over whole traces

      [ProvisionalSuffix] (the premise of [e2e_system]) only allows
      provisional events after the analysed trace.  [LifecycleSafe tr
      full]: the observed trace [full] is the analysed trace [tr] with
      provisional events (accept, drop, reset) inserted anywhere
      ([Erases]), and nothing is committed on it after a close
      ([CompSpec.CloseFinal]).  Then the committed list is the analysed
      one ([committed_erases]) and is fixed at the first close
      ([closefinal_committed]).  What a front end does after a stream it
      forwarded early fails is not modelled here ([docs/trusted-base.md]). *)
  Inductive Erases {I} : list (cev L I) -> list (cev L I) -> Prop :=
  | ENil : Erases [] []
  | EKeep e tr full : Erases tr full -> Erases (e :: tr) (e :: full)
  | EIns e tr full : provisional e -> Erases tr full -> Erases tr (e :: full).

  Lemma committed_erases {I} (tr full : list (cev L I)) : Erases tr full -> committed full = committed tr.
  Proof.
    induction 1 as [|e tr full _ IH|e tr full P _ IH]; [reflexivity| |].
    - change (committed (e :: full)) with (committed ([e] ++ full)).
      change (committed (e :: tr)) with (committed ([e] ++ tr)).
      unfold committed in *. rewrite !flat_map_app, IH. reflexivity.
    - rewrite <- IH. exact (committed_ignores_provisional [] full e P).
  Qed.

  Lemma erases_refl {I} (tr : list (cev L I)) : Erases tr tr.
  Proof. induction tr; constructor; assumption. Qed.

  Lemma suffix_erases {I} (tr extra : list (cev L I)) : ProvisionalSuffix extra -> Erases tr (tr ++ extra).
  Proof.
    intros H. induction tr as [|e tr IH]; cbn; [|constructor; exact IH].
    induction H as [|e ex He _ IHx]; [constructor|]. constructor; assumption.
  Qed.

  Definition LifecycleSafe {I} (tr full : list (cev L I)) : Prop := Erases tr full /\ CloseFinal full.

  Lemma committed_nil_no_commit {I} (t : list (cev L I)) : ~ (exists q, In (CCommit q) t) -> committed t = [].
  Proof.
    induction t as [|e t IH]; intros N; [reflexivity|].
    destruct e as [q|q| | |]; cbn; try (apply IH; intros (q' & Iq); apply N; exists q'; right; exact Iq).
    exfalso. apply N. exists q. left. reflexivity.
  Qed.

  Theorem closefinal_committed {I} (t1 t2 : list (cev L I)) :
    CloseFinal (t1 ++ CClose :: t2) -> committed (t1 ++ CClose :: t2) = committed t1.
  Proof.
    intros C. assert (E : committed t2 = []).
    { apply committed_nil_no_commit. intros Ex. exact (C t1 t2 Ex (ex_intro _ [] eq_refl)). }
    unfold committed in *. rewrite flat_map_app. cbn. rewrite E, app_nil_r. reflexivity.
  Qed.

  (** [e2e_system_mapped] over whole traces of the two ends; both ends'
      committed lists are fixed at their first close (review S02: the
      sender's [CloseFinal] is used, not dropped). *)
  Theorem e2e_system_life {I} (tr0 full0 trl fulll : list (cev L I))
      (trs : list ((list (cev L I) * list (cev L I) * (TId -> TId)) * (TId -> TId))) h0 :
    let ms := map (fun t => (MMid (committed (fst (fst (fst t)))) (committed (snd (fst (fst t)))) (snd (fst t)), snd t)) trs in
    (forall a b c, R a b -> R b c -> R a c) ->
    LocalSafetyM (committed tr0) h0 ms (committed trl) -> RelayAllM ms ->
    UniqueIds _ _ _ _ _ _ (committed tr0) ->
    LifecycleSafe tr0 full0 -> LifecycleSafe trl fulll ->
    EndToEndId (chain_map h0 ms) (committed full0) (committed fulll) /\
    (forall t1 t2, full0 = t1 ++ CClose :: t2 -> committed full0 = committed t1) /\
    (forall t1 t2, fulll = t1 ++ CClose :: t2 -> committed fulll = committed t1).
  Proof.
    intros ms T Hl Hr U [E0 C0] [El Cl].
    split; [rewrite (committed_erases _ _ E0), (committed_erases _ _ El); exact (e2e_safe_mapped _ _ _ _ T Hl Hr U)|].
    split; intros t1 t2 ->; [exact (closefinal_committed t1 t2 C0)|exact (closefinal_committed t1 t2 Cl)].
  Qed.
End Sys.

Arguments Mid {TId TOrg TCont TAuth TName TVal}.
Arguments m_recv {TId TOrg TCont TAuth TName TVal}.
Arguments m_sent {TId TOrg TCont TAuth TName TVal}.
Arguments MMid {TId TOrg TCont TAuth TName TVal}.
Arguments mm_recv {TId TOrg TCont TAuth TName TVal}.
Arguments mm_sent {TId TOrg TCont TAuth TName TVal}.
Arguments mm_rec {TId TOrg TCont TAuth TName TVal}.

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

(** The swap of the review (R02): two requests with the same content,
    received in swapped order under fresh identities.  [e2e_safe]'s
    conclusion holds (prefix, both ends unique, [IdCorr]); the
    receiver's record [mu] (10 stands for 0, 11 for 1) shows the swap,
    and [EndToEndId] fails. *)
Definition ireq (i c : nat) : lreq nat nat nat nat nat nat := LReq i 0 0 c 0 (fun _ => []).

Theorem e2e_swap :
  let sent0 := [ireq 0 7; ireq 1 7] in
  let rlast := [ireq 11 7; ireq 10 7] in
  let mu := fun x => x - 10 in
  EndToEndSafe _ _ _ _ _ _ ceq sent0 rlast /\
  IdentityPreserving _ _ _ _ _ _ sent0 rlast /\
  ~ EndToEndId _ _ _ _ _ _ ceq mu sent0 rlast.
Proof.
  cbn. assert (U : IdentityPreserving _ _ _ _ _ _ [ireq 0 7; ireq 1 7] [ireq 11 7; ireq 10 7]).
  { split; cbn; repeat constructor; cbn; intuition discriminate. }
  split; [|split; [exact U|]].
  - split; [exists 2; split; [cbn; lia|cbn; repeat constructor]|exact (idcorr_of_unique _ _ _ _ _ _ _ _ U)].
  - intros [(k & _ & F) _]. destruct k as [|k]; inversion F as [|? ? ? ? [_ H] _]; subst. cbn in H. discriminate H.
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

  (** The positional hop map of HTTP/1.1: position [i] of the receiver's
      connection stands for position [i] of the sender's connection
      [conn]. *)
  Definition pos_map (conn : nat) (x : rid) : rid :=
    match x with IdH1 _ i => IdH1 conn i | y => y end.

  Lemma forall2_pos {A B} (P : A -> B -> Prop) (fa : A -> rid) (fb : B -> rid) c1 c2 :
    forall l1 l2 n, (forall i a, nth_error l1 i = Some a -> fa a = IdH1 c1 (n + i)) ->
      (forall i b, nth_error l2 i = Some b -> fb b = IdH1 c2 (n + i)) ->
      Forall2 P l1 l2 -> Forall2 (fun a b => P a b /\ pos_map c2 (fa a) = fb b) l1 l2.
  Proof.
    intros l1 l2 n Ha Hb F. revert n Ha Hb.
    induction F as [|a b l1 l2 Hp F IH]; intros n Ha Hb; constructor.
    - split; [exact Hp|]. rewrite (Ha 0 a eq_refl), (Hb 0 b eq_refl). reflexivity.
    - apply (IH (S n)).
      + intros i x E. rewrite (Ha (S i) x E). f_equal. lia.
      + intros i x E. rewrite (Hb (S i) x E). f_equal. lia.
  Qed.

  (** One HTTP/1.1 hop with its positional map, from [Full]. *)
  Lemma h1_hop_mapped conn_r conn_s (orgsR orgsS : nat -> O) q fuel ws :
    Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn_r orgsR q fuel ws) (h1_sent O conn_s orgsS ws) ->
    HopM _ _ _ _ _ _ H1Eq (pos_map conn_s) (h1_read O conn_r orgsR q fuel ws) (h1_sent O conn_s orgsS ws).
  Proof.
    intros F. pose proof (full_h1eq _ _ F) as (k & Hk & P). exists k. split; [exact Hk|].
    apply (forall2_pos _ lr_id lr_id conn_r conn_s _ _ 0); [| |exact P].
    - intros i a E. exact (proj1 (CrossId.nth_error_h1_read O conn_r orgsR q fuel ws i a E)).
    - intros i b E. apply nth_error_firstn_some in E.
      destruct (CrossId.nth_error_h1_sent O conn_s orgsS ws i b E) as (w & e & _ & ->). reflexivity.
  Qed.

  (** [h1_chain_full] with identity maps: the intermediary's forwarding
      record says that the request it wrote at position [i] of [conn2]
      is the one it committed at position [i] of [conn1] (the relay
      premise, now with its record).  The end-to-end map is the
      composite of the hop maps and the record; it maps each of C's
      positions to the position of A's request it stands for, and it is
      injective. *)
  Theorem h1_chain_mapped conn1 conn2 (orgsA orgsB orgsB' orgsC : nat -> O) q1 q2 fuel ws1 ws2 :
    Forall qw_ok ws1 -> Forall qw_ok ws2 ->
    (forall i, i < length (h1_read O conn1 orgsB q1 fuel ws1) -> orgsB i = orgsA i) ->
    (forall i, i < length (h1_read O conn2 orgsC q2 fuel ws2) -> orgsC i = orgsB' i) ->
    HopM _ _ _ _ _ _ H1Eq (pos_map conn1) (h1_sent O conn2 orgsB' ws2) (h1_read O conn1 orgsB q1 fuel ws1) ->
    EndToEndId _ _ _ _ _ _ H1Eq (fun x => pos_map conn1 (pos_map conn1 (pos_map conn2 x)))
      (h1_sent O conn1 orgsA ws1) (h1_read O conn2 orgsC q2 fuel ws2).
  Proof.
    intros H1 H2 Ag1 Ag2 Hr.
    apply (e2e_safe_mapped _ _ _ _ _ _ H1Eq _ (pos_map conn1)
             [(MMid (h1_read O conn1 orgsB q1 fuel ws1) (h1_sent O conn2 orgsB' ws2) (pos_map conn1), pos_map conn2)] _
             h1eq_trans).
    - split; [exact (h1_hop_mapped _ _ _ _ _ _ _ (h1_full_indep O conn1 orgsA orgsB q1 fuel ws1 H1 Ag1))|].
      exact (h1_hop_mapped _ _ _ _ _ _ _ (h1_full_indep O conn2 orgsB' orgsC q2 fuel ws2 H2 Ag2)).
    - constructor; [exact Hr|constructor].
    - exact (proj2 (h1_ids_unique conn1 orgsA q1 fuel ws1)).
  Qed.
End H1Chain.
