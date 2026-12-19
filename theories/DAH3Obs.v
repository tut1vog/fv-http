(** * DA52-DA59 (file DAH3Obs): identity and observation adequacy for HTTP/3

    DA52 three events for a stream [s] of a run whose chunks are [evs]:
    - seen: some chunk labelled [s] arrived ([sids3], [seen_iff]);
    - produced: some nonempty chunk labelled [s] arrived ([sids3n],
      [produced_iff]);
    - committed: the front end committed [s] ([t_cm]).
    [produced_seen]: produced implies seen; [seen_not_produced]: not
    conversely (an empty chunk); [h3_events_reach]: both gaps occur in
    the reachable runs of nginx's HTTP/3 chain (a stream seen with no
    byte, a stream with bytes and no commit); [h3_commit_produced]:
    every reachable commit is of a produced stream.

    DA53 two send representations: [h3hist] (DAMuxH23) issues the seen
    streams, [h3nhist] the produced ones; [h3n_beta], [h3n_msafe_nobv]:
    [h3nhist] is [beta]'s reading of SD's [h3_wn] carrier
    (SDObsInst), as [h3hist] is of [h3_w].

    DA54 empty sends.
    - [h3_ident_mono] (preservation): [MSafe] with produced streams gives
      [MSafe] with seen streams;
    - [h3_ident_exact]: the converse holds exactly when every claimed
      stream is produced;
    - [h3_ident_nonempty] (equivalence): it holds whenever no commit is
      empty: a nonempty honest commit names a produced stream
      ([DAMuxEvent.sends_reflect]);
    - [h3_ident_differ]: an empty commit of an empty stream separates
      them;
    - [h3_chain_ident]: on every reachable state of the chain both are
      [MSafe] ([SDObsInst.h3_tags_nonempty]).
    The empty send matters only for empty commits; no commit is empty
    on the reachable runs.  No premise says that sends are nonempty.

    DA55 an independent byte attribution: [Attr3 evs k s u]: unit [u] is
    a byte of a chunk labelled [s] among the first [k] chunks.  It uses
    no reader footprint, tag list or ghost state.  [h3ahist]: the
    history whose commits consume their attributed bytes.
    [attr3_honest]: it is honest by construction.

    DA56-DA57 observation adequacy.
    - [h3_obs_exact]: for any commits and tag lists with the same
      streams, [MSafe observed <-> MSafe attributed /\ Honest observed];
    - [h3_obs_equal] (actual commit times): on every reachable state,
      the tags of the i-th commit are exactly the bytes attributed to
      its stream among the first [ks_i] chunks, [ks_i] being the
      chunks read at that commit ([SDObsInst.j3t_alltags]);
    - [h3_chain_obs]: so both histories are [MSafe] there.
    Unlike HTTP/2 (DAH2Obs: incomparable footprints) the two footprints
    are equal on the reachable runs, not only their verdicts.

    DA58 identity: [h3_id_from_tags]: on reachable runs a commit's
    stream is recoverable from any of its tags (the label of the tag's
    chunk) and it has one; [h3_empty_id_free]: with empty tag lists the
    stream is not determined by the tags.

    DA59 relative minimality.
    - abstract histories: claims, footprints and production are needed
      (DAMuxEvent, DAMux);
    - well-formed ([StructIntegrity], DAMuxH23.h3_msafe_nodup; here
      [h3n_msafe_nodup] for [h3_wn]): the verdict is [NoDup] of the
      committed streams; [h3_claims_needed]: and that list cannot be
      dropped (same chunks, honest issued commits, one list safe, the
      other not);
    - without integrity the list does not suffice
      ([h3_claims_insufficient_misrouted]);
    - reachable: always [MSafe] ([h3_chain_obs]). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd CompStream InstH1 H3Chain H3Run DownOrder SDGeneric SDTrans SDGenericH3 SDObsInst
  DALogic DAMinimal DAH1 DAH1Min DAMuxEvent DAMux DAMuxH23.
From FvHttp Require H3Msg Qpack QpackH3 ReqFwdSp.
From Stdlib Require Import List.
Import ListNotations.

(** ** DA52 *)
Theorem seen_iff evs s : In s (sids3 evs) <-> exists d, In (s, d) evs.
Proof.
  unfold sids3. rewrite nodup_In, in_map_iff. split.
  - intros ([s' d] & E & I). cbn in E. subst. eauto.
  - intros (d & I). exists (s, d). auto.
Qed.

Theorem produced_iff evs s : In s (sids3n evs) <-> exists d, In (s, d) evs /\ d <> [].
Proof.
  unfold sids3n. rewrite nodup_In, in_map_iff. split.
  - intros ([s' d] & E & I). apply filter_In in I as [I N]. cbn in E, N. subst. exists d. split; [exact I|].
    intros ->. discriminate N.
  - intros (d & I & N). exists (s, d). split; [reflexivity|]. apply filter_In. split; [exact I|].
    destruct d; [contradiction|reflexivity].
Qed.

Theorem produced_seen evs : incl (sids3n evs) (sids3 evs).
Proof. intros s I. apply produced_iff in I as (d & I & _). apply seen_iff. eauto. Qed.

Theorem seen_not_produced : In 0 (sids3 [(0, [])]) /\ ~ In 0 (sids3n [(0, [])]).
Proof. split; [left; reflexivity|intros []]. Qed.

Theorem h3prod_produced evs t s : h3prod evs t = Some s -> In s (sids3n evs).
Proof.
  unfold h3prod. destruct (nth_error evs (fst t)) as [[s' d]|] eqn:E; [|discriminate].
  destruct (Nat.ltb_spec (snd t) (length d)) as [L|]; [|discriminate]. intros X. injection X as <-.
  apply produced_iff. exists d. split; [exact (nth_error_In _ _ E)|]. intros ->. cbn in L. lia.
Qed.

Lemma h3prod_some (evs : list chunk) k o s d : nth_error evs k = Some (s, d) -> o < length d -> h3prod evs (k, o) = Some s.
Proof.
  intros E L. unfold h3prod. cbn [fst snd]. match goal with |- context [nth_error ?l k] => replace (nth_error l k) with (Some (s, d)) by exact (eq_sym E) end.
  destruct (Nat.ltb_spec o (length d)); [reflexivity|lia].
Qed.

Theorem produced_prod evs s : In s (sids3n evs) -> exists t, h3prod evs t = Some s.
Proof.
  intros I. apply produced_iff in I as (d & I & N). apply In_nth_error in I as (k & E).
  exists (k, 0). unfold h3prod. cbn [fst snd]. match goal with |- context [nth_error ?l k] => replace (nth_error l k) with (Some (s, d)) by exact (eq_sym E) end. destruct d; [contradiction|reflexivity].
Qed.

(** ** DA53 *)
Definition h3nhist (evs : list chunk) (cms : list (nat * list (nat * nat))) : mhist (nat * nat) :=
  WithSends (sids3n evs) (h3hist evs cms).

Definition H3BN evs cms : hop qu := beta (nat * nat) qu QStream qproj (h3nhist evs cms).
Definition H3CN evs cms : hop qu := SDTrans.Hop (h3_wn evs) (h3_r cms).

Theorem h3n_beta evs cms : AnchorsEq (H3BN evs cms) (H3CN evs cms) /\ FeetEq (H3BN evs cms) (H3CN evs cms).
Proof.
  unfold H3BN, H3CN, beta, h3nhist, WithSends, h3hist, h3_wn, h3_r. cbn. rewrite !map_map. split; split; apply f2_map; intros x _; cbn.
  - reflexivity.
  - reflexivity.
  - intros [s|k o]; cbn; [tauto|]. unfold MSent, h3prod. cbn [mprod fst snd]. destruct (nth_error evs k) as [[s d]|].
    + destruct (Nat.ltb_spec o (length d)) as [L|L]; split.
      * intros X. injection X as <-. exists d. auto.
      * intros (d' & X & L'). injection X as -> ->. reflexivity.
      * discriminate.
      * intros (d' & X & L'). injection X as -> ->. lia.
    + split; [discriminate|intros (d' & X & _); discriminate].
  - intros [s|k o]; cbn; reflexivity.
Qed.

Theorem h3n_msafe_nobv evs cms : MSafe (h3nhist evs cms) <-> NoBV (H3CN evs cms).
Proof.
  rewrite (msafe_iff (nat * nat) qu QStream (fun t => QUnit (fst t) (snd t)) qproj (fun t => ltac:(destruct t; reflexivity))
             (fun s s' E => ltac:(injection E; auto))).
  destruct (h3n_beta evs cms) as (A & F). split; [exact (ae_fe_nobv _ _ A F)|exact (ae_fe_nobv _ _ (aeq_sym _ _ A) (feq_sym _ _ F))].
Qed.

Theorem h3n_msafe_nodup evs cms : StructIntegrity (h3_wn evs) (h3_r cms) -> (MSafe (h3nhist evs cms) <-> NoDup (map fst cms)).
Proof.
  intros S. rewrite h3n_msafe_nobv.
  assert (Q : Exclusive (hr (H3CN evs cms)) <-> NoDup (map fst cms))
    by exact (excl_nodup_fst QStream (fun s s' E => ltac:(injection E; auto))
                (fun c u => match u with QUnit k o => In (k, o) (snd c) | QStream _ => False end) cms).
  unfold NoBV, HopSI. unfold H3CN in Q |- *. cbn [hw hr] in Q |- *. tauto.
Qed.

(** ** DA54 *)
Lemma h3_claims evs cms j s c : Claims (h3hist evs cms) j s c ->
  exists tg, nth_error cms j = Some (s, tg) /\ c = fun t => In t tg.
Proof.
  unfold Claims. cbn. rewrite nth_error_map. destruct (nth_error cms j) as [[s0 tg]|]; cbn; [|discriminate].
  intros X. injection X as <- <-. eauto.
Qed.

Lemma h3_claims_in evs cms c : In c cms -> exists j, Claims (h3hist evs cms) j (fst c) (fun t => In t (snd c)).
Proof.
  intros I. apply In_nth_error in I as (j & E). exists j. unfold Claims. cbn. rewrite nth_error_map, E. reflexivity.
Qed.

Lemma h3_seen_hist evs cms : WithSends (sids3 evs) (h3hist evs cms) = h3hist evs cms.
Proof. reflexivity. Qed.

Theorem h3_ident_mono evs cms : MSafe (h3nhist evs cms) -> MSafe (h3hist evs cms).
Proof. rewrite <- h3_seen_hist. apply sends_mono, produced_seen. Qed.

Theorem h3_ident_exact evs cms :
  MSafe (h3nhist evs cms) <-> MSafe (h3hist evs cms) /\ forall c, In c cms -> In (fst c) (sids3n evs).
Proof.
  unfold h3nhist. rewrite (sends_exact _ (sids3n evs) (sids3 evs) _ (produced_seen evs)), h3_seen_hist.
  split; intros (S & I); split; try exact S.
  - intros c Ic. destruct (h3_claims_in evs cms c Ic) as (j & C). exact (I _ _ _ C).
  - intros j s c C. destruct (h3_claims evs cms j s c C) as (tg & E & _).
    exact (I (s, tg) (nth_error_In _ _ E)).
Qed.

Theorem h3_ident_nonempty evs cms : (forall c, In c cms -> snd c <> []) ->
  (MSafe (h3nhist evs cms) <-> MSafe (h3hist evs cms)).
Proof.
  intros N. unfold h3nhist. rewrite <- (h3_seen_hist evs cms) at 2. apply sends_reflect; [apply produced_seen| |].
  - intros s t P. exact (h3prod_produced evs t s P).
  - intros j s c C. destruct (h3_claims evs cms j s c C) as (tg & E & ->).
    destruct tg as [|u tg]; [exfalso; exact (N _ (nth_error_In _ _ E) eq_refl)|]. exists u. left. reflexivity.
Qed.

Theorem h3_ident_differ : MSafe (h3hist [(0, [])] [(0, [])]) /\ ~ MSafe (h3nhist [(0, [])] [(0, [])]).
Proof.
  split.
  - intros j s c C. destruct (h3_claims _ _ j s c C) as (tg & E & ->). destruct j as [|j]; [|destruct j; discriminate E].
    injection E as <- <-. split; [left; reflexivity|]. split; [intros t []|].
    intros k c' C'. destruct (h3_claims _ _ k 0 c' C') as (tg' & E' & _). destruct k as [|k]; [reflexivity|destruct k; discriminate E'].
  - intros S. destruct (S 0 0 (fun t => In t []) eq_refl) as (I & _). exact (proj2 seen_not_produced I).
Qed.

(** ** DA55 *)
Definition Attr3 (evs : list chunk) (k s : nat) (u : nat * nat) : Prop :=
  fst u < k /\ exists d, nth_error evs (fst u) = Some (s, d) /\ snd u < length d.

Definition h3ahist (evs : list chunk) (cks : list (nat * nat)) : mhist (nat * nat) :=
  MHist (sids3 evs) (h3prod evs) (map (fun c => (fst c, Attr3 evs (snd c) (fst c))) cks).

Theorem attr3_honest evs cks : Honest (h3ahist evs cks).
Proof.
  intros j s c t C Ct. unfold Claims in C. cbn in C. rewrite nth_error_map in C.
  destruct (nth_error cks j) as [[s0 k]|]; cbn in C; [|discriminate]. injection C as <- <-.
  destruct Ct as (_ & d & E & L). destruct t as [k0 o]. exact (h3prod_some evs k0 o s0 d E L).
Qed.

(** ** DA56-DA57 *)
Theorem h3_obs_exact evs cms cks : map fst cms = map fst cks ->
  (MSafe (h3hist evs cms) <-> MSafe (h3ahist evs cks) /\ Honest (h3hist evs cms)).
Proof.
  intros M. apply obs_exact; [|apply attr3_honest]. split; [reflexivity|]. split; [reflexivity|]. cbn. rewrite !map_map. exact M.
Qed.

Lemma in_alltags evs s u : In u (alltags evs s) <-> exists d, nth_error evs (fst u) = Some (s, d) /\ snd u < length d.
Proof.
  split.
  - intros H. destruct (alltags_lt evs s u H) as [_ (d & E & L)]. eauto.
  - induction evs as [|[sid d] evs IH] using rev_ind; intros (d0 & E & L).
    + destruct (fst u); discriminate E.
    + rewrite alltags_snoc. apply in_or_app. destruct (Nat.lt_ge_cases (fst u) (length evs)) as [Lt|Ge].
      * left. apply IH. exists d0. rewrite nth_error_app1 in E by exact Lt. auto.
      * rewrite nth_error_app2 in E by exact Ge. destruct (fst u - length evs) as [|n] eqn:En; [|destruct n; discriminate E].
        cbn in E. injection E as -> ->. right. rewrite Nat.eqb_refl. unfold tags. apply in_map_iff. exists (snd u). split.
        -- destruct u as [k o]; cbn in *. f_equal. unfold chunk in *. lia.
        -- apply in_seq. lia.
Qed.

Lemma in_alltags_firstn evs k s u : In u (alltags (firstn k evs) s) <-> Attr3 evs k s u.
Proof.
  rewrite in_alltags. unfold Attr3. rewrite nth_error_firstn. destruct (Nat.ltb_spec (fst u) k) as [L|L].
  - split; [intros X; split; [exact L|exact X]|intros (_ & X); exact X].
  - split; [intros (d & X & _); discriminate X|intros (L' & _); lia].
Qed.

Section Reach.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option Spec.field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).

  Lemma j3t_cm S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    map ent_sid (t_log (j_h3 S)) = t_cm (j_h3 S).
  Proof.
    intros K. pose proof (proj2 (j3t_iff _ _ _ _ _ _ _ _ _ _ _ _ _ S) (ex_intro _ evs (ex_intro _ ks (ex_intro _ rt (ex_intro _ lt K))))) as HR.
    destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S HR) as (Hf & _). unfold H3XFs in Hf.
    exact (proj1 (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf)).
  Qed.

  Theorem h3_obs_equal S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    forall i s tg k, nth_error (combine (t_cm (j_h3 S)) lt) i = Some (s, tg) -> nth_error ks i = Some k ->
      forall u, In u tg <-> Attr3 evs k s u.
  Proof.
    intros K i s tg k Ec Ek u. pose proof (j3t_cm S evs ks rt lt K) as Hm.
    apply nth_error_combine in Ec as [Es Et].
    rewrite <- Hm, nth_error_map in Es. destruct (nth_error (t_log (j_h3 S)) i) as [[[s0 c] x]|] eqn:El; [|discriminate Es].
    injection Es as Es. unfold ent_sid in Es. cbn in Es. subst s0.
    destruct (j3t_alltags _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K) as (_ & _ & _ & Lg).
    destruct (Lg i s c x El) as (tg' & k' & Et' & Ek' & _ & ->). rewrite Et in Et'. injection Et' as ->.
    rewrite Ek in Ek'. injection Ek' as <-. apply in_alltags_firstn.
  Qed.

  Lemma length_lt_ks S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    length lt = length (t_cm (j_h3 S)) /\ length ks = length (t_cm (j_h3 S)).
  Proof.
    intros K. rewrite <- (j3t_cm S evs ks rt lt K), length_map.
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K) as (_ & _ & Ll & Lk & _). auto.
  Qed.

  Lemma map_fst_combine {A B} (l : list A) (l' : list B) : length l = length l' -> map fst (combine l l') = l.
  Proof.
    revert l'. induction l as [|a l IH]; intros [|b l'] E; cbn in *; try discriminate; [reflexivity|]. rewrite IH by lia. reflexivity.
  Qed.

  Theorem h3_chain_obs S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    MSafe (h3hist evs (combine (t_cm (j_h3 S)) lt)) /\ MSafe (h3ahist evs (combine (t_cm (j_h3 S)) ks)).
  Proof.
    intros K. pose proof (h3_chain_msafe _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K) as M. split; [exact M|].
    destruct (length_lt_ks S evs ks rt lt K) as [Ll Lk].
    apply (proj1 (h3_obs_exact evs _ _ (eq_trans (map_fst_combine _ _ (eq_sym Ll)) (eq_sym (map_fst_combine _ _ (eq_sym Lk)))))), M.
  Qed.

  (** ** DA58 *)
  Theorem h3_id_from_tags S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    forall c, In c (combine (t_cm (j_h3 S)) lt) -> snd c <> [] /\ forall u, In u (snd c) -> h3prod evs u = Some (fst c).
  Proof.
    intros K c Ic. split; [exact (h3_tags_nonempty _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K c Ic)|].
    intros u Iu. destruct (h3_claims_in evs _ c Ic) as (j & C).
    destruct (proj1 (h3_chain_obs S evs ks rt lt K) j _ _ C) as (_ & U & _). exact (U u Iu).
  Qed.

  Theorem h3_commit_produced S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    forall c, In c (combine (t_cm (j_h3 S)) lt) -> In (fst c) (sids3n evs).
  Proof.
    intros K c Ic. destruct (h3_id_from_tags S evs ks rt lt K c Ic) as (N & P).
    destruct (snd c) as [|u tg] eqn:E; [contradiction|]. apply (h3prod_produced evs u), P. left. reflexivity.
  Qed.

  Theorem h3_chain_ident S evs ks rt lt : J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
    MSafe (h3hist evs (combine (t_cm (j_h3 S)) lt)) /\ MSafe (h3nhist evs (combine (t_cm (j_h3 S)) lt)).
  Proof.
    intros K. pose proof (proj1 (h3_chain_obs S evs ks rt lt K)) as M. split; [exact M|].
    apply (proj2 (h3_ident_nonempty _ _ (fun c Ic => proj1 (h3_id_from_tags S evs ks rt lt K c Ic)))), M.
  Qed.
End Reach.

(** DA52: both gaps between the three events occur in reachable runs:
    stream 0 is seen with no byte, stream 4 has a byte and no commit. *)
Theorem h3_events_reach :
  exists S evs ks rt lt,
    J3T 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp (spec_full_mr strict)
      QpackH3.ex_t0 S evs ks rt lt /\
    In 0 (sids3 evs) /\ ~ In 0 (sids3n evs) /\ In 4 (sids3n evs) /\ ~ In 4 (t_cm (j_h3 S)).
Proof.
  do 5 eexists. split.
  - eapply TF; [eapply TF; [apply T0| |]|  |].
    + apply (LFrame _ _ _ _ _ _ _ _ _ _ _ 0 [] false); [reflexivity|cbn; lia|intros []].
    + reflexivity.
    + apply (LFrame _ _ _ _ _ _ _ _ _ _ _ 4 [x61] false); [reflexivity|cbn; lia|intros []].
    + reflexivity.
  - cbn. split; [auto|]. split; [intros [E|[]]; discriminate E|]. split; [left; reflexivity|intros []].
Qed.

(** ** DA58 *)
Theorem h3_empty_id_free :
  MSafe (h3hist [(0, []); (4, [])] [(0, [])]) /\ MSafe (h3hist [(0, []); (4, [])] [(4, [])]).
Proof.
  split; intros j s c C; destruct (h3_claims _ _ j s c C) as (tg & E & ->); (destruct j as [|j]; [|destruct j; discriminate E]);
    injection E as <- <-; (split; [cbn; auto|]); (split; [intros t []|]);
    intros k c' C'; destruct (h3_claims _ _ k _ c' C') as (tg' & E' & _); (destruct k as [|k]; [reflexivity|destruct k; discriminate E']).
Qed.

(** ** DA59 *)
Definition ev2 : list chunk := [(0, [x61]); (4, [x62])].

Theorem h3_claims_needed :
  MSafe (h3hist ev2 [(0, [(0, 0)]); (4, [(1, 0)])]) /\
  Issued (h3hist ev2 [(0, [(0, 0)]); (0, [(0, 0)])]) /\ Honest (h3hist ev2 [(0, [(0, 0)]); (0, [(0, 0)])]) /\
  ~ MSafe (h3hist ev2 [(0, [(0, 0)]); (0, [(0, 0)])]).
Proof.
  split; [|split; [|split]].
  - intros j s c C. destruct (h3_claims _ _ j s c C) as (tg & E & ->).
    destruct j as [|[|j]]; [| |destruct j; discriminate E]; injection E as <- <-;
      (split; [cbn; auto|]); (split; [intros t [<-|[]]; reflexivity|]);
      intros k c' C'; destruct (h3_claims _ _ k _ c' C') as (tg' & E' & _);
      (destruct k as [|[|k]]; [| |destruct k; discriminate E']); first [reflexivity|discriminate E'].
  - intros j s c C. destruct (h3_claims _ _ j s c C) as (tg & E & ->).
    destruct j as [|[|j]]; [| |destruct j; discriminate E]; injection E as <- <-; cbn; auto.
  - intros j s c t C Ct. destruct (h3_claims _ _ j s c C) as (tg & E & ->).
    destruct j as [|[|j]]; [| |destruct j; discriminate E]; injection E as <- <-; destruct Ct as [<-|[]]; reflexivity.
  - intros S. destruct (S 0 0 (fun t => In t [(0, 0)]) eq_refl) as (_ & _ & L).
    specialize (L 1 (fun t => In t [(0, 0)]) eq_refl). discriminate L.
Qed.

Theorem h3_claims_insufficient_misrouted :
  NoDup (map fst [(0, [(0, 0); (1, 0)])]) /\ ~ MSafe (h3hist [(0, [x61]); (4, [x62])] [(0, [(0, 0); (1, 0)])]).
Proof.
  split; [constructor; [intros []|constructor]|]. rewrite h3_msafe_nobv. intros (S & _). exact (h3_misroute_violates S).
Qed.
