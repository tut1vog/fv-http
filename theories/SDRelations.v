(** * SD07: the candidate definitions and the existing security properties

    Every relation below is proved; the matrix in
    [docs/smuggling-definition.md] sorts them into proven equivalence,
    proven implication, implication under extra premises, proven
    independence, and open.

    - [XSpec.XSecure]:
      [provfree_xsecure]: [ProvFree] (no fan-out, no self-originated
      requests) with semantic consistency implies [XSecure] when the
      identities are read off the provenance ([prov_ids]);
      [xsecure_not_provfree]: [XSecure] with identities supplied
      otherwise does not imply [ProvFree] -- two requests with the same
      content let a smuggled commitment borrow the identity of a request
      that was never realized -- while [XSecure] with [prov_ids] rejects
      the same run ([prov_ids_detect]).  [ChainSecure] has [XSecure] as
      its first component ([chainsecure_xsecure]), so it is related to
      the new definition only through that component; its H1 instance
      fixes the identities to positions ([ChainSecure.h1_chain_secure]
      uses [seq 0 n]), i.e. positional provenance.
    - [Refine.NoSmuggle] and candidate A ([PrefixFree]):
      [obs_prefix_iff]: [Refine.obs_prefix] is [CompSpec.prefix_by eq];
      [refine_nosmuggle_encoded]: [NoSmuggle F be] is, exactly,
      [PrefixFree] (with equality) of the trace that encodes each run
      with *positional* provenance ([encode]).
    - candidate A and candidate C:
      [prefix_not_provfree] (identical content hides a smuggled
      commitment) and [provfree_not_prefix_retry], [provfree_not_prefix_h2]
      (a declared retry, a multiplexed reordering) make them independent;
      [positional_sem_iff_prefix]: under positional provenance, request
      integrity ([SemConsistent]) and [PrefixFree] coincide.
    - the definition is a *family*: [provfree_policy_mono] (a more
      permissive policy keeps it), [no_policy_independent_definition]
      (no predicate on traces agrees with [ProvFree P] for every policy),
      [no_content_definition] (no predicate on what an observer of
      origins, contents and event order sees agrees with it even for one
      fixed policy).  Hence [SmugglingFree Sys P Obs].
    - origin labels and identity are not interchangeable:
      [origin_not_provfree], [provfree_not_origin];
    - request integrity and [ProvFree] are independent
      ([integrity_provfree_independent]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec SDExecution SDCorrespondence SDSanity.
From FvHttp Require Spec Refine XSpec ChainSecure.
Import ListNotations.

(** ** Small list facts *)
Lemma Forall2_nth_intro {X Y} (R : X -> Y -> Prop) l1 l2 :
  length l1 = length l2 -> (forall j x y, nth_error l1 j = Some x -> nth_error l2 j = Some y -> R x y) -> Forall2 R l1 l2.
Proof.
  revert l2. induction l1 as [|x l1 IH]; intros [|y l2] L H; cbn in L; try discriminate; constructor.
  - exact (H 0 x y eq_refl eq_refl).
  - apply IH; [lia|]. intros j. exact (H (S j)).
Qed.

Lemma Forall2_nth_elim {X Y} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall j x y, nth_error l1 j = Some x -> nth_error l2 j = Some y -> R x y.
Proof.
  induction 1 as [|x y l1 l2 Hr _ IH]; intros [|j] a b E1 E2; cbn in E1, E2; try discriminate.
  - congruence.
  - exact (IH j a b E1 E2).
Qed.

Lemma Forall2_eq_iff {X} (l1 l2 : list X) : Forall2 eq l1 l2 <-> l1 = l2.
Proof.
  split; [induction 1; congruence|intros ->; induction l2; constructor; auto].
Qed.

Lemma prefix_by_map {X Y X' Y'} (R : X' -> Y' -> Prop) (f : X -> X') (g : Y -> Y') l1 l2 :
  prefix_by R (map f l1) (map g l2) <-> prefix_by (fun x y => R (f x) (g y)) l1 l2.
Proof.
  unfold prefix_by. rewrite length_map. split; intros (k & Lk & F); exists k; split; try exact Lk.
  - rewrite firstn_map in F. revert F. generalize (firstn k l2). clear. induction l1 as [|x l1 IH]; intros [|y l] F;
      inversion F; subst; constructor; auto.
  - rewrite firstn_map. revert F. generalize (firstn k l2). clear. induction 1; constructor; auto.
Qed.

Lemma prefix_by_nth {X Y} (R : X -> Y -> Prop) l1 l2 :
  prefix_by R l1 l2 -> forall j x, nth_error l1 j = Some x -> exists y, nth_error l2 j = Some y /\ R x y.
Proof.
  intros P j x E. apply prefix_by_k in P.
  assert (j < length l1) by (apply nth_error_Some; congruence).
  pose proof (Forall2_length P) as L. rewrite length_firstn in L.
  destruct (nth_error l2 j) as [y|] eqn:Ey; [|apply nth_error_None in Ey; lia].
  exists y. split; [reflexivity|]. apply (Forall2_nth_elim _ _ _ P j); [exact E|].
  rewrite nth_error_firstn. destruct (Nat.ltb_spec j (length l1)); [exact Ey|lia].
Qed.

Lemma NoDup_map_eq {X Y} (f : X -> Y) l x y : NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|z l IH]; intros Nd Hx Hy E; [destruct Hx|].
  cbn in Nd. inversion Nd as [|? ? Hn Nd']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; auto.
  - exfalso. apply Hn. rewrite E. apply in_map, Hy.
  - exfalso. apply Hn. rewrite <- E. apply in_map, Hx.
Qed.

(** ** [XSpec.XSecure] *)
Section XSecure.
  Context {O S K : Type}.
  Abbreviation Tr := (trace nat O S K Spec.request).
  Variable P : policy S Spec.request.

  (** The identity a commitment realizes, read off its provenance. *)
  Definition prov_id (d : dreq nat O K Spec.request) : nat := match d_src d with (i, _) :: _ => i | [] => 0 end.
  Definition prov_ids (tr : Tr) : list nat := map prov_id (commits tr).

  (** The front end's unit [u] carried [q]: an accepted request. *)
  Definition Front (tr : Tr) (u : nat) (q : S) : Prop := exists v, In v (accepted tr) /\ u_id v = u /\ u_sem v = q.

  Theorem provfree_xsecure (tr : Tr) :
    p_fanout P = false -> (forall t, ~ p_self P t) ->
    ProvFree P tr -> SemConsistent P tr ->
    XSpec.XSecure (prov_ids tr) (Front tr) (p_rel P) (map d_sem (commits tr)).
  Proof.
    intros Fo Ns (Tt & Pu & _ & Inj & _) Sc. split.
    - intros j t E. rewrite nth_error_map in E.
      destruct (nth_error (commits tr) j) as [d|] eqn:Ed; [|discriminate]. cbn in E. injection E as <-.
      destruct (Tt j d Ed) as [Ne|Hs]; [|exfalso; exact (Ns _ Hs)].
      destruct (d_src d) as [|[i k] rest] eqn:Es; [congruence|].
      assert (Hi : In (i, k) (d_src d)) by (rewrite Es; left; reflexivity).
      pose proof (Pu j d i k Ed Hi) as ->.
      destruct (Sc j d i Ed Hi) as (u & Hu & Eu & R).
      exists i, (u_sem u). split; [unfold prov_ids; rewrite nth_error_map, Ed; cbn; unfold prov_id; rewrite Es; reflexivity|].
      split; [exists u; auto|exact R].
    - intros j j' L L' E. rewrite length_map in L, L'.
      destruct (nth_error (commits tr) j) as [d|] eqn:Ed; [|apply nth_error_None in Ed; lia].
      destruct (nth_error (commits tr) j') as [d'|] eqn:Ed'; [|apply nth_error_None in Ed'; lia].
      unfold prov_ids in E. rewrite (nth_indep _ 0 (prov_id d)) in E by (rewrite length_map; lia).
      rewrite (nth_indep _ 0 (prov_id d)) in E by (rewrite length_map; lia).
      rewrite !map_nth in E. rewrite (nth_error_nth _ _ _ Ed), (nth_error_nth _ _ _ Ed') in E.
      destruct (Tt j d Ed) as [Ne|Hs]; [|exfalso; exact (Ns _ Hs)].
      destruct (Tt j' d' Ed') as [Ne'|Hs]; [|exfalso; exact (Ns _ Hs)].
      unfold prov_id in E.
      destruct (d_src d) as [|[i k] rest] eqn:Es; [congruence|].
      destruct (d_src d') as [|[i' k'] rest'] eqn:Es'; [congruence|]. subst i'.
      apply (Inj Fo j j' d d' i k k' Ed Ed'); [rewrite Es|rewrite Es']; left; reflexivity.
  Qed.

  (** [XSecure] with identities chosen by content does not give
      [ProvFree]: two accepted requests carry the same content [r]; the
      receiver commits the first, then a request built from the first's
      data.  Matching the second commitment to the second request makes
      [XSecure] hold. *)
  Variables (o1 o2 : O) (k1 k2 : K).
  Definition twins_bad (r : S) (q : Spec.request) : Tr :=
    [EAccept (UReq 1 o1 r); EAccept (UReq 2 o2 r); EForward (UReq 1 o1 r); EForward (UReq 2 o2 r);
     ECommit (DReq k1 q [(1, KMsg)] None); ECommit (DReq k2 q [(1, KData)] None)].

  Theorem xsecure_not_provfree r q :
    p_rel P r q ->
    XSpec.XSecure [1; 2] (Front (twins_bad r q)) (p_rel P) (map d_sem (commits (twins_bad r q))) /\
    ~ ProvFree P (twins_bad r q).
  Proof.
    intros R. split; [split|].
    - intros j t E. destruct j as [|[|j]]; cbn in E; try (destruct j; discriminate).
      + injection E as <-. exists 1, r. split; [reflexivity|]. split; [|exact R].
        exists (UReq 1 o1 r). cbn. auto.
      + injection E as <-. exists 2, r. split; [reflexivity|]. split; [|exact R].
        exists (UReq 2 o2 r). cbn. auto.
    - intros j j' L L' E. cbn in L, L'. destruct j as [|[|j]], j' as [|[|j']]; cbn in E; try lia; discriminate.
    - intros (_ & Pu & _). pose proof (Pu 1 _ 1 KData eq_refl (or_introl eq_refl)). discriminate.
  Qed.

  (** With the provenance identities, [XSecure] sees it: both
      commitments name request 1. *)
  Theorem prov_ids_detect r q : ~ XSpec.XSecure (prov_ids (twins_bad r q)) (Front (twins_bad r q)) (p_rel P)
                                                (map d_sem (commits (twins_bad r q))).
  Proof. intros (_ & Inj). specialize (Inj 0 1 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl). discriminate. Qed.
End XSecure.

(** [ChainSecure] constrains the new definition only through its
    [XSecure] component. *)
Theorem chainsecure_xsecure (X Og B L A : Prop) : ChainSecure.ChainSecure X Og B L A -> X.
Proof. intros (Hx & _). exact Hx. Qed.

(** ** [Refine.NoSmuggle] is candidate A with positional provenance *)
Theorem obs_prefix_iff (a b : list Refine.obs) : Refine.obs_prefix a b <-> prefix_by eq a b.
Proof.
  unfold Refine.obs_prefix, prefix_by. split; intros (k & Lk & E); exists k; split; try exact Lk.
  - rewrite E. apply Forall2_eq_iff. reflexivity.
  - apply Forall2_eq_iff, E.
Qed.

(** A run of the pair, as a trace: the [j]-th forwarded write is accepted
    and forwarded with identity [j]; the [j]-th observed request is
    committed with provenance [j].  The provenance is positional by
    construction: that is the reading [NoSmuggle] takes. *)
Section Encode.
  Context {X : Type}.
  Definition enc_u (p : nat * X) : ureq nat unit X := UReq (fst p) tt (snd p).
  Definition enc_d (p : nat * X) : dreq nat unit nat X := DReq (fst p) (snd p) [(fst p, KMsg)] None.

  Definition encode (fwd obs : list X) : trace nat unit X nat X :=
    map (fun p => EAccept (enc_u p)) (combine (seq 0 (length fwd)) fwd) ++
    map (fun p => EForward (enc_u p)) (combine (seq 0 (length fwd)) fwd) ++
    map (fun p => ECommit (enc_d p)) (combine (seq 0 (length obs)) obs).

  Lemma flat_map_map_nil {A B} (f : A -> ev nat unit X nat X) (g : ev nat unit X nat X -> list B) l :
    (forall a, g (f a) = []) -> flat_map g (map f l) = [].
  Proof. intros H. induction l; cbn; [reflexivity|]. rewrite H, IHl. reflexivity. Qed.

  Lemma flat_map_map_one {A B} (f : A -> ev nat unit X nat X) (g : ev nat unit X nat X -> list B) h l :
    (forall a, g (f a) = [h a]) -> flat_map g (map f l) = map h l.
  Proof. intros H. induction l; cbn; [reflexivity|]. rewrite H, IHl. reflexivity. Qed.

  Lemma map_snd_combine_seq (l : list X) s : map snd (combine (seq s (length l)) l) = l.
  Proof. revert s. induction l; intros s; cbn; [reflexivity|]. f_equal. apply IHl. Qed.

  Lemma encode_forwarded fwd obs : forwarded (encode fwd obs) = map enc_u (combine (seq 0 (length fwd)) fwd).
  Proof.
    unfold encode, forwarded. rewrite !flat_map_app.
    rewrite (flat_map_map_nil _ fwd_of) by reflexivity.
    rewrite (flat_map_map_one _ fwd_of enc_u) by reflexivity.
    rewrite (flat_map_map_nil _ fwd_of) by reflexivity. apply app_nil_r.
  Qed.

  Lemma encode_commits fwd obs : commits (encode fwd obs) = map enc_d (combine (seq 0 (length obs)) obs).
  Proof.
    unfold encode, commits. rewrite !flat_map_app.
    rewrite (flat_map_map_nil _ com_of) by reflexivity.
    rewrite (flat_map_map_nil _ com_of) by reflexivity.
    rewrite (flat_map_map_one _ com_of enc_d) by reflexivity. reflexivity.
  Qed.

  Theorem encode_prefixfree fwd obs :
    PrefixFree (one_to_one eq) (encode fwd obs) <-> prefix_by eq obs fwd.
  Proof.
    unfold PrefixFree. rewrite encode_forwarded, encode_commits.
    rewrite prefix_by_map.
    rewrite <- (map_snd_combine_seq obs 0) at 3. rewrite <- (map_snd_combine_seq fwd 0) at 3.
    rewrite prefix_by_map. cbn.
    split; apply prefix_by_impl; intros [] []; cbn; auto.
  Qed.
End Encode.

Theorem refine_nosmuggle_encoded F be :
  Refine.NoSmuggle F be <->
  forall fuel ws, Forall F ws -> PrefixFree (one_to_one eq) (encode (Refine.forwarded ws) (Refine.observed be fuel ws)).
Proof.
  unfold Refine.NoSmuggle. split; intros H fuel ws Hws; specialize (H fuel ws Hws).
  - apply encode_prefixfree, obs_prefix_iff, H.
  - apply obs_prefix_iff, encode_prefixfree, H.
Qed.

(** ** Candidate A and candidate C are independent *)

(** Identical content hides a smuggled commitment from the prefix
    definition. *)
Definition s_twins_bad : Tr :=
  [EAccept a; EAccept b'; EForward a; EForward b'; ECommit (D 1 100 [(1, KMsg)]); ECommit (D 2 100 [(1, KData)])].

Theorem prefix_not_provfree : WF s_twins_bad /\ PrefixFree P_eq s_twins_bad /\ ~ ProvFree P_eq s_twins_bad.
Proof.
  split; [wf|]. split.
  - exists 2. split; [cbn; lia|]. cbn. repeat constructor.
  - intros (_ & Pu & _). pose proof (Pu 1 _ 1 KData eq_refl (or_introl eq_refl)). discriminate.
Qed.

(** A declared retry and a multiplexed reordering are legal
    correspondences the prefix definition rejects. *)
Theorem provfree_not_prefix_retry : ProvFree P_retry s_retry /\ ~ PrefixFree P_retry s_retry.
Proof.
  split; [apply retry_policy_dependent|]. intros Pf. apply prefix_by_length in Pf. cbn in Pf. lia.
Qed.

Theorem provfree_not_prefix_h2 : ProvFree P_h2 s_h2 /\ ~ PrefixFree P_h2 s_h2.
Proof.
  split; [apply s_h2_ok|]. intros Pf.
  destruct (prefix_by_nth _ _ _ Pf 0 _ eq_refl) as (y & Ey & R). cbn in Ey. injection Ey as <-. cbn in R. discriminate.
Qed.

(** Under positional provenance, request integrity is the prefix
    definition. *)
Section Positional.
  Context {I O S K T : Type}.
  Variable P : policy S T.

  Definition Positional (tr : trace I O S K T) : Prop :=
    forall j d, nth_error (commits tr) j = Some d ->
      exists u, nth_error (forwarded tr) j = Some u /\ d_src d = [(u_id u, KMsg)].

  Lemma forwarded_accepted (tr : trace I O S K T) u : WF tr -> In u (forwarded tr) -> In u (accepted tr).
  Proof.
    intros (_ & Hf & _) H. apply forwarded_In, In_nth_error in H. destruct H as (k & Ek).
    destruct (Hf k u Ek) as (a & _ & Ea). apply accepted_In. exact (nth_error_In _ _ Ea).
  Qed.

  Theorem positional_sem_iff_prefix (tr : trace I O S K T) :
    WF tr -> Positional tr -> (SemConsistent P tr <-> PrefixFree P tr).
  Proof.
    intros Hw Hp. split.
    - intros Sc.
      assert (Lc : length (commits tr) <= length (forwarded tr)).
      { destruct (length (commits tr)) as [|n] eqn:L; [lia|].
        destruct (nth_error (commits tr) n) as [d|] eqn:E; [|apply nth_error_None in E; lia].
        destruct (Hp n d E) as (u & Eu & _). assert (n < length (forwarded tr)) by (apply nth_error_Some; congruence). lia. }
      apply prefix_by_intro; [exact Lc|]. apply Forall2_nth_intro; [rewrite length_firstn; lia|].
      intros j d u E Eu. rewrite nth_error_firstn in Eu. destruct (Nat.ltb j (length (commits tr))); [|discriminate].
      destruct (Hp j d E) as (u' & Eu' & Es). rewrite Eu in Eu'. injection Eu' as <-.
      assert (Hi : In (u_id u, KMsg) (d_src d)) by (rewrite Es; left; reflexivity).
      destruct (Sc j d (u_id u) E Hi) as (v & Hv & Ev & R).
      assert (Hu : In u (accepted tr)) by (apply (forwarded_accepted tr u Hw), (nth_error_In _ _ Eu)).
      destruct Hw as (Nd & _). rewrite (NoDup_map_eq u_id _ v u Nd Hv Hu Ev) in R. exact R.
    - intros Pf j d i E Hi. destruct (Hp j d E) as (u & Eu & Es). rewrite Es in Hi.
      destruct Hi as [Hi|[]]. injection Hi as <-.
      destruct (prefix_by_nth _ _ _ Pf j d E) as (u' & Eu' & R). rewrite Eu in Eu'. injection Eu' as <-.
      exists u. split; [apply (forwarded_accepted tr u Hw), (nth_error_In _ _ Eu)|]. auto.
  Qed.
End Positional.

(** ** A family, not one definition *)
Section Family.
  Context {I O S K T : Type}.

  (** [P'] is at least as permissive as [P]. *)
  Definition policy_le (P P' : policy S T) : Prop :=
    (forall t, p_self P t -> p_self P' t) /\
    (p_fanin P' = false -> p_fanin P = false) /\
    (p_fanout P' = false -> p_fanout P = false) /\
    (p_order P' = true -> p_order P = true).

  Theorem provfree_policy_mono (P P' : policy S T) (tr : trace I O S K T) :
    policy_le P P' -> ProvFree P tr -> ProvFree P' tr.
  Proof.
    intros (Hs & Hi & Ho & Hr) (Tt & Pu & Fu & Inj & Sa & Op & Ca). repeat split.
    - intros j d E. destruct (Tt j d E) as [N|Hp]; [left; exact N|right; exact (Hs _ Hp)].
    - exact Pu.
    - intros F. exact (Fu (Hi F)).
    - intros F. exact (Inj (Ho F)).
    - exact Sa.
    - intros F. exact (Op (Hr F)).
    - exact Ca.
  Qed.

  (** The parameterized family: a system [Sys] of raw executions, a
      policy, and an observation semantics that reads each execution as
      a trace (with its provenance). *)
  Definition SmugglingFree {E} (Sys : E -> Prop) (P : policy S T) (Obs : E -> trace I O S K T) : Prop :=
    forall e, Sys e -> ProvFree P (Obs e).

  Theorem smugglingfree_policy_mono {E} (Sys : E -> Prop) P P' Obs :
    policy_le P P' -> SmugglingFree Sys P Obs -> SmugglingFree Sys P' Obs.
  Proof. intros L H e He. exact (provfree_policy_mono P P' _ L (H e He)). Qed.

  Theorem smugglingfree_sys_antitone {E} (Sys Sys' : E -> Prop) P Obs :
    (forall e, Sys' e -> Sys e) -> SmugglingFree Sys P Obs -> SmugglingFree Sys' P Obs.
  Proof. intros L H e He. exact (H e (L e He)). Qed.
End Family.

(** No predicate on traces agrees with [ProvFree P] for every policy,
    even restricted to well-formed traces and to policies whose rewrite
    relation is equality. *)
Theorem no_policy_independent_definition :
  ~ exists Dfn : Tr -> Prop, forall (P : policy nat nat) tr, WF tr -> (Dfn tr <-> ProvFree P tr).
Proof.
  intros (Dfn & H).
  destruct s_retry_ok as (Hw & _).
  destruct retry_policy_dependent as (Hr & Ne).
  apply Ne. apply (H P_eq s_retry Hw). apply (H P_retry s_retry Hw). exact Hr.
Qed.

(** What an observer sees without provenance: the order of events, the
    origins and contents of accepted and forwarded requests, the
    contents of commitments. *)
Inductive cview := CAcc (o s : nat) | CFwd (o s : nat) | CRef | CCom (t : nat) | CUC | CDC.

Definition view (e : ev nat nat nat nat nat) : cview :=
  match e with
  | EAccept u => CAcc (u_org u) (u_sem u)
  | EForward u => CFwd (u_org u) (u_sem u)
  | ERefuse _ => CRef
  | ECommit d => CCom (d_sem d)
  | EUClose => CUC
  | EDClose => CDC
  end.

Theorem no_content_definition :
  ~ exists Dfn : list cview -> Prop, forall tr, WF tr -> (Dfn (map view tr) <-> ProvFree P_eq tr).
Proof.
  intros (Dfn & H).
  destruct s_twins_ok as (Hw & Hp & _).
  destruct prefix_not_provfree as (Hw' & _ & Ne).
  apply Ne. apply (H s_twins_bad Hw'). replace (map view s_twins_bad) with (map view s_twins) by reflexivity.
  apply (H s_twins Hw). exact Hp.
Qed.

(** ** Origin labels and identity are not interchangeable *)
Definition s_single_misattr : Tr := [EAccept a; EForward a; ECommit (DReq 1 100 [(1, KMsg)] (Some 8))].

Theorem provfree_not_origin : WF s_single_misattr /\ ProvFree P_eq s_single_misattr /\ ~ OriginConsistent s_single_misattr.
Proof.
  split; [wf|]. split; [provfree|].
  intros Oc. pose proof (Oc 0 _ 1 8 a eq_refl (or_introl eq_refl) eq_refl ltac:(cbn; auto) eq_refl). discriminate.
Qed.

Definition s_smuggle_org : Tr :=
  [EAccept a; EForward a; ECommit (DReq 1 100 [(1, KMsg)] (Some 7)); ECommit (DReq 2 999 [(1, KData)] (Some 7))].

Theorem origin_not_provfree : WF s_smuggle_org /\ OriginConsistent s_smuggle_org /\ ~ ProvFree P_eq s_smuggle_org.
Proof.
  split; [wf|]. split.
  - intros j d i o u E Hi Ho Hu Eu. enum E; src Hi; injection Ho; intros; subst; apply accepted_In in Hu; cbn in Hu;
      repeat destruct Hu as [Hu|Hu]; try contradiction; try discriminate Hu; injection Hu; intros; subst; reflexivity.
  - intros (_ & Pu & _). pose proof (Pu 1 _ 1 KData eq_refl (or_introl eq_refl)). discriminate.
Qed.

(** ** Request integrity and the correspondence definition are independent *)
Theorem integrity_provfree_independent :
  (ProvFree P_eq s_rewrite /\ ~ Integrity P_eq s_rewrite) /\
  (Integrity P_eq s_smuggle /\ ~ ProvFree P_eq s_smuggle).
Proof.
  split; [exact rewrite_needs_policy|]. split; [|apply smuggle_any_policy].
  split.
  - intros j d i E Hi. enum E; cbn in Hi; destruct Hi as [Hi|[]]; try discriminate Hi;
      injection Hi; intros; subst; eexists; cbn; inpick.
  - intros j d i o u E Hi Ho. enum E; discriminate Ho.
Qed.
