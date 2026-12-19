(** * IP01, IP09 (file IPBridge): the SD semantic policies as instances of intent preservation

    The only IP file that depends on the HTTP development.  It changes
    nothing in SD: it imports [SDSemPolicy], [SDAudit], [SDConsolidate]
    and states their objects in IP terms.

    Observers from SD.  [Preserve k], [PreserveSem I k] and [PreserveRaw
    k] are equivalences on requests ([obs_preserve], [obs_sem],
    [obs_raw]).  [preserve_ieq]: [Preserve k a c] is exactly intent
    equivalence of [a] and [c] for the canonical interpretation (a
    request is its own intent) and the observer [obs_preserve k]: the SD
    policy is an exact IP instance.  [preserve_mono_finer] is
    [SDSemPolicy.preserve_mono] read as observer refinement (IP08).

    Raw, normalised, field-semantic (IP09 on SD).  [raw_finer]: raw
    preservation refines [Preserve]; [norm_sem_finer]: [Preserve] refines
    [PreserveSem I] when [I] factors through [fnorm].
    [norm_sem_incomparable]: for the interpretations [Itrim] and
    [Ilower] of SD167 the refinement fails both ways, and
    [norm_sem_ip_split] gives for each direction a one-pair
    transformation preserving for one observer and not the other.  So the
    SD result "normalisation agreement and field-semantic agreement do
    not imply each other" is an instance of IP08's failure of the
    converse.

    Transformations of SD.  [trim_ip]: [trim_req] is exact for every
    [obs_preserve k]; [sim_ip]: so is the reader relation [req_sim];
    [const_not_ip]: the constant intermediary of SD144 is not.

    [EPol] (the end-to-end policy on a decoded source).  With the source
    interpreted by its decoder [Dec] and the final request by itself:
    [epol_seen]: [EPol Dec k e c] says [c] is in the observed meaning of
    [e]; [epol_sound]: it is exactly the soundness inclusion (the final
    request means nothing the source does not mean), not the exact
    equivalence; [epol_exact]: the two agree when the decodings of [e]
    are pairwise [Preserve k]-equivalent; [epol_not_exact]: an
    ambiguous decoder separates them; [dec2_exact], [dec3_exact]: SD's
    decoders are functions ([SDAudit.dec2_unique], [dec3_unique]), so on
    them [EPol] is the exact guarantee.

    [CommitSemIntegrity] (the owner's question).  [LinkT] is the
    transformation a configuration induces from source contents to final
    commits (through the ownership of the last hop and the source map),
    [Boundary] is [CommitSemIntegrity] for the trivial policy (every final
    commit has a unique source and both contents exist).
    - [csi_decompose]: [CommitSemIntegrity Pol] iff [Boundary] and every
      pair of [LinkT] is in [Pol].
    - [csi_preserve_exact]: for [Pol = Preserve k] the second part is
      [IPExact] of [LinkT] (canonical interpretations, [obs_preserve k]).
    - [csi_epol_sound]: for [Pol = EPol Dec k] it is [IPSound]
      (interpretations [Dec] and canonical); [csi_epol_exact]: [IPExact]
      when [Dec] is deterministic up to [Preserve k].
    - [ri_epol]: [RequestIntegrity] with [EPol] is the structural part
      ([Exclusive], [E2EExclusive], [Boundary]) and the IP soundness of
      [LinkT].
    - [csi_any_sound]: every policy is, trivially, an IP soundness
      instance (interpret the source by the policy itself); being an
      instance is cheap, the content is in the interpretation and
      observer ([Dec], [Preserve k]) the instance uses.
    - [csi_not_relational]: the [Boundary] part is not an IP property:
      no property of the induced relation [LinkT] alone (invariant under
      extensional equality) is equivalent to [CommitSemIntegrity], since
      two configurations with the same, empty, [LinkT] differ on it.
    - [corruption_ip]: SD's [corruption_strict] counterexample is, in IP
      terms, an intact [Boundary] with a failed [IPExact]. *)
From Stdlib Require Import List Bool Arith Lia Setoid.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec SpRun InstH1 H2Chain SDGeneric SDTrans SDTransMulti SDSemPolicy SDSemJoint
  SDAudit SDConsolidate.
From FvHttp Require Import IPIntent IPPreserve IPRefine.
Import ListNotations.

(** ** Observers from SD *)
Definition obs_preserve (k : bytes -> bool) : Observer request :=
  {| oeq := Preserve k; o_refl := preserve_refl k; o_sym := preserve_sym k; o_trans := preserve_trans k |}.

Lemma psem_refl {V} (I : bytes -> list bytes -> V) k a : PreserveSem I k a a.
Proof. repeat split; auto. Qed.

Lemma psem_sym {V} (I : bytes -> list bytes -> V) k a c : PreserveSem I k a c -> PreserveSem I k c a.
Proof. intros (M & T & B & F). repeat split; auto. intros nm Hk. symmetry. auto. Qed.

Lemma psem_trans {V} (I : bytes -> list bytes -> V) k a b c : PreserveSem I k a b -> PreserveSem I k b c -> PreserveSem I k a c.
Proof.
  intros (M & T & B & F) (M' & T' & B' & F'). repeat split; try congruence. intros nm Hk. rewrite (F' nm Hk). auto.
Qed.

Definition obs_sem {V} (I : bytes -> list bytes -> V) (k : bytes -> bool) : Observer request :=
  {| oeq := PreserveSem I k; o_refl := psem_refl I k; o_sym := psem_sym I k; o_trans := psem_trans I k |}.

Definition obs_raw (k : bytes -> bool) : Observer request := obs_sem (fun _ vs => vs) k.

Lemma obs_raw_eq k a c : oeq (obs_raw k) a c <-> PreserveRaw k a c.
Proof. apply sem_id_raw. Qed.

Definition sreq : Sem request request := sself request.

Theorem preserve_ieq k a c : Preserve k a c <-> IEq sreq sreq (obs_preserve k) a c.
Proof. symmetry. apply (ieq_self (obs_preserve k)). Qed.

Theorem preserve_mono_finer (k k' : bytes -> bool) :
  (forall nm, k' nm = true -> k nm = true) -> Finer (obs_preserve k) (obs_preserve k').
Proof. intros S a c P. exact (preserve_mono k k' a c S P). Qed.

(** ** Raw, normalised, field-semantic *)
Theorem raw_finer k : Finer (obs_raw k) (obs_preserve k).
Proof. intros a c P. apply raw_preserve, (obs_raw_eq k a c), P. Qed.

Theorem norm_sem_finer {V} (I : bytes -> list bytes -> V) k :
  (forall nm vs vs', fnorm vs = fnorm vs' -> I nm vs = I nm vs') -> Finer (obs_preserve k) (obs_sem I k).
Proof. intros R a c P. exact (norm_sem I k a c R P). Qed.

Definition kall : bytes -> bool := fun _ => true.

Theorem norm_sem_incomparable :
  ~ Finer (obs_preserve kall) (obs_sem Itrim kall) /\ ~ Finer (obs_sem Ilower kall) (obs_preserve kall).
Proof.
  split.
  - intros F. destruct norm_not_sem as [P N]. exact (N (F q2 q1 P)).
  - intros F. destruct sem_not_norm as [P N]. exact (N (F g1 g2 P)).
Qed.

Theorem norm_sem_ip_split :
  IPExact sreq sreq (obs_preserve kall) (fun a b => a = q2 /\ b = q1) /\
  ~ IPExact sreq sreq (obs_sem Itrim kall) (fun a b => a = q2 /\ b = q1) /\
  IPExact sreq sreq (obs_sem Ilower kall) (fun a b => a = g1 /\ b = g2) /\
  ~ IPExact sreq sreq (obs_preserve kall) (fun a b => a = g1 /\ b = g2).
Proof.
  destruct norm_not_sem as [P N]. destruct sem_not_norm as [P' N'].
  split; [intros a b [-> ->]; apply ieq_self, P|]. split; [intros H; apply N, (ieq_self (obs_sem Itrim kall)), H; auto|].
  split; [intros a b [-> ->]; apply ieq_self, P'|]. intros H. apply N', (ieq_self (obs_preserve kall)), H. auto.
Qed.

(** ** Transformations of SD *)
Theorem trim_ip k : IPExactF sreq sreq (obs_preserve k) trim_req.
Proof. intros r. apply ieq_self, trim_preserve. Qed.

Theorem sim_ip k : IPExact sreq sreq (obs_preserve k) req_sim.
Proof. intros a c S. apply ieq_self, sim_preserve, S. Qed.

Theorem const_not_ip k : ~ IPExactF sreq sreq (obs_preserve k) (fun r => qw_full (fwd_const r)).
Proof.
  intros H. destruct (const_fwd_violates k) as (_ & _ & N). apply N. apply (ieq_self (obs_preserve k)), H.
Qed.

(** ** EPol *)
Section EPolIP.
  Context {E : Type} (Dec : E -> request -> Prop) (k : bytes -> bool).

  Theorem epol_seen e c : EPol Dec k e c <-> Seen Dec (obs_preserve k) e c.
  Proof. reflexivity. Qed.

  Theorem epol_sound e c : EPol Dec k e c <-> ISub sreq Dec (obs_preserve k) c e.
  Proof.
    split.
    - intros (rin & D & P) i (c' & Ec & Q). unfold sreq, sself, fsem in Ec. cbn in Q. subst c'. exists rin. split; [exact D|]. exact (preserve_trans k _ _ _ P Q).
    - intros H. exact (H c (seen_intro sreq (obs_preserve k) c c eq_refl)).
  Qed.

  Theorem epol_exact e c : (forall r1 r2, Dec e r1 -> Dec e r2 -> Preserve k r1 r2) ->
    (EPol Dec k e c <-> IEq Dec sreq (obs_preserve k) e c).
  Proof.
    intros U. rewrite epol_sound. split.
    - intros H. apply isub_antisym; [|exact H]. apply isub_lift. intros r Dr.
      destruct (proj1 (isub_lift _ _ _ _ _) H c eq_refl) as (r' & Dr' & P). exists c. split; [reflexivity|].
      exact (preserve_trans k _ _ _ (U r r' Dr Dr') (preserve_sym k _ _ P)).
    - intros H. exact (proj2 (proj1 (ieq_isub _ _ _ _ _) H)).
  Qed.
End EPolIP.

Definition Damb (_ : unit) (r : request) : Prop := r = r_get \/ r = r_post.

Theorem epol_not_exact k : EPol Damb k tt r_get /\ ~ IEq Damb sreq (obs_preserve k) tt r_get.
Proof.
  split; [exists r_get; split; [left; reflexivity|apply preserve_refl]|].
  intros H. apply ieq_lift in H as [A _]. destruct (A r_post (or_intror eq_refl)) as (j & Ej & P).
  unfold sreq, sself, fsem in Ej. cbn in P. subst j. exact (post_not_get k P).
Qed.

Theorem dec2_exact k e c : EPol Dec2 k e c <-> IEq Dec2 sreq (obs_preserve k) e c.
Proof. apply epol_exact. intros r1 r2 D1 D2. rewrite (dec2_unique e r1 r2 D1 D2). apply preserve_refl. Qed.

Theorem dec3_exact reject k e c : EPol (Dec3 reject) k e c <-> IEq (Dec3 reject) sreq (obs_preserve k) e c.
Proof. apply epol_exact. intros r1 r2 D1 D2. rewrite (dec3_unique reject e r1 r2 D1 D2). apply preserve_refl. Qed.

(** ** CommitSemIntegrity *)
Section Integrity.
  Context {UA CA CF : Type} (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat).
  Context (c0 : nat -> option CA) (cf : nat -> option CF).

  Definition Boundary : Prop := CommitSemIntegrity _ _ _ H0 Hn s c0 cf (fun _ _ => True).

  Definition LinkT : Trans CA CF :=
    fun a c => exists p j i, p < length (hr Hn) /\ Own Hn p j /\ s j = Some i /\ c0 i = Some a /\ cf p = Some c.

  Theorem csi_decompose Pol :
    CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol <-> Boundary /\ forall a c, LinkT a c -> Pol a c.
  Proof.
    split.
    - intros I. split; [exact (integrity_mono _ _ _ _ _ _ _ _ Pol _ (fun _ _ _ => Logic.I) I)|].
      intros a c (p & j & i & Lp & O & S & A & C).
      destruct (I p Lp) as (j0 & i0 & a0 & c' & _ & _ & _ & A0 & C0 & P & U).
      destruct (U j i O S) as (-> & ->). rewrite A in A0. injection A0 as <-. rewrite C in C0. injection C0 as <-. exact P.
    - intros (B & K) p Lp. destruct (B p Lp) as (j & i & a & c & O & S & L & A & C & _ & U).
      exists j, i, a, c. repeat (split; [assumption|]). split; [apply K; exists p, j, i; auto|exact U].
  Qed.

  Theorem csi_any_sound Pol :
    CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol <-> Boundary /\ IPSound Pol (sself CF) (obs_eq CF) LinkT.
  Proof.
    rewrite csi_decompose. unfold IPSound. split; intros [B K]; split; try exact B; intros a c L.
    - apply isub_lift. intros i Ei. unfold sself, fsem in Ei. subst i. exists c. split; [apply K, L|reflexivity].
    - destruct (proj1 (isub_lift _ _ _ _ _) (K a c L) c eq_refl) as (c' & P & E). cbn in E. subst c'. exact P.
  Qed.
End Integrity.

Theorem csi_preserve_exact {UA} (H0 : hop UA) Hn s (c0 cf : nat -> option request) k :
  CommitSemIntegrity _ _ _ H0 Hn s c0 cf (Preserve k) <->
  Boundary H0 Hn s c0 cf /\ IPExact sreq sreq (obs_preserve k) (LinkT Hn s c0 cf).
Proof.
  rewrite csi_decompose. unfold IPExact. split; intros [B K]; split; try exact B; intros a c L.
  - apply preserve_ieq, K, L.
  - apply preserve_ieq, K, L.
Qed.

Theorem csi_epol_sound {UA E} (H0 : hop UA) Hn s (c0 : nat -> option E) (cf : nat -> option request) Dec k :
  CommitSemIntegrity _ _ _ H0 Hn s c0 cf (EPol Dec k) <->
  Boundary H0 Hn s c0 cf /\ IPSound Dec sreq (obs_preserve k) (LinkT Hn s c0 cf).
Proof.
  rewrite csi_decompose. unfold IPSound. split; intros [B K]; split; try exact B; intros a c L.
  - apply epol_sound, K, L.
  - apply epol_sound, K, L.
Qed.

Theorem csi_epol_exact {UA E} (H0 : hop UA) Hn s (c0 : nat -> option E) (cf : nat -> option request) Dec k :
  (forall e r1 r2, Dec e r1 -> Dec e r2 -> Preserve k r1 r2) ->
  (CommitSemIntegrity _ _ _ H0 Hn s c0 cf (EPol Dec k) <->
   Boundary H0 Hn s c0 cf /\ IPExact Dec sreq (obs_preserve k) (LinkT Hn s c0 cf)).
Proof.
  intros U. rewrite csi_decompose. unfold IPExact. split; intros [B K]; split; try exact B; intros a c L.
  - apply epol_exact; [apply U|apply K, L].
  - apply (epol_exact Dec k a c (U a)), K, L.
Qed.

Theorem ri_epol {UA E} (H0 : hop UA) Hn s (c0 : nat -> option E) (cf : nat -> option request) Dec k :
  RequestIntegrity H0 Hn s c0 cf (EPol Dec k) <->
  (Exclusive (hr Hn) /\ E2EExclusive Hn s /\ Boundary H0 Hn s c0 cf) /\ IPSound Dec sreq (obs_preserve k) (LinkT Hn s c0 cf).
Proof. rewrite ri_general, csi_epol_sound. tauto. Qed.

(** The boundary part is not a property of the induced relation. *)
Lemma linkt_none {CA CF} (Hn : hop nat) (c0 : nat -> option CA) (cf : nat -> option CF) a c :
  ~ LinkT Hn (fun _ => None) c0 cf a c.
Proof. intros (p & j & i & _ & _ & S & _). discriminate S. Qed.

Theorem csi_not_relational (P : Trans unit unit -> Prop) :
  (forall R R', (forall a c, R a c <-> R' a c) -> P R -> P R') ->
  ~ (forall Hn : hop nat,
       CommitSemIntegrity _ _ _ H0a Hn (fun _ => None) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True) <->
       P (LinkT Hn (fun _ => None) (fun _ => Some tt) (fun _ => Some tt))).
Proof.
  intros Ext H.
  assert (E0 : CommitSemIntegrity _ _ _ H0a (@Hop nat [] []) (fun _ => None) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True))
    by (intros p Lp; cbn in Lp; lia).
  apply (proj1 (H _)) in E0. apply (Ext _ (LinkT Hna (fun _ => None) (fun _ => Some tt) (fun _ => Some tt))) in E0.
  - apply (proj2 (H Hna)) in E0. exact (proj2 si_not_integrity E0).
  - intros a c. split; intros L; exfalso; exact (linkt_none _ _ _ _ _ L).
Qed.

(** SD's strict corruption counterexample: boundary intact, intent preservation broken. *)
Theorem corruption_ip :
  Boundary Hna Hna s2 c0r cf_good /\ IPExact sreq sreq (obs_preserve Kreq) (LinkT Hna s2 c0r cf_good) /\
  Boundary Hna Hna s2 c0r cf_bad /\ ~ IPExact sreq sreq (obs_preserve Kreq) (LinkT Hna s2 c0r cf_bad).
Proof.
  pose proof corruption_strict as (_ & _ & _ & _ & _ & _ & _ & _ & _ & G & _ & _ & _ & N & _).
  apply csi_preserve_exact in G as [BG IG]. split; [exact BG|]. split; [exact IG|].
  assert (BB : Boundary Hna Hna s2 c0r cf_bad).
  { apply hna_integrity. intros p Lp. destruct p as [|[|p]]; [| |lia]; eexists _, _; repeat split. }
  split; [exact BB|]. intros I. apply N, csi_preserve_exact. auto.
Qed.
