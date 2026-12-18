(** * Observation records as evidence (BO01–BO10)

    BN reduced trusted inference to a source obligation (a contract) and
    an observation obligation ([ProbeLower] on 24 probes).  Here the
    observation obligation is discharged from a recorded set of
    observations, kept apart from the mathematical oracle [oracle_of].

    - BO01–BO02 [Verdict] (accept, reject, unknown, error), [DeployId],
      [ObsRecord]: a deployment identity and a list of (input, verdict).
    - BO03 [Faithful], [FaithfulObservation]: every accept or reject in
      the record is what the implementation of the record's own
      deployment does; unknown and error entries claim nothing.  This is
      an explicit hypothesis of every theorem below.
    - BO04 [answer] (known, missing, conflicting), [complete],
      [conflict_unfaithful]: a conflicting record is faithful to no
      implementation.
    - BO05 [sufficient], [record_probe_lower]: a faithful record that
      shows acceptance of every probe the bound accepts gives
      [ProbeLower]; [record_infer]: a faithful complete record gives the
      same inference result as the implementation's own oracle
      ([infer_r_probes]: inference reads only the probes).
    - BO06 [unknown_inert], [unknown_faithful], [missing_insufficient]:
      unknown and error entries change no answer and no faithfulness, and
      a probe observed only as unknown never counts as accepted.  The
      record is never summarised point by point into a three-valued
      profile ([H1Infer.three_valued_loses]); a complete record is read
      as an ordinary oracle by the existing [infer_r].
    - BO07–BO08 [dep_of], [applicable], [reuse_ext], [reuse_domain_ext],
      [reuse_needs_identity]: a deployment is determined by its identity
      and a domain registry; a record applies to the deployment it names;
      it carries over to another identity when the two runs agree, and in
      general not otherwise.
    - BO09 [record_member], [partial_guarantee]: membership in
      [HContract] from implementation evidence and a sufficient record.
    - BO10 [observed_guarantee]: implementation evidence, a faithful,
      applicable, complete and sufficient record give the least upper
      approximation from the record; [observed_witness]: an instance in
      the model with unknown and error entries. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec H1Infer Candidates InferenceValidation InferResult Coverage
  ProfileEquiv BehaviourOrder Approximation BestApprox ImplContract IndepParser IndepService IndepFamily UpperEvidence.
From FvHttp Require ContractEvidence.
Import ListNotations.

(** ** BO01, BO02, BO07: records, verdicts, deployment identity *)

Inductive Verdict := VAccept | VReject (s : nat) | VUnknown | VError.

(** A deployment is named by its version, configuration, length limit,
    close flag, and the name of its domain in a registry. *)
Definition prod_eq_dec' (u v : bytes * bytes) : {u = v} + {u <> v}.
Proof. decide equality; apply (list_eq_dec Byte.byte_eq_dec). Defined.

Record DeployId := mkId { id_version : nat; id_config : list (bytes * bytes); id_limit : option nat; id_close : bool;
                          id_domain : nat }.

Definition Registry := nat -> bytes -> bool.

Definition dep_of (reg : Registry) (i : DeployId) : Deployment :=
  mkDeployment (id_version i) (id_config i) (reg (id_domain i)) (id_limit i) (id_close i).

Record ObsRecord := mkRec { or_id : DeployId; or_entries : list (bytes * Verdict) }.

Definition id_eq_dec (a b : DeployId) : {a = b} + {a <> b}.
Proof.
  decide equality; [apply Nat.eq_dec|apply bool_dec|decide equality; apply Nat.eq_dec|
                    apply (list_eq_dec (fun u v => prod_eq_dec' u v))|apply Nat.eq_dec].
Defined.

Definition id_eqb (a b : DeployId) : bool := if id_eq_dec a b then true else false.

Definition applicable (R : ObsRecord) (i : DeployId) : bool := id_eqb (or_id R) i.

(** ** BO03: faithfulness *)

Definition entry_ok (I : parser) (e : bytes * Verdict) : Prop :=
  match snd e with
  | VAccept => acc (I (fst e)) = true
  | VReject _ => acc (I (fst e)) = false
  | VUnknown | VError => True
  end.

Definition Faithful (es : list (bytes * Verdict)) (I : parser) : Prop := Forall (entry_ok I) es.

(** The record is faithful to the implementation [M] runs in the
    deployment the record names. *)
Definition FaithfulObservation (R : ObsRecord) (M : nat -> list (bytes * bytes) -> parser) (reg : Registry) : Prop :=
  Faithful (or_entries R) (ContractEvidence.run_dep M (dep_of reg (or_id R))).

Definition entry_okb (I : parser) (e : bytes * Verdict) : bool :=
  match snd e with
  | VAccept => acc (I (fst e))
  | VReject _ => negb (acc (I (fst e)))
  | VUnknown | VError => true
  end.

Lemma faithfulb_spec es I : forallb (entry_okb I) es = true <-> Faithful es I.
Proof.
  unfold Faithful. rewrite Forall_forall, forallb_forall. split; intros H e He; specialize (H e He);
    unfold entry_okb, entry_ok in *; destruct (snd e); auto.
  - apply negb_true_iff. exact H.
  - apply negb_true_iff in H. exact H.
Qed.

(** ** BO04: answers, completeness, conflicts *)

Definition known (es : list (bytes * Verdict)) (x : bytes) : list bool :=
  flat_map (fun e => if bytes_eqb (fst e) x then
                       match snd e with VAccept => [true] | VReject _ => [false] | _ => [] end else []) es.

Inductive Answer := AKnown (b : bool) | AMissing | AConflict.

Definition answer (es : list (bytes * Verdict)) (x : bytes) : Answer :=
  match known es x with
  | [] => AMissing
  | b :: l => if forallb (Bool.eqb b) l then AKnown b else AConflict
  end.

Definition complete (R : ObsRecord) : bool :=
  forallb (fun k => match answer (or_entries R) (probe_at k) with AKnown _ => true | _ => false end) (seq 0 24).

Definition sufficient (R : ObsRecord) (b : Profile) : bool :=
  forallb (fun k => implb (facc b (probe_at k))
                          (match answer (or_entries R) (probe_at k) with AKnown true => true | _ => false end))
          (seq 0 24).

(** The record read as an oracle; only used on complete records. *)
Definition oracle_rec (R : ObsRecord) (x : bytes) : bool :=
  match answer (or_entries R) x with AKnown true => true | _ => false end.

Lemma faithful_known es I x b : Faithful es I -> In b (known es x) -> acc (I x) = b.
Proof.
  intros F H. unfold known in H. apply in_flat_map in H as (e & He & Hb).
  pose proof (proj1 (Forall_forall _ _) F e He) as Ok. unfold entry_ok in Ok.
  destruct (bytes_eqb (fst e) x) eqn:Ex; [|destruct Hb].
  apply bytes_eqb_eq in Ex. subst x.
  destruct (snd e); cbn in Hb; try destruct Hb as [<-|[]]; try contradiction; exact Ok.
Qed.

Theorem faithful_answer es I x b : Faithful es I -> answer es x = AKnown b -> acc (I x) = b.
Proof.
  intros F. unfold answer. destruct (known es x) as [|c l] eqn:K; [discriminate|].
  destruct (forallb (Bool.eqb c) l); [|discriminate]. intros E. injection E as <-.
  apply (faithful_known es I x c F). rewrite K. left. reflexivity.
Qed.

Theorem conflict_unfaithful es x : answer es x = AConflict -> forall I, ~ Faithful es I.
Proof.
  unfold answer. destruct (known es x) as [|c l] eqn:K; [discriminate|].
  destruct (forallb (Bool.eqb c) l) eqn:A; [discriminate|]. intros _ I F.
  apply forallb_false in A as (d & Hd & N).
  pose proof (faithful_known es I x c F ltac:(rewrite K; left; reflexivity)) as E1.
  pose proof (faithful_known es I x d F ltac:(rewrite K; right; exact Hd)) as E2.
  rewrite E1 in E2. subst d. rewrite eqb_reflx in N. discriminate.
Qed.

(** ** BO05: from the record to the observation obligation *)

Theorem record_probe_lower es i b I : Faithful es I -> sufficient (mkRec i es) b = true -> ProbeLower I b.
Proof.
  intros F S k Hk Fb. unfold sufficient in S. rewrite forallb_forall in S.
  specialize (S k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))). rewrite Fb in S. cbn [implb or_entries] in S.
  destruct (answer es (probe_at k)) as [[|]| |] eqn:A; try discriminate.
  exact (faithful_answer es I _ true F A).
Qed.

Lemma record_oracle R I : Faithful (or_entries R) I -> complete R = true ->
  forall k, k < 24 -> oracle_rec R (probe_at k) = oracle_of I (probe_at k).
Proof.
  intros F C k Hk. unfold complete in C. rewrite forallb_forall in C.
  specialize (C k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))).
  unfold oracle_rec, oracle_of. destruct (answer (or_entries R) (probe_at k)) as [c| |] eqn:A; try discriminate.
  rewrite (faithful_answer _ I _ c F A). destruct c; reflexivity.
Qed.

Theorem infer_r_probes o1 o2 : (forall k, k < 24 -> o1 (probe_at k) = o2 (probe_at k)) -> infer_r o1 = infer_r o2.
Proof.
  intros H. unfold infer_r, obs_consistent, infer. rewrite !H by lia.
  replace (map _ (seq 0 24)) with
    (map (fun k => if k =? 12 then (if o2 (probe_at 4) then None else Some (o2 (probe_at 12)))
                   else if k =? 23 then (if o2 (probe_at 11) then Some (o2 (probe_at 23)) else None)
                   else Some (o2 (probe_at k))) (seq 0 24)).
  - reflexivity.
  - apply map_ext_in. intros k Hk. apply in_seq in Hk. rewrite !H by lia. reflexivity.
Qed.

Theorem record_infer R I : Faithful (or_entries R) I -> complete R = true -> infer_r (oracle_rec R) = infer_r (oracle_of I).
Proof. intros F C. apply infer_r_probes. exact (record_oracle R I F C). Qed.

(** ** BO06: unknown and error entries are inert; nothing unknown counts *)

Definition Inert (v : Verdict) : Prop := v = VUnknown \/ v = VError.

Lemma known_inert es x y v : Inert v -> known (es ++ [(y, v)]) x = known es x.
Proof.
  intros Hv. unfold known. rewrite flat_map_app. cbn.
  destruct Hv as [->| ->]; destruct (bytes_eqb y x); rewrite app_nil_r; reflexivity.
Qed.

Theorem unknown_inert es x y v : Inert v -> answer (es ++ [(y, v)]) x = answer es x.
Proof. intros Hv. unfold answer. rewrite known_inert by exact Hv. reflexivity. Qed.

Theorem unknown_faithful es y v I : Inert v -> (Faithful (es ++ [(y, v)]) I <-> Faithful es I).
Proof.
  intros Hv. unfold Faithful. rewrite Forall_app. split; [intros [H _]; exact H|].
  intros H. split; [exact H|]. constructor; [|constructor].
  unfold entry_ok. destruct Hv as [->| ->]; exact Logic.I.
Qed.

(** A probe the bound accepts, observed only as unknown or error, makes
    the record insufficient. *)
Theorem missing_insufficient R b k : k < 24 -> facc b (probe_at k) = true ->
  answer (or_entries R) (probe_at k) = AMissing -> sufficient R b = false.
Proof.
  intros Hk Fb A. unfold sufficient. apply not_true_iff_false. rewrite forallb_forall. intros S.
  specialize (S k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))). rewrite Fb, A in S. discriminate.
Qed.

Lemma answer_only_inert es x : Forall (fun e => fst e = x -> Inert (snd e)) es -> answer es x = AMissing.
Proof.
  intros H. unfold answer. replace (known es x) with (@nil bool); [reflexivity|].
  induction H as [|e es He _ IH]; [reflexivity|]. unfold known in *. cbn. rewrite <- IH.
  destruct (bytes_eqb (fst e) x) eqn:Ex; [|reflexivity]. apply bytes_eqb_eq in Ex.
  destruct (He Ex) as [E|E]; rewrite E; reflexivity.
Qed.

(** ** BO08: when a record carries over to another deployment *)

Lemma id_eqb_eq a b : id_eqb a b = true -> a = b.
Proof. unfold id_eqb. destruct (id_eq_dec a b); [auto|discriminate]. Qed.

Theorem reuse_ext es I J : (forall x, acc (I x) = acc (J x)) -> Faithful es I -> Faithful es J.
Proof.
  intros E F. unfold Faithful in *. rewrite Forall_forall in *. intros e He. specialize (F e He).
  unfold entry_ok in *. rewrite <- E. exact F.
Qed.

(** Two identities that differ only in the domain name, with registered
    domains that agree, run the same parser. *)
Theorem reuse_domain_ext M reg i j :
  id_version i = id_version j -> id_config i = id_config j -> id_limit i = id_limit j -> id_close i = id_close j ->
  (forall x, reg (id_domain i) x = reg (id_domain j) x) ->
  forall x, ContractEvidence.run_dep M (dep_of reg i) x = ContractEvidence.run_dep M (dep_of reg j) x.
Proof.
  intros Ev Ec El Ek Ed x. unfold ContractEvidence.run_dep, dep_of, deploy, close_wrap, limit_wrap, ContractEvidence.gate.
  cbn. rewrite Ev, Ec, El, Ek, Ed. reflexivity.
Qed.

(** ** BO09: membership from implementation evidence and a record *)

Theorem record_member M reg R i b :
  ContractEvidence.Evidence M (dep_of reg i) b -> FaithfulObservation R M reg -> applicable R i = true ->
  sufficient R b = true -> HContract b (ContractEvidence.run_dep M (dep_of reg i)).
Proof.
  intros Ev F A S. apply id_eqb_eq in A. unfold FaithfulObservation in F. rewrite A in F.
  split; [exact (ContractEvidence.evidence_contract M _ b Ev)|]. apply probe_lowerb_spec.
  destruct R as [i' es]. exact (record_probe_lower es i' b _ F S).
Qed.

(** Without completeness the record still establishes membership, so the
    implementation's own inference result is the bound. *)
Corollary partial_guarantee M reg R i b :
  ContractEvidence.Evidence M (dep_of reg i) b -> FaithfulObservation R M reg -> applicable R i = true ->
  sufficient R b = true ->
  exists s, infer_r (oracle_of (ContractEvidence.run_dep M (dep_of reg i))) = IConsistent s /\
    LeastUpper (ContractEvidence.run_dep M (dep_of reg i)) (InferResult.decode s) /\
    acc_equiv (InferResult.decode s) b /\ SoundPlus (ContractEvidence.run_dep M (dep_of reg i)).
Proof. intros Ev F A S. exact (conditional_guarantee b _ (record_member M reg R i b Ev F A S)). Qed.

(** ** BO10: the integrated theorem *)

Theorem observed_guarantee M reg R i b :
  ContractEvidence.Evidence M (dep_of reg i) b ->   (* implementation evidence (source) *)
  FaithfulObservation R M reg ->                    (* external: the record is what the deployment does *)
  applicable R i = true ->                          (* checked: the record names this deployment *)
  complete R = true ->                              (* checked: every probe has a known answer *)
  sufficient R b = true ->                          (* checked: the bound's probes were accepted *)
  exists s, infer_r (oracle_rec R) = IConsistent s /\
    LeastUpper (ContractEvidence.run_dep M (dep_of reg i)) (InferResult.decode s) /\
    acc_equiv (InferResult.decode s) b /\ SoundPlus (ContractEvidence.run_dep M (dep_of reg i)).
Proof.
  intros Ev F A C S. destruct (partial_guarantee M reg R i b Ev F A S) as (s & E & L & Q & P).
  exists s. split; [|split; [exact L|split; assumption]].
  pose proof A as A'. apply id_eqb_eq in A'. unfold FaithfulObservation in F. rewrite A' in F.
  rewrite (record_infer R _ F C). exact E.
Qed.

(** ** In the model: a record with unknown and error entries *)

Definition reg0 : Registry := fun n _ => Nat.eqb n 0.
Definition id0 : DeployId := mkId 0 [] None false 0.
Definition id1 : DeployId := mkId 0 [] None false 1.
Definition fam_impl : nat -> list (bytes * bytes) -> parser := fun _ _ => fam true.

Definition rec0 : ObsRecord :=
  mkRec id0 (map (fun k => (probe_at k, if k =? 3 then VAccept else VReject 400)) (seq 0 24) ++
             [(w_skip, VUnknown); (probe_at 0, VError)]).

Lemma rec0_faithful : FaithfulObservation rec0 fam_impl reg0.
Proof. apply faithfulb_spec. vm_compute. reflexivity. Qed.

Lemma fam_evidence : ContractEvidence.Evidence fam_impl (dep_of reg0 id0) pskip.
Proof.
  unfold ContractEvidence.Evidence. cbn. destruct (fam_contract_self true) as (f & R & B).
  exists f. split; [intros x r rest c _ E; exact (R x r rest c eq_refl E)|intros x _; exact (B x eq_refl)].
Qed.

Theorem observed_witness :
  exists s, infer_r (oracle_rec rec0) = IConsistent s /\
    LeastUpper (ContractEvidence.run_dep fam_impl (dep_of reg0 id0)) (InferResult.decode s) /\
    acc_equiv (InferResult.decode s) pskip /\ SoundPlus (ContractEvidence.run_dep fam_impl (dep_of reg0 id0)).
Proof.
  apply (observed_guarantee fam_impl reg0 rec0 id0 pskip fam_evidence rec0_faithful);
    vm_compute; reflexivity.
Qed.

(** The same record does not carry over to the deployment that differs
    only in its domain: there the implementation refuses probe 3. *)
Theorem reuse_needs_identity :
  applicable rec0 id1 = false /\ ~ Faithful (or_entries rec0) (ContractEvidence.run_dep fam_impl (dep_of reg0 id1)).
Proof.
  split; [vm_compute; reflexivity|]. intros F. apply faithfulb_spec in F. vm_compute in F. discriminate.
Qed.
