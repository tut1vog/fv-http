(** * P3-I HTTP instance (P306-P309): Profile v1 and v2 inside P3

    The P3 core ([P3Core]) instantiated with the input and output events
    of Profile v1 and v2: an input is the bytes left on the connection, an
    output is the [Spec.outcome] of one read, and a read is followed by
    another, on the rest, exactly when it accepts without closing
    ([hcont]).  The observation domain is fixed here for all of P3-I:
    on a fully received byte string, the sequence of outcomes one
    connection produces.  The internal state is never observed, and the
    input type is the one v1 and v2 already use.

    - P306 [of_parser], [iota1], [iota2]: the embeddings; a v2 profile
      [(b, D, S, Mr)] becomes the one-state profile that reads with its
      extended reference [ext_model b (gamma D S) Mr], a v1 profile [b]
      the one that reads with [spec b].  [iota2_empty]: with no class the
      two embeddings are observationally equal, so v1 -> v2 -> P3 and
      v1 -> P3 agree.
    - P307 [iota2_first], [iota1_first], [iota2_accept], [iota1_accept]:
      the embedding keeps the single-read outcome and the acceptance
      language ([facc b] for v1); [ext_contract_first]: an extended
      contract puts every accepted input of the implementation in the
      acceptance language of the embedded reference.
    - P308 [Conn]: Profile v2's own connection observation, read off the
      reader by direct recursion (the reading [ImplLifecycle.lstep]
      performs: read again on the rest while the read accepts and does
      not close).  [of_parser_obs]: the P3 observation of the embedding
      is exactly [Conn]; [conn_det], [conn_total]: it is a function of
      the input for a reader that makes progress, so for every v2
      profile with a legal, compatible residual reader ([iota2_conn]).
      [ext_contract_conn], [contract_conn]: an extended (or v1) contract
      lifts from single reads to connections: every connection
      observation of the implementation is matched by one of the
      reference in the order [TLe] (accepted prefix with the same rests,
      requests up to [req_sim], the implementation closes at least when
      the reference does; nothing is claimed after a refusal).
    - P309 [keep1]: a two-state profile that reads with [spec b] until
      its first request that keeps the connection open and refuses
      everything afterwards; both readers are well formed
      ([keep1_readers]), the profile is deterministic
      ([keep1_functional]), and on the single-read domain it is exactly
      the v1 profile [b] ([keep1_first]).  [keep1_strict]: no stateless
      profile, hence no v1 or v2 profile and no reader at all, has its
      connection observations.  [p3_strict] packs the result.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun H1Infer Coverage ImplContract Prefix
  ResidualDomain ParserSpace PrefixSufficient StreamRealize ExtContract INVCore P3Core.
Import ListNotations.

(** ** The events *)
Definition hcont (o : outcome) : option bytes :=
  match o with OAccept _ rest false => Some rest | _ => None end.

Definition HP3 : Type := @SP bytes outcome.

Lemma hcont_some o y : hcont o = Some y -> exists r, o = OAccept r y false.
Proof. destruct o as [r rest [|]| |]; cbn; try discriminate. intros E. injection E as <-. exists r. reflexivity. Qed.

(** ** P306: the embeddings *)
Definition of_parser (M : parser) : HP3 := of_rel (fun x o => M x = o).

Definition iota1 (b : Profile) : HP3 := of_parser (spec b).

Definition iota2 (b : Profile) (D : RDom) (S : nat -> bool) (Mr : parser) : HP3 :=
  of_parser (ext_model b (gamma D S) Mr).

(** ** P308: Profile v2's connection observation *)
Inductive Conn (M : parser) : bytes -> list outcome -> Prop :=
| CEnd x : hcont (M x) = None -> Conn M x [M x]
| CCont x y os : hcont (M x) = Some y -> Conn M y os -> Conn M x (M x :: os).

Lemma conn_head M x os : Conn M x os -> exists os', os = M x :: os'.
Proof. intros H. destruct H; eexists; reflexivity. Qed.

Theorem of_parser_obs M x os : Obs hcont (of_parser M) x os <-> Conn M x os.
Proof.
  unfold of_parser. rewrite of_rel_obs. split.
  - revert x. induction os as [|o os IH]; intros x H; [inversion H|].
    apply of_rel_run in H as (<- & [(C & ->)|(y & C & R)]).
    + exact (CEnd M x C).
    + exact (CCont M x y os C (IH y R)).
  - induction 1 as [x C|x y os C _ IH].
    + exact (RunEnd hcont (of_parser M) tt x (M x) tt eq_refl C).
    + exact (RunCont hcont (of_parser M) tt x (M x) y tt os eq_refl C IH).
Qed.

Theorem conn_det M x os os' : Conn M x os -> Conn M x os' -> os = os'.
Proof.
  intros H. revert os'. induction H as [x C|x y os C _ IH]; intros os' H'.
  - inversion H' as [x' C'|x' y' os1 C' _]; subst; [reflexivity|]. rewrite C in C'. discriminate.
  - inversion H' as [x' C'|x' y' os1 C' R']; subst; [rewrite C in C'; discriminate|].
    rewrite C in C'. injection C' as <-. f_equal. exact (IH _ R').
Qed.

Theorem conn_total M : Progress M -> forall x, exists os, Conn M x os.
Proof.
  intros P x. remember (length x) as n eqn:En. revert x En.
  induction n as [n IH] using (well_founded_induction lt_wf). intros x ->.
  destruct (hcont (M x)) as [y|] eqn:C.
  - destruct (hcont_some _ _ C) as (r & E).
    assert (L : length y < length x) by exact (P x r y false E).
    destruct (IH _ L y eq_refl) as (os & H). exists (M x :: os). exact (CCont M x y os C H).
  - exists [M x]. exact (CEnd M x C).
Qed.

Lemma conn_ext M M' : (forall x, M x = M' x) -> forall x os, Conn M x os -> Conn M' x os.
Proof.
  intros E x os H. induction H as [x C|x y os C _ IH]; rewrite E in *.
  - exact (CEnd M' x C).
  - exact (CCont M' x y os C IH).
Qed.

Theorem of_parser_ext M M' : (forall x, M x = M' x) -> ObsEq hcont (of_parser M) (of_parser M').
Proof.
  intros E x os. rewrite !of_parser_obs. split; apply conn_ext; [exact E|intros z; symmetry; apply E].
Qed.

Theorem iota2_empty b D Mr : ObsEq hcont (iota2 b D empty Mr) (iota1 b).
Proof. apply of_parser_ext. intros x. apply ext_model_empty. Qed.

Theorem iota2_conn b D S Mr : WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
  forall x, exists os, Obs hcont (iota2 b D S Mr) x os /\
    forall os', Obs hcont (iota2 b D S Mr) x os' -> os' = os.
Proof.
  intros W C x. destruct (ext_model_wfp b (gamma D S) Mr W C) as ((_ & P & _) & _).
  destruct (conn_total _ P x) as (os & H). exists os. split; [apply of_parser_obs; exact H|].
  intros os' H'. apply of_parser_obs in H'. exact (conn_det _ _ _ _ H' H).
Qed.

(** On readers that make progress the embedding loses nothing: the
    connection observations determine the reader. *)
Theorem obseq_reader M M' : Progress M -> Progress M' ->
  ObsEq hcont (of_parser M) (of_parser M') -> forall x, M x = M' x.
Proof.
  intros P P' E x. destruct (conn_total M P x) as (os & H).
  assert (H' : Conn M' x os) by (apply of_parser_obs, E, of_parser_obs; exact H).
  destruct (conn_head _ _ _ H) as (t & Et). destruct (conn_head _ _ _ H') as (t' & Et').
  rewrite Et in Et'. injection Et' as Ex _. exact Ex.
Qed.

Theorem iota_stateless M : Stateless hcont (of_parser M).
Proof. exists (fun x o => M x = o). apply obsEq_refl. Qed.

(** ** P307: single reads and the acceptance language *)
Theorem of_parser_first M x o : Obs1 (of_parser M) x o <-> M x = o.
Proof. split; [intros (? & ? & ? & H); exact H|intros H; exists tt, tt; split; [exact I|exact H]]. Qed.

Theorem of_parser_first_inj M M' :
  (forall x o, Obs1 (of_parser M) x o <-> Obs1 (of_parser M') x o) -> forall x, M x = M' x.
Proof. intros E x. apply of_parser_first, E, of_parser_first. reflexivity. Qed.

Theorem iota2_first b D S Mr x o : Obs1 (iota2 b D S Mr) x o <-> ext_model b (gamma D S) Mr x = o.
Proof. apply of_parser_first. Qed.

Theorem iota1_first b x o : Obs1 (iota1 b) x o <-> spec b x = o.
Proof. apply of_parser_first. Qed.

Theorem iota2_accept b D S Mr x :
  (exists o, Obs1 (iota2 b D S Mr) x o /\ acc o = true) <-> acc (ext_model b (gamma D S) Mr x) = true.
Proof.
  split; [intros (o & H & A); apply iota2_first in H; rewrite H; exact A|].
  intros A. exists (ext_model b (gamma D S) Mr x). split; [apply iota2_first; reflexivity|exact A].
Qed.

Theorem iota1_accept b x : (exists o, Obs1 (iota1 b) x o /\ acc o = true) <-> facc b x = true.
Proof.
  split; [intros (o & H & A); apply iota1_first in H; unfold facc; rewrite H; exact A|].
  intros A. exists (spec b x). split; [apply iota1_first; reflexivity|exact A].
Qed.

Theorem ext_contract_first D S Mr I b x : ExtContract D S Mr I b -> acc (I x) = true ->
  exists o, Obs1 (iota2 b D S Mr) x o /\ acc o = true.
Proof.
  intros K A. apply acc_true in A as (r & rest & c & E).
  destruct (ext_contract_sim D S Mr I b K x r rest c E) as (r' & c' & E' & _).
  apply iota2_accept. unfold rel_of in E'. rewrite E'. reflexivity.
Qed.

(** ** P308: contracts lift to connections *)

(** The implementation's observation [os] below the reference's [os']. *)
Inductive TLe : list outcome -> list outcome -> Prop :=
| TLRefuse o o' os' : acc o = false -> TLe [o] (o' :: os')
| TLClose r rest r' c' os' : req_sim r r' -> TLe [OAccept r rest true] (OAccept r' rest c' :: os')
| TLCont r rest r' os os' : req_sim r r' -> TLe os os' ->
    TLe (OAccept r rest false :: os) (OAccept r' rest false :: os').

Theorem srefine_conn I M : SRefinesSim I (rel_of M) -> Progress M ->
  forall x os, Conn I x os -> exists os', Conn M x os' /\ TLe os os'.
Proof.
  intros K P x os H. induction H as [x C|x y os C _ IH].
  - destruct (conn_total M P x) as (os' & H'). destruct (conn_head _ _ _ H') as (os'' & ->).
    exists (M x :: os''). split; [exact H'|].
    destruct (I x) as [r rest [|]| |] eqn:E; cbn in C; try discriminate.
    + destruct (K x r rest true E) as (r' & c' & E' & S' & _). unfold rel_of in E'. rewrite E'.
      exact (TLClose r rest r' c' os'' S').
    + apply TLRefuse. reflexivity.
    + apply TLRefuse. reflexivity.
  - destruct (hcont_some _ _ C) as (r & E). rewrite E in *.
    destruct (K x r y false E) as (r' & c' & E' & S' & Cl). unfold rel_of in E'.
    assert (c' = false) as -> by (destruct c'; [discriminate (Cl eq_refl)|reflexivity]).
    destruct IH as (os' & H' & T). exists (M x :: os'). split.
    + apply (CCont M x y os'); [rewrite E'; reflexivity|exact H'].
    + rewrite E'. exact (TLCont r y r' os os' S' T).
Qed.

Theorem ext_contract_conn D S Mr I b : WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
  ExtContract D S Mr I b ->
  forall x os, Obs hcont (of_parser I) x os -> exists os', Obs hcont (iota2 b D S Mr) x os' /\ TLe os os'.
Proof.
  intros W C K x os H. apply of_parser_obs in H.
  destruct (ext_model_wfp b (gamma D S) Mr W C) as ((_ & P & _) & _).
  destruct (srefine_conn I _ (ext_contract_sim D S Mr I b K) P x os H) as (os' & H' & T).
  exists os'. split; [apply of_parser_obs; exact H'|exact T].
Qed.

Theorem contract_conn I b : Contract all_inputs I b ->
  forall x os, Obs hcont (of_parser I) x os -> exists os', Obs hcont (iota1 b) x os' /\ TLe os os'.
Proof.
  intros K x os H. apply of_parser_obs in H.
  destruct (spec_wellformed_plus b) as ((_ & P & _) & _).
  destruct (srefine_conn I _ (contract_sim I b K) P x os H) as (os' & H' & T).
  exists os'. split; [apply of_parser_obs; exact H'|exact T].
Qed.

(** ** P309: strictly more expressive *)

(** Refuses every input. *)
Definition refuse_all : parser := fun _ => OReject 503.

Theorem refuse_all_wfp : WellFormedPlus refuse_all.
Proof.
  split; [split; [|split]|]; unfold refuse_all.
  - intros x r rest c E. discriminate.
  - intros x r rest c E. discriminate.
  - split; [intros x y r rest c E; discriminate|intros x y s E; exact E].
  - intros x r rest c u E. discriminate.
Qed.

(** Serves one request that keeps the connection open, then refuses. *)
Definition keep1 (b : Profile) : HP3 := phase hcont (fun x o => spec b x = o) (fun x o => refuse_all x = o).

Theorem keep1_readers b : WellFormedPlus (spec b) /\ WellFormedPlus refuse_all.
Proof. exact (conj (spec_wellformed_plus b) refuse_all_wfp). Qed.

Theorem keep1_functional b s x o o' s1 s2 :
  sp_step (keep1 b) s x o s1 -> sp_step (keep1 b) s x o' s2 -> o = o' /\ s1 = s2.
Proof.
  cbn. intros (H1 & E1) (H2 & E2). assert (o = o') as <- by (destruct s; congruence).
  split; [reflexivity|congruence].
Qed.

Theorem keep1_first b x o : Obs1 (keep1 b) x o <-> Obs1 (iota1 b) x o.
Proof.
  rewrite iota1_first. split.
  - intros (s & s' & Is & St & _). cbn in Is. subst s. exact St.
  - intros H. exists false, (goes_on hcont o). split; [reflexivity|split; [exact H|reflexivity]].
Qed.

(** The witness input: the first probe, sent twice. *)
Definition w1 : bytes := probe_at 0.

Lemma w1_accept : exists r, spec lenient w1 = OAccept r [] false.
Proof.
  destruct (spec lenient w1) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate|vm_compute in E; discriminate].
  exists r. assert (H : rest = [] /\ c = false) by (vm_compute in E; injection E as _ <- <-; split; reflexivity).
  destruct H as [-> ->]. reflexivity.
Qed.

Theorem keep1_strict :
  Obs hcont (keep1 lenient) (w1 ++ w1) [spec lenient (w1 ++ w1); OReject 503] /\
  ~ Obs hcont (keep1 lenient) w1 [OReject 503] /\
  ~ Stateless hcont (keep1 lenient).
Proof.
  destruct w1_accept as (r & E).
  assert (E2 : spec lenient (w1 ++ w1) = OAccept r w1 false) by exact (spec_prefix_accept lenient w1 w1 r [] false E).
  rewrite E2.
  apply (phase_strict hcont (fun x o => spec lenient x = o) (fun x o => refuse_all x = o) (w1 ++ w1) _ w1 _ E2 eq_refl eq_refl eq_refl).
  rewrite E. discriminate.
Qed.

Lemma obseq_stateless P Q : ObsEq hcont P Q -> Stateless hcont Q -> Stateless hcont P.
Proof. intros E (R & E'). exists R. exact (obsEq_trans hcont _ _ _ E E'). Qed.

Theorem p3_strict : exists P : HP3,
  ~ Stateless hcont P /\
  (forall M, ~ ObsEq hcont P (of_parser M)) /\
  (forall b D S Mr, ~ ObsEq hcont P (iota2 b D S Mr)) /\
  (forall b, ~ ObsEq hcont P (iota1 b)) /\
  (forall x o, Obs1 P x o <-> Obs1 (iota1 lenient) x o).
Proof.
  exists (keep1 lenient). destruct keep1_strict as (_ & _ & N).
  split; [exact N|split; [|split; [|split]]].
  - intros M E. exact (N (obseq_stateless _ _ E (iota_stateless M))).
  - intros b D S Mr E. exact (N (obseq_stateless _ _ E (iota_stateless _))).
  - intros b E. exact (N (obseq_stateless _ _ E (iota_stateless _))).
  - apply keep1_first.
Qed.
