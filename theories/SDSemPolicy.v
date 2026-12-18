(** * SD141-SD147 (file SDSemPolicy): an end-to-end semantic policy, stated apart from any forwarding function

    SD-R55, SD-R56.  The relations the composition theorems carry are of
    two kinds (SD141, the audit is in docs/smuggling-sem-v17.md): some
    describe a behaviour ([SDTransJoint.RelF]: the graph of the
    intermediary's [fwd]; [SDTransJoint.MidR]: what the HTTP/1.1 reader
    of hop 1 takes, against the writer's view), some are normative and
    stated without the behaviour ([NgxPolicy.NgxPolicy], [SpRun.req_sim]).
    A [SemFull] over a behavioural relation says that the output is what
    the component computes, not that it is what it should be.

    SD142, [Preserve keep a c]: the request [c] keeps the method, the
    target, the content of [a] and, for every field name [keep] selects,
    the field's values up to OWS trimming and SP runs ([fnorm]).  It
    mentions no forwarding function, no reader, no carrier.

    SD143, refinement and composition: [Preserve] is an equivalence
    ([preserve_refl], [preserve_sym], [preserve_trans]), antitone in
    [keep] ([preserve_mono], [preserve_meet]); [NgxPolicy] refines it on
    [ngx_kept] ([ngx_preserve]), [req_sim] and [trim_req] on every name
    ([sim_preserve], [trim_preserve]).  [relN_refines]: a policy family
    that contains the first hop's relation and is closed under one more
    [Mid] and [Rel] contains [RelN n], for every n.

    SD144, a graph relation does not give a policy: [graph_insufficient]
    (any relation not everywhere true has a function whose graph a
    [SemFull] over it accepts and that violates it), and in the model
    [const_fwd_violates]: a constant intermediary, every write of it
    well formed, satisfies its own graph [RelF] and does not [Preserve]
    the method.  [SDTransJointH.h2_joint_e2e] is parametric in [fwd], so
    its conclusion holds for that intermediary too.

    SD145, [h1_read_bridge]: on an HTTP/1.1 hop of an execution, the
    request the reader commits at [p] is [R]-related to the view of the
    write that owns it.

    SD146, [CommitSemIntegrity]: every final commit has a unique source
    commit (through its unique owner) and the source's content and the
    commit's content are in the policy.

    SD147, [commit_integrity]: [E2EOrigin], [WellAnchored] writes on the
    last hop, [SemFull] of the composite, the reader bridge of the last
    hop, and a refinement of the composite relation and the reader
    relation into the policy give [CommitSemIntegrity]. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec SpRun ReqFwd CompSpec CompStream CompTrace InstH1 NgxH2Pair NgxPolicy ChainTrace
  H2Chain H2Run SDMsg SDH1 SDGeneric SDGenericH1 SDTrans SDTransChain SDTransMulti SDTransJoint.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** SD142 *)
Definition fnorm (vs : list bytes) : list bytes := map sq (map trim vs).

Definition Preserve (keep : bytes -> bool) (a c : request) : Prop :=
  req_method c = req_method a /\ req_target c = req_target a /\ req_body c = req_body a /\
  forall nm, keep nm = true -> fnorm (field_values nm (req_fields c)) = fnorm (field_values nm (req_fields a)).

(** ** SD143 *)
Lemma preserve_refl k a : Preserve k a a.
Proof. repeat split; auto. Qed.

Lemma preserve_sym k a c : Preserve k a c -> Preserve k c a.
Proof. intros (M & T & B & F). repeat split; auto. intros nm Hk. symmetry. auto. Qed.

Lemma preserve_trans k a b c : Preserve k a b -> Preserve k b c -> Preserve k a c.
Proof.
  intros (M & T & B & F) (M' & T' & B' & F'). repeat split; try congruence.
  intros nm Hk. rewrite (F' nm Hk). auto.
Qed.

Lemma preserve_mono (k k' : bytes -> bool) a c : (forall nm, k' nm = true -> k nm = true) -> Preserve k a c -> Preserve k' a c.
Proof. intros S (M & T & B & F). repeat split; auto. Qed.

Lemma preserve_meet k1 k2 a b c : Preserve k1 a b -> Preserve k2 b c -> Preserve (fun nm => k1 nm && k2 nm) a c.
Proof.
  intros P1 P2. apply (preserve_trans _ a b c).
  - apply (preserve_mono k1); [|exact P1]. intros nm H. apply andb_true_iff in H. tauto.
  - apply (preserve_mono k2); [|exact P2]. intros nm H. apply andb_true_iff in H. tauto.
Qed.

Lemma fnorm_sq l : fnorm l = map trim (map sq l).
Proof. unfold fnorm. rewrite !map_map. apply map_ext. apply sq_trim. Qed.

Theorem sim_preserve k a c : req_sim a c -> Preserve k a c.
Proof.
  intros (M & T & _ & F & B & _). repeat split; auto. intros nm _.
  rewrite !fnorm_sq, (field_values_sim nm _ _ F). reflexivity.
Qed.

Theorem trim_preserve k r : Preserve k r (trim_req r).
Proof.
  repeat split; auto. intros nm _. cbn [trim_req req_fields]. rewrite field_values_trim.
  unfold fnorm. rewrite (map_map trim trim), (map_ext (fun x => trim (trim x)) trim trim_idem). reflexivity.
Qed.

Theorem ngx_preserve hostv a c : NgxPolicy hostv a c -> Preserve ngx_kept a c.
Proof. intros (M & T & B & F & _). repeat split; auto. intros nm Hk. rewrite (F nm Hk). reflexivity. Qed.

Theorem relN_refines {CR CW : nat -> Type} (Rel : forall k, CR k -> CW (S k) -> Prop) (Mid : forall k, CW k -> CR k -> Prop)
  (P : forall n, CR 0 -> CW (S n) -> Prop) :
  (forall a c, Rel 0 a c -> P 0 a c) ->
  (forall n a b b' c, P n a b -> Mid (S n) b b' -> Rel (S n) b' c -> P (S n) a c) ->
  forall n a c, RelN Rel Mid n a c -> P n a c.
Proof.
  intros P0 PS n. induction n as [|n IH]; intros a c R; [exact (P0 a c R)|].
  destruct R as (b & b' & Rn & M & Rl). exact (PS n a b b' c (IH a b Rn) M Rl).
Qed.

(** ** SD144 *)
Definition Graph {A B} (f : A -> B) (a : A) (b : B) : Prop := b = f a.

Theorem graph_insufficient {A B} (P : A -> B -> Prop) :
  (exists a b, ~ P a b) -> exists f : A -> B, (forall a, Graph f a (f a)) /\ ~ (forall a b, Graph f a b -> P a b).
Proof.
  intros (a & b & N). exists (fun _ => b). split; [intros; reflexivity|]. intros R. exact (N (R a b eq_refl)).
Qed.

Definition r_get : request := mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1) [] [] [].
Definition r_post : request := mkRequest (String.list_byte_of_string "POST") (String.list_byte_of_string "/") (1, 1) [] [] [].
Definition fwd_const (_ : request) : qwrite := fwd_of hostv_h2 true part_h2 r_get.

Theorem const_fwd_violates k :
  (forall q, qw_ok (fwd_const q)) /\ (forall a, RelF fwd_const qw_full a (qw_full (fwd_const a))) /\
  ~ Preserve k r_post (qw_full (fwd_const r_post)).
Proof.
  split; [|split; [intros; reflexivity|]].
  - intros q. apply fwd_of_ok; [intros b; apply app_nil_r|]. vm_compute. reflexivity.
  - intros (M & _). destruct (fwd_of_policy hostv_h2 true part_h2 r_get) as (M' & _).
    unfold fwd_const in M. rewrite M' in M. discriminate M.
Qed.

(** ** SD145 *)
Section Read.
  Variables (wb : qwrite -> bytes) (view : qwrite -> request) (R : request -> request -> Prop) (P : qwrite -> Prop).
  Variable mr : mreader request byte.
  Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb P mr me.
  Hypothesis Hne : forall w, P w -> wb w <> [].

  Theorem h1_read_bridge s t : Exec byte qwrite request wb P mr (s :: t) ->
    forall p j w, Own (h1hop byte qwrite request wb me (s :: t) s) p j -> nth_error (s_fwd _ _ _ s) j = Some w ->
    exists c, nth_error (s_got _ _ _ s) p = Some c /\ R c (view w) /\ P w.
  Proof.
    intros X p j w O Ew. destruct (h1_bridge wb view R P mr Hf Hs me Hmf Hne _ _ X) as (_ & Own1 & _ & _).
    pose proof (trace_safe _ _ _ _ wb view R P mr Hf Hs _ (exec_reach _ _ _ _ _ _ _ _ X)) as (Fp & (k & Lk & F2) & _).
    apply Own1 in O as (<- & Lp).
    destruct (nth_error (s_got _ _ _ s) p) as [c|] eqn:Ec; [|apply nth_error_None in Ec; lia].
    exists c. split; [reflexivity|]. split; [|rewrite Forall_forall in Fp; exact (Fp w (nth_error_In _ _ Ew))].
    assert (Lp' : p < k) by (pose proof (Forall2_length F2) as L2; rewrite length_firstn, length_map in L2; lia).
    assert (Ev : nth_error (firstn k (map view (s_fwd _ _ _ s))) p = Some (view w))
      by (rewrite nth_error_firstn; destruct (Nat.ltb_spec p k); [rewrite nth_error_map, Ew; reflexivity|lia]).
    exact (Forall2_nth_error_local _ _ _ F2 p c (view w) Ec Ev).
  Qed.
End Read.

(** ** SD146-SD147 *)
Section Integrity.
  Variables (UA CA CW CF : Type) (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat).
  Variables (c0 : nat -> option CA) (w : nat -> option CW) (cf : nat -> option CF).

  Definition CommitSemIntegrity (Pol : CA -> CF -> Prop) : Prop :=
    forall p, p < length (hr Hn) ->
      exists j i a c, Own Hn p j /\ s j = Some i /\ i < length (hr H0) /\ c0 i = Some a /\ cf p = Some c /\ Pol a c /\
        forall j' i', Own Hn p j' -> s j' = Some i' -> j' = j /\ i' = i.

  Definition ReadBridge (Rd : CF -> CW -> Prop) : Prop :=
    forall p j b, Own Hn p j -> w j = Some b -> exists c, cf p = Some c /\ Rd c b.

  Theorem commit_integrity (Rel : CA -> CW -> Prop) (Rd : CF -> CW -> Prop) (Pol : CA -> CF -> Prop) :
    E2EOrigin H0 Hn s -> WellAnchored _ (hw Hn) -> SemFull _ _ _ Hn s c0 w Rel -> ReadBridge Rd ->
    (forall a b c, Rel a b -> Rd c b -> Pol a c) -> CommitSemIntegrity Pol.
  Proof.
    intros EO WA (_ & Ot & Sp) RB Ref p Lp.
    destruct (nth_error (hr Hn) p) as [m|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (EO m (nth_error_In _ _ E)) as (i & ma & wa & (w' & Iw & Ow & Sw) & Ema & _ & _).
    assert (O : Own Hn p (w_id _ w')) by (exists m, w'; auto).
    destruct (Ot w' Iw) as (b & Eb). destruct (Sp w' i b Iw Sw Eb) as (a & Ea & Ra).
    destruct (RB p _ b O Eb) as (c & Ec & Rc).
    exists (w_id _ w'), i, a, c. split; [exact O|]. split; [exact Sw|].
    split; [apply nth_error_Some; congruence|]. split; [exact Ea|]. split; [exact Ec|].
    split; [exact (Ref a b c Ra Rc)|].
    intros j' i' O' S'. pose proof (own_unique _ Hn WA p _ _ O O') as <-. split; [reflexivity|congruence].
  Qed.

  Lemma integrity_mono (Pol Pol' : CA -> CF -> Prop) :
    (forall a c, Pol a c -> Pol' a c) -> CommitSemIntegrity Pol -> CommitSemIntegrity Pol'.
  Proof.
    intros M I p Lp. destruct (I p Lp) as (j & i & a & c & O & S & L & A & C & P & U). exists j, i, a, c. auto 10.
  Qed.
End Integrity.

(** The end-to-end policy on a decoded source: the source decodes to a request the final commit [Preserve]s. *)
Definition EPol {E} (Dec : E -> request -> Prop) (k : bytes -> bool) (e : E) (c : request) : Prop :=
  exists rin, Dec e rin /\ Preserve k rin c.

Lemma epol_mono {E} (Dec : E -> request -> Prop) (k k' : bytes -> bool) e c :
  (forall nm, k' nm = true -> k nm = true) -> EPol Dec k e c -> EPol Dec k' e c.
Proof. intros M (rin & D & P). exists rin. split; [exact D|]. exact (preserve_mono k k' _ _ M P). Qed.
