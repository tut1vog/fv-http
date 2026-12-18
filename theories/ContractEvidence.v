(** * Contracts from independent evidence (BJ01, BJ03–BJ10).

    - BJ01: [contract_iff_semantic_on], [contract_iff_semantic],
      [contract_iff_trace]: over all inputs, [Contract all_inputs I b] is
      exactly [SemanticCloseCoverage I b], hence [TraceCoverage I b].  The
      contract of ImplContract.v is a decomposition of the coverage
      property into obligations, not a weaker or independent premise; what
      can make it independent evidence is where its choice function comes
      from (BJ05–BJ09).
    - BJ03: [run_dep M d]: the implementation a deployment runs, built from
      a model [M] indexed by version and configuration, behind the
      deployment's domain gate, size limit and close mode;
      [Evidence M d b]: a contract for that model on that domain.
      [evidence_contract]: evidence gives a contract for what the
      deployment runs; [evidence_transfer]: it carries over to another
      deployment whose domain is smaller and whose model agrees there;
      [evidence_not_transfer]: two deployments that differ only in the
      version can have different evidence.
    - BJ04: which wrappers keep which structure.  [close_wrap_wf]: closing
      keeps [WellFormedPlus]; [msg_limit n] (refuse a message whose
      consumed part is longer than [n]) keeps [WellFormedPlus]
      ([msg_limit_wf]) and the contract ([msg_limit_reads]);
      [buffer_limit_not_stable]: a limit on the whole buffer
      ([limit_wrap], ImplContract.v) keeps the contract but not [Stable].
    - BJ05–BJ07: [ModImpl]: an implementation made of a head module and a
      body module, each returning, with its result, the record of the
      decisions it took (a profile), and of the checks between them.
      [mod_run]: the composition, which passes the head's remainder to the
      body and computes the close flag.  [HeadSound] and [BodySound]: the
      local semantic contracts ([Head], [ReqBody] at the recorded
      decisions); [mod_req]: they compose to [Req] at the merged record
      [mod_record]; [req_reads]: [Req] gives [ReadsAs];
      [mod_contract]: with local bounds on the records, the composite has
      a contract whose choice is the recorded decisions, not an arbitrary
      function.
    - BJ08: [be_of I], the back-end view of a parser; [reads_backend]:
      [ReadsAs] gives back-end agreement; [backend_not_parser]: back-end
      agreement does not give [SemanticCloseCoverage] (it says nothing on
      the field section, the version or the close flag).
    - BJ09: [hybrid]: a head that tries [strict] and falls back to
      [hap_profile], with a [strict] body; [hybrid_contract],
      [hybrid_confirmed]: its contract and the coverage of every target
      above [hap_profile] follow from the module soundness theorems of
      Sound.v ([head_loop_sound], [req_body_exec_sound]) alone, with no
      coverage premise.
    - BJ10: [contract_refines]: a contract makes the implementation's
      reader a refinement, up to [req_sim], of the bound's reader
      (ProfileRefine.v); [contract_hop_safety]: every hop property of the
      bound holds for the implementation ([safety_preservation]);
      [contract_trace_inv]: the trace invariant of CompTrace.v
      ([trace_covered_safe]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono Sound SpRun CloseExec ReqFwd CompSpec CompStream CompTrace
  ProfileRefine TraceRefine H1Infer Coverage CloseCoverage ParserSpace PrefixSufficient CoverDecomp
  BehaviourOrder Approximation ImplContract HapReqLine.
Import ListNotations.

(** ** BJ01: what a contract is *)

Definition SemanticCloseOn (D : bytes -> bool) (I : parser) (f : Profile) : Prop :=
  forall x r rest c, D x = true -> I x = OAccept r rest c ->
    exists r' c', spec f x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).

Theorem contract_iff_semantic_on D I b : Contract D I b <-> SemanticCloseOn D I b.
Proof.
  split.
  - intros (f & R & B) x r rest c Dx E. destruct (R x r rest c Dx E) as (r1 & c1 & E1 & S1 & C1).
    destruct (stricter_close_eq (f x) b x r1 rest c1 (le_of_fld _ _ (B x Dx)) E1) as (r2 & E2 & S2).
    exists r2, c1. split; [exact E2|split; [exact (req_sim_trans _ _ _ S1 S2)|exact C1]].
  - intros S. exists (fun _ => b). split; [exact S|intros x _ i _ H; exact H].
Qed.

Theorem contract_iff_semantic I b : Contract all_inputs I b <-> SemanticCloseCoverage I b.
Proof.
  rewrite contract_iff_semantic_on. split.
  - intros S x r rest c E. exact (S x r rest c eq_refl E).
  - intros S x r rest c _ E. exact (S x r rest c E).
Qed.

Corollary contract_iff_trace I b : Contract all_inputs I b <-> TraceCoverage I b.
Proof. rewrite contract_iff_semantic. apply semantic_close_iff_trace. Qed.

(** ** BJ03: deployments bound to a model *)

Definition gate (D : bytes -> bool) (I : parser) : parser := fun x => if D x then I x else OReject 400.

Definition run_dep (M : nat -> list (bytes * bytes) -> parser) (d : Deployment) : parser :=
  deploy d (gate (dep_domain d) (M (dep_version d) (dep_config d))).

Definition Evidence (M : nat -> list (bytes * bytes) -> parser) (d : Deployment) (b : Profile) : Prop :=
  Contract (dep_domain d) (M (dep_version d) (dep_config d)) b.

Theorem evidence_contract M d b : Evidence M d b -> Contract all_inputs (run_dep M d) b.
Proof.
  intros (f & R & B). apply deploy_contract.
  exists (fun x => if dep_domain d x then f x else strict). split.
  - intros x r rest c _ E. unfold gate in E. destruct (dep_domain d x) eqn:Dx; [|discriminate].
    exact (R x r rest c Dx E).
  - intros x _ i Hi H. destruct (dep_domain d x) eqn:Dx; [exact (B x Dx i Hi H)|].
    do 24 (destruct i as [|i]; [discriminate H|]). lia.
Qed.

Theorem evidence_transfer M d d' b :
  (forall x, dep_domain d' x = true -> dep_domain d x = true) ->
  (forall x, dep_domain d' x = true ->
     M (dep_version d') (dep_config d') x = M (dep_version d) (dep_config d) x) ->
  Evidence M d b -> Evidence M d' b.
Proof.
  intros S A (f & R & B). exists f. split.
  - intros x r rest c Dx E. rewrite (A x Dx) in E. exact (R x r rest c (S x Dx) E).
  - intros x Dx. exact (B x (S x Dx)).
Qed.

Definition two_versions : nat -> list (bytes * bytes) -> parser :=
  fun v _ => if v =? 0 then spec strict else spec lenient.

Theorem evidence_not_transfer :
  Evidence two_versions (mkDeployment 0 [] all_inputs None false) strict /\
  ~ Evidence two_versions (mkDeployment 1 [] all_inputs None false) strict.
Proof.
  split.
  - exists (fun _ => strict). split; [|intros x _ i _ H; exact H].
    intros x r rest c _ E. exists r, c. split; [exact E|split; [apply req_sim_refl|auto]].
  - intros K. pose proof (contract_accept _ _ strict jreq K eq_refl lenient_jreq) as H.
    rewrite strict_jreq in H. discriminate.
Qed.

(** ** BJ04: wrappers and structure *)

Theorem close_wrap_wf b I : WellFormedPlus I -> WellFormedPlus (close_wrap b I).
Proof.
  intros [(Hs & Hp & SA & SR) Hc]. split; [split; [|split; [|split]]|].
  - intros x r rest c E. unfold close_wrap in E. destruct (I x) eqn:Ei; try discriminate.
    injection E as _ <- _. exact (Hs _ _ _ _ Ei).
  - intros x r rest c E. unfold close_wrap in E. destruct (I x) eqn:Ei; try discriminate.
    injection E as _ <- _. exact (Hp _ _ _ _ Ei).
  - intros x y r rest c E. unfold close_wrap in *. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
    injection E as <- <- <-. rewrite (SA _ y _ _ _ Ei). reflexivity.
  - intros x y s E. unfold close_wrap in *. destruct (I x) as [r0 rest0 c0|s0|] eqn:Ei; try discriminate.
    injection E as <-. rewrite (SR _ y _ Ei). reflexivity.
  - intros x r rest c w E Ex. unfold close_wrap in *. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
    injection E as <- <- <-. rewrite (Hc _ _ _ _ w Ei Ex). reflexivity.
Qed.

Definition msg_limit (n : nat) (I : parser) : parser := fun x =>
  match I x with
  | OAccept r rest c => if n <? length x - length rest then OReject 413 else OAccept r rest c
  | o => o
  end.

Theorem msg_limit_wf n I : WellFormedPlus I -> WellFormedPlus (msg_limit n I).
Proof.
  intros [(Hs & Hp & SA & SR) Hc]. split; [split; [|split; [|split]]|].
  - intros x r rest c E. unfold msg_limit in E. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
    destruct (n <? length x - length rest0); [discriminate|]. injection E as _ <- _. exact (Hs _ _ _ _ Ei).
  - intros x r rest c E. unfold msg_limit in E. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
    destruct (n <? length x - length rest0); [discriminate|]. injection E as _ <- _. exact (Hp _ _ _ _ Ei).
  - intros x y r rest c E. unfold msg_limit in *. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
    destruct (n <? length x - length rest0) eqn:N; [discriminate|]. injection E as <- <- <-.
    rewrite (SA _ y _ _ _ Ei), !length_app.
    replace (length x + length y - (length rest0 + length y)) with (length x - length rest0) by lia.
    rewrite N. reflexivity.
  - intros x y s E. unfold msg_limit in *. destruct (I x) as [r0 rest0 c0|s0|] eqn:Ei; try discriminate.
    + destruct (n <? length x - length rest0) eqn:N; [|discriminate]. injection E as <-.
      rewrite (SA _ y _ _ _ Ei), !length_app.
      replace (length x + length y - (length rest0 + length y)) with (length x - length rest0) by lia.
      rewrite N. reflexivity.
    + injection E as <-. rewrite (SR _ y _ Ei). reflexivity.
  - intros x r rest c w E Ex. unfold msg_limit in *. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
    destruct (n <? length x - length rest0) eqn:N; [discriminate|]. injection E as <- <- <-.
    rewrite (Hc _ _ _ _ w Ei Ex).
    replace (length w - length (@nil byte)) with (length x - length rest0)
      by (rewrite Ex, length_app; cbn [length]; lia).
    rewrite N. reflexivity.
Qed.

Theorem msg_limit_reads n D I f : ReadsAs D I f -> ReadsAs D (msg_limit n I) f.
Proof.
  intros R x r rest c Dx E. unfold msg_limit in E. destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate.
  destruct (n <? length x - length rest0); [discriminate|]. injection E as <- <- <-. exact (R x r0 rest0 c0 Dx Ei).
Qed.

Theorem buffer_limit_not_stable : exists n, ~ Stable (limit_wrap (Some n) (spec lenient)).
Proof.
  exists (length (probe_at 0)).
  destruct (spec lenient (probe_at 0)) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
  intros [SA _].
  assert (A : limit_wrap (Some (length (probe_at 0))) (spec lenient) (probe_at 0) = OAccept r rest c)
    by (unfold limit_wrap; rewrite Nat.ltb_irrefl; exact E).
  pose proof (SA _ [x41] _ _ _ A) as B. unfold limit_wrap in B. rewrite length_app in B. cbn [length] in B.
  replace (length (probe_at 0) <? length (probe_at 0) + 1) with true in B by (symmetry; apply Nat.ltb_lt; lia).
  discriminate.
Qed.

(** ** BJ05–BJ07: modules with decision records *)

Definition HeadMod : Type := bytes -> option (reqline * list field * bytes * Profile).
Definition BodyMod : Type := bytes -> nat -> list field -> bytes -> option (bytes * list field * bytes * bool * Profile).

Record ModImpl := mkMod {
  mi_head : HeadMod;    (** request line and field section, and the decisions taken *)
  mi_body : BodyMod;    (** message body, and the decisions taken *)
  mi_check : Profile    (** the decisions of the checks between them (the target) *)
}.

Definition mod_run (M : ModImpl) : parser := fun x =>
  match mi_head M x with
  | Some ((m, t, (maj, minor)), fs, x1, _) =>
      if (maj =? 1) && target_ok (mi_check M) m t && host_ok minor fs && conn_noctl fs then
        match mi_body M m minor fs x1 with
        | Some (b, tr, x', f, _) => OAccept (mkRequest m t (maj, minor) fs b tr) x' (f || negb (persistent minor fs))
        | None => OReject 400
        end
      else OReject 400
  | None => OReject 400
  end.

(** The decisions the composite took on [x]: those its modules recorded. *)
Definition mod_record (M : ModImpl) (x : bytes) : Profile :=
  match mi_head M x with
  | Some ((m, t, (maj, minor)), fs, x1, dh) =>
      match mi_body M m minor fs x1 with
      | Some (_, _, _, _, db) => pjoin (pjoin dh db) (mi_check M)
      | None => strict
      end
  | None => strict
  end.

Definition HeadSound (h : HeadMod) : Prop :=
  forall x rl fs x1 d, h x = Some (rl, fs, x1, d) -> Head d x rl fs x1.

Definition BodySound (bm : BodyMod) : Prop :=
  forall m minor fs x1 b tr x' f d, bm m minor fs x1 = Some (b, tr, x', f, d) -> ReqBody d m minor fs x1 b tr x' f.

Lemma fld_pjoin i p q : i < 24 -> fld i (pjoin p q) = fld i p || fld i q.
Proof. intros H. unfold pjoin. apply fld_prof_of, H. Qed.

Lemma pjoin_le_l p q : profile_le p (pjoin p q).
Proof. apply le_of_fld. intros i Hi H. rewrite fld_pjoin, H by exact Hi. reflexivity. Qed.

Lemma pjoin_le_r p q : profile_le q (pjoin p q).
Proof. apply le_of_fld. intros i Hi H. rewrite fld_pjoin, H, orb_true_r by exact Hi. reflexivity. Qed.

Lemma le_fld p q : profile_le p q -> forall i, i < 24 -> fld i p = true -> fld i q = true.
Proof.
  intros H i Hi. unfold profile_le in H. repeat match goal with H : _ /\ _ |- _ => destruct H end.
  do 24 (destruct i as [|i]; [cbn; assumption|]). lia.
Qed.

Lemma profile_le_trans' p q r : profile_le p q -> profile_le q r -> profile_le p r.
Proof.
  intros H1 H2. apply le_of_fld. intros i Hi H. exact (le_fld q r H2 i Hi (le_fld p q H1 i Hi H)).
Qed.

Theorem mod_req M : HeadSound (mi_head M) -> BodySound (mi_body M) ->
  forall x r rest c, mod_run M x = OAccept r rest c -> Req (mod_record M x) x r rest c.
Proof.
  intros Hh Hb x r rest c E. unfold mod_run, mod_record in *.
  destruct (mi_head M x) as [[[[[[m t] [maj minor]] fs] x1] dh]|] eqn:Eh; [|discriminate].
  destruct ((maj =? 1) && target_ok (mi_check M) m t && host_ok minor fs && conn_noctl fs) eqn:G; [|discriminate].
  destruct (mi_body M m minor fs x1) as [[[[[b tr] x'] f] db]|] eqn:Eb; [|discriminate].
  injection E as <- <- <-. rewrite !andb_true_iff in G. destruct G as [[[Mj Tg] Ho] Co].
  apply Nat.eqb_eq in Mj.
  set (d := pjoin (pjoin dh db) (mi_check M)).
  assert (Lh : profile_le dh d) by exact (profile_le_trans' _ _ _ (pjoin_le_l dh db) (pjoin_le_l _ _)).
  assert (Lb : profile_le db d) by exact (profile_le_trans' _ _ _ (pjoin_le_r dh db) (pjoin_le_l _ _)).
  assert (Lc : profile_le (mi_check M) d) by exact (pjoin_le_r _ _).
  eapply R_intro.
  - exact (Head_mono dh d Lh _ _ _ _ (Hh _ _ _ _ _ Eh)).
  - exact Mj.
  - exact (target_ok_mono (mi_check M) d Lc m t Tg).
  - exact Ho.
  - exact Co.
  - exact (ReqBody_mono db d Lb _ _ _ _ _ _ _ _ (Hb _ _ _ _ _ _ _ _ _ Eb)).
  - intros Hc. apply orb_false_iff in Hc as [-> Hp]. split; [reflexivity|]. apply negb_false_iff, Hp.
Qed.

Theorem req_reads D I f :
  (forall x r rest c, D x = true -> I x = OAccept r rest c -> Req (f x) x r rest c) -> ReadsAs D I f.
Proof.
  intros H x r rest c Dx E. pose proof (H x r rest c Dx E) as HR.
  destruct (spec_complete (f x) _ _ _ _ HR) as (r' & c' & E' & S). exists r', c'.
  split; [exact E'|split; [exact S|]]. intros Hc.
  apply (Req_close_of _ _ _ _ _ HR). rewrite (close_of_sim r r' S), <- (spec_close_canon _ _ _ _ _ E'). exact Hc.
Qed.

Definition HeadBound (h : HeadMod) (b : Profile) : Prop :=
  forall x rl fs x1 d, h x = Some (rl, fs, x1, d) -> forall i, i < 24 -> fld i d = true -> fld i b = true.

Definition BodyBound (bm : BodyMod) (b : Profile) : Prop :=
  forall m minor fs x1 o d, bm m minor fs x1 = Some (o, d) -> forall i, i < 24 -> fld i d = true -> fld i b = true.

Theorem mod_contract M b :
  HeadSound (mi_head M) -> BodySound (mi_body M) -> HeadBound (mi_head M) b -> BodyBound (mi_body M) b ->
  (forall i, i < 24 -> fld i (mi_check M) = true -> fld i b = true) ->
  Contract all_inputs (mod_run M) b.
Proof.
  intros Hh Hb Bh Bb Bc. exists (mod_record M). split.
  - apply req_reads. intros x r rest c _ E. exact (mod_req M Hh Hb x r rest c E).
  - intros x _ i Hi H. unfold mod_record in H.
    destruct (mi_head M x) as [[[[[[m t] [maj minor]] fs] x1] dh]|] eqn:Eh;
      [|do 24 (destruct i as [|i]; [discriminate H|]); lia].
    destruct (mi_body M m minor fs x1) as [[[[[b0 tr] x'] f] db]|] eqn:Eb;
      [|do 24 (destruct i as [|i]; [discriminate H|]); lia].
    rewrite !fld_pjoin in H by exact Hi. apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]|].
    + exact (Bh _ _ _ _ _ Eh i Hi H).
    + exact (Bb _ _ _ _ _ _ Eb i Hi H).
    + exact (Bc i Hi H).
Qed.

(** ** BJ08: the back-end view *)

Definition be_of (I : parser) : backend := fun x =>
  match I x with
  | OAccept r rest _ => Some (req_method r, req_target r, req_body r, rest)
  | _ => None
  end.

Theorem reads_backend D I f : ReadsAs D I f -> forall x o, D x = true -> be_of I x = Some o -> be_spec (f x) x = Some o.
Proof.
  intros R x o Dx H. unfold be_of in H. destruct (I x) as [r rest c| |] eqn:E; try discriminate.
  injection H as <-. destruct (R x r rest c Dx E) as (r' & c' & E' & (Sm & St & _ & _ & Sb & _) & _).
  unfold be_spec. rewrite E', Sm, St, Sb. reflexivity.
Qed.

Definition drop_fields (I : parser) : parser := fun x =>
  match I x with
  | OAccept r rest c => OAccept (mkRequest (req_method r) (req_target r) (req_version r) [] (req_body r) (req_trailers r)) rest c
  | o => o
  end.

Theorem backend_not_parser :
  (forall x o, be_of (drop_fields (spec lenient)) x = Some o -> be_spec lenient x = Some o) /\
  ~ SemanticCloseCoverage (drop_fields (spec lenient)) lenient.
Proof.
  split.
  - intros x o H. unfold be_of, drop_fields in H. unfold be_spec.
    destruct (spec lenient x); try discriminate. exact H.
  - intros S. destruct (spec lenient (probe_at 0)) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
    assert (Ef : req_fields r <> []) by (vm_compute in E; injection E as <- _ _; discriminate).
    assert (D : drop_fields (spec lenient) (probe_at 0) =
                OAccept (mkRequest (req_method r) (req_target r) (req_version r) [] (req_body r) (req_trailers r)) rest c)
      by (unfold drop_fields; rewrite E; reflexivity).
    destruct (S _ _ _ _ D) as (r' & c' & E' & (_ & _ & _ & F & _) & _). rewrite E in E'.
    injection E' as <- _. cbn [req_fields] in F. destruct (req_fields r) eqn:Er; [exact (Ef eq_refl)|]. inversion F.
Qed.

(** ** BJ09: an instance from module evidence *)

Definition exec_head (p : Profile) : HeadMod := fun x =>
  match head_loop p (S (length x)) x with
  | Ok (rl, fs) x1 => Some (rl, fs, x1, p)
  | _ => None
  end.

Definition exec_body (p : Profile) : BodyMod := fun m minor fs x1 =>
  match req_body_exec p (S (length x1)) m minor fs x1 with
  | Ok (b, tr, f) x' => Some (b, tr, x', f, p)
  | _ => None
  end.

Definition fallback_head (h1 h2 : HeadMod) : HeadMod := fun x =>
  match h1 x with Some o => Some o | None => h2 x end.

Lemma exec_head_sound p : HeadSound (exec_head p).
Proof.
  intros x rl fs x1 d H. unfold exec_head in H.
  destruct (head_loop p (S (length x)) x) as [[rl0 fs0] x0| | |] eqn:E; try discriminate.
  injection H as <- <- <- <-. exact (head_loop_sound p _ _ _ _ _ E).
Qed.

Lemma exec_body_sound p : BodySound (exec_body p).
Proof.
  intros m minor fs x1 b tr x' f d H. unfold exec_body in H.
  destruct (req_body_exec p (S (length x1)) m minor fs x1) as [[[b0 tr0] f0] x0| | |] eqn:E; try discriminate.
  injection H as <- <- <- <- <-. exact (req_body_exec_sound p _ _ _ _ _ _ _ _ _ E).
Qed.

Lemma fallback_sound h1 h2 : HeadSound h1 -> HeadSound h2 -> HeadSound (fallback_head h1 h2).
Proof.
  intros H1 H2 x rl fs x1 d H. unfold fallback_head in H. destruct (h1 x) eqn:E.
  - injection H as ->. exact (H1 _ _ _ _ _ E).
  - exact (H2 _ _ _ _ _ H).
Qed.

Lemma exec_head_bound p b : (forall i, i < 24 -> fld i p = true -> fld i b = true) -> HeadBound (exec_head p) b.
Proof.
  intros L x rl fs x1 d H. unfold exec_head in H.
  destruct (head_loop p (S (length x)) x) as [[rl0 fs0] x0| | |]; try discriminate.
  injection H as _ _ _ <-. exact L.
Qed.

Lemma exec_body_bound p b : (forall i, i < 24 -> fld i p = true -> fld i b = true) -> BodyBound (exec_body p) b.
Proof.
  intros L m minor fs x1 o d H. unfold exec_body in H.
  destruct (req_body_exec p (S (length x1)) m minor fs x1) as [[[b0 tr0] f0] x0| | |]; try discriminate.
  injection H as _ <-. exact L.
Qed.

Lemma fallback_bound h1 h2 b : HeadBound h1 b -> HeadBound h2 b -> HeadBound (fallback_head h1 h2) b.
Proof.
  intros B1 B2 x rl fs x1 d H. unfold fallback_head in H. destruct (h1 x) eqn:E.
  - injection H as ->. exact (B1 _ _ _ _ _ E).
  - exact (B2 _ _ _ _ _ H).
Qed.

Lemma strict_below i b : fld i strict = true -> fld i b = true.
Proof. intros H. do 24 (destruct i as [|i]; [discriminate H|]). discriminate H. Qed.

(** Try the strict head first, fall back to HAProxy's choices; strict body
    and checks. *)
Definition hybrid : ModImpl := mkMod (fallback_head (exec_head strict) (exec_head hap_profile)) (exec_body strict) strict.

Theorem hybrid_contract : Contract all_inputs (mod_run hybrid) hap_profile.
Proof.
  apply mod_contract.
  - apply fallback_sound; apply exec_head_sound.
  - apply exec_body_sound.
  - apply fallback_bound; apply exec_head_bound; [intros i _; apply strict_below|auto].
  - apply exec_body_bound. intros i _. apply strict_below.
  - intros i _. apply strict_below.
Qed.

Corollary hybrid_confirmed t : accept_le hap_profile t -> TraceCoverage (mod_run hybrid) t.
Proof. apply contract_confirmed, hybrid_contract. Qed.

(** ** BJ10: refinement and property preservation *)

Definition open_of (I : parser) : mreader request byte := fun x =>
  match I x with OAccept r rest _ => MAcc r rest false | OReject _ => MRej | ONeedMore => MMore end.

Theorem contract_refines I b : Contract all_inputs I b -> RefinesBy req_sim (open_of I) (open_mr b).
Proof.
  intros K x q r c E. apply contract_iff_semantic in K. unfold open_of in E.
  destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate. injection E as <- <- <-.
  destruct (K x r0 rest0 c0 Ei) as (r' & c' & E' & S & _). exists r'. unfold open_mr. rewrite E'. auto.
Qed.

Corollary contract_hop_safety {Y} I b (R : request -> Y -> Prop) fuel x (s : list Y) :
  Contract all_inputs I b -> prefix_by R (mstream (open_mr b) fuel x) s ->
  prefix_by (fun a y => exists c, req_sim a c /\ R c y) (mstream (open_of I) fuel x) s.
Proof. intros K. apply safety_preservation, contract_refines, K. Qed.

Corollary contract_trace_inv I b s :
  Contract all_inputs I b -> Reach byte qwrite request qw_bytes qw_ok (mr_of I) s ->
  Inv byte qwrite (bytes * bytes * bytes) request qw_bytes qw_view
      (fun a v => exists c, req_sim a c /\ mtb c = v) qw_ok s.
Proof. intros K. apply (trace_covered_safe I b s), contract_iff_trace, K. Qed.
