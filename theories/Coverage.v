(** * Layers of coverage and what each observation can carry (AB05, AB06).

    [H1Infer.Covers f q] says three things at once about an inspector [f]
    and a parser [q]: every request [q] accepts, [f] accepts; with the
    same boundary; and with the same reading.  [H1Infer.impl_accept_covered]
    carries only the first to an implementation, because the
    implementation is seen as [accepts : bytes -> bool], which has no
    boundary and no request in it.  This file separates the layers for an
    implementation seen as a full parser ([parser]: an [outcome] per
    input) and says which representation premise carries which layer.

    | layer               | definition          | carried by                                |
    |---------------------|---------------------|-------------------------------------------|
    | acceptance          | [AcceptCoverage]    | acceptance representation (`impl_accept_covered`) |
    | boundary            | [BoundaryCoverage]  | [RepresentsFull] ([impl_semantic_covered]) |
    | reading (semantic)  | [SemanticCoverage]  | [RepresentsFull] ([impl_semantic_covered]) |
    | connection trace    | [TraceCoverage]     | follows from the semantic layer ([semantic_trace]) |

    [semantic_boundary], [boundary_accept]: each layer implies the one
    below.  [acceptance_cannot_decide_semantic] (AB06): two
    implementations with exactly the acceptance of the same profile, one
    semantically covered and one not even boundary-covered: no amount of
    acceptance evidence, and no acceptance-level representation premise,
    decides the boundary or semantic layer.  [node_acceptance_gap]
    instantiates it with the Node.js profile and the most lenient RFC
    request parser. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Mono SpRun Main Candidates ObsEquiv H1Infer
  InferenceValidation.
From FvHttp Require LlhttpHeaders.
Import ListNotations.

(** An implementation seen through its full parse result. *)
Definition parser := bytes -> outcome.

Definition AcceptCoverage (I : parser) (f : Profile) : Prop :=
  forall x, acc (I x) = true -> facc f x = true.

Definition BoundaryCoverage (I : parser) (f : Profile) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> exists r' c', spec f x = OAccept r' rest c'.

Definition SemanticCoverage (I : parser) (f : Profile) : Prop :=
  forall x r rest c, I x = OAccept r rest c ->
    exists r' c', spec f x = OAccept r' rest c' /\ req_sim r r'.

(** The requests read from one connection, message after message, while
    the parser accepts. *)
Fixpoint trace (I : parser) (fuel : nat) (x : bytes) : list request :=
  match fuel with
  | 0 => []
  | S n => match I x with OAccept r rest _ => r :: trace I n rest | _ => [] end
  end.

(** The inspector reads at least as many messages, the same ones. *)
Definition TraceCoverage (I : parser) (f : Profile) : Prop :=
  forall fuel x,
    length (trace I fuel x) <= length (trace (spec f) fuel x) /\
    Forall2 req_sim (trace I fuel x) (firstn (length (trace I fuel x)) (trace (spec f) fuel x)).

(** ** The hierarchy *)

Lemma semantic_boundary I f : SemanticCoverage I f -> BoundaryCoverage I f.
Proof. intros H x r rest c E. destruct (H x r rest c E) as (r' & c' & E' & _). eauto. Qed.

Lemma boundary_accept I f : BoundaryCoverage I f -> AcceptCoverage I f.
Proof.
  intros H x. unfold acc, facc. destruct (I x) as [r rest c| |] eqn:E; try discriminate.
  intros _. destruct (H x r rest c E) as (r' & c' & ->). reflexivity.
Qed.

Theorem semantic_trace I f : SemanticCoverage I f -> TraceCoverage I f.
Proof.
  intros H fuel. induction fuel as [|n IH]; intros x; [cbn; split; [lia|constructor]|].
  cbn [trace]. destruct (I x) as [r rest c| |] eqn:E; [|cbn; split; [lia|constructor]..].
  destruct (H x r rest c E) as (r' & c' & E' & Hs). rewrite E'.
  destruct (IH rest) as [Hl Hf]. cbn [length firstn]. split; [lia|]. constructor; assumption.
Qed.

(** ** What carries each layer to an implementation *)

(** The implementation accepts only where [q] does, and then reads
    exactly what [q] reads.  This is [Refine.accept_subset] on full
    parse results. *)
Definition RepresentsFull (I : parser) (q : Profile) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> spec q x = OAccept r rest c.

Theorem impl_semantic_covered I q f : RepresentsFull I q -> Covers f q -> SemanticCoverage I f.
Proof. intros Hr Hc x r rest c E. apply (Hc x r rest c), Hr, E. Qed.

(** With inference: a black box whose acceptance on the probes was seen,
    and which is fully represented by some profile with the same
    acceptance, is semantically covered by every inspector that covers all
    candidates. *)
Theorem impl_semantic_covered_cand (I : parser) f :
  (exists q, RepresentsFull I q /\ forall x, acc (I x) = facc q x) ->
  (forall q, Cand semA Hall (E_box (fun x => acc (I x))) q -> Covers f q) ->
  SemanticCoverage I f.
Proof.
  intros (q & Hr & Ha) Hall'. apply (impl_semantic_covered I q f Hr), Hall'.
  apply (inference_sound _ _ _ semA Hall (Iacc (fun x => acc (I x))) _ q); [exact Logic.I| |].
  - intros x b Hb. unfold Iacc in Hb. unfold semA, semf. rewrite <- Ha. exact Hb.
  - apply box_observes.
Qed.

(** ** AB06: acceptance does not decide the upper layers *)

(** Keep [q]'s acceptance, move the boundary away from [f]'s. *)
Definition shifted (q f : Profile) : parser := fun x =>
  match spec q x with
  | OAccept r rest c =>
      OAccept r (match spec f x with OAccept _ rf _ => rf ++ [x41] | _ => rest end) c
  | o => o
  end.

Lemma acc_shifted q f x : acc (shifted q f x) = facc q x.
Proof. unfold shifted, facc, acc. destruct (spec q x); reflexivity. Qed.

Lemma app_x41_neq (u : bytes) : u ++ [x41] <> u.
Proof. intros H. apply (f_equal (@length byte)) in H. rewrite length_app in H. cbn in H. lia. Qed.

Lemma shifted_not_boundary q f x : facc q x = true -> ~ BoundaryCoverage (shifted q f) f.
Proof.
  unfold facc, acc. intros Hq Hb. destruct (spec q x) as [r rest c| |] eqn:E; try discriminate.
  destruct (spec f x) as [rf0 rf c0| |] eqn:Ef.
  - assert (Es : shifted q f x = OAccept r (rf ++ [x41]) c)
      by (unfold shifted; rewrite E, Ef; reflexivity).
    destruct (Hb x _ _ _ Es) as (r' & c' & Ef2). rewrite Ef in Ef2.
    injection Ef2 as _ Hr _. exact (app_x41_neq _ (eq_sym Hr)).
  - assert (Es : shifted q f x = OAccept r rest c) by (unfold shifted; rewrite E, Ef; reflexivity).
    destruct (Hb x _ _ _ Es) as (r' & c' & Ef2). rewrite Ef in Ef2. discriminate.
  - assert (Es : shifted q f x = OAccept r rest c) by (unfold shifted; rewrite E, Ef; reflexivity).
    destruct (Hb x _ _ _ Es) as (r' & c' & Ef2). rewrite Ef in Ef2. discriminate.
Qed.

Theorem acceptance_cannot_decide_semantic q f x0 :
  Covers f q -> facc q x0 = true ->
  exists I1 I2 : parser,
    (forall x, acc (I1 x) = facc q x) /\ (forall x, acc (I2 x) = facc q x) /\
    SemanticCoverage I1 f /\ ~ BoundaryCoverage I2 f.
Proof.
  intros Hc Hx. exists (spec q), (shifted q f). split; [reflexivity|split; [apply acc_shifted|split]].
  - apply (impl_semantic_covered (spec q) q f); [intros x r rest c E; exact E|exact Hc].
  - apply (shifted_not_boundary q f x0 Hx).
Qed.

(** Node.js and the most lenient RFC request parser: same acceptance
    everywhere, opposite verdicts on the boundary layer. *)
Theorem node_acceptance_gap :
  exists I1 I2 : parser,
    (forall x, acc (I1 x) = facc LlhttpHeaders.node_profile x) /\
    (forall x, acc (I2 x) = facc LlhttpHeaders.node_profile x) /\
    SemanticCoverage I1 lenient_req /\ ~ BoundaryCoverage I2 lenient_req.
Proof.
  apply (acceptance_cannot_decide_semantic _ _ (probe_at 3)).
  - apply covers_le, profile_le_lenient_req. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
