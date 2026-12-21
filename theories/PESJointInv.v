(** * PES-III-C1-B (PES78): joint state invariants and the codec contract

    P3-III-C1-B's joint invariants ([P3Joint.JointInv]) carry a relation
    between the two components' states along every reachable step of
    their composition.  For the codec, [P3Codec.SyAbs ae ad] is such an
    invariant; what it gives the ES contract, and what it does not:

    - [pes78_jinv]: the encoder contract, the decoder's soundness
      ([P3Joint.DecSound]: what it decodes is what the shared semantics
      reads, and it updates its table as the semantics does) and the two
      initial-table facts make [SyAbs] a joint invariant of
      [seq (EncP enc en0 Ok) (DecP dec d0)]; [pes78_reach]: every
      reachable pair of the composite is synchronised.
    - [pes78_jinv_contract]: the decoder contract (completeness:
      [P3Codec.DecContract]) gives the same invariant, the decoder being
      a function.
    - [pes78_not_field]: soundness alone does not give [c_sy_step]: the
      decoder that never decodes is sound, the joint invariant holds, the
      composite refines the identity ([P3Joint.codec_joint]) and the ES
      field fails.  The joint-invariant mechanism migrates the safety half
      of the codec contract (every decoded block is the block encoded,
      states stay related), not the existence half (the decoder succeeds),
      which needs the decoder's completeness ([PESCodec.pes64]).

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore P3Core P3Compose P3System P3Codec P3Joint.
From FvHttp Require Spec ESXSyncWitness PESCodec.
Import ListNotations.

Local Abbreviation field := Spec.field.
Local Abbreviation byte := Init.Byte.byte.

Section Joint.
  Context {Ex D T : Type}.
  Variables (enc : Ex -> list field -> Ex * list byte) (dec : D -> list byte -> option (D * list field)).
  Variables (en0 : Ex) (d0 : D) (Ok : list field -> Prop).
  Variables (interp : T -> list byte -> option (list field)) (upd : T -> list field -> T).
  Variables (ae : Ex -> T) (ad : D -> T) (t0 : T).

  Theorem pes78_jinv :
    EncContract enc Ok interp upd ae -> DecSound dec interp upd ad ->
    PESCodec.EncInit en0 ae t0 -> PESCodec.DecInit d0 ad t0 ->
    JointInv (EncP enc en0 Ok) (DecP dec d0) (SyAbs ae ad).
  Proof.
    intros He Hd Ie Id. split.
    - intros e d E0 D0. cbn in E0, D0. subst e d. exact (PESCodec.pes63 en0 d0 ae ad t0 Ie Id).
    - intros e d x m o e' d' S (K & Ee) Dd. cbn in Dd.
      destruct (He e x K) as (A & U). rewrite Ee in A, U. cbn in A, U.
      destruct (Hd d m o d' Dd) as (A' & U'). unfold SyAbs in *. rewrite S in A. rewrite A in A'.
      injection A' as <-. rewrite U, U', S. reflexivity.
  Qed.

  Theorem pes78_reach :
    EncContract enc Ok interp upd ae -> DecSound dec interp upd ad ->
    PESCodec.EncInit en0 ae t0 -> PESCodec.DecInit d0 ad t0 ->
    forall s, Reach (sp_st (seq (EncP enc en0 Ok) (DecP dec d0))) (list field * list field)
                (sp_init (seq (EncP enc en0 Ok) (DecP dec d0))) (Step (seq (EncP enc en0 Ok) (DecP dec d0))) s ->
      SyAbs ae ad (fst s) (snd s).
  Proof. intros He Hd Ie Id. exact (jinv_reach _ _ _ (pes78_jinv He Hd Ie Id)). Qed.

  Theorem pes78_jinv_contract :
    EncContract enc Ok interp upd ae -> DecContract dec interp upd ad ->
    PESCodec.EncInit en0 ae t0 -> PESCodec.DecInit d0 ad t0 ->
    JointInv (EncP enc en0 Ok) (DecP dec d0) (SyAbs ae ad).
  Proof.
    intros He Hd Ie Id. split.
    - intros e d E0 D0. cbn in E0, D0. subst e d. exact (PESCodec.pes63 en0 d0 ae ad t0 Ie Id).
    - intros e d x m o e' d' S (K & Ee) Dd. cbn in Dd.
      destruct (He e x K) as (A & U). rewrite Ee in A, U. cbn in A, U.
      unfold SyAbs in S. rewrite S in A. destruct (Hd d m x A) as (d'' & Dd' & U').
      rewrite Dd in Dd'. injection Dd' as <- <-. unfold SyAbs. rewrite U, U', S. reflexivity.
  Qed.
End Joint.

(** Soundness without completeness: [ESXSyncWitness]'s encoder, a decoder
    that never decodes. *)
Definition dnone (_ : option (list field)) (_ : list byte) : option (option (list field) * list field) := None.

Theorem pes78_not_field :
  EncContract ESXSyncWitness.henc (fun _ => True) hinterp hupd (fun e => e) /\
  DecSound dnone hinterp hupd (fun d => d) /\
  JointInv (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP dnone None) (SyAbs (fun e => e) (fun d => d)) /\
  Refines KStep (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP dnone None)) (IdOk (fun (_ : list field) => True)) /\
  ~ (forall e d fs, SyAbs (fun e : option (list field) => e) (fun d => d) e d ->
       exists d', dnone d (snd (ESXSyncWitness.henc e fs)) = Some (d', fs)).
Proof.
  destruct witness_components as (He & _).
  assert (Hd : DecSound dnone hinterp hupd (fun d => d)) by (intros d b f d' E; discriminate E).
  split; [exact He|]. split; [exact Hd|].
  split; [exact (pes78_jinv _ _ None None _ _ _ _ _ None He Hd eq_refl eq_refl)|].
  split; [exact (codec_joint _ _ None None _ _ _ None None _ _ He Hd eq_refl eq_refl eq_refl)|].
  intros H. destruct (H None None [] eq_refl) as (d' & E). discriminate E.
Qed.
