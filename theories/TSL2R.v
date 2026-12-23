(** * TD-L2-R1: the v0.6 mechanism and the SD 1.0 property

    TD-Σ v0.6 ([TSL2]) derives what the back end {e reads}: on the bytes
    that nginx forwards for the payload, a back end with body deviation
    [d] reads two requests exactly when [d] skips the content of this one
    method and target ([TSL2.cl0_iff_skip]).  That is an observation, not
    the safety property.  This file registers the separate step to SD 1.0
    on the TS-Σ member [MDEV]:

    - [skip_sd]: every deviation that skips the content of this request
      makes the system (nginx front, that back end, strict) fail SD;
    - [sd_contrast]: with the RFC back end the same front satisfies SD.

    The step goes one way only.  Not skipping this one request does not
    make a deviation safe: SD quantifies over every front write, and a
    deviation may differ elsewhere.  No new axioms. *)

From Stdlib Require Import List.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Spec.
From FvHttp Require ReqFwd Refine BodyDev Pair Exec ProfileEquiv TSL2 TSCand.
Import ListNotations.
Open Scope string_scope.

Theorem skip_sd d :
  BodyDev.bd_skip d (Pair.s2b "POST") (Pair.s2b "/x") = true ->
  ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (Pair.ngx_front, d, strict)).
Proof.
  intros S H. destruct TSL2.kw_front as [Fw _].
  destruct (H 3 [TSL2.kw] (Forall_cons _ Fw (Forall_nil _))) as (k & _ & K).
  cbn [TSCand.sys TSCand.SD TSCand.SD_pair fst snd] in K. unfold Refine.observed in K.
  rewrite TSL2.cl0_iff_skip, S in K. unfold TSL2.two in K.
  destruct k as [|[|k]]; cbn in K; discriminate.
Qed.

Lemma xspec_rfc q x : BodyDev.be_xspec BodyDev.rfc_bdev q x = ReqFwd.be_spec q x.
Proof. unfold BodyDev.be_xspec, ReqFwd.be_spec. destruct (Exec.spec q x); reflexivity. Qed.

Theorem sd_contrast d :
  BodyDev.bd_skip d (Pair.s2b "POST") (Pair.s2b "/x") = true ->
  TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (Pair.ngx_front, BodyDev.rfc_bdev, strict)) /\
  ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (Pair.ngx_front, d, strict)).
Proof.
  intros S. split; [|exact (skip_sd d S)].
  cbn [TSCand.sys TSCand.SD TSCand.SD_pair fst snd].
  apply (ProfileEquiv.pointwise_nosmuggle _ (ReqFwd.be_spec strict)); [intros x; symmetry; apply xspec_rfc|].
  intros fuel ws H. apply (TSCand.rfc_backend_safe strict). exact (Forall_impl _ Pair.ngx_front_ok H).
Qed.
