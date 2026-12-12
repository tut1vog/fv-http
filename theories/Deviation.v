(** * Deviations: choices outside the RFC, written as local rewrites of the
    spec at one decision point.

    This file adds the deviation layer of [docs/profile-design.md] for the
    two decision points of the chunked coding that real parsers are known
    to treat differently: the chunk line (what may follow chunk-size) and
    the trailer section.  Each point gets a small, finite vocabulary of
    deviations ([ChunkDev]); [XChunked dv p] is [Spec.Chunked p] with the
    selected deviations applied.  With no deviation selected ([rfc_dev]) it
    is exactly [Chunked p] ([xchunked_rfc_iff]), so every result about RFC
    profiles carries over unchanged.

    Implementation limits (here: the largest chunk size accepted) are kept
    apart from deviations: a limit only makes the receiver reject more,
    which [Allowed] already permits. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

(** ** Vocabulary *)

(** Bytes that may open a chunk extension in a lenient parser: ";", SP or
    HTAB (RFC 9112 §7.1.1 allows BWS before ";"). *)
Definition ext_start (b : byte) : bool := byte_eqb b x3b || byte_eqb b SP || byte_eqb b HTAB.

Record ChunkDev := mkChunkDev {
  ext_skip : bool;
    (** ChunkLine: after chunk-size, a byte from [ext_start] opens an
        extension that is skipped, unchecked, up to the CR of CRLF.  The
        RFC requires the extension to match [chunk_ext]. *)
  trailer_skip : bool;
    (** TrailerSec: each trailer line is skipped up to its CRLF without
        checking the field-line grammar, and trailers are discarded.  The
        RFC requires field lines (RFC 9112 §7.1.2). *)
  size_limit : option nat
    (** Implementation limit, not a deviation: the largest chunk size. *)
}.

Definition rfc_dev : ChunkDev := mkChunkDev false false None.

Definition within (dv : ChunkDev) (n : nat) : Prop :=
  match size_limit dv with None => True | Some l => n <= l end.

(** What may follow chunk-size on a chunk line. *)
Definition chunk_ext_ok (dv : ChunkDev) (ext : bytes) : Prop :=
  if ext_skip dv
  then ext = [] \/ exists b r, ext = b :: r /\ ext_start b = true /\ Forall (fun c => c <> CR) r
  else matches chunk_ext ext.

(** The trailer section, from the line after the last chunk up to and
    including the empty line that ends it. *)
Inductive Trailers (dv : ChunkDev) (p : Profile) : bytes -> bytes -> Prop :=
| T_rfc x tr x' :
    trailer_skip dv = false -> Fields p PTrailer None false x tr x' -> Trailers dv p x x'
| T_end x x' :
    trailer_skip dv = true -> next_line false x = LOk [] x' -> Trailers dv p x x'
| T_line x x1 b c x' :
    trailer_skip dv = true -> next_line false x = LOk (b :: c) x1 ->
    Forall (fun c0 => c0 <> CR) (b :: c) -> Trailers dv p x1 x' -> Trailers dv p x x'.

(** [Spec.Chunked] with the deviations [dv].  Bodies and remainders only:
    a receiver with [trailer_skip] keeps no trailers, and the framing
    queries compare boundaries. *)
Inductive XChunked (dv : ChunkDev) (p : Profile) : bytes -> bytes -> bytes -> Prop :=
| XC_last x x1 zs ext x' :
    next_line false x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> chunk_ext_ok dv ext ->
    Trailers dv p x1 x' ->
    XChunked dv p x [] x'
| XC_chunk x x1 hs ext d x2 data x' :
    next_line false x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> chunk_ext_ok dv ext ->
    0 < hex_value hs -> within dv (hex_value hs) -> length d = hex_value hs ->
    x1 = d ++ CR :: LF :: x2 ->
    XChunked dv p x2 data x' ->
    XChunked dv p x (d ++ data) x'.

(** ** No deviation selected: exactly the RFC *)
Theorem xchunked_rfc_iff p x d x' :
  XChunked rfc_dev p x d x' <-> exists tr, Chunked p x d tr x'.
Proof.
  split.
  - induction 1 as [x x1 zs ext x' E Hz He Ht|x x1 hs ext d x2 data x' E Hh He Hp _ Hl -> _ [tr IH]].
    + inversion Ht as [? tr ? _ HF| ? ? Hs _|? ? ? ? ? Hs _ _ _]; try discriminate.
      exists tr. eapply C_last; eauto.
    + exists tr. eapply C_chunk; eauto.
  - intros [tr H]. induction H as [x x1 zs ext tr x' E Hz He HF|x x1 hs ext d x2 data tr x' E Hh He Hp Hl -> _ IH].
    + eapply XC_last; eauto. eapply T_rfc; eauto.
    + eapply XC_chunk; eauto. exact I.
Qed.
