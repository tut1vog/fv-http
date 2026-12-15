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
    apart from deviations: a limit only makes the receiver reject more and
    never moves a boundary.  It is not inside [Allowed], whose reject
    branch requires that no extension of the input is a strict request;
    it is a separate, explicit implementation choice. *)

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
  size_limit : option nat;
    (** Implementation limit, not a deviation: the largest chunk size.
        A limit on the number of digits (Tomcat gap G2) is the limit
        [Schema.LChunkSizeDigits], not a deviation. *)
  ext_to_lf : bool;
    (** ChunkLine (curl C1): after the hex digits, everything up to LF is
        skipped: the line may end in LF alone and may hold bare CR.  The
        RFC requires [chunk_ext] and CRLF. *)
  data_crs : bool
    (** ChunkData (curl C2): the data ends in any run of CR (none
        included) and then LF, instead of CRLF. *)
}.

Definition rfc_dev : ChunkDev := mkChunkDev false false None false false.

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
    line false (bare_cr_chunk p) x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> chunk_ext_ok dv ext ->
    Trailers dv p x1 x' ->
    XChunked dv p x [] x'
| XC_chunk x x1 hs ext d x2 data x' :
    line false (bare_cr_chunk p) x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> chunk_ext_ok dv ext ->
    0 < hex_value hs -> within dv (hex_value hs) -> length d = hex_value hs ->
    x1 = d ++ CR :: LF :: x2 ->
    XChunked dv p x2 data x' ->
    XChunked dv p x (d ++ data) x'.

(** The chunk-line reader with [ext_to_lf]: the line runs to LF, CRs
    included. *)
Definition lf_line (x : bytes) : line_result :=
  match split_lf x with None => LMore | Some (raw, x') => LOk raw x' end.

Definition cline (dv : ChunkDev) (p : Profile) (x : bytes) : line_result :=
  if ext_to_lf dv then lf_line x else line false (bare_cr_chunk p) x.

(** With [ext_to_lf], what follows the digits does not start with a
    digit, so the split between size and the rest is unique. *)
Definition chunk_ext_x (dv : ChunkDev) (ext : bytes) : Prop :=
  if ext_to_lf dv then (match ext with b :: _ => is_hexdig b = false | [] => True end)
  else chunk_ext_ok dv ext.

Definition data_end_ok (dv : ChunkDev) (crs : bytes) : Prop :=
  Forall (fun c => c = CR) crs /\ (data_crs dv = false -> crs = [CR]).

(** [XChunked] with the two line-level deviations of curl.  Kept apart
    from [XChunked] so that results about the other deviations are not
    touched: with neither switch on, [XChunkedL] is [XChunked]
    ([xchunkedl_off]). *)
Inductive XChunkedL (dv : ChunkDev) (p : Profile) : bytes -> bytes -> bytes -> Prop :=
| XL_last x x1 zs ext x' :
    cline dv p x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> chunk_ext_x dv ext ->
    Trailers dv p x1 x' ->
    XChunkedL dv p x [] x'
| XL_chunk x x1 hs ext d crs x2 data x' :
    cline dv p x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> chunk_ext_x dv ext ->
    0 < hex_value hs -> within dv (hex_value hs) -> length d = hex_value hs ->
    data_end_ok dv crs ->
    x1 = d ++ crs ++ LF :: x2 ->
    XChunkedL dv p x2 data x' ->
    XChunkedL dv p x (d ++ data) x'.

Lemma cline_off dv p x : ext_to_lf dv = false -> cline dv p x = line false (bare_cr_chunk p) x.
Proof. intros H. unfold cline. now rewrite H. Qed.

Lemma chunk_ext_x_off dv ext : ext_to_lf dv = false -> chunk_ext_x dv ext = chunk_ext_ok dv ext.
Proof. intros H. unfold chunk_ext_x. now rewrite H. Qed.

Theorem xchunkedl_off dv p x d x' :
  ext_to_lf dv = false -> data_crs dv = false ->
  XChunkedL dv p x d x' <-> XChunked dv p x d x'.
Proof.
  intros Hl Hc. split.
  - induction 1 as [x x1 zs ext x' E Hz He Ht|x x1 hs ext d crs x2 data x' E Hh He Hp Hw Hl' [_ Hcr] -> _ IH].
    + rewrite (cline_off _ _ _ Hl) in E. rewrite (chunk_ext_x_off _ _ Hl) in He.
      eapply XC_last; eauto.
    + rewrite (cline_off _ _ _ Hl) in E. rewrite (chunk_ext_x_off _ _ Hl) in He.
      rewrite (Hcr Hc) in E. eapply XC_chunk; eauto. reflexivity.
  - induction 1 as [x x1 zs ext x' E Hz He Ht|x x1 hs ext d x2 data x' E Hh He Hp Hw Hl' -> _ IH].
    + eapply XL_last; eauto.
      * rewrite (cline_off _ _ _ Hl). exact E.
      * rewrite (chunk_ext_x_off _ _ Hl). exact He.
    + eapply (XL_chunk dv p x _ hs ext d [CR]); eauto.
      * rewrite (cline_off _ _ _ Hl). exact E.
      * rewrite (chunk_ext_x_off _ _ Hl). exact He.
      * split; [repeat constructor|reflexivity].
Qed.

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

(** ** Field lines

    The decision point for a field section ([FieldSec] at a position):
    which field lines count, what a value may contain, how a line may
    end, and what is trimmed from a value.  [XFields dv p pos] reads a
    field section without obs-fold and without whitespace-preceded lines;
    with no deviation selected it is [Spec.Fields] for every profile that
    does not use those two choices ([xfields_rfc_iff]). *)

(** A byte that can appear in a field name at all: not a CTL, SP or DEL,
    and not ":". *)
Definition ctl_or_sp (b : byte) : bool := (bnat b <=? 32) || (bnat b =? 127).
Definition name_byte (b : byte) : bool := negb (ctl_or_sp b) && negb (byte_eqb b COLON).

(** "-", DIGIT, ALPHA: the bytes nginx's lowcase table maps to non-zero. *)
Definition alnum_dash (b : byte) : bool :=
  let n := bnat b in
  (n =? 45) || ((48 <=? n) && (n <=? 57)) || ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)).

(** SP-only trimming. *)
Fixpoint ltrim_sp (u : bytes) : bytes :=
  match u with
  | b :: u' => if byte_eqb b SP then ltrim_sp u' else u
  | [] => []
  end.
Definition sp_trim (u : bytes) : bytes := rev (ltrim_sp (rev (ltrim_sp u))).

(** A line ending in one or more CR before LF. *)
Fixpoint drop_crs (u : bytes) : bytes :=
  match u with
  | b :: u' => if byte_eqb b CR then drop_crs u' else u
  | [] => []
  end.

Definition next_line_crs (blf : bool) (x : bytes) : line_result :=
  match split_lf x with
  | None => LMore
  | Some (raw, x') =>
      match strip_cr raw with
      | Some c => LOk (rev (drop_crs (rev c))) x'
      | None => if blf then LOk raw x' else LBad
      end
  end.

Record HeaderDev := mkHeaderDev {
  ignore_bad_names : bool;
    (** A line whose name has bytes outside "-", DIGIT, ALPHA (but no CTL,
        SP, DEL or ":") is dropped instead of rejected.  For names that are
        tokens this is the RFC's "ignore unrecognized fields"; for other
        names the RFC requires a token, so the line is invalid. *)
  cr_run : bool;
    (** A field line may end in CR CR ... LF. *)
  trim_sp_only : bool;
    (** Only SP is trimmed around a value, so a leading or trailing HTAB
        stays in it; the RFC trims OWS (SP and HTAB). *)
  keep_bad_names : bool;
    (** curl C6: a line whose name is not a token (but has no CTL, SP,
        DEL or ":") is kept as a field; the RFC requires a token. *)
  strip_lone_cr : bool;
    (** Envoy D3: a CR inside a value that is not part of CRLF is
        removed and the rest of the line stays in the value; the RFC
        treats the line as invalid or replaces the CR by SP. *)
  fold_keeps_ws : bool
    (** Envoy D4: an obs-fold continuation line is appended to the value
        as received, leading SP/HTAB included; the RFC replaces
        OWS CRLF RWS by SP. *)
}.
(** A value holding CTL octets other than NUL is not a deviation: RFC 9110
    §5.5 lets a recipient retain them ([ctl_ok]). *)

Definition rfc_hdev : HeaderDev := mkHeaderDev false false false false false false.

(** With [cr_run], the line is read by [next_line_crs]; the bare-CR choice
    of the profile then plays no part (the deviation is only used for a
    receiver that rejects bare CR). *)
Definition xline (dv : HeaderDev) (p : Profile) (pos : Pos) (x : bytes) : line_result :=
  if cr_run dv then next_line_crs (bare_lf p pos) x else pline p pos x.

Definition name_ok (dv : HeaderDev) (n : bytes) : Prop :=
  if ignore_bad_names dv || keep_bad_names dv then n <> [] /\ Forall (fun b => name_byte b = true) n
  else matches field_name n.

Definition name_kept (dv : HeaderDev) (n : bytes) : bool :=
  if keep_bad_names dv then true
  else if ignore_bad_names dv then forallb alnum_dash n else true.

Definition value_ok (p : Profile) (pos : Pos) (r : bytes) : Prop :=
  matches (frule p pos) (fvalue p pos r).

Definition vtrim (dv : HeaderDev) (p : Profile) (pos : Pos) (r : bytes) : bytes :=
  if trim_sp_only dv then sp_trim (fvalue p pos r) else trim (fvalue p pos r).

(** The value as the deviations [strip_lone_cr] see it. *)
Definition vraw (dv : HeaderDev) (r : bytes) : bytes :=
  if strip_lone_cr dv then filter (fun b => negb (byte_eqb b CR)) r else r.

(** Continuation lines appended as received ([fold_keeps_ws]). *)
Inductive Folds (dv : HeaderDev) (p : Profile) (pos : Pos) : bytes -> bytes -> bytes -> bytes -> Prop :=
| FO_none x r : Folds dv p pos x r r x
| FO_more x x1 b c r r' x' :
    fold_keeps_ws dv = true -> xline dv p pos x = LOk (b :: c) x1 -> is_sp_htab b = true ->
    Folds dv p pos x1 (r ++ b :: c) r' x' -> Folds dv p pos x r r' x'.

Definition xdev (dv : HeaderDev) : bool := strip_lone_cr dv || fold_keeps_ws dv.

Inductive XFields (dv : HeaderDev) (p : Profile) (pos : Pos) : bytes -> list field -> bytes -> Prop :=
| XF_end x x' :
    pline p pos x = LOk [] x' -> XFields dv p pos x [] x'
| XF_line x x1 n r fs x' :
    xline dv p pos x = LOk (n ++ COLON :: r) x1 ->
    name_ok dv n -> value_ok p pos r -> XFields dv p pos x1 fs x' ->
    XFields dv p pos x ((if name_kept dv n then [(n, vtrim dv p pos r)] else []) ++ fs) x'
| XF_xline x x1 x2 n r r' fs x' :
    (* Envoy D3, D4: only when one of those switches is on *)
    xdev dv = true ->
    xline dv p pos x = LOk (n ++ COLON :: r) x1 -> Folds dv p pos x1 r r' x2 ->
    name_ok dv n -> value_ok p pos (vraw dv r') -> XFields dv p pos x2 fs x' ->
    XFields dv p pos x ((if name_kept dv n then [(n, vtrim dv p pos (vraw dv r'))] else []) ++ fs) x'.

Lemma fields_xfields p pos cur first x fs x' :
  unfold_obs_fold p pos = false -> consume_ws_lines p = false -> ws_colon_at p pos = false ->
  Fields p pos cur first x fs x' ->
  exists o fs', flush p pos cur = Some o /\ fs = o ++ fs' /\ XFields rfc_hdev p pos x fs' x'.
Proof.
  intros Hu Hc Hw.
  induction 1 as [cur first x x' o E Hfl | cur first x x1 n r o fs x' E Hn Hfl _ IH
                 | cur first x x1 n w r o fs x' Hwc _ _ _ _ _ _ _
                 | x x1 b c fs x' Hws _ _ _ _ | first x x1 n r b c k fs x' Hob _ _ _ _].
  - exists o, []. split; [exact Hfl|split; [rewrite app_nil_r; reflexivity|apply XF_end; exact E]].
  - destruct IH as (o2 & fs2 & Hfl2 & -> & HX). simpl in Hfl2.
    destruct (matchb (frule p pos) (fvalue p pos r)) eqn:M; [|discriminate]. injection Hfl2 as <-.
    exists o, ([(n, trim (fvalue p pos r))] ++ fs2). split; [exact Hfl|split; [reflexivity|]].
    apply (XF_line rfc_hdev p pos x x1 n r fs2 x'); [exact E|exact Hn|apply matchb_spec; exact M|exact HX].
  - congruence.
  - congruence.
  - congruence.
Qed.

Lemma xfields_fields p pos x fs x' : XFields rfc_hdev p pos x fs x' ->
  forall cur first o, flush p pos cur = Some o -> Fields p pos cur first x (o ++ fs) x'.
Proof.
  induction 1 as [x x' E | x x1 n r fs x' E Hn Hv _ IH | x x1 x2 n r r' fs x' Hx _ _ _ _ _ _];
    intros cur first o Hfl.
  - rewrite app_nil_r. eapply F_end; eauto.
  - eapply F_field; [exact E|exact Hn|exact Hfl|]. apply IH.
    simpl. unfold value_ok in Hv. apply matchb_spec in Hv. rewrite Hv. reflexivity.
  - discriminate Hx.
Qed.

Theorem xfields_rfc_iff p pos x fs x' :
  unfold_obs_fold p pos = false -> consume_ws_lines p = false -> ws_colon_at p pos = false ->
  XFields rfc_hdev p pos x fs x' <-> Fields p pos None true x fs x'.
Proof.
  intros Hu Hc Hw. split.
  - intros H. exact (xfields_fields _ _ _ _ _ H None true [] eq_refl).
  - intros H. destruct (fields_xfields _ _ _ _ _ _ _ Hu Hc Hw H) as (o & fs' & Hfl & -> & HX).
    simpl in Hfl. injection Hfl as <-. exact HX.
Qed.
