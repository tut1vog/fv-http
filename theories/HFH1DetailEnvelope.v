(** RFC 9112 §§2.1, 3.1, 5, 10 and Appendix A. The octet grammar
    admits any body. A distinct delimiter check is required in §6.3. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext
  HFOctets HFDecode HFH1CoverageSyntax HFH1Detail.
Import ListNotations.

Inductive direction := RequestMessage | ResponseMessage.
Inductive start : direction -> (nat * nat) -> bytes -> Prop :=
| Ask m t v : matches method_r m -> matches request_target t -> matches HTTP_version v ->
    start RequestMessage (version_of v) (m ++ SP :: t ++ SP :: v)
| Answer v s r : matches HTTP_version v -> matches status_code s -> matches reason_phrase r ->
    start ResponseMessage (version_of v) (StatusWire v s r).

Definition same_method (m m' : bytes) := m = m'.
Definition same_field (n n' : bytes) := lower n = lower n'.
Definition line_of (f : field) raw :=
  exists v, matches field_name (fst f) /\ matches field_line_rest v /\
    snd f = trim v /\ raw = fst f ++ COLON :: v ++ [CR;LF].
Definition message d v fields body wire :=
  exists first lines, start d v first /\ Forall2 line_of fields lines /\
    wire = first ++ [CR;LF] ++ concat lines ++ [CR;LF] ++ body.
Theorem limits_body d v fs data wire :
  message d v fs data wire -> exists prefix, wire = prefix ++ [CR;LF] ++ data.
Proof.
  intros (first & lines & _ & _ & ->). exists (first ++ [CR;LF] ++ concat lines).
  now rewrite <- !app_assoc.
Qed.
Example case_distinction :
  ~ same_method [x47;x45;x54] [x67;x65;x74] /\ same_field [x41] [x61].
Proof. split; [discriminate|reflexivity]. Qed.

(** For message/http only. [a] and [b] exclude whitespace belonging
    to obs-fold. Embedded field values are validated after replacement. *)
Inductive unfold_value : bytes -> bytes -> Prop :=
| Single v : Clean v -> unfold_value v v
| Fold a before after raw decoded k :
    Clean a -> rtrim a = a -> ltrim raw = raw -> matches OWS before -> matches RWS after ->
    unfold_value raw decoded ->
    unfold_value (a ++ before ++ [CR;LF] ++ after ++ raw)
      (a ++ repeat SP (S k) ++ decoded).
Definition embedded f raw plain :=
  exists source target, unfold_value source target /\
    raw = fst f ++ COLON :: source ++ [CR;LF] /\
    plain = fst f ++ COLON :: target ++ [CR;LF] /\
    line_of f plain.
Definition unfold_message d v raw plain :=
  exists first pairs body,
    start d v first /\
    Forall (fun pair => exists f, embedded f (fst pair) (snd pair)) pairs /\
    raw = first ++ [CR;LF] ++ concat (map fst pairs) ++ [CR;LF] ++ body /\
    plain = first ++ [CR;LF] ++ concat (map snd pairs) ++ [CR;LF] ++ body.
Theorem unfolded_clean raw plain : unfold_value raw plain -> Clean plain.
Proof.
  intros U. induction U; auto. unfold Clean in *. rewrite !in_app_iff.
  assert (R : forall c, In c (repeat SP (S k)) -> c = SP) by
    (intros c I; now apply repeat_spec in I).
  intuition; specialize (R _ ltac:(eassumption)); discriminate.
Qed.

(** Only an actual chunked trailer is another place where field-line
    unfolding is allowed. The chunk-data remains opaque, even for text. *)
Definition folded_trailers raw plain :=
  exists wire data z ext pairs,
    Chunks wire data /\ matches zeros z /\ matches chunk_ext ext /\
    Forall (fun pair => exists f, embedded f (fst pair) (snd pair)) pairs /\
    raw = wire ++ z ++ ext ++ [CR;LF] ++ concat (map fst pairs) ++ [CR;LF] /\
    plain = wire ++ z ++ ext ++ [CR;LF] ++ concat (map snd pairs) ++ [CR;LF].
Definition body_kind_at p rp d method hd k :=
  match d with
  | RequestMessage => exists target version fs,
      Head p hd (method,target,version) fs [] /\ request_kind fs = k
  | ResponseMessage => exists version code reason fs,
      RHead rp hd version code reason fs [] /\ rsp_kind method code fs = k
  end.
Definition consume_tail p rp d method interim plain :=
  exists hd raw body k, body_kind_at p rp d method hd k /\
    interim = hd ++ raw /\ plain = hd ++ body /\
    match k with KChunks => folded_trailers raw body | _ => raw = body end.
Theorem opaque_tail p rp d method hd raw body k :
  body_kind_at p rp d method hd k -> k <> KChunks ->
  (match k with KChunks => folded_trailers raw body | _ => raw = body end) ->
  raw = body.
Proof. destruct k; intuition. Qed.

Record item := Item {
  side : direction;
  version : nat * nat;
  octets : bytes
}.

(** The request method is necessary side information to delimit certain
    responses. EOF is available only for the final message. *)
Definition delimited p rp (method : bytes) (final : bool) i :=
  match side i with
  | RequestMessage =>
      exists q close, RequestOctets p (octets i) q close /\ req_version q = version i /\ req_method q = method
  | ResponseMessage =>
      exists r, rsp_version r = version i /\
        ((exists c, RspOctets rp method (octets i) r c) \/
         (final = true /\ ByClose rp method (octets i) r))
  end.
Fixpoint sequence p rp (methods : list bytes) (items : list item) :=
  match methods, items with
  | [], [] => True
  | m :: ms, i :: rest =>
    delimited p rp m (match rest with [] => true | _ => false end) i /\
    sequence p rp ms rest
  | _, _ => False
  end.

Record parameters := Parameters {
  declared_version : option (nat * nat);
  msgtype : option direction
}.
Definition parameters_fit params first rest :=
  (forall d, msgtype params = Some d -> d = side first) /\
  (forall v, declared_version params = Some v ->
    forall i, In i (first :: rest) -> version i = v).
Inductive encoding := SevenBit | EightBit | Binary.
Definition message_http p rp params method (mime_ok : encoding -> bytes -> Prop) enc input :=
  exists i, parameters_fit params i [] /\ mime_ok enc input /\
    (exists interim, unfold_message (side i) (version i) input interim /\
      consume_tail p rp (side i) method interim (octets i)) /\
    delimited p rp method true i.
Definition application_http p rp params methods items input :=
  exists i rest, items = i :: rest /\ parameters_fit params i rest /\
    Forall (fun j => side j = side i) rest /\ sequence p rp methods items /\
    input = concat (map octets items).

Theorem homogeneous p rp params ms items input i j :
  application_http p rp params ms items input ->
  In i items -> In j items -> side i = side j.
Proof.
  intros (first & rest & -> & _ & All & _) I J.
  rewrite Forall_forall in All. assert (K : forall x, In x (first :: rest) -> side x = side first).
  { intros x [<-|X]; auto. }
  now rewrite (K _ I),(K _ J).
Qed.
Theorem one_method_context p rp methods items :
  sequence p rp methods items -> length methods = length items.
Proof.
  revert methods. induction items; intros [|m ms] H; cbn in *; try contradiction; auto.
  f_equal. apply IHitems. tauto.
Qed.
Theorem no_empty p rp params methods input :
  ~ application_http p rp params methods [] input.
Proof. intros (i & rest & E & _). discriminate. Qed.
Definition application_email (suitable : bytes -> bytes -> bytes -> Prop)
    (scheme : bytes) raw delivered :=
  matches token scheme /\ suitable scheme raw delivered.
