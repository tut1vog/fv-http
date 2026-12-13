(** * Completeness of the profile layer, and RFC-level framing ambiguity.

    Scope.  Every statement here is about the fragment of RFC 9112 that is
    formalized today (request direction, one connection, no proxy; see the
    known approximations in [docs/traceability.md]).  Extending the scope
    adds decision points to [Catalogue.Point]; the results below are stated
    per profile or per point, so an extension adds obligations for the new
    points instead of invalidating these proofs.

    Three results:

    - [allowed_accept_iff]: on the accept branch, [Allowed] is exactly the
      union of the profiles' relations.  This is the completeness direction
      of [spec_sound]; it is what licenses reading a counterexample found
      over profiles as a statement about the RFC.
    - [req_unique]: for one input, no two profiles accept with different
      message boundaries, or with requests that differ other than in the
      length of SP runs inside field values.  So inside the formalized fragment the RFC leaves
      no framing ambiguity at all: every cross-profile divergence is
      accept-versus-reject, never a different split.
    - [allowed_reject_not_complete]: on the reject branch the union is
      *strictly* smaller than [Allowed], with a concrete counterexample.
      [Allowed] is deliberately loose there (any 4xx/5xx status, and no
      liveness requirement: approximations 7 and 8 of
      [docs/traceability.md]), so the equality holds on accepts only. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Prefix Main Catalogue.
Import ListNotations.

(** ** Accept branch: [Allowed] is the union of the profiles *)

Theorem allowed_accept_iff x r rest close :
  Allowed x (OAccept r rest close) <->
  exists p, RfcProfile p /\ ws_colon p = false /\ Req p x r rest close.
Proof.
  split.
  - intros H. exists lenient_req. split; [apply every_profile_rfc|split; [reflexivity|exact H]].
  - intros [p [_ [Hw H]]]. apply (Req_mono p lenient_req (profile_le_lenient_req p Hw) _ _ _ _ H).
Qed.

(** [ws_colon] is a response-only choice: RFC 9112 §5.1 requires a server
    to reject whitespace before a request field's colon.

    The witness above is [lenient_req], so the equivalence alone says little.
    Its content is that [Allowed] introduces no leniency that no profile
    has: together with [Mono.Req_mono] (every profile is below [lenient])
    and [Main.spec_sound], the accept branch of the RFC relation and the
    profile layer describe the same set of parses. *)

(** ** No RFC-level framing ambiguity in the formalized fragment *)

(** For a fixed input, every profile that accepts produces the same request
    and leaves the same remainder.  The request is the same up to the
    length of SP runs in field values: a recipient that unfolds obs-fold
    chooses how many SP replace it (RFC 9112 §5.2), and nothing the
    semantics reads from a value depends on that choice ([SpRun]).  Only the
    close flag may differ otherwise, and closing is always permitted
    (RFC 9112 §9.6). *)
Theorem req_unique p q x r1 rest1 c1 r2 rest2 c2 :
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.
Proof.
  intros H1 H2.
  apply (Req_mono p lenient (profile_le_lenient p)) in H1.
  apply (Req_mono q lenient (profile_le_lenient q)) in H2.
  destruct (spec_complete lenient _ _ _ _ H1) as (r1' & c1' & E1 & S1).
  destruct (spec_complete lenient _ _ _ _ H2) as (r2' & c2' & E2 & S2).
  rewrite E1 in E2. inversion E2; subst. split; [|reflexivity].
  exact (req_sim_trans _ _ _ S1 (req_sim_sym _ _ S2)).
Qed.

(** Hence two RFC profiles never disagree about a boundary: on any input,
    either they agree on the request (up to SP runs) and on the remainder,
    or at least one of them does not accept at all.  A framing divergence
    between two receivers in this fragment therefore requires a deviation;
    it cannot be obtained from RFC-permitted choices alone. *)
Corollary no_rfc_framing_ambiguity p q x :
  RfcProfile p -> RfcProfile q ->
  forall r1 rest1 c1 r2 rest2 c2,
    Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.
Proof. intros _ _. apply req_unique. Qed.

(** ** Reject branch: the union is strictly smaller than [Allowed] *)

(** A line that ends in a bare LF is not a line under [strict], and no
    extension can repair it, because the first LF is already in place. *)
Lemma next_line_strict_lf y : pline strict PStart (LF :: y) = LBad.
Proof. reflexivity. Qed.

Lemma no_strict_after_lf y : ~ exists r rest close, Req strict (LF :: y) r rest close.
Proof.
  intros [r [rest [close H]]]. inversion H as [? ? ? ? ? ? ? ? ? ? ? ? Hh]; subst.
  inversion Hh as [? ? ? ? ? _ E|? ? ? ? ? ? E]; subst;
    rewrite next_line_strict_lf in E; discriminate.
Qed.

(** [Allowed] permits any 4xx/5xx status on a rejection; the executable
    layer only ever answers 400, 501 or 505 (approximation 8).  So 403 is
    an allowed outcome that no profile produces. *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 403) /\
  ~ exists p, RfcProfile p /\ spec p [LF] = OReject 403.
Proof.
  split.
  - left. split; [lia|split].
    + intros [y [r [rest [close H]]]].
      apply (no_strict_after_lf y). exists r, rest, close. exact H.
    + intros (m & t & minor & fs & x1 & Hh & _).
      inversion Hh as [? ? ? ? ? _ E|? ? ? ? ? ? E]; subst;
        rewrite next_line_strict_lf in E; discriminate.
  - intros [p [_ E]]. unfold spec in E.
    destruct (exec_fuel p (S (length [LF])) [LF]) as [[r close] rest|s| |] eqn:Ee;
      try discriminate E.
    inversion E; subst.
    destruct (exec_fuel_status p _ _ _ Ee) as [H|[H|H]]; discriminate.
Qed.

(** The need-more branch is loose in the same way: [Allowed] permits
    [ONeedMore] whenever no strictly well-formed request is complete, with
    no liveness requirement (approximation 7), while a profile that does
    not recognize a bare LF rejects at once.  The extracted parser shows
    this on "GET / HTTP/1.1\nHost: a\n\n": of the 4096 profiles, the 1024
    that recognize a bare LF both in the start-line and in the field
    section accept, the other 3072 reject with 400, and none waits, yet
    [Allowed] permits waiting.
    That statement needs [spec] to be run, which does not fit in a Rocq
    computation here, so it is recorded as evidence from the extracted
    layer rather than proved; see [docs/differential.md]. *)

(** ** Rejections the RFC permits on strictly well-formed requests *)

(** "GET / HTTP/1.1", "Host: :80", "": strictly well-formed, yet the target
    URI would have an empty host, which RFC 9110 §4.2.1 requires a
    recipient to reject. *)
Definition bytes_of_nats (s : list nat) : bytes :=
  map (fun n => match Byte.of_nat n with Some b => b | None => x30 end) s.

Definition w_empty_host : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
            72;111;115;116;58;32;58;56;48;13;10;13;10].

Theorem empty_host_reject_allowed :
  (exists r rest c, spec strict w_empty_host = OAccept r rest c) /\
  Allowed w_empty_host (OReject 400).
Proof.
  split.
  - destruct (spec strict w_empty_host) as [r rest c| |] eqn:E.
    all: try (exfalso; vm_compute in E; discriminate E).
    eauto.
  - right. right. right. left. split; [reflexivity|].
    destruct (spec lenient_req w_empty_host) as [r rest c| |] eqn:E.
    all: try (exfalso; vm_compute in E; discriminate E).
    exists r, rest, c. split; [exact (spec_accept _ _ _ _ _ E)|].
    pose proof E as E0. vm_compute in E0. injection E0 as <- _ _. vm_compute. reflexivity.
Qed.
