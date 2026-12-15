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
      [Allowed] keeps the limit statuses 413, 414, 431 on any input
      (approximation 8 of [docs/traceability.md]), so the equality holds on
      accepts only; any other status is tied to its RFC case
      ([reject_403_not_allowed]).  The need-more branch has a liveness
      requirement on the complete header section
      ([wait_cl_zz_not_allowed]), on dead partial lines
      ([wait_tls_not_allowed]) and on chunked content
      ([wait_chunk_zz_not_allowed]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Prefix Main Catalogue Dead.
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

(** [Allowed] restricts a rejection to the statuses the RFCs name for it
    (400; 505 for a major version other than 1; 501 for a coding sequence
    or method the server does not implement; 411, 301, 417, 408 in their
    cases; and the limit statuses 413, 414, 431, which are the server's
    choice whatever the input).  So an arbitrary 4xx such as 403 is not
    an allowed answer to a malformed request. *)
Theorem reject_403_not_allowed : ~ Allowed [LF] (OReject 403).
Proof.
  cbn [Allowed]. intros H.
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H as [H|H]
  | H : _ /\ _ |- _ => destruct H as [H _]
  end; try discriminate H.
Qed.

(** The limit statuses stay allowed on any input, and the executable
    layer only ever answers 400, 501 or 505 (approximation 8).  So the
    reject branch is still wider than the union of the profiles: 431 is
    an allowed outcome that no profile produces. *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 431) /\
  ~ exists p, RfcProfile p /\ spec p [LF] = OReject 431.
Proof.
  split.
  - cbn [Allowed]. do 9 right. reflexivity.
  - intros [p [_ E]]. unfold spec in E.
    destruct (exec_fuel p (S (length [LF])) [LF]) as [[r close] rest|s| |] eqn:Ee;
      try discriminate E.
    inversion E; subst.
    destruct (exec_fuel_status p _ _ _ Ee) as [H|[H|H]]; discriminate.
Qed.

Definition bytes_of_nats (s : list nat) : bytes :=
  map (fun n => match Byte.of_nat n with Some b => b | None => x30 end) s.

(** The need-more branch: [Allowed] permits [ONeedMore] only while no
    strictly well-formed request is complete, and, once the header section
    is in, only on a head the most lenient request profile accepts
    ([HeadEnded], [HeadValid]; validation V6).  The two inputs of the
    validation report, a complete head with "Content-Length: zz" and one
    with "Host : a", may no longer be answered by waiting.  What stays
    loose: waiting on a valid head whose body can never complete (a chunk
    line that is not hex), and waiting on a head that is valid only for
    profiles that read it with bare LF ("GET / HTTP/1.1\nHost: a\n\n":
    the extracted parser shows that no profile waits there, but [Allowed]
    still permits it; see [docs/differential.md]). *)
Definition w_cl_zz : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
                 72;111;115;116;58;32;97;13;10;
                 67;111;110;116;101;110;116;45;76;101;110;103;116;104;58;32;122;122;13;10;13;10].
Definition w_host_ws : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
                 72;111;115;116;32;58;32;97;13;10;13;10].

Lemma head_ended_cl_zz : HeadEnded w_cl_zz.
Proof.
  eapply HE_start; [vm_compute; reflexivity|].
  eapply FE_line; [vm_compute; reflexivity|].
  eapply FE_line; [vm_compute; reflexivity|].
  eapply FE_end. vm_compute. reflexivity.
Qed.

Lemma head_ended_host_ws : HeadEnded w_host_ws.
Proof.
  eapply HE_start; [vm_compute; reflexivity|].
  eapply FE_line; [vm_compute; reflexivity|].
  eapply FE_end. vm_compute. reflexivity.
Qed.

Theorem wait_cl_zz_not_allowed : ~ Allowed w_cl_zz ONeedMore.
Proof.
  intros [_ [H _]]. destruct (H head_ended_cl_zz) as (m & t & minor & fs & x1 & f & Hh & _ & _ & _ & Hf).
  destruct (head_loop_complete lenient_req _ _ _ _ Hh (S (length w_cl_zz))) as (fs' & Eh & Hs); [lia|].
  pose proof (framing_exec_complete lenient_req _ _ _ x1 _ Hf Hs) as E.
  vm_compute in Eh. inversion Eh; subst. vm_compute in E. discriminate E.
Qed.

Theorem wait_host_ws_not_allowed : ~ Allowed w_host_ws ONeedMore.
Proof.
  intros [_ [H _]]. destruct (H head_ended_host_ws) as (m & t & minor & fs & x1 & f & Hh & _).
  destruct (head_loop_complete lenient_req _ _ _ _ Hh (S (length w_host_ws))) as (fs' & Eh & _); [lia|].
  vm_compute in Eh. discriminate Eh.
Qed.

(** Dead partial lines.  The first bytes of a TLS ClientHello on a
    plaintext port: no request-line can contain 0x16, so no profile may
    wait for the end of the line, and every profile answers 400 at once. *)
Definition w_tls : bytes := bytes_of_nats [22; 3; 1; 2; 0].

Theorem wait_tls_not_allowed : ~ Allowed w_tls ONeedMore /\ forall p, spec p w_tls = OReject 400.
Proof.
  split.
  - intros (_ & _ & H & _). apply H. apply HD_here; vm_compute; reflexivity.
  - intros p. unfold spec, exec_fuel, early, exec_core. cbn [head_pre head_loop length].
    unfold pline. rewrite (line_of_split _ _ w_tls) by (vm_compute; reflexivity).
    replace (start_dead w_tls) with true by (vm_compute; reflexivity). reflexivity.
Qed.

(** Dead prefixes that no byte class can see: every octet may occur in a
    request-line, but no completion is one.  "GET /%zz" (a "%" must be
    followed by two hex digits, RFC 3986 §2.1) and "GET / HTTP/1.1x"
    (only whitespace may follow the version). *)
Definition w_pct : bytes := bytes_of_nats [71;69;84;32;47;37;122;122].
Definition w_ver : bytes := bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;120].

Ltac dead_start w :=
  split;
  [ intros (_ & _ & H & _); apply H; apply HD_here; vm_compute; reflexivity
  | intros p; unfold spec, exec_fuel, early, exec_core; cbn [head_pre head_loop length];
    unfold pline; rewrite (line_of_split _ _ w) by (vm_compute; reflexivity);
    replace (start_dead w) with true by (vm_compute; reflexivity); reflexivity ].

Theorem wait_pct_not_allowed : ~ Allowed w_pct ONeedMore /\ forall p, spec p w_pct = OReject 400.
Proof. dead_start w_pct. Qed.

Theorem wait_ver_not_allowed : ~ Allowed w_ver ONeedMore /\ forall p, spec p w_ver = OReject 400.
Proof. dead_start w_ver. Qed.

(** A chunked body whose first chunk-size line starts "zz", and one whose
    one-octet chunk is followed by "B" instead of CR: the request can
    never complete, so waiting is not allowed (it was before: the
    liveness requirement stopped at the header section). *)
Definition w_te_head : list nat :=
  [80;79;83;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
   72;111;115;116;58;32;97;13;10;
   84;114;97;110;115;102;101;114;45;69;110;99;111;100;105;110;103;58;32;
   99;104;117;110;107;101;100;13;10;13;10].
Definition w_chunk_zz : bytes := bytes_of_nats (w_te_head ++ [122;122]).
Definition w_chunk_nocr : bytes := bytes_of_nats (w_te_head ++ [49;13;10;65;66]).

Ltac body_dead_head w :=
  destruct (head_loop lenient_req 100 w) as [[[[m t] [maj minor]] fs] x1| | |] eqn:E;
    [|vm_compute in E; discriminate E..];
  pose proof (head_loop_sound _ _ _ _ _ _ E) as Hh;
  vm_compute in E; injection E as <- <- <- <- <- <-;
  eexists _, _, _, _, _; split; [exact Hh|];
  split; [vm_compute; reflexivity|]; split; [vm_compute; discriminate|].

Theorem wait_chunk_zz_not_allowed :
  ~ Allowed w_chunk_zz ONeedMore /\ spec strict w_chunk_zz = OReject 400.
Proof.
  split; [|vm_compute; reflexivity].
  intros (_ & _ & _ & H & _). apply H. body_dead_head w_chunk_zz.
  apply CD_line; vm_compute; reflexivity.
Qed.

Theorem wait_chunk_nocr_not_allowed :
  ~ Allowed w_chunk_nocr ONeedMore /\ spec strict w_chunk_nocr = OReject 400.
Proof.
  split; [|vm_compute; reflexivity].
  intros (_ & _ & _ & H & _). apply H. body_dead_head w_chunk_nocr.
  eapply CD_data; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; lia|vm_compute; lia|].
  vm_compute. intros Hc. discriminate Hc.
Qed.

(** A field line "X Y" (a field-name, whitespace, then not a colon) and
    a chunk-size line "1;=" (a chunk-ext needs a name before "="): every
    octet is one such a line may contain, yet no completion is valid. *)
Definition w_name_sp : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
                 72;111;115;116;58;32;97;13;10; 88;32;89].
Definition w_chunk_ext : bytes := bytes_of_nats (w_te_head ++ [49;59;61]).

Theorem wait_name_sp_not_allowed :
  ~ Allowed w_name_sp ONeedMore /\ spec strict w_name_sp = OReject 400.
Proof.
  split; [|vm_compute; reflexivity].
  intros (_ & _ & H & _). apply H.
  eapply HD_fields; [vm_compute; reflexivity|].
  eapply FD_line; [vm_compute; reflexivity|].
  apply FD_here; vm_compute; reflexivity.
Qed.

Theorem wait_chunk_ext_not_allowed :
  ~ Allowed w_chunk_ext ONeedMore /\ spec strict w_chunk_ext = OReject 400.
Proof.
  split; [|vm_compute; reflexivity].
  intros (_ & _ & _ & H & _). apply H. body_dead_head w_chunk_ext.
  apply CD_line; vm_compute; reflexivity.
Qed.

(** Semantic dead ends before the header section ends.  "GET /
    HTTP/2.0" with the header section still open: the major version is
    known, so waiting is not allowed and the parser answers 505 at once;
    a second complete Host field line (RFC 9112 §3.2) with the header
    section still open: 400 at once. *)
Definition w_v2 : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;50;46;48;13;10; 72;111;115;116;58;32;97;13;10].
Definition w_dup_host : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
                 72;111;115;116;58;32;97;13;10; 72;111;115;116;58;32;98;13;10; 88;58;32;49;13;10].

Definition rl_get (maj minor : nat) : reqline := (bytes_of_nats [71;69;84], bytes_of_nats [47], (maj, minor)).

Lemma no_cr_ok (r : bytes) : existsb (fun b => byte_eqb b CR) r = false -> ~ In CR r.
Proof.
  intros H Hin. assert (existsb (fun b => byte_eqb b CR) r = true) by (apply existsb_exists; exists CR; split; [exact Hin|apply byte_eqb_eq; reflexivity]).
  congruence.
Qed.

Ltac rs_line :=
  match goal with |- ReqStart ?p ?x _ _ =>
    let E := fresh "E" in let E0 := fresh "E0" in let c := fresh "c" in let x1 := fresh "x1" in
    destruct (pline p PStart x) as [c x1| |] eqn:E; [|vm_compute in E; discriminate E..];
    pose proof E as E0; vm_compute in E0; injection E0 as <- <-;
    eapply RS_line; [exact E|]; apply reqline_exec_sound; vm_compute; reflexivity
  end.

Ltac fs_step n r :=
  match goal with |- FieldsSoFar ?p ?pos ?cur ?x _ =>
    let E := fresh "E" in let E0 := fresh "E0" in let c := fresh "c" in let x1 := fresh "x1" in
    destruct (pline p pos x) as [c x1| |] eqn:E; [|vm_compute in E; discriminate E..];
    pose proof E as E0; vm_compute in E0; injection E0 as <- <-;
    eapply (FS_field p pos cur x _ n r);
      [rewrite E; f_equal; vm_compute; reflexivity
      |apply matchb_spec; vm_compute; reflexivity
      |apply no_cr_ok; vm_compute; reflexivity
      |vm_compute; reflexivity|]
  end.

Theorem wait_v2_not_allowed :
  ~ Allowed w_v2 ONeedMore /\ spec strict w_v2 = OReject 505 /\ spec lenient_req w_v2 = OReject 505.
Proof.
  split; [|split; vm_compute; reflexivity].
  intros (_ & _ & _ & _ & H). apply H. exists (bytes_of_nats [71;69;84]), (bytes_of_nats [47]), 2, 0.
  eexists. split; [rs_line|left; discriminate].
Qed.

Theorem wait_dup_host_not_allowed :
  ~ Allowed w_dup_host ONeedMore /\ spec strict w_dup_host = OReject 400 /\ spec lenient_req w_dup_host = OReject 400.
Proof.
  split; [|split; vm_compute; reflexivity].
  intros (_ & _ & _ & _ & H). apply H. exists (bytes_of_nats [71;69;84]), (bytes_of_nats [47]), 1, 1.
  eexists. split; [rs_line|]. right. right.
  assert (F : FieldsSoFar strict PFields None
            (bytes_of_nats [72;111;115;116;58;32;97;13;10; 72;111;115;116;58;32;98;13;10; 88;58;32;49;13;10])
            [(bytes_of_nats [72;111;115;116], bytes_of_nats [97]); (bytes_of_nats [72;111;115;116], bytes_of_nats [98])]).
  { change [(bytes_of_nats [72;111;115;116], bytes_of_nats [97]); (bytes_of_nats [72;111;115;116], bytes_of_nats [98])]
      with ([] ++ [(bytes_of_nats [72;111;115;116], bytes_of_nats [97])] ++ [(bytes_of_nats [72;111;115;116], bytes_of_nats [98])] ++ []).
    fs_step (bytes_of_nats [72;111;115;116]) (bytes_of_nats [32;97]).
    fs_step (bytes_of_nats [72;111;115;116]) (bytes_of_nats [32;98]).
    fs_step (bytes_of_nats [88]) (bytes_of_nats [32;49]).
    apply FS_stop. }
  eexists. split; [exact F|left; vm_compute; reflexivity].
Qed.

(** ** Rejections the RFC permits on strictly well-formed requests *)

(** "GET / HTTP/1.1", "Host: :80", "": strictly well-formed, yet the target
    URI would have an empty host, which RFC 9110 §4.2.1 requires a
    recipient to reject. *)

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
