(** * PS-I: HTTP/1.1 co-acceptance uniqueness, its non-vacuity, and the
      conditional framing theorem

    Protocol Security branch, phase PS-I ([docs/ps-v1.md]).  The generic
    vocabulary is [PSDefs]; this file instantiates it with the request
    readers of the RFC 9112 fragment ([Exec.spec], one per [Profile]) and
    adds nothing to their definitions.  It reuses [Ambiguity.req_unique]
    (through [Stream.spec_boundary_unique]) and
    [CompStream.mstream_comparable]; no existing definition or theorem is
    changed.

    - PS07 [h1_coaccept_unique]: for any two profiles, the executable
      readers are co-acceptance unique, so there is no [BoundaryAmb] and no
      [SemDiff] between them ([h1_no_boundary_amb], [h1_no_sem_diff]).
      [h1_below_lenient] is the reason, in the vocabulary of
      [PSDefs.below_common_coaccept]: every profile's reader is below the
      reader of [lenient].
    - PS08 non-vacuity: the premise "both accept" is satisfiable for every
      pair of profiles ([h1_coaccept_every_pair]); profiles with different
      accepted languages exist ([h1_accept_diff]); a co-accepted input can
      exercise a framing choice (Transfer-Encoding with Content-Length,
      [h1_coaccept_te_cl]); and the stream statement is exercised on a
      connection with two requests ([h1_stream_two]).
    - PS09 on HTTP/1.1: [h1_comparable_not_eq] -- two RFC profiles whose
      streams are comparable but not equal, so [Stream.stream_comparable]
      is not stream equality, and the two readers are not in [FullAgree]
      ([h1_not_full]).
    - PS10 [ps1_conditional_framing]: any two receivers whose readings are
      covered by some profile (the model-coverage hypothesis, called O9 in
      the EV records) are co-acceptance unique and stream comparable.
      [ps1_ambiguity_needs_uncovered]: a boundary or semantic ambiguity
      between two receivers implies that not both are covered.
      [cl0_reader_not_covered]: the hypothesis is not trivially true --
      a CL.0 reader ([BodyDev.cl0_all]) has a boundary ambiguity with
      [strict] and so is covered by no profile.

    Scope.  The request direction of the fragment in
    [docs/traceability.md]: one connection, readers that read bytes, no
    timing, no response direction, no forwarding.  The theorems are about
    the model; whether a real implementation's reading is covered is a
    separate question ([docs/ps-v1.md] PS06). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Main
  Ambiguity Stream NgxReq Kettle BodyDev.
From FvHttp Require Import CompSpec CompStream PSDefs.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The readers *)

Definition h1 (p : Profile) : mreader request byte := spec_mr p.

Lemma h1_acc p x r rest c : h1 p x = MAcc r rest c <-> spec p x = OAccept r rest c.
Proof.
  unfold h1, spec_mr. destruct (spec p x); split; intros E; try discriminate; congruence.
Qed.

(** [req_sim] is decidable, as [PSDefs.coaccept_unique_iff] needs. *)
Lemma bytes_dec (u v : bytes) : {u = v} + {u <> v}.
Proof. apply list_eq_dec, Byte.byte_eq_dec. Qed.

Lemma fs_sim_dec fs : forall gs, fs_sim fs gs \/ ~ fs_sim fs gs.
Proof.
  induction fs as [|f fs IH]; intros [|g gs].
  - left. constructor.
  - right. intros H. inversion H.
  - right. intros H. inversion H.
  - destruct (bytes_dec (fst f) (fst g)) as [E1|N1];
      [|right; intros H; inversion H as [|? ? ? ? [E _]]; contradiction].
    destruct (bytes_dec (sq (snd f)) (sq (snd g))) as [E2|N2];
      [|right; intros H; inversion H as [|? ? ? ? [_ E]]; contradiction].
    destruct (IH gs) as [H|H]; [left; constructor; [split; assumption|exact H]|].
    right. intros H'. inversion H'. contradiction.
Qed.

Lemma version_dec (v w : nat * nat) : {v = w} + {v <> w}.
Proof. decide equality; apply Nat.eq_dec. Qed.

Lemma req_sim_dec a b : req_sim a b \/ ~ req_sim a b.
Proof.
  unfold req_sim.
  destruct (bytes_dec (req_method a) (req_method b)) as [E1|N]; [|right; tauto].
  destruct (bytes_dec (req_target a) (req_target b)) as [E2|N]; [|right; tauto].
  destruct (version_dec (req_version a) (req_version b)) as [E3|N]; [|right; tauto].
  destruct (fs_sim_dec (req_fields a) (req_fields b)) as [E4|N]; [|right; tauto].
  destruct (bytes_dec (req_body a) (req_body b)) as [E5|N]; [|right; tauto].
  destruct (fs_sim_dec (req_trailers a) (req_trailers b)) as [E6|N]; [|right; tauto].
  left. tauto.
Qed.

(** ** PS07: co-acceptance uniqueness for HTTP/1.1 *)

(** Every profile's reader is below the reader of [lenient]: what [p]
    accepts, [lenient] accepts with the same remainder and a request equal
    up to SP runs ([Mono.Req_mono], [Main.spec_complete]). *)
Theorem h1_below_lenient p : Below req_sim (h1 p) (h1 lenient).
Proof.
  intros x r rest c E. apply h1_acc in E. apply spec_accept in E.
  apply (Req_mono p lenient (profile_le_lenient p)) in E.
  destruct (spec_complete lenient _ _ _ _ E) as (r' & c' & E' & S).
  exists r', c'. split; [apply h1_acc; exact E'|exact S].
Qed.

Theorem h1_coaccept_unique p q : CoAcceptUnique req_sim (h1 p) (h1 q).
Proof.
  apply (below_common_coaccept req_sim req_sim_sym req_sim_trans _ _ (h1 lenient));
    apply h1_below_lenient.
Qed.

(** The same, read off [Ambiguity.req_unique] directly: the two proofs
    agree, the one above only names the criterion. *)
Theorem h1_coaccept_unique' p q : CoAcceptUnique req_sim (h1 p) (h1 q).
Proof.
  intros x r1 rest1 c1 r2 rest2 c2 E1 E2.
  apply h1_acc in E1, E2. exact (spec_boundary_unique p q x _ _ _ _ _ _ E1 E2).
Qed.

Corollary h1_no_boundary_amb p q x : ~ BoundaryAmb (h1 p) (h1 q) x.
Proof. apply (coaccept_no_boundary_amb req_sim), h1_coaccept_unique. Qed.

Corollary h1_no_sem_diff p q x : ~ SemDiff req_sim (h1 p) (h1 q) x.
Proof. apply coaccept_no_sem_diff, h1_coaccept_unique. Qed.

Corollary h1_coaccept_iff p q :
  CoAcceptUnique req_sim (h1 p) (h1 q) <->
  forall x, ~ BoundaryAmb (h1 p) (h1 q) x /\ ~ SemDiff req_sim (h1 p) (h1 q) x.
Proof. apply coaccept_unique_iff; [exact Byte.byte_eq_dec|exact req_sim_dec]. Qed.

(** ** PS08: the premises are satisfiable *)

Definition x_get : bytes := req_of ["GET / HTTP/1.1"; "Host: a"] [].
Definition x_lf : bytes := s2b "GET / HTTP/1.1" ++ [LF] ++ s2b "Host: a" ++ [LF; LF].

(** Every profile accepts [x_get] (it is accepted by [strict], and every
    profile is above [strict]); so for any two profiles the co-acceptance
    premise holds on at least one input. *)
Theorem h1_accepts_get p : accepts (h1 p) x_get.
Proof.
  destruct (spec strict x_get) as [r rest c|s|] eqn:E; try (vm_compute in E; discriminate).
  apply spec_accept in E. apply (Req_mono strict p (profile_le_strict p)) in E.
  destruct (spec_complete p _ _ _ _ E) as (r' & c' & E' & _).
  exists r', rest, c'. apply h1_acc. exact E'.
Qed.

Theorem h1_coaccept_every_pair p q : exists x, CoAccept (h1 p) (h1 q) x.
Proof. exists x_get. split; apply h1_accepts_get. Qed.

(** [strict] and [lenient] accept different languages: a bare LF line
    end is accepted by one and not the other.  So the uniqueness theorem
    is not about two readers that accept the same inputs. *)
Theorem h1_accept_diff : AcceptDiff (h1 strict) (h1 lenient) x_lf.
Proof.
  right. split.
  - intros (r & rest & c & E). vm_compute in E. discriminate E.
  - destruct (spec lenient x_lf) as [r rest c|s|] eqn:E; try (vm_compute in E; discriminate).
    exists r, rest, c. apply h1_acc. exact E.
Qed.

(** A co-accepted input on which a framing choice is taken: RFC 9112
    §6.1 lets a server reject a request with both Transfer-Encoding and
    Content-Length, or process it by Transfer-Encoding alone; either way
    the server must close the connection after responding.  [te_cl]
    is [strict] with that one choice turned on; it and [lenient] differ
    in many other choices and both accept [x_te_cl], with the chunked
    framing (the Content-Length of 99 would take the whole input) and the
    close flag set. *)
Definition te_cl : Profile :=
  mkProfile false false false false false false false false true false false false
            false false false false false false false false false false false false.

Definition x_te_cl : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"; "Content-Length: 99"]
         (s2b "1" ++ crlf ++ s2b "z" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "NEXT").

Definition dummy_req : request := mkRequest [] [] (0, 0) [] [] [].
Definition acc_req (o : outcome) : request := match o with OAccept r _ _ => r | _ => dummy_req end.

Lemma te_cl_accepts :
  spec te_cl x_te_cl = OAccept (acc_req (spec te_cl x_te_cl)) (s2b "NEXT") true /\
  req_body (acc_req (spec te_cl x_te_cl)) = s2b "z".
Proof. split; vm_compute; reflexivity. Qed.

Lemma lenient_te_cl_accepts :
  spec lenient x_te_cl = OAccept (acc_req (spec lenient x_te_cl)) (s2b "NEXT") true.
Proof. vm_compute. reflexivity. Qed.

Theorem h1_coaccept_te_cl :
  te_with_cl te_cl = true /\ te_with_cl strict = false /\
  ~ accepts (h1 strict) x_te_cl /\
  (exists r1 r2, h1 te_cl x_te_cl = MAcc r1 (s2b "NEXT") true /\
                 h1 lenient x_te_cl = MAcc r2 (s2b "NEXT") true /\
                 req_body r1 = s2b "z" /\ req_sim r1 r2).
Proof.
  split; [reflexivity|split; [reflexivity|split]].
  - intros (r & rest & c & E). vm_compute in E. discriminate E.
  - destruct te_cl_accepts as [E1 B]. pose proof lenient_te_cl_accepts as E2.
    pose proof (spec_boundary_unique _ _ _ _ _ _ _ _ _ E1 E2) as [S _].
    exists (acc_req (spec te_cl x_te_cl)), (acc_req (spec lenient x_te_cl)).
    split; [apply h1_acc; exact E1|split; [apply h1_acc; exact E2|split; [exact B|exact S]]].
Qed.

(** The stream statement on a connection where both readers take two
    requests: [Kettle.w_cl0] (two requests, [/x] then [/evil]). *)
Theorem h1_stream_two :
  length (fst (stream strict w_cl0)) = 2 /\ length (fst (stream lenient w_cl0)) = 2 /\
  Stream.comparable (fst (stream strict w_cl0)) (fst (stream lenient w_cl0)).
Proof. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|apply stream_comparable]]. Qed.

(** ** PS09 on HTTP/1.1: comparable is not equal, co-acceptance is not
    full agreement *)

(** One well-formed request, then one with bare LF line ends.  [strict]
    takes the first and rejects; [lenient] takes both. *)
Definition x_two : bytes := x_get ++ x_lf.

Theorem h1_comparable_not_eq :
  length (fst (stream strict x_two)) = 1 /\ length (fst (stream lenient x_two)) = 2 /\
  Stream.comparable (fst (stream strict x_two)) (fst (stream lenient x_two)) /\
  snd (stream strict x_two) = SReject 400 /\ snd (stream lenient x_two) = SWait.
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [apply stream_comparable|]]].
  split; vm_compute; reflexivity.
Qed.

Theorem h1_not_full : ~ FullAgree req_sim (h1 strict) (h1 lenient).
Proof. intros H. specialize (H x_lf). vm_compute in H. exact H. Qed.

(** ** PS10: the conditional framing theorem *)

(** A receiver, as a request reader, is covered when some profile's
    reader is at least as accepting, with the same remainder and a request
    equal up to SP runs.  This is the model-coverage hypothesis: it is a
    property of the receiver, not something this development proves for
    any implementation. *)
Definition Covered (mr : mreader request byte) : Prop := exists p, Below req_sim mr (h1 p).

Lemma h1_covered p : Covered (h1 p).
Proof. exists p. apply below_refl, req_sim_refl. Qed.

Lemma covered_below_lenient mr : Covered mr -> Below req_sim mr (h1 lenient).
Proof.
  intros (p & H). eapply (below_trans req_sim req_sim_sym req_sim_trans); [exact H|apply h1_below_lenient].
Qed.

Theorem ps1_conditional_framing mr1 mr2 :
  Covered mr1 -> Covered mr2 ->
  CoAcceptUnique req_sim mr1 mr2 /\
  forall fuel x, CompStream.comparable req_sim (mstream mr1 fuel x) (mstream mr2 fuel x).
Proof.
  intros C1 C2.
  assert (U : CoAcceptUnique req_sim mr1 mr2).
  { apply (below_common_coaccept req_sim req_sim_sym req_sim_trans _ _ (h1 lenient));
      apply covered_below_lenient; assumption. }
  split; [exact U|]. exact (coaccept_stream_comparable req_sim mr1 mr2 U).
Qed.

(** Contrapositive form: a boundary ambiguity or a semantic difference
    between two receivers means that not both are covered: at least one of
    them reads outside every RFC profile of the fragment. *)
Corollary ps1_ambiguity_needs_uncovered mr1 mr2 x :
  BoundaryAmb mr1 mr2 x \/ SemDiff req_sim mr1 mr2 x -> ~ (Covered mr1 /\ Covered mr2).
Proof.
  intros H [C1 C2]. destruct (ps1_conditional_framing _ _ C1 C2) as [U _].
  destruct H as [H|H]; [exact (coaccept_no_boundary_amb req_sim mr1 mr2 U x H)|exact (coaccept_no_sem_diff req_sim mr1 mr2 U x H)].
Qed.

(** The hypothesis is not trivially true.  A reader that skips a
    Content-Length body when [BodyDev] says so (the CL.0 deviation): on
    [Kettle.w_cl] it leaves the body on the connection, [strict] does not,
    so the two have a boundary ambiguity and the CL.0 reader is covered by
    no profile. *)
Definition xspec_mr (d : BodyDev) (q : Profile) : mreader request byte := fun x =>
  match spec q x with
  | OAccept r rest c =>
      if skips d (req_method r) (req_target r) (req_fields r)
      then MAcc (mkRequest (req_method r) (req_target r) (req_version r) (req_fields r) [] (req_trailers r))
                (req_body r ++ rest) c
      else MAcc r rest c
  | OReject _ => MRej
  | ONeedMore => MMore
  end.

Definition macc_q (m : mres request byte) : request :=
  match m with MAcc q _ _ => q | _ => dummy_req end.

Lemma cl0_x_reads :
  xspec_mr cl0_all strict w_cl = MAcc (macc_q (xspec_mr cl0_all strict w_cl)) w_prefix false.
Proof. vm_compute. reflexivity. Qed.

Lemma strict_w_cl_reads : h1 strict w_cl = MAcc (macc_q (h1 strict w_cl)) [] false.
Proof. vm_compute. reflexivity. Qed.

Theorem cl0_boundary_amb : BoundaryAmb (xspec_mr cl0_all strict) (h1 strict) w_cl.
Proof.
  do 6 eexists. split; [exact cl0_x_reads|split; [exact strict_w_cl_reads|]].
  vm_compute. discriminate.
Qed.

Theorem cl0_reader_not_covered : ~ Covered (xspec_mr cl0_all strict).
Proof.
  intros C. apply (ps1_ambiguity_needs_uncovered _ _ _ (or_introl cl0_boundary_amb)).
  split; [exact C|apply h1_covered].
Qed.

(** With no deviation, the reader is the profile's own. *)
Lemma xspec_rfc q x : xspec_mr rfc_bdev q x = h1 q x.
Proof. unfold xspec_mr, h1, spec_mr. destruct (spec q x); reflexivity. Qed.
