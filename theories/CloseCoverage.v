(** * Close-aware coverage and close-aware equivalence (BB01–BB03).

    [Coverage.StreamCoverage] and [ProfileEquiv.stream_equiv] drop the
    close flag: they read message after message from the remainder, also
    after a message that closes the connection.  [TraceRefine.close_matters]
    shows that forgetting the flag does not give refinement of connection
    traces.  This file separates three layers and proves that, on the
    profile space, acceptance equivalence reaches all three.

    | layer                        | definition              | meaning |
    |------------------------------|-------------------------|---------|
    | stream (close dropped)       | [Coverage.StreamCoverage] | repeated parsing from the remainder |
    | close-aware request sequence | [CloseAwareCoverage]    | [CompStream.mstream]: reading stops after a closing message |
    | connection trace             | [TraceCoverage]         | [TraceRefine.RefinesClose]: the event system of CompTrace.v |

    - BB01: [SemanticCloseCoverage] (the message-level premise: same
      boundary, same reading, and the inspector closes only where the
      implementation closes) gives [CloseAwareCoverage]
      ([semantic_close_aware]) and is equivalent to [TraceCoverage]
      ([semantic_close_iff_trace]); [trace_covered_safe] carries the trace
      invariant of CompTrace.v to the implementation.
      [forget_separates]: the parser of the strict profile with its close
      flag forced off is semantically and stream covered by the strict
      profile, but neither close-aware nor trace covered.
    - BB02: [acc_cframe]: two profiles with the same acceptance agree on
      the close flag too ([CloseExec.spec_close_agree]); [acc_iff_cframe],
      [acc_cstream].
    - BB03: [acc_iff_trace]: acceptance equivalence is exactly mutual
      close-aware trace refinement of the two connection systems
      ([trace_refines] in both directions); [equiv_trace_safe] carries the
      trace invariant across an equivalence and [cand_trace_safe] to every
      candidate of the 24 probes. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun ReqFwd CompStream CompTrace
  ProfileRefine TraceRefine CloseExec Candidates ObsEquiv H1Infer Coverage ProfileEquiv.
From FvHttp Require Stream.
Import ListNotations.
Import String.StringSyntax.

(** A parser as a message reader of the composition theory. *)
Definition mr_of (I : parser) : mreader request byte := fun x =>
  match I x with
  | OAccept r rest c => MAcc r rest c
  | OReject _ => MRej
  | ONeedMore => MMore
  end.

Lemma mr_of_spec q x : mr_of (spec q) x = Stream.spec_mr q x.
Proof. reflexivity. Qed.

(** ** BB01: the three layers *)

Definition SemanticCloseCoverage (I : parser) (f : Profile) : Prop :=
  forall x r rest c, I x = OAccept r rest c ->
    exists r' c', spec f x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).

Definition CloseAwareCoverage (I : parser) (f : Profile) : Prop :=
  forall fuel x,
    length (mstream (mr_of I) fuel x) <= length (mstream (Stream.spec_mr f) fuel x) /\
    Forall2 req_sim (mstream (mr_of I) fuel x)
                    (firstn (length (mstream (mr_of I) fuel x)) (mstream (Stream.spec_mr f) fuel x)).

Definition TraceCoverage (I : parser) (f : Profile) : Prop :=
  RefinesClose byte request request req_sim (mr_of I) (Stream.spec_mr f).

Lemma semantic_close_semantic I f : SemanticCloseCoverage I f -> SemanticCoverage I f.
Proof. intros H x r rest c E. destruct (H x r rest c E) as (r' & c' & E' & Hs & _). eauto. Qed.

Theorem semantic_close_aware I f : SemanticCloseCoverage I f -> CloseAwareCoverage I f.
Proof.
  intros H fuel. induction fuel as [|n IH]; intros x; [cbn; split; [lia|constructor]|].
  cbn [mstream]. destruct (mr_of I x) as [r rest c| |] eqn:Em; [|cbn; split; [lia|constructor]..].
  assert (E : I x = OAccept r rest c)
    by (unfold mr_of in Em; destruct (I x); [injection Em as -> -> ->; reflexivity|discriminate..]).
  destruct (H x r rest c E) as (r' & c' & E' & Hs & Hc).
  replace (Stream.spec_mr f x) with (MAcc r' rest c') by (unfold Stream.spec_mr; rewrite E'; reflexivity).
  destruct c.
  - cbn [length firstn]. split; [lia|]. constructor; [exact Hs|constructor].
  - destruct c'; [discriminate (Hc eq_refl)|]. destruct (IH rest) as [Hl Hf].
    cbn [length firstn]. split; [lia|]. constructor; assumption.
Qed.

Theorem semantic_close_iff_trace I f : SemanticCloseCoverage I f <-> TraceCoverage I f.
Proof.
  unfold SemanticCloseCoverage, TraceCoverage, RefinesClose, mr_of, Stream.spec_mr. split.
  - intros H x q1 r c1 E. destruct (I x) as [r1 rest1 cc| |] eqn:Ex; try discriminate.
    injection E as <- <- <-. destruct (H x _ _ _ Ex) as (r' & c' & -> & Hs & Hc). eauto.
  - intros H x r rest c Ex. specialize (H x r rest c). rewrite Ex in H.
    destruct (H eq_refl) as (q2 & c2 & E2 & Hs & Hc).
    destruct (spec f x) as [r2 rest2 cc| |]; try discriminate. injection E2 as <- <- <-. eauto.
Qed.

(** The trace invariant of CompTrace.v ([Inv]: at every moment of every
    interleaving the back end's requests are a prefix of the front end's
    writes, the boundary invariant, the abort rule) holds for the
    implementation, up to [req_sim], for forwarded writes. *)
Theorem trace_covered_safe I f s :
  TraceCoverage I f -> Reach byte qwrite request qw_bytes qw_ok (mr_of I) s ->
  Inv byte qwrite (bytes * bytes * bytes) request qw_bytes qw_view
      (fun a v => exists b, req_sim a b /\ mtb b = v) qw_ok s.
Proof.
  intros H Re.
  exact (trace_safety_preservation byte qwrite request request qw_bytes qw_ok req_sim (mr_of I)
           (Stream.spec_mr f) H qw_view _ (close_faithful f) (close_stable f) s Re).
Qed.

(** *** The layers are distinct: drop the close flag *)

Definition forget (q : Profile) : parser := fun x =>
  match spec q x with OAccept r rest _ => OAccept r rest false | o => o end.

Lemma forget_semantic q : SemanticCoverage (forget q) q.
Proof.
  intros x r rest c. unfold forget. destruct (spec q x) as [r0 rest0 c0| |]; try discriminate.
  intros E. injection E; intros; subst. eexists _, _. split; [reflexivity|apply req_sim_refl].
Qed.

Lemma forget_not_close q x r rest :
  spec q x = OAccept r rest true -> ~ SemanticCloseCoverage (forget q) q.
Proof.
  intros E H. assert (Ef : forget q x = OAccept r rest false) by (unfold forget; rewrite E; reflexivity).
  destruct (H x _ _ _ Ef) as (r' & c' & E' & _ & Hc). rewrite E in E'. injection E' as _ <-.
  discriminate (Hc eq_refl).
Qed.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

(** An HTTP/1.0 request without keep-alive: the connection closes after it. *)
Local Open Scope string_scope.
Definition get10_line : bytes := s2b "GET / HTTP/1.0".
Local Open Scope list_scope.
Definition get10 : bytes := get10_line ++ CRLF ++ CRLF.

Theorem forget_separates :
  SemanticCoverage (forget strict) strict /\ StreamCoverage (forget strict) strict /\
  ~ SemanticCloseCoverage (forget strict) strict /\
  ~ CloseAwareCoverage (forget strict) strict /\ ~ TraceCoverage (forget strict) strict.
Proof.
  assert (Hc : exists r rest, spec strict get10 = OAccept r rest true).
  { destruct (spec strict get10) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
    assert (c = true) as -> by (vm_compute in E; injection E; intros; congruence). eauto. }
  destruct Hc as (r & rest & Hc).
  split; [apply forget_semantic|]. split; [apply semantic_stream, forget_semantic|].
  split; [exact (forget_not_close _ _ _ _ Hc)|]. split.
  - intros H. destruct (H 2 (get10 ++ get10)) as [Hl _]. vm_compute in Hl. lia.
  - rewrite <- semantic_close_iff_trace. exact (forget_not_close _ _ _ _ Hc).
Qed.

(** ** BB02: acceptance equivalence keeps the close flag *)

(** The back-end view with the close flag. *)
Definition cframe (q : Profile) (x : bytes) : option (bytes * bytes * bytes * bytes * bool) :=
  match spec q x with
  | OAccept r rest c => Some (req_method r, req_target r, req_body r, rest, c)
  | _ => None
  end.

Definition cframe_equiv (p q : Profile) : Prop := forall x, cframe p x = cframe q x.

Theorem acc_cframe p q : acc_equiv p q -> cframe_equiv p q.
Proof.
  intros He x. pose proof (He x) as Ex. unfold facc, acc, cframe in *.
  destruct (spec p x) as [r1 rest1 c1| |] eqn:E1, (spec q x) as [r2 rest2 c2| |] eqn:E2;
    try discriminate; try reflexivity.
  destruct (spec_close_agree p q x _ _ _ _ _ _ E1 E2) as (-> & -> & Hm & Ht & _ & _ & Hb & _).
  rewrite Hm, Ht, Hb. reflexivity.
Qed.

Lemma cframe_acc p q : cframe_equiv p q -> acc_equiv p q.
Proof.
  intros He x. specialize (He x). unfold facc, acc, cframe in *.
  destruct (spec p x), (spec q x); congruence.
Qed.

Corollary acc_iff_cframe p q : acc_equiv p q <-> cframe_equiv p q.
Proof. split; [apply acc_cframe|apply cframe_acc]. Qed.

(** Message-level agreement, in both directions, close flag included. *)
Lemma acc_close_agree p q : acc_equiv p q -> SemanticCloseCoverage (spec p) q.
Proof.
  intros He x r rest c E. pose proof (He x) as Ex. unfold facc, acc in Ex. rewrite E in Ex.
  destruct (spec q x) as [r2 rest2 c2| |] eqn:E2; try discriminate.
  destruct (spec_close_agree p q x _ _ _ _ _ _ E E2) as (<- & <- & Hs). exists r2, c. auto.
Qed.

(** The close-aware request sequences agree, message by message. *)
Theorem acc_cstream p q : acc_equiv p q ->
  forall fuel x, Forall2 req_sim (mstream (Stream.spec_mr p) fuel x) (mstream (Stream.spec_mr q) fuel x).
Proof.
  intros He fuel. induction fuel as [|n IH]; intros x; [constructor|].
  cbn [mstream]. pose proof (He x) as Ex. unfold Stream.spec_mr, facc, acc in *.
  destruct (spec p x) as [r1 rest1 c1| |] eqn:E1, (spec q x) as [r2 rest2 c2| |] eqn:E2;
    try discriminate; try solve [constructor].
  destruct (spec_close_agree p q x _ _ _ _ _ _ E1 E2) as (<- & <- & Hs).
  constructor; [exact Hs|]. destruct c1; [constructor|apply IH].
Qed.

(** ** BB03: acceptance equivalence is mutual trace refinement *)

Lemma refines_close_acc p q :
  RefinesClose byte request request req_sim (Stream.spec_mr p) (Stream.spec_mr q) ->
  forall x, facc p x = true -> facc q x = true.
Proof.
  intros H x. unfold facc, acc. destruct (spec p x) as [r rest c| |] eqn:E; try discriminate.
  intros _. assert (E' : Stream.spec_mr p x = MAcc r rest c) by (unfold Stream.spec_mr; rewrite E; reflexivity).
  destruct (H x r rest c E') as (q2 & c2 & E2 & _). unfold Stream.spec_mr in E2.
  destruct (spec q x); [reflexivity|discriminate..].
Qed.

Theorem acc_iff_trace p q :
  acc_equiv p q <->
  RefinesClose byte request request req_sim (Stream.spec_mr p) (Stream.spec_mr q) /\
  RefinesClose byte request request req_sim (Stream.spec_mr q) (Stream.spec_mr p).
Proof.
  split.
  - intros He. split; apply (proj1 (semantic_close_iff_trace _ _)), acc_close_agree;
      [exact He|apply acc_equiv_sym, He].
  - intros [H1 H2] x. destruct (facc p x) eqn:E.
    + symmetry. exact (refines_close_acc p q H1 x E).
    + destruct (facc q x) eqn:E'; [|reflexivity]. rewrite (refines_close_acc q p H2 x E') in E. discriminate.
Qed.

(** Every run of [p]'s connection system is matched by a run of [q]'s,
    and conversely (CompTrace.v's events, [TrMap] relabelling, [StRel]). *)
Theorem equiv_trace_refines {W} (wbytes : W -> bytes) (P : W -> Prop) p q :
  acc_equiv p q ->
  forall evs s, Run byte W wbytes P (Stream.spec_mr p) (init byte W request) evs s ->
    exists evs2 s2, Run byte W wbytes P (Stream.spec_mr q) (init byte W request) evs2 s2 /\
      TrMap W evs evs2 /\ StRel byte W request request req_sim s s2.
Proof.
  intros He. apply trace_refines. exact (proj1 (proj1 (acc_iff_trace p q) He)).
Qed.

Theorem equiv_trace_safe p q s :
  acc_equiv p q -> Reach byte qwrite request qw_bytes qw_ok (Stream.spec_mr p) s ->
  Inv byte qwrite (bytes * bytes * bytes) request qw_bytes qw_view
      (fun a v => exists b, req_sim a b /\ mtb b = v) qw_ok s.
Proof.
  intros He. apply (trace_covered_safe (spec p) q). apply semantic_close_iff_trace, acc_close_agree, He.
Qed.

(** Every candidate left by the 24 probes has the true profile's
    connection traces, close flag included. *)
Corollary cand_trace t q :
  Cand semA Hall (E_of t) q ->
  RefinesClose byte request request req_sim (Stream.spec_mr q) (Stream.spec_mr t) /\
  RefinesClose byte request request req_sim (Stream.spec_mr t) (Stream.spec_mr q).
Proof. intros Hc. apply acc_iff_trace, cand_iff_equiv, Hc. Qed.
