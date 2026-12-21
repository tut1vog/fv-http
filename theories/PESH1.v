(** * PES09 (file PESH1): Profile contract, execution and SD safety on one HTTP/1.1 hop

    The first unified bridge of the PES line (Profile–Execution–Smuggling
    correspondence).  Its shape is

      ProfileContract(I, b) /\ Compatible(b, L) /\ Exec(I, L, E)
        ==>  SDSafe(observe(E))

    in the restricted model of one HTTP/1.1 hop ([CompTrace]): one front
    end writing a sequence of [qwrite]s, one connection, one back end
    reading with the implementation [I].  Every object is an existing one;
    nothing of Profile v1/v2, ES, IL or SD is redefined.

    - ProfileContract: [PContract I b] := [ParserSpace.WellFormed I] (the
      v1/v2 well-formedness, of which [WellFormedPlus] is a strengthening)
      and [ImplContract.Contract all_inputs I b] (the Profile v1
      implementation contract: whatever [I] accepts it reads as some
      profile below [b] reads it, at the same boundary).  [PContractExt]
      is the Profile v2 extended contract [ExtContract.ExtContract D S Mr I b]
      with the same well-formedness.
    - Compatible: [CompatB b L]: every profile below [b] that accepts
      a write of [L] followed by anything reads exactly that write
      ([ReadSound]: same method, target and body, and stops at its end),
      and writes are not empty.  It is a property of the pair (front-end
      write language, profile bound), not of [I]; it is implied by the IL
      persistent language of the RFC family ([compatB_of_ilp]) and so by
      [qw_ok] ([compatB_ok]).  For v2 the residual reader owes the same
      on the residual class ([ReadSoundOn]).
    - Exec: [SDMsg.Exec] of the trace semantics with the implementation's
      reader [impl_mr I].  The execution assumptions are the step rules
      of [CompTrace.Step] and nothing else: the front end writes only
      [L] ([SWrite]), aborts close the connection ([SAbort]), delivery and
      reading interleave arbitrarily.  No ES contract is assumed.
    - SDSafe(observe(E)): the SD v1.0 conclusions on the SD observation of
      the execution: the receiver's commits are a prefix of the writes
      (up to the view), [ProvFree P_h1] of the derived SD trace, [HopSI],
      [Exclusive], no [BoundaryViolation], and the SD message record is
      the consumption record.

    Results.

    - [pes_faithful], [pes_nodiscard], [pes_stable]: the two ES180/IL
      reader contracts [faithful_tr] and [accept_stable] are *derived*
      from the Profile contract (the first needs [CompatB] as well).
    - [pes09_h1] (v1 contract), [pes09_ext] (v2 extended contract): the
      unified statement.
    - [pes09_spec]: non-vacuity: every RFC profile with the sender's
      [qw_ok] writes is an instance.
    - [pes_faith], [pes_stab]: the streaming back-end contracts
      [ESStreamLife.Faith] and [ESStreamLife.Stab] of ES290/ES350 derived
      from the same premises, given a translation whose legal outputs are
      writes of [L].
    - Boundaries: [contract_not_compat]: a Profile contract alone does not
      give a faithful reader; the reader with the identity implementation
      of an RFC profile and a write outside [CompatB] reads a different
      request ([w_short]).  [pes_vacuous]: the conclusion is safety only,
      a reader that refuses everything satisfies every premise and never
      commits.

    Model only: [I] is a function in the model; that a real program is
    such an [I] is the separate obligation of profile coverage (O9). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require ExtContract ResidualDomain.
From FvHttp Require Import SDCorrespondence SDCarrier SDH1 SDMsg SDTrans SDGeneric SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSD.
From FvHttp Require ESStreamLife.
Import ListNotations.

(** ** The three premises *)

(** The implementation's reader on the trace semantics: the same shape as
    [CompInst.spec_view_mr], for any parser. *)
Definition impl_mr (I : Coverage.parser) : mreader V byte := fun x =>
  match I x with
  | OAccept r rest c => MAcc (req_method r, req_target r, req_body r) rest c
  | OReject _ => MRej
  | ONeedMore => MMore
  end.

Theorem impl_mr_spec q x : impl_mr (spec q) x = spec_view_mr q x.
Proof. reflexivity. Qed.

(** ProfileContract (Profile v1 implementation contract). *)
Definition PContract (I : Coverage.parser) (b : Profile) : Prop := WellFormed I /\ Contract all_inputs I b.

(** ProfileContract (Profile v2 extended contract). *)
Definition PContractExt (D : ResidualDomain.RDom) (S : nat -> bool) (Mr I : Coverage.parser) (b : Profile) : Prop :=
  WellFormed I /\ ExtContract.ExtContract D S Mr I b.

(** A profile [q] takes the lenient choice only where [b] does. *)
Definition PBelow (q b : Profile) : Prop := forall i, i < 24 -> fld i q = true -> fld i b = true.

(** A parser that accepts a write of [L] followed by anything reads
    exactly that write. *)
Definition ReadSound (M : Coverage.parser) (L : lang) : Prop :=
  forall w y r rest c, L w -> M (qw_bytes w ++ y) = OAccept r rest c ->
    (req_method r, req_target r, req_body r) = qw_view w /\ rest = y.

Definition ReadSoundOn (G : bytes -> bool) (M : Coverage.parser) (L : lang) : Prop :=
  forall w y r rest c, L w -> G (qw_bytes w ++ y) = true -> M (qw_bytes w ++ y) = OAccept r rest c ->
    (req_method r, req_target r, req_body r) = qw_view w /\ rest = y.

(** Compatible(b, L). *)
Definition CompatB (b : Profile) (L : lang) : Prop :=
  (forall q, PBelow q b -> ReadSound (spec q) L) /\ (forall w, L w -> qw_bytes w <> []).

(** Exec(I, L, E): an execution of the trace semantics, recorded as SD
    observes it. *)
Definition ExecH1 (I : Coverage.parser) (L : lang) (h : list (st byte qwrite V)) : Prop :=
  SDMsg.Exec byte qwrite V qw_bytes L (impl_mr I) h.

(** SDSafe(observe(E)): the SD v1.0 conclusions on the observation of the
    last state [s] of the execution [s :: t]. *)
Definition SDSafeH1 (I : Coverage.parser) (s : st byte qwrite V) (t : list (st byte qwrite V)) : Prop :=
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s))
                   (recm byte qwrite V qw_bytes (me_rem (impl_mr I)) (s :: t))) /\
  HopSI (h1hop byte qwrite V qw_bytes (me_rem (impl_mr I)) (s :: t) s) /\
  Exclusive (hr (h1hop byte qwrite V qw_bytes (me_rem (impl_mr I)) (s :: t) s)) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (impl_mr I)) (s :: t) s) /\
  recm byte qwrite V qw_bytes (me_rem (impl_mr I)) (s :: t) = recf byte qwrite V (s :: t).

(** ** Compatibility from the IL *)

Theorem readsound_of_pers q L : sub L (ILp fam_spec) -> ReadSound (spec q) L.
Proof.
  intros H w y r rest c Lw E. specialize (H w Lw q y). change (be_spec q (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y)) in H.
  unfold be_spec in H. rewrite E in H. injection H as E1 E2 E3 E4. unfold qw_view. rewrite E1, E2, E3. auto.
Qed.

Lemma spec_nil_none q : forall r rest c, spec q [] <> OAccept r rest c.
Proof.
  intros r rest c E. pose proof (proj1 (faithful_spec q)) as N. unfold be_spec in N. rewrite E in N. discriminate N.
Qed.

Theorem compatB_of_ilp b L : sub L (ILp fam_spec) -> CompatB b L.
Proof.
  intros H. split; [intros q _; exact (readsound_of_pers q L H)|].
  intros w Lw E. specialize (H w Lw b []). change (be_spec b (qw_bytes w ++ []) = Some (qw_m w, qw_t w, qw_body w, [])) in H.
  rewrite E in H. unfold be_spec in H. cbn [app] in H. destruct (spec b []) as [r rest c| |] eqn:S; try discriminate H.
  exact (spec_nil_none b r rest c S).
Qed.

Corollary compatB_ok b : CompatB b qw_ok.
Proof. exact (compatB_of_ilp b qw_ok ok_pers_spec). Qed.

(** ** The reader contracts derived from the Profile contract *)

Lemma readsas_nil I : (exists choice, ReadsAs all_inputs I choice) -> forall v r c, impl_mr I [] <> MAcc v r c.
Proof.
  intros (ch & Ra) v r c E. unfold impl_mr in E. destruct (I []) as [rq rest c0| |] eqn:S; try discriminate E.
  destruct (Ra [] rq rest c0 eq_refl S) as (r' & c' & E' & _). exact (spec_nil_none _ _ _ _ E').
Qed.

(** Well-formedness alone already excludes a request read from no input
    ([Progress]). *)
Lemma wf_nil I : WellFormed I -> forall v r c, impl_mr I [] <> MAcc v r c.
Proof.
  intros (_ & Pr & _) v r c E. unfold impl_mr in E. destruct (I []) as [rq rest c0| |] eqn:S; try discriminate E.
  pose proof (Pr _ _ _ _ S) as Lt. cbn in Lt. lia.
Qed.

(** NoDiscard and faithfulness: [ReadsAs] moves each acceptance of [I] to
    an acceptance of a profile below [b], at the same boundary; [CompatB]
    reads that acceptance as the write. *)
Theorem pes_nodiscard I b L : Contract all_inputs I b -> CompatB b L ->
  forall w y v r c, L w -> impl_mr I (qw_bytes w ++ y) = MAcc v r c -> v = qw_view w /\ r = y.
Proof.
  intros (ch & Ra & Bd) [Hc _] w y v r c Lw E. unfold impl_mr in E.
  destruct (I (qw_bytes w ++ y)) as [rq rest c0| |] eqn:S; try discriminate E. injection E as <- <- _.
  destruct (Ra _ rq rest c0 eq_refl S) as (r' & c' & E' & (Em & Et & _ & _ & Eb & _) & _).
  assert (Pb : PBelow (ch (qw_bytes w ++ y)) b) by (intros i Hi F; exact (Bd _ eq_refl i Hi F)).
  destruct (Hc _ Pb w y r' rest c' Lw E') as (Ev & ->). rewrite Em, Et, Eb. auto.
Qed.

Theorem pes_faithful I b L : Contract all_inputs I b -> CompatB b L -> faithful_tr qw_bytes qw_view eq L (impl_mr I).
Proof.
  intros Ct Cb. split.
  - destruct Ct as (ch & Ra & _). exact (readsas_nil I (ex_intro _ ch Ra)).
  - intros w y v r c Lw E. destruct (pes_nodiscard I b L Ct Cb w y v r c Lw E) as (-> & ->). auto.
Qed.

Theorem pes_stable I : WellFormed I -> accept_stable (impl_mr I).
Proof.
  intros (_ & _ & [Sa _]) x z v r c E. unfold impl_mr in *.
  destruct (I x) as [rq rest c0| |] eqn:S; try discriminate E. rewrite (Sa x z rq rest c0 S). injection E as <- <- <-. reflexivity.
Qed.

(** ** PES09: the unified H1 statement *)

Theorem pes09_h1 I b L s t :
  PContract I b -> CompatB b L -> ExecH1 I L (s :: t) -> SDSafeH1 I s t.
Proof.
  intros [Wf Ct] Cb X. pose proof (pes_faithful I b L Ct Cb) as F. pose proof (pes_stable I Wf) as Hs.
  assert (Nd : NoDiscard byte qwrite V qw_bytes L (impl_mr I)).
  { intros w y v r c Lw E. exact (proj2 (pes_nodiscard I b L Ct Cb w y v r c Lw E)). }
  pose proof (proj2 (rem_faithful_iff byte qwrite V V qw_bytes qw_view eq L (impl_mr I) F) Nd) as Mf.
  destruct (sd_safe_me byte qwrite V V qw_bytes qw_view eq L (impl_mr I) (me_rem (impl_mr I)) s t F Hs Mf
              (stable_msgstable byte V (impl_mr I) Hs) (proj2 Cb) X) as (A1 & A2 & A3 & A4).
  split; [exact (trace_prefix _ _ _ _ _ _ _ _ _ F Hs s (exec_reach _ _ _ _ _ _ s t X))|].
  split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|]]]].
  exact (recm_rem_recf byte qwrite V qw_bytes L (impl_mr I) _ X).
Qed.

(** The Profile v2 extended contract: the residual reader owes the same
    reading on the residual class [gamma D S]. *)
Theorem pes_nodiscard_ext D S Mr I b L : ExtContract.ExtContract D S Mr I b -> CompatB b L ->
  ReadSoundOn (ResidualDomain.gamma D S) Mr L ->
  forall w y v r c, L w -> impl_mr I (qw_bytes w ++ y) = MAcc v r c -> v = qw_view w /\ r = y.
Proof.
  intros (ch & Bd & Ra) [Hc _] Hr w y v r c Lw E. unfold impl_mr in E.
  destruct (I (qw_bytes w ++ y)) as [rq rest c0| |] eqn:Si; try discriminate E. injection E as <- <- _.
  destruct (Ra _ rq rest c0 Si) as [(r' & c' & E' & (Em & Et & _ & _ & Eb & _) & _)|(G & r' & c' & E' & (Em & Et & _ & _ & Eb & _) & _)].
  - assert (Pb : PBelow (ch (qw_bytes w ++ y)) b) by (intros i Hi F; exact (Bd _ eq_refl i Hi F)).
    destruct (Hc _ Pb w y r' rest c' Lw E') as (Ev & ->). rewrite Em, Et, Eb. auto.
  - destruct (Hr w y r' rest c' Lw G E') as (Ev & ->). rewrite Em, Et, Eb. auto.
Qed.

Theorem pes09_ext D S Mr I b L s t :
  PContractExt D S Mr I b -> CompatB b L -> ReadSoundOn (ResidualDomain.gamma D S) Mr L ->
  ExecH1 I L (s :: t) -> SDSafeH1 I s t.
Proof.
  intros [Wf Ct] Cb Hr X. pose proof (pes_stable I Wf) as Hs.
  pose proof (wf_nil I Wf) as Nil.
  assert (F : faithful_tr qw_bytes qw_view eq L (impl_mr I)).
  { split; [exact Nil|]. intros w y v r c Lw E. destruct (pes_nodiscard_ext D S Mr I b L Ct Cb Hr w y v r c Lw E) as (-> & ->). auto. }
  assert (Nd : NoDiscard byte qwrite V qw_bytes L (impl_mr I)).
  { intros w y v r c Lw E. exact (proj2 (pes_nodiscard_ext D S Mr I b L Ct Cb Hr w y v r c Lw E)). }
  pose proof (proj2 (rem_faithful_iff byte qwrite V V qw_bytes qw_view eq L (impl_mr I) F) Nd) as Mf.
  destruct (sd_safe_me byte qwrite V V qw_bytes qw_view eq L (impl_mr I) (me_rem (impl_mr I)) s t F Hs Mf
              (stable_msgstable byte V (impl_mr I) Hs) (proj2 Cb) X) as (A1 & A2 & A3 & A4).
  split; [exact (trace_prefix _ _ _ _ _ _ _ _ _ F Hs s (exec_reach _ _ _ _ _ _ s t X))|].
  split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|]]]].
  exact (recm_rem_recf byte qwrite V qw_bytes L (impl_mr I) _ X).
Qed.

(** ** Non-vacuity: the RFC profiles *)

Theorem pcontract_spec q : PContract (spec q) q.
Proof.
  split; [exact (proj1 (spec_wellformed_plus q))|]. exists (fun _ => q). split.
  - intros x r rest c _ E. exists r, c. split; [exact E|]. split; [apply req_sim_refl|auto].
  - intros x _ i _ F. exact F.
Qed.

Corollary pes09_spec q s t : ExecH1 (spec q) qw_ok (s :: t) -> SDSafeH1 (spec q) s t.
Proof. exact (pes09_h1 (spec q) q qw_ok s t (pcontract_spec q) (compatB_ok q)). Qed.

(** ** The streaming back end of ES290/ES350 *)

Section Stream.
  Variables (H R : Type).
  Variable fin : H -> bytes -> list field -> option R.
  Variable Tf : R -> bytes.
  (** The translation's legal outputs are writes of [L]. *)
  Variable tw : R -> qwrite.
  Variable L : lang.
  Hypothesis tw_bytes : forall q, qw_bytes (tw q) = Tf q.
  Hypothesis tw_lang : forall q, ESStreamLife.Legal H R (list field) fin q -> L (tw q).

  Definition tobs (q : R) (v : V) : Prop := v = qw_view (tw q).

  Theorem pes_faith I b : Contract all_inputs I b -> CompatB b L ->
    ESStreamLife.Faith H R (list field) V fin Tf (impl_mr I) tobs.
  Proof.
    intros Ct Cb. split.
    - destruct Ct as (ch & Ra & _). exact (readsas_nil I (ex_intro _ ch Ra)).
    - intros q y v r c Lg E. rewrite <- tw_bytes in E.
      destruct (pes_nodiscard I b L Ct Cb (tw q) y v r c (tw_lang q Lg) E) as (-> & ->). split; reflexivity.
  Qed.

  Theorem pes_stab I : WellFormed I -> ESStreamLife.Stab V (impl_mr I).
  Proof. exact (pes_stable I). Qed.
End Stream.

(** ** Boundaries *)

(** A safety statement: a reader that refuses everything satisfies every
    premise, and commits nothing. *)
Definition I_rej : Coverage.parser := fun _ => OReject 400.

Theorem pes_vacuous b L s t :
  PContract I_rej b /\ (ExecH1 I_rej L (s :: t) -> s_got _ _ _ s = []).
Proof.
  split.
  - split; [split; [|split]|].
    + intros x r rest c E. discriminate E.
    + intros x r rest c E. discriminate E.
    + split; [intros x y r rest c E; discriminate E|intros x y st0 E; exact E].
    + exists (fun _ => b). split; [intros x r rest c _ E; discriminate E|intros x _ i _ F; exact F].
  - intros X. pose proof (exec_reach _ _ _ _ _ _ s t X) as Rs. clear X. induction Rs as [|s0 e s1 _ IH St]; [reflexivity|].
    destruct St as [s0 w0 _ _|s0 w0 k _ _ _|s0 d _ _|s0 q r c _ Em|s0 _ _|s0|s0 _ _]; cbn [s_got]; try exact IH.
    discriminate Em.
Qed.

(** [CompatB] cannot be dropped: [spec strict] satisfies its own contract
    and is well formed, but [w_short] says it carries one byte of body
    while its bytes have no Content-Length; the reader takes an empty body
    and leaves that byte as the rest, so it is not faithful to the write. *)
Definition w_short : qwrite := mkQw (fun _ => []) [x47] [x2f] [([x48; x6f; x73; x74], [x61])] QLen [x41].

Theorem contract_not_compat :
  PContract (spec strict) strict /\
  impl_mr (spec strict) (qw_bytes w_short) = MAcc ([x47], [x2f], []) [x41] false /\
  ~ faithful_tr qw_bytes qw_view eq (fun w => w = w_short) (impl_mr (spec strict)) /\
  ~ CompatB strict (fun w => w = w_short).
Proof.
  assert (E : impl_mr (spec strict) (qw_bytes w_short ++ []) = MAcc ([x47], [x2f], []) [x41] false) by (vm_compute; reflexivity).
  split; [exact (pcontract_spec strict)|]. split; [rewrite app_nil_r in E; exact E|]. split.
  - intros [_ F]. destruct (F w_short [] _ _ _ eq_refl E) as [Hv _]. unfold qw_view in Hv. cbn in Hv. inversion Hv.
  - intros Cb. destruct (pes_faithful (spec strict) strict _ (proj2 (pcontract_spec strict)) Cb) as [_ F].
    destruct (F w_short [] _ _ _ eq_refl E) as [Hv _]. unfold qw_view in Hv. cbn in Hv. inversion Hv.
Qed.
