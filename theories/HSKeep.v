(** * HS-IV-C2: a commit guard, the head stage, and two different answers

    Read this header before the theorems: the review of HS-IV-C2
    (HS-F51-F56) narrowed what the results here may be read as saying, and
    the corrections are recorded in place rather than by deleting anything.
    The baseline is kept intact; see [theories/HSObs.v] (HS-IV-C2-R) for
    the audit.

    HS-IV-C1 added response events and found them conservative: they change
    no request-direction state, and the two domains have the same
    observations (HSResp.life_rel_same_obs).  This file adds two mechanisms
    that do change request-direction behaviour.

    - The *head stage* (HS111): a receiver marks a request's head stage
      before it may answer that request ([KS_head], [KS_prov],
      [KS_final]).  HS-F53: this is an *abstract stage marker*.  Its
      premise is [k_pos s < k_read s], which says only that some read byte
      is not yet logically consumed.  It does **not** say the request line
      is parsed, that the complete head has arrived, that the method and
      target are determined, or that the head is well formed.  So HS-O17
      splits: bytes have arrived before a response (proved,
      [k_resp_arrived]); the request being answered has begun arriving
      (proved under this theorem's premises, [k_head_arrival]); the
      complete head has been confirmed (OPEN, HS-O17c).
    - *Abandoning pending bytes* (HS114): a receiver that has already
      answered the request in flight may advance its consumption pointer
      without committing a request ([KS_abandon]).  HS-F52: the event skips
      *pending bytes*, whatever they are - head bytes included - so it is
      not a formalisation of "did not read the content".

    The step relation is parameterised by [strict].  With [strict = true] a
    commit requires [k_skip s = 0]: after abandoning bytes the receiver may
    not serve a request on that connection.  HS-F52: call this what it is,
    a *commit guard*.  Its correspondence with RFC 9112 9.3 ("read the
    entire request message body, or close the connection") is **not
    established**: 9.3 is about the content, the guard is about any skipped
    bytes, and the witness below skips the head bytes of a request whose
    content is empty ([HSObs.msg_get_content_empty]).  HS-O18 is reopened.

    The two domains get different answers (HS119):
    - [hs_keep_no]: with the guard, NO - no additional safety condition,
      the same admission condition as HS-IV-B ([HSRel.ProtoRel]) plus a
      compliant sender.
    - [hs_keep_yes]: without the guard, YES - a reachable execution whose
      chain observation has a boundary violation.  HS-F51: this is a
      violation *of the observation as SD 1.0's H1 instance computes it*,
      and [HSObs] shows the footprint the execution itself gives satisfies
      [HopSI], so the witness is registered as
      MODEL_OBSERVATION_VIOLATION, not as a protocol-level smuggling
      state.  What stands without qualification is
      [hs_keep_guard_separation]: these two formal domains, differing in
      one execution constraint, have different safety conclusions under
      the current observation.
    - HS-F54: nothing here says the guard is necessary for *every* safe
      model.  The separation is about these two domains.

    What is still not here (HS120): response content and status codes, a
    receiver whose request processing is *driven* by its responses beyond
    the head stage, Expect/100-continue's own semantics (HS-F55: only the
    waiting condition is expressible, [ExpectWait], and no theorem here
    uses it), close/write races, CONNECT and upgrade. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto HSRel HSResp.
Import ListNotations.

(** ** HS111: the state

    H1-v8's four positions, plus the head stage [k_head] (how many request
    heads have been parsed), the response bookkeeping of HS-IV-C1, and
    [k_skip] - bytes the receiver consumed without committing a request. *)
Record kst := KS {
  k_sent : nat; k_deliv : nat; k_read : nat; k_pos : nat;
  k_ends : list nat; k_open : bool;
  k_head : nat; k_prov : list nat; k_fin : nat; k_skip : nat }.

Inductive KEv := KWrite (n : nat) | KDeliver (n : nat) | KRead (n : nat)
  | KCommit (m : bytes) | KHead | KProv (i : nat) | KFinal (i : nat)
  | KAbandon (n : nat) | KAbort | KClose.

Definition c_of_k (s : kst) : cst :=
  CS (k_sent s) (k_deliv s) (k_read s) (k_pos s) (k_ends s) (k_open s).

Definition kbuf (ws : list bytes) (s : kst) : bytes := cbuf ws (c_of_k s).

(** ** HS112, HS113, HS114, HS115: the steps

    [KS_head] is the head stage: the request in flight is the one with
    index [length (k_ends s)], its head may be parsed once, and only if a
    byte of it has arrived ([k_pos s < k_read s]).  [KS_commit] requires
    that head ([k_head s = S (length (k_ends s))]), so a request is never
    committed without having been parsed.  [KS_prov] and [KS_final] answer
    request [k_fin s], and only a request whose head is parsed. *)
Inductive KStep (strict : bool) (ws : list bytes) (R : rrel)
  : kst -> KEv -> kst -> Prop :=
| KS_write s n :
    k_open s = true -> k_sent s + n <= length (xs ws) ->
    KStep strict ws R s (KWrite n)
      (KS (k_sent s + n) (k_deliv s) (k_read s) (k_pos s) (k_ends s) true
          (k_head s) (k_prov s) (k_fin s) (k_skip s))
| KS_deliver s n :
    k_open s = true -> k_deliv s + n <= k_sent s ->
    KStep strict ws R s (KDeliver n)
      (KS (k_sent s) (k_deliv s + n) (k_read s) (k_pos s) (k_ends s) true
          (k_head s) (k_prov s) (k_fin s) (k_skip s))
| KS_read s n :
    k_open s = true -> k_read s + n <= k_deliv s ->
    KStep strict ws R s (KRead n)
      (KS (k_sent s) (k_deliv s) (k_read s + n) (k_pos s) (k_ends s) true
          (k_head s) (k_prov s) (k_fin s) (k_skip s))
| KS_head s :
    k_open s = true -> k_head s = length (k_ends s) -> k_pos s < k_read s ->
    KStep strict ws R s KHead
      (KS (k_sent s) (k_deliv s) (k_read s) (k_pos s) (k_ends s) true
          (S (k_head s)) (k_prov s) (k_fin s) (k_skip s))
| KS_commit s m rest :
    k_open s = true -> k_head s = S (length (k_ends s)) ->
    (strict = true -> k_skip s = 0) ->
    R (kbuf ws s) m rest ->
    KStep strict ws R s (KCommit m)
      (KS (k_sent s) (k_deliv s) (k_read s)
          (k_pos s + (length (kbuf ws s) - length rest))
          (k_ends s ++ [k_pos s + (length (kbuf ws s) - length rest)]) true
          (k_head s) (k_prov s) (k_fin s) (k_skip s))
| KS_prov s i :
    k_open s = true -> i = k_fin s -> k_fin s < k_head s ->
    KStep strict ws R s (KProv i)
      (KS (k_sent s) (k_deliv s) (k_read s) (k_pos s) (k_ends s) true
          (k_head s) (k_prov s ++ [i]) (k_fin s) (k_skip s))
| KS_final s i :
    k_open s = true -> i = k_fin s -> k_fin s < k_head s ->
    KStep strict ws R s (KFinal i)
      (KS (k_sent s) (k_deliv s) (k_read s) (k_pos s) (k_ends s) true
          (k_head s) (k_prov s) (S (k_fin s)) (k_skip s))
| KS_abandon s n :
    k_open s = true -> k_fin s = S (length (k_ends s)) ->
    0 < n -> k_pos s + n <= k_read s ->
    KStep strict ws R s (KAbandon n)
      (KS (k_sent s) (k_deliv s) (k_read s) (k_pos s + n) (k_ends s) true
          (k_head s) (k_prov s) (k_fin s) (k_skip s + n))
| KS_abort s :
    k_open s = true ->
    KStep strict ws R s KAbort
      (KS (k_sent s) (k_deliv s) (k_read s) (k_pos s) (k_ends s) false
          (k_head s) (k_prov s) (k_fin s) (k_skip s))
| KS_close s :
    KStep strict ws R s KClose
      (KS (k_sent s) (k_deliv s) (k_read s) (k_pos s) (k_ends s) false
          (k_head s) (k_prov s) (k_fin s) (k_skip s)).

Definition KInit (s : kst) : Prop := s = KS 0 0 0 0 [] true 0 [] 0 0.
Definition KReach (strict : bool) (ws : list bytes) (R : rrel) : kst -> Prop :=
  Reach kst KEv KInit (KStep strict ws R).

(** ** HS113: the stage invariants

    None of these needs anything from the protocol. *)
Definition KOrd (ws : list bytes) (s : kst) : Prop :=
  k_pos s <= k_read s /\ k_read s <= k_deliv s /\ k_deliv s <= k_sent s /\
  k_sent s <= length (xs ws).

Definition KStage (s : kst) : Prop :=
  length (k_ends s) <= k_head s /\ k_head s <= S (length (k_ends s)) /\
  k_fin s <= k_head s /\ k_skip s <= k_pos s /\
  (0 < k_head s -> 0 < k_read s) /\
  Forall (fun i => i < k_head s) (k_prov s).


Lemma k_inv strict ws R s : KReach strict ws R s -> KOrd ws s /\ KStage s.
Proof.
  apply (ind_invariant kst KEv KInit (KStep strict ws R)
           (fun s => KOrd ws s /\ KStage s)). split.
  - intros s' ->. unfold KOrd, KStage. cbn. repeat split; try lia. constructor.
  - intros s0 e s' H Hst. destruct H as ((Hp & Hr & Hd & Hs) & A & B & C & D & E & F).
    unfold KOrd, KStage in *.
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                    |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 n Ho Ef Ln L|s1 Ho|s1];
      cbn [k_sent k_deliv k_read k_pos k_ends k_head k_prov k_fin k_skip] in *.
    + repeat split; try lia. exact F.
    + repeat split; try lia. exact F.
    + repeat split; try lia. exact F.
    + repeat split; try lia. rewrite Forall_forall in F |- *. intros j Hj. specialize (F j Hj). lia.
    + assert (Lb : length (kbuf ws s1) <= k_read s1 - k_pos s1).
      { unfold kbuf, cbuf, c_of_k. cbn [c_pos c_read].
        rewrite length_skipn, length_firstn. lia. }
      rewrite length_app. cbn [length]. repeat split; try lia.
      rewrite Forall_forall in F |- *. intros j Hj. specialize (F j Hj). lia.
    + repeat split; try lia. apply Forall_app. split; [exact F|].
      constructor; [lia|constructor].
    + repeat split; try lia. exact F.
    + repeat split; try lia. exact F.
    + repeat split; try lia. exact F.
    + repeat split; try lia. exact F.
Qed.

Lemma k_ord strict ws R s : KReach strict ws R s -> KOrd ws s.
Proof. intros HR. exact (proj1 (k_inv strict ws R s HR)). Qed.

Lemma k_stage strict ws R s : KReach strict ws R s -> KStage s.
Proof. intros HR. exact (proj2 (k_inv strict ws R s HR)). Qed.

(** HS-O17 closes: a response is only permitted for a request that has
    begun arriving.  [k_fin] and [k_prov] can only move once a head has
    been parsed, and a head can only be parsed once a byte has been read. *)
Corollary k_resp_arrived strict ws R s :
  KReach strict ws R s -> 0 < k_fin s \/ k_prov s <> [] -> 0 < k_read s.
Proof.
  intros HR [Hf|Hp]; destruct (k_stage strict ws R s HR) as (_ & _ & Cf & _ & E & F).
  - apply E. lia.
  - apply E. destruct (k_prov s) as [|i l]; [exfalso; exact (Hp eq_refl)|].
    inversion F as [|x l' Hx _]; subst. lia.
Qed.

(** A commit needs a byte: an admitted relation cannot fire on empty input
    ([HSRel.rel_rfc_empty]), so the head stage never blocks a receiver that
    could commit. *)
Lemma rel_commit_pos ws R s m rest :
  ProtoRel R -> COrd ws s -> R (cbuf ws s) m rest -> c_pos s < c_read s.
Proof.
  intros HP (Hp & Hr & Hd & Hs) HRc. apply HP in HRc.
  destruct (Nat.le_gt_cases (c_read s) (c_pos s)) as [Le|Lt]; [|exact Lt].
  exfalso.
  assert (Eb : cbuf ws s = []).
  { unfold cbuf. apply length_zero_iff_nil.
    rewrite length_skipn, length_firstn, Nat.min_l by lia. lia. }
  rewrite Eb in HRc. exact (rel_rfc_empty m rest HRc).
Qed.

(** ** HS112: HS-IV-B embeds, head stage and all

    Every HS-IV-B execution is an execution here: insert the head event
    before each commit.  So the domain is not smaller than HS-IV-B's, in
    either mode. *)
Definition k_of_c (s : cst) : kst :=
  KS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) (c_open s)
     (length (c_ends s)) [] 0 0.

Theorem rreach_to_kreach strict ws R s :
  ProtoRel R -> RReach ws R s -> KReach strict ws R (k_of_c s).
Proof.
  intros HP HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit. unfold KInit, k_of_c. rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho|s1].
    + eapply RNext; [exact IH|]. exact (KS_write strict ws R (k_of_c s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (KS_deliver strict ws R (k_of_c s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (KS_read strict ws R (k_of_c s1) n Ho L).
    + assert (Lp : c_pos s1 < c_read s1)
        by exact (rel_commit_pos ws R s1 m rest HP (rel_ord ws R s1 HR) HRc).
      assert (RH : KReach strict ws R
                     (KS (c_sent s1) (c_deliv s1) (c_read s1) (c_pos s1)
                         (c_ends s1) true (S (length (c_ends s1))) [] 0 0)).
      { eapply RNext; [exact IH|].
        exact (KS_head strict ws R (k_of_c s1) Ho eq_refl Lp). }
      eapply RNext; [exact RH|].
      assert (Eb : kbuf ws (KS (c_sent s1) (c_deliv s1) (c_read s1) (c_pos s1)
                               (c_ends s1) true (S (length (c_ends s1))) [] 0 0)
                   = cbuf ws s1) by reflexivity.
      assert (Ek : k_of_c (CS (c_sent s1) (c_deliv s1) (c_read s1)
                      (c_pos s1 + (length (cbuf ws s1) - length rest))
                      (c_ends s1 ++ [c_pos s1 + (length (cbuf ws s1) - length rest)])
                      true)
              = KS (c_sent s1) (c_deliv s1) (c_read s1)
                   (c_pos s1 + (length (cbuf ws s1) - length rest))
                   (c_ends s1 ++ [c_pos s1 + (length (cbuf ws s1) - length rest)]) true
                   (S (length (c_ends s1))) [] 0 0).
      { unfold k_of_c. cbn [c_sent c_deliv c_read c_pos c_ends c_open].
        rewrite length_app. cbn [length]. rewrite Nat.add_1_r. reflexivity. }
      rewrite Ek.
      exact (KS_commit strict ws R
               (KS (c_sent s1) (c_deliv s1) (c_read s1) (c_pos s1) (c_ends s1) true
                   (S (length (c_ends s1))) [] 0 0)
               m rest eq_refl eq_refl (fun _ => eq_refl) HRc).
    + eapply RNext; [exact IH|]. exact (KS_abort strict ws R (k_of_c s1) Ho).
    + eapply RNext; [exact IH|]. exact (KS_close strict ws R (k_of_c s1)).
Qed.

(** ** HS115, HS118: the observation, and what 9.3 buys

    The observation is H1-v8's, on the projection that forgets the head
    stage, the response bookkeeping and the abandoned bytes.  [kerase] puts
    the consumption pointer back on the message boundary, which is where it
    is whenever nothing has been abandoned. *)
Definition kpi (ws : list bytes) (s : kst) : hop nat := cpi ws (c_of_k s).

Definition kerase (s : kst) : cst :=
  CS (k_sent s) (k_deliv s) (k_read s) (k_pos s - k_skip s) (k_ends s) (k_open s).

Lemma kpi_erase ws s : kpi ws s = cpi ws (kerase s).
Proof. reflexivity. Qed.

Lemma kpi_blind ws s s' :
  k_sent s = k_sent s' -> k_ends s = k_ends s' -> kpi ws s = kpi ws s'.
Proof.
  intros Es Ee. unfold kpi, cpi, z_of_c, zpi, c_of_k. cbn [c_sent c_ends].
  rewrite Es, Ee. reflexivity.
Qed.

(** With 9.3 in force, every reachable state erases to an HS-IV-B state:
    the abandoned bytes are the *only* difference, and no commit follows
    them. *)
Theorem kreach_erase ws R s : KReach true ws R s -> RReach ws R (kerase s).
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit. unfold CInit, kerase. rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                    |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 n Ho Ef Ln L|s1 Ho|s1].
    + eapply RNext; [exact IH|]. exact (RS_write ws R (kerase s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_deliver ws R (kerase s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_read ws R (kerase s1) n Ho L).
    + unfold kerase. cbn [k_sent k_deliv k_read k_pos k_ends k_open k_skip].
      rewrite <- Ho. exact IH.
    + assert (Hs0 : k_skip s1 = 0) by exact (Hsk eq_refl).
      assert (Eb : kbuf ws s1 = cbuf ws (kerase s1)).
      { unfold kbuf, kerase, c_of_k, cbuf. cbn [c_pos c_read].
        rewrite Hs0, Nat.sub_0_r. reflexivity. }
      assert (HRc' : R (cbuf ws (kerase s1)) m rest) by (rewrite <- Eb; exact HRc).
      eapply RNext; [exact IH|].
      assert (Ee : kerase (KS (k_sent s1) (k_deliv s1) (k_read s1)
                      (k_pos s1 + (length (kbuf ws s1) - length rest))
                      (k_ends s1 ++ [k_pos s1 + (length (kbuf ws s1) - length rest)])
                      true (k_head s1) (k_prov s1) (k_fin s1) (k_skip s1))
              = CS (c_sent (kerase s1)) (c_deliv (kerase s1)) (c_read (kerase s1))
                  (c_pos (kerase s1) + (length (cbuf ws (kerase s1)) - length rest))
                  (c_ends (kerase s1)
                     ++ [c_pos (kerase s1) + (length (cbuf ws (kerase s1)) - length rest)])
                  true).
      { rewrite Eb. unfold kerase.
        cbn [c_sent c_deliv c_read c_pos c_ends k_sent k_deliv k_read k_pos k_ends k_skip].
        rewrite Hs0. rewrite !Nat.sub_0_r. reflexivity. }
      rewrite Ee.
      exact (RS_commit ws R (kerase s1) m rest Ho HRc').
    + unfold kerase. cbn [k_sent k_deliv k_read k_pos k_ends k_open k_skip].
      rewrite <- Ho. exact IH.
    + unfold kerase. cbn [k_sent k_deliv k_read k_pos k_ends k_open k_skip].
      rewrite <- Ho. exact IH.
    + assert (Ee : kerase (KS (k_sent s1) (k_deliv s1) (k_read s1) (k_pos s1 + n)
                      (k_ends s1) true (k_head s1) (k_prov s1) (k_fin s1) (k_skip s1 + n))
              = kerase s1).
      { unfold kerase. cbn [k_sent k_deliv k_read k_pos k_ends k_open k_skip].
        replace (k_pos s1 + n - (k_skip s1 + n)) with (k_pos s1 - k_skip s1) by lia.
        rewrite Ho. reflexivity. }
      rewrite Ee. exact IH.
    + eapply RNext; [exact IH|]. exact (RS_abort ws R (kerase s1) Ho).
    + eapply RNext; [exact IH|]. exact (RS_close ws R (kerase s1)).
Qed.

(** ** HS115: with 9.3, the boundary invariant still holds

    The abandoned bytes are the whole gap between the consumption pointer
    and the message boundary.  In particular, when nothing was abandoned
    the pointer is exactly on a boundary, as in HS-IV-B. *)
Theorem k_boundary ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach true ws R s ->
    k_ends s = firstn (length (k_ends s)) (xc ws) /\
    k_pos s = xlen (length (k_ends s)) ws + k_skip s /\
    length (k_ends s) <= length ws.
Proof.
  intros HP Hws HR.
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach ws (be_spec lenient_req) (kerase s)).
  { apply rel_in_proto.
    exact (rreach_mono ws R RelRfc HP (kerase s) (kreach_erase ws R s HR)). }
  destruct (c_boundary ws (be_spec lenient_req) SpecSends spec_sends_frames
              spec_sends_nonempty Hws Hbd Hrs (kerase s) HC) as (Ee & Ep & Lk).
  cbn [c_ends c_pos kerase] in Ee, Ep, Lk.
  destruct (k_inv true ws R s HR) as (_ & _ & _ & _ & D & _).
  split; [exact Ee|]. split; [lia|exact Lk].
Qed.

(** ** HS111: a head is parsed only after a byte of that request arrives

    At the step that parses request [i]'s head, [i = k_head s] and the read
    pointer is past that request's first byte.  This is HS-O17's content,
    now a theorem rather than an open obligation. *)
Theorem k_head_arrival ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach true ws R s -> k_skip s = 0 ->
  k_head s = length (k_ends s) -> k_pos s < k_read s ->
  xlen (k_head s) ws < k_read s.
Proof.
  intros HP Hws HR H0 Eh Lp.
  destruct (k_boundary ws R s HP Hws HR) as (_ & Ep & _).
  rewrite Eh. rewrite H0, Nat.add_0_r in Ep. lia.
Qed.

(** ** HS117: closing is terminal

    Every other step requires [k_open s = true], so after a close the only
    step available is another close, which changes nothing. *)
Theorem k_close_terminal strict ws R s e s' :
  k_open s = false -> KStep strict ws R s e s' -> e = KClose /\ s' = s.
Proof.
  intros Hc Hst.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1]; try (rewrite Hc in Ho; discriminate).
  split; [reflexivity|]. destruct s1. cbn in Hc. rewrite Hc. reflexivity.
Qed.

(** ** HS119: the execution domain and the fourth binary conclusion *)
Record kexec := KE {
  ke_n : nat;
  ke_ws : nat -> list bytes;
  ke_R : nat -> rrel;
  ke_st : nat -> kst }.

Definition KeepExec (strict : bool) (t : kexec) : Prop :=
  forall k, k <= ke_n t ->
    Forall SpecSends (ke_ws t k) /\ ProtoRel (ke_R t k) /\
    KReach strict (ke_ws t k) (ke_R t k) (ke_st t k).

Definition kobs (t : kexec) : forall k, hop nat :=
  fun k => kpi (ke_ws t k) (ke_st t k).

(** With RFC 9112 9.3 in force: NO, with no additional safety condition.
    The admission condition is HS-IV-B's, plus the sender's compliance;
    9.3 is a *protocol* condition on the receiver's steps, not a safety
    predicate on the observation. *)
Theorem hs_keep_no : HSNo (KeepExec true) ke_n kobs.
Proof.
  apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & HP & HR).
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach (ke_ws t k) (be_spec lenient_req) (kerase (ke_st t k))).
  { apply rel_in_proto.
    exact (rreach_mono (ke_ws t k) (ke_R t k) RelRfc HP (kerase (ke_st t k))
             (kreach_erase (ke_ws t k) (ke_R t k) (ke_st t k) HR)). }
  unfold kobs. rewrite kpi_erase.
  exact (cpi_boundary (ke_ws t k) (be_spec lenient_req) SpecSends spec_sends_frames
           spec_sends_nonempty Hws Hbd Hrs (kerase (ke_st t k)) HC).
Qed.

Corollary hs_keep_not_yes : ~ HSYes (KeepExec true) ke_n kobs.
Proof. apply hs_no_iff. exact hs_keep_no. Qed.

(** ** HS119: without 9.3, YES - the fourth binary conclusion is negative

    Two complete requests are written and read.  The receiver parses the
    first request's head, answers it (RFC 9110 10.1.1 permits that), then
    abandons its bytes and commits the *second* request.  Every commit it
    makes is one the protocol relation permits - the admission condition is
    untouched - yet the hop it produces claims one request spanning both of
    the sender's messages.  That is a boundary violation.

    The only premise that rules this out is [strict = true]: the commit
    guard forbids committing after bytes were abandoned.  HS-F52: the bytes
    abandoned here are request 0's *head* bytes, and that request's content
    is empty ([HSObs.msg_get_content_empty]), so this execution does not
    exhibit a receiver that failed to read a request content; HS-F51: and
    the boundary violation below is a property of the computed observation,
    not of the execution's own footprints ([HSObs]). *)
Definition kg : nat := length msg_get.
Definition kL : nat := length (xs ws1).

Lemma xs_ws1 : xs ws1 = msg_get ++ msg_get.
Proof. unfold ws1, xs. cbn [flat_map]. rewrite app_nil_r. reflexivity. Qed.

Lemma kL_kg : kL = kg + kg.
Proof. unfold kL, kg. rewrite xs_ws1, length_app. reflexivity. Qed.

Lemma kg_pos : 0 < kg.
Proof. pose proof ws1_len as L. pose proof kL_kg as E. unfold kL in E. lia. Qed.

Definition ks_bad : kst := KS kL kL kL kL [kL] true 1 [] 1 kg.

Lemma kbuf_bad :
  kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg) = msg_get.
Proof.
  unfold kbuf, cbuf, c_of_k. cbn [c_pos c_read k_pos k_read]. unfold kL.
  rewrite firstn_all, xs_ws1. unfold kg.
  rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Lemma ks_bad_reach : KReach false ws1 RelRfc ks_bad.
Proof.
  pose proof kg_pos as Lg. pose proof kL_kg as Ekl.
  assert (R1 : KReach false ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [apply RInit; reflexivity|].
    assert (E : KS kL 0 0 0 [] true 0 [] 0 0
                = KS (0 + kL) 0 0 0 [] true 0 [] 0 0) by (f_equal; lia).
    rewrite E.
    exact (KS_write false ws1 RelRfc (KS 0 0 0 0 [] true 0 [] 0 0) kL eq_refl
             ltac:(cbn; unfold kL; lia)). }
  assert (R2 : KReach false ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R1|].
    assert (E : KS kL kL 0 0 [] true 0 [] 0 0
                = KS kL (0 + kL) 0 0 [] true 0 [] 0 0) by (f_equal; lia).
    rewrite E.
    exact (KS_deliver false ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0) kL eq_refl
             ltac:(cbn; lia)). }
  assert (R3 : KReach false ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R2|].
    assert (E : KS kL kL kL 0 [] true 0 [] 0 0
                = KS kL kL (0 + kL) 0 [] true 0 [] 0 0) by (f_equal; lia).
    rewrite E.
    exact (KS_read false ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0) kL eq_refl
             ltac:(cbn; lia)). }
  assert (R4 : KReach false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0)).
  { eapply RNext; [exact R3|].
    exact (KS_head false ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0) eq_refl eq_refl
             ltac:(cbn; lia)). }
  assert (R5 : KReach false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0)).
  { eapply RNext; [exact R4|].
    exact (KS_final false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0) 0 eq_refl eq_refl
             ltac:(cbn; lia)). }
  assert (R6 : KReach false ws1 RelRfc (KS kL kL kL kg [] true 1 [] 1 kg)).
  { eapply RNext; [exact R5|].
    assert (E : KS kL kL kL kg [] true 1 [] 1 kg
                = KS kL kL kL (0 + kg) [] true 1 [] 1 (0 + kg)) by (f_equal; lia).
    rewrite E.
    exact (KS_abandon false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0) kg eq_refl
             eq_refl Lg ltac:(cbn; lia)). }
  destruct (be_spec_lenient_accepts msg_get [] msg_get_sends) as (m & tg & b & He).
  rewrite app_nil_r in He.
  assert (HRc : RelRfc (kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg)) m []).
  { rewrite kbuf_bad. apply rel_rfc_iff. exists tg, b. exact He. }
  eapply RNext; [exact R6|].
  assert (E : ks_bad
              = KS kL kL kL
                  (kg + (length (kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg))
                         - length (@nil byte)))
                  ([] ++ [kg + (length (kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg))
                                - length (@nil byte))]) true 1 [] 1 kg).
  { rewrite kbuf_bad. unfold ks_bad, kg. cbn [length app].
    rewrite Nat.sub_0_r. rewrite Ekl. unfold kg. reflexivity. }
  rewrite E.
  exact (KS_commit false ws1 RelRfc (KS kL kL kL kg [] true 1 [] 1 kg) m []
           eq_refl eq_refl ltac:(discriminate) HRc).
Qed.

Lemma kpi_bad : kpi ws1 ks_bad = Hop (h1_w (xc ws1)) (h1_r [kL] [kL]).
Proof.
  assert (L2 : 2 <= xfull ws1 kL).
  { apply xfull_ge; [|unfold ws1; cbn [length]; lia].
    unfold xlen, kL. rewrite firstn_all2 by (unfold ws1; cbn [length]; lia). lia. }
  assert (E2 : firstn (xfull ws1 kL) (xc ws1) = xc ws1).
  { apply firstn_all2. rewrite xc_length. unfold ws1 in *. cbn [length] in *. lia. }
  unfold kpi, cpi, zpi, z_of_c, c_of_k, ks_bad.
  cbn [z_sent z_ends c_sent c_ends k_sent k_ends]. rewrite E2. reflexivity.
Qed.

Theorem kpi_bad_violates : ~ HopSI (kpi ws1 ks_bad).
Proof.
  rewrite kpi_bad. unfold HopSI. cbn [hw hr]. intros HSI.
  assert (Ne : forall j, j < length [kL] -> ms [kL] j < nth j [kL] 0).
  { intros j Lj. cbn [length] in Lj. destruct j as [|j]; [|lia].
    unfold ms, prev, kL. cbn [nth]. pose proof ws1_len as L. lia. }
  apply (proj1 (h1_si_formula (xc ws1) [kL] [kL] Ne)) in HSI.
  destruct (HSI 0 ltac:(cbn [length]; lia)) as (i & Li & Ea & Eb).
  rewrite xc_length in Li. unfold ws1 in Li. cbn [length] in Li.
  pose proof kg_pos as Lg. pose proof kL_kg as Ekl.
  assert (Exc : xc ws1 = [kg; kL]).
  { unfold xc, ws1. cbn [length List.seq map]. unfold xlen, kg, kL.
    cbn [firstn]. rewrite xs_ws1.
    assert (E1 : xs [msg_get] = msg_get) by (unfold xs; cbn [flat_map]; apply app_nil_r).
    rewrite E1, length_app. reflexivity. }
  rewrite Exc in Ea, Eb. destruct i as [|[|i]].
  - revert Eb. unfold ms, prev. cbn [nth]. lia.
  - revert Ea. unfold ms, prev. cbn [nth]. lia.
  - cbn [length] in Li. lia.
Qed.

Definition t_bad : kexec := KE 0 (fun _ => ws1) (fun _ => RelRfc) (fun _ => ks_bad).

Theorem hs_keep_yes : HSYes (KeepExec false) ke_n kobs.
Proof.
  exists t_bad. split.
  - intros k _. cbn [ke_ws ke_R ke_st t_bad].
    split; [exact ws1_sends|]. split; [intros x m rest H; exact H|exact ks_bad_reach].
  - exists 0. split; [cbn [ke_n t_bad]; lia|]. left.
    unfold kobs. cbn [ke_ws ke_st t_bad]. exact kpi_bad_violates.
Qed.

(** The same state is *not* reachable with 9.3 in force: the receiver that
    obeys 9.3 can abandon the content, but then it cannot commit again, so
    the reader's boundaries stay a prefix of the writer's. *)
Theorem ks_bad_not_strict : ~ KReach true ws1 RelRfc ks_bad.
Proof.
  intros HR.
  destruct (k_boundary ws1 RelRfc ks_bad (fun x m rest H => H) ws1_sends HR)
    as (Ee & _ & _).
  cbn [k_ends ks_bad length] in Ee.
  assert (Exc : xc ws1 = [kg; kL]).
  { unfold xc, ws1. cbn [length List.seq map]. unfold xlen, kg, kL.
    cbn [firstn]. rewrite xs_ws1.
    assert (E1 : xs [msg_get] = msg_get) by (unfold xs; cbn [flat_map]; apply app_nil_r).
    rewrite E1, length_app. reflexivity. }
  rewrite Exc in Ee. cbn [firstn] in Ee.
  injection Ee as Ekg. pose proof kg_pos as Lg. pose proof kL_kg as Ekl. lia.
Qed.

(** ** HS119, HS120: the answer

    Two formal execution domains that differ in one execution constraint -
    the commit guard - get different answers under the current observation.
    HS-F52: this is a *separation between two models*, not a proof that RFC
    9112 9.3 is necessary for HTTP/1.1 safety; HS-F51: the negative side is
    a violation of the computed observation, audited in [theories/HSObs.v]. *)
Theorem hs_keep_guard_separation :
  HSNo (KeepExec true) ke_n kobs /\ HSYes (KeepExec false) ke_n kobs.
Proof. split; [exact hs_keep_no|exact hs_keep_yes]. Qed.

(** ** HS117, HS120: the strict domain is not empty

    Two hops, two requests each, all committed, request 0 answered with an
    interim and a final response, request 1 with a final response - and no
    byte abandoned, so 9.3 is satisfied the first way. *)
Definition ks_full : kst :=
  KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full) (c_pos cs_full)
     (c_ends cs_full) (c_open cs_full) 2 [0] 2 0.

Lemma ks_full_reach : KReach true ws0 RelRfc ks_full.
Proof.
  assert (HRr : RReach ws0 RelRfc cs_full).
  { apply (rreach_mono ws0 (rel_of_backend (be_spec lenient_req)) RelRfc).
    - intros x m rest H. exact (proj2 (rel_rfc_iff x m rest) H).
    - exact (rreach_of_creach ws0 (be_spec lenient_req) cs_full cs_full_reach). }
  assert (R0 : KReach true ws0 RelRfc
                 (KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full)
                     (c_pos cs_full) (c_ends cs_full) (c_open cs_full) 2 [] 0 0)).
  { exact (rreach_to_kreach true ws0 RelRfc cs_full (fun x m rest H => H) HRr). }
  assert (R1 : KReach true ws0 RelRfc
                 (KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full)
                     (c_pos cs_full) (c_ends cs_full) (c_open cs_full) 2 [0] 0 0)).
  { eapply RNext; [exact R0|].
    exact (KS_prov true ws0 RelRfc
             (KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full)
                 (c_pos cs_full) (c_ends cs_full) (c_open cs_full) 2 [] 0 0)
             0 eq_refl eq_refl ltac:(cbn; lia)). }
  assert (R2 : KReach true ws0 RelRfc
                 (KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full)
                     (c_pos cs_full) (c_ends cs_full) (c_open cs_full) 2 [0] 1 0)).
  { eapply RNext; [exact R1|].
    exact (KS_final true ws0 RelRfc
             (KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full)
                 (c_pos cs_full) (c_ends cs_full) (c_open cs_full) 2 [0] 0 0)
             0 eq_refl eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R2|].
  exact (KS_final true ws0 RelRfc
           (KS (c_sent cs_full) (c_deliv cs_full) (c_read cs_full)
               (c_pos cs_full) (c_ends cs_full) (c_open cs_full) 2 [0] 1 0)
           1 eq_refl eq_refl ltac:(cbn; lia)).
Qed.

Definition t_keep : kexec := KE 1 (fun _ => ws0) (fun _ => RelRfc) (fun _ => ks_full).

Theorem hs_keep_nonvacuous :
  KeepExec true t_keep /\
  (forall k, k <= ke_n t_keep -> length (hr (kobs t_keep k)) = 2) /\
  ~ ChainSmuggling (kobs t_keep) (ke_n t_keep) /\
  k_fin ks_full = 2 /\ k_prov ks_full = [0] /\ k_skip ks_full = 0.
Proof.
  assert (C : KeepExec true t_keep).
  { intros k _. cbn [ke_ws ke_R ke_st t_keep].
    split; [exact ws0_sends|]. split; [intros x m rest H; exact H|exact ks_full_reach]. }
  split; [exact C|]. destruct hs_h1v8_nonvacuous as (_ & Hlen & Hns).
  split; [exact Hlen|]. split; [exact Hns|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** ** HS116: Expect/100-continue, as far as this model reaches

    The waiting a client does for a 100 response is a condition on the
    *sender*: with [hd i] the length of request [i]'s head and [exp i]
    saying whether it carries Expect: 100-continue, the client must not
    write past that head until an interim response for [i] has been sent.
    The condition is expressible here; what is not formalised is the
    server's own choice between 100 and a final status, and the client's
    permission to send anyway after a timeout (HS-O19). *)
Definition ExpectWait (ws : list bytes) (hd : nat -> nat) (exp : nat -> bool)
  (s : kst) : Prop :=
  forall i, exp i = true -> xlen i ws + hd i < k_sent s -> In i (k_prov s).

(** The safety theorem does not rest on it: it holds on the sub-domain that
    satisfies the gate because it holds on all of [KeepExec true]. *)
Corollary hs_keep_no_expect hd exp :
  HSNo (fun t => KeepExec true t /\
         forall k, k <= ke_n t -> ExpectWait (ke_ws t k) hd exp (ke_st t k))
       ke_n kobs.
Proof. intros t (C & _). exact (hs_keep_no t C). Qed.
