(** * HS-IV-C2-R: an audit of the fourth binary conclusion (HS121-HS130)

    HS-IV-C2 proved two things about two formal execution domains that
    differ in one execution constraint, the commit guard
    ([HSKeep.KS_commit]'s [strict = true -> k_skip s = 0]):
    [HSKeep.hs_keep_no] on the guarded domain and [HSKeep.hs_keep_yes] on
    the unguarded one.  The review (HS-F51, HS-F52) accepted the
    mathematics and refused two protocol readings of it.  This file is the
    audit, and it does not weaken or restate the baseline theorems: they
    stand where they are.

    What the audit establishes:

    - HS121: the two domains differ only in that one premise
      ([kstep_relax], [kreach_relax], [kstep_strict_of_noskip]): every step
      of the guarded domain is a step of the unguarded one, and conversely
      whenever no byte has been abandoned.
    - HS122, HS123: the request whose bytes the witness abandons has an
      *empty content* ([msg_get_content_empty]).  So the witness does not
      exhibit a receiver that failed to read a request content, and the
      execution it describes is not a violation of RFC 9112 9.3's duty.
      [KS_abandon] skips pending bytes of the message, which is a coarser
      action than "stop reading the content".
    - HS124, HS125: the H1 observation of SD 1.0 reconstructs the reader's
      footprints from the *cumulative* commit ends: reader message [j] is
      taken to span [[ms ends j, nth j ends 0)].  The two observations have
      the same *representation* exactly when each commit starts where the
      previous one ended ([ofoot], [Contiguous], [contiguous_iff]; the
      forward direction is [opi_kpi_of_contiguous], the converse came from
      the SC line's cross-review).  Equality of the safety *verdicts* is
      weaker: [Contiguous] is sufficient for it and nothing here says when
      it holds otherwise.  In the guarded domain the condition holds
      ([o_contiguous_strict]), so every HS result up to HS-IV-C2's positive
      side is unaffected.  An abandoned byte breaks it.  The records
      themselves are well formed in every domain ([o_starts_length]: one
      start per commit end, from the step relation alone).
    - HS126: the head stage marker fires with a single byte of the request
      read ([k_head_one_byte]), which is HS-F53's point.
    - HS127: the abandoned bytes are consumed and claimed by no reader
      message of the faithful observation ([skip_unclaimed]) - consumption,
      claim and completeness are three different things.
    - HS129: with the footprints the execution itself gives, the witness
      satisfies [HopSI] and [Exclusive]
      ([opi_bad_sound], [keep_yes_observation_artifact]).  The negative
      result is therefore registered as MODEL_OBSERVATION_VIOLATION: what
      it shows is a gap between the execution semantics and the H1
      observation map, not a protocol-level smuggling state.
    - HS128: the positive side survives the change of observation
      ([opi_boundary_strict], [hs_keep_no_faithful]), which is the reason
      the audit does not disturb anything proved before HS-IV-C2; the
      assumptions each side rests on are listed in docs/hs-iv-c2-r-v1.md
      and checked by scripts/check-hs.sh.

    Still open after this audit (HS130): whether the unguarded domain
    contains an execution that is unsafe under the *faithful* observation
    (that needs a stream where the tail of one message and the next form a
    request the relation admits - not constructed here); the correspondence
    between any model constraint and RFC 9112 9.3 (HS-O18); the complete
    head (HS-O17c); and which of the four readings of the split - protocol
    semantics, protocol coverage, observation faithfulness, SD 1.0's reach
    into extended lifecycles - the split actually belongs to. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto HSRel HSResp HSKeep.
Import ListNotations.

(** ** HS121: the exact difference between the two domains *)
Lemma kstep_relax ws R s e s' : KStep true ws R s e s' -> KStep false ws R s e s'.
Proof.
  intros Hst.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1].
  - exact (KS_write false ws R s1 n Ho L).
  - exact (KS_deliver false ws R s1 n Ho L).
  - exact (KS_read false ws R s1 n Ho L).
  - exact (KS_head false ws R s1 Ho Eh Lp).
  - exact (KS_commit false ws R s1 m rest Ho Eh ltac:(discriminate) HRc).
  - exact (KS_prov false ws R s1 i Ho Ei Lf).
  - exact (KS_final false ws R s1 i Ho Ei Lf).
  - exact (KS_abandon false ws R s1 n Ho Ef Ln L).
  - exact (KS_abort false ws R s1 Ho).
  - exact (KS_close false ws R s1).
Qed.

Lemma kreach_relax ws R s : KReach true ws R s -> KReach false ws R s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit. exact Hi.
  - eapply RNext; [exact IH|]. exact (kstep_relax ws R s0 e s' Hst).
Qed.

(** The converse, step by step: the guard is the only difference, so it is
    only steps taken after bytes were abandoned that the two domains
    disagree about. *)
Lemma kstep_strict_of_noskip ws R s e s' :
  KStep false ws R s e s' -> k_skip s = 0 -> KStep true ws R s e s'.
Proof.
  intros Hst H0.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1].
  - exact (KS_write true ws R s1 n Ho L).
  - exact (KS_deliver true ws R s1 n Ho L).
  - exact (KS_read true ws R s1 n Ho L).
  - exact (KS_head true ws R s1 Ho Eh Lp).
  - exact (KS_commit true ws R s1 m rest Ho Eh (fun _ => H0) HRc).
  - exact (KS_prov true ws R s1 i Ho Ei Lf).
  - exact (KS_final true ws R s1 i Ho Ei Lf).
  - exact (KS_abandon true ws R s1 n Ho Ef Ln L).
  - exact (KS_abort true ws R s1 Ho).
  - exact (KS_close true ws R s1).
Qed.

(** ** HS122, HS123: what the witness actually abandons

    [HSSpec.msg_get] is a GET with a Host field and no framing field, so
    RFC 9112 6.3 gives it content length zero - and the formal parser
    returns an empty content for it.  The witness abandons [length msg_get]
    bytes, i.e. that request's *head*.  "Did not read the content" is
    therefore not what the witness shows. *)
Theorem msg_get_content_empty :
  exists m t, be_spec lenient_req msg_get = Some (m, t, [], []).
Proof. exists [x47; x45; x54], [x2f]. vm_compute. reflexivity. Qed.

Theorem witness_abandons_head :
  k_skip ks_bad = length msg_get /\ 0 < length msg_get /\
  (exists m t, be_spec lenient_req msg_get = Some (m, t, [], [])).
Proof.
  split; [reflexivity|]. split; [exact kg_pos|exact msg_get_content_empty].
Qed.

(** ** HS124: the execution's own footprints

    [HSKeep.kst] records where each commit *ended*; it does not record
    where each commit *began*, because until HS-IV-C2 the two were the
    same: a commit began where the previous one ended.  [ost] adds the
    starts, and [OStep] is [HSKeep.KStep] with the start of each commit
    written down.  Nothing else changes: [ostep_kstep] and [oreach_kreach]
    project back, [kreach_oreach] lifts every execution, so this is a
    refinement of the same domain, not a different one. *)
Record ost := OS { o_k : kst; o_starts : list nat }.

Inductive OStep (strict : bool) (ws : list bytes) (R : rrel) : ost -> KEv -> ost -> Prop :=
| OS_commit o m rest :
    k_open (o_k o) = true -> k_head (o_k o) = S (length (k_ends (o_k o))) ->
    (strict = true -> k_skip (o_k o) = 0) -> R (kbuf ws (o_k o)) m rest ->
    OStep strict ws R o (KCommit m)
      (OS (KS (k_sent (o_k o)) (k_deliv (o_k o)) (k_read (o_k o))
              (k_pos (o_k o) + (length (kbuf ws (o_k o)) - length rest))
              (k_ends (o_k o)
                 ++ [k_pos (o_k o) + (length (kbuf ws (o_k o)) - length rest)])
              true (k_head (o_k o)) (k_prov (o_k o)) (k_fin (o_k o)) (k_skip (o_k o)))
          (o_starts o ++ [k_pos (o_k o)]))
| OS_other o e s' :
    (forall m, e <> KCommit m) -> KStep strict ws R (o_k o) e s' ->
    OStep strict ws R o e (OS s' (o_starts o)).

Definition OInit (o : ost) : Prop := KInit (o_k o) /\ o_starts o = [].
Definition OReach (strict : bool) (ws : list bytes) (R : rrel) : ost -> Prop :=
  Reach ost KEv OInit (OStep strict ws R).

Lemma kstep_ends_other strict ws R s e s' :
  (forall m, e <> KCommit m) -> KStep strict ws R s e s' -> k_ends s' = k_ends s.
Proof.
  intros Hne Hst.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1]; try reflexivity.
  exfalso. exact (Hne m eq_refl).
Qed.

Lemma ostep_kstep strict ws R o e o' :
  OStep strict ws R o e o' -> KStep strict ws R (o_k o) e (o_k o').
Proof.
  intros Hst. destruct Hst as [o1 m rest Ho Eh Hsk HRc|o1 e' s' Hne Hk].
  - exact (KS_commit strict ws R (o_k o1) m rest Ho Eh Hsk HRc).
  - exact Hk.
Qed.

Lemma oreach_kreach strict ws R o : OReach strict ws R o -> KReach strict ws R (o_k o).
Proof.
  intros HR. induction HR as [o0 Hi|o0 e o' HR IH Hst].
  - apply RInit. exact (proj1 Hi).
  - eapply RNext; [exact IH|]. exact (ostep_kstep strict ws R o0 e o' Hst).
Qed.

Lemma kreach_oreach strict ws R s :
  KReach strict ws R s -> exists st, OReach strict ws R (OS s st).
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - exists []. apply RInit. split; [exact Hi|reflexivity].
  - destruct IH as (st & HO).
    destruct e as [n|n|n|m| |i|i|n| |];
      try (exists st; eapply RNext; [exact HO|];
           lazymatch type of Hst with
           | KStep _ _ _ _ ?ev _ =>
               apply (OS_other strict ws R (OS s0 st) ev s');
                 [intros mm HE; discriminate|exact Hst]
           end).
    exists (st ++ [k_pos s0]). eapply RNext; [exact HO|].
    inversion Hst; subst.
    apply (OS_commit strict ws R (OS s0 st) m rest); cbn [o_k o_starts]; assumption.
Qed.

(** The footprint of commit [j]: from where it began to where it ended. *)
Definition ofoot (o : ost) : list (rmsg nat) :=
  map (fun j => RM (nth j (o_starts o) 0)
                   (iv (nth j (o_starts o) 0) (nth j (k_ends (o_k o)) 0)))
      (List.seq 0 (length (k_ends (o_k o)))).

Definition opi (ws : list bytes) (o : ost) : hop nat :=
  Hop (h1_w (firstn (xfull ws (k_sent (o_k o))) (xc ws))) (ofoot o).

Lemma ofoot_in o j :
  j < length (k_ends (o_k o)) ->
  In (RM (nth j (o_starts o) 0)
         (iv (nth j (o_starts o) 0) (nth j (k_ends (o_k o)) 0))) (ofoot o).
Proof.
  intros Lj. unfold ofoot. apply in_map_iff. exists j.
  split; [reflexivity|apply in_seq; lia].
Qed.

(** ** HS125: when the H1 observation is faithful

    [HSKeep.kpi] takes reader message [j] to span [[ms ends j, nth j ends
    0)] - it reconstructs the start from the previous end.  It agrees with
    the execution's own footprint whenever each commit began where the
    previous one ended, and (with the converse below, contributed by the SC
    line) only then.  Equality of the two *verdicts* is weaker, and is not
    characterised here.  Note also that where the condition fails the two
    observations do not differ in a fixed direction: [opi] is not uniformly
    the more permissive one, since an abandoned stretch inside one written
    message puts [opi]'s anchor inside that message. *)
Definition Contiguous (o : ost) : Prop :=
  forall j, j < length (k_ends (o_k o)) -> nth j (o_starts o) 0 = ms (k_ends (o_k o)) j.

Lemma opi_kpi_of_contiguous ws o : Contiguous o -> opi ws o = kpi ws (o_k o).
Proof.
  intros C. unfold opi, kpi, cpi, zpi, z_of_c, c_of_k, ofoot, h1_r.
  cbn [z_sent z_ends c_sent c_ends k_sent k_ends].
  f_equal. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  rewrite (C j ltac:(lia)). reflexivity.
Qed.

(** The converse, from the SC line's cross-review of HS-F51: if the two
    observations agree then every commit did begin where the previous one
    ended.  So for *equality of the two observation representations*
    [Contiguous] is necessary as well as sufficient.  (Equality of the two
    safety *verdicts* is a weaker statement: [Contiguous] is sufficient for
    it, and nothing here characterises when it holds otherwise.) *)
Lemma contiguous_of_opi_kpi ws o : opi ws o = kpi ws (o_k o) -> Contiguous o.
Proof.
  intros E j Lj. apply (f_equal hr) in E.
  unfold opi, kpi, cpi, zpi, z_of_c, c_of_k, ofoot, h1_r in E.
  cbn [hr z_sent z_ends c_sent c_ends k_sent k_ends] in E.
  apply (f_equal (fun l => nth_error l j)) in E.
  rewrite !nth_error_map, nth_error_seq in E.
  destruct (Nat.ltb j (length (k_ends (o_k o)))) eqn:L; [|apply Nat.ltb_ge in L; lia].
  cbn in E. injection E as A _. exact A.
Qed.

Theorem contiguous_iff ws o : Contiguous o <-> opi ws o = kpi ws (o_k o).
Proof. split; [apply opi_kpi_of_contiguous|apply contiguous_of_opi_kpi]. Qed.

(** HS-F60: the records are well formed in *every* domain - one start per
    commit end.  This follows from the shape of [OStep] alone: no protocol
    premise, no safety premise, no guard. *)
Lemma o_starts_length strict ws R o :
  OReach strict ws R o -> length (o_starts o) = length (k_ends (o_k o)).
Proof.
  intros HR. induction HR as [o0 Hi|o0 e o' HR IH Hst].
  - destruct Hi as (Hk & Hs). unfold KInit in Hk. rewrite Hs, Hk. reflexivity.
  - destruct Hst as [o1 m rest Ho Eh Hsk HRc|o1 e' s' Hne Hk].
    + cbn [o_k o_starts k_ends] in *. rewrite !length_app. cbn [length]. lia.
    + cbn [o_k o_starts]. rewrite (kstep_ends_other strict ws R (o_k o1) e' s' Hne Hk).
      exact IH.
Qed.

(** In the guarded domain every commit does begin where the previous one
    ended, so the observation HS-I to HS-IV-C2's positive side uses is the
    faithful one. *)
Lemma o_starts_strict ws R o :
  ProtoRel R -> Forall SpecSends ws -> OReach true ws R o ->
  length (o_starts o) = length (k_ends (o_k o)) /\
  (forall j, j < length (k_ends (o_k o)) -> nth j (o_starts o) 0 = xlen j ws).
Proof.
  intros HP Hws HR. induction HR as [o0 Hi|o0 e o' HR IH Hst].
  - destruct Hi as (Hk & Hs). unfold KInit in Hk. rewrite Hk, Hs. cbn.
    split; [reflexivity|intros j Lj; lia].
  - destruct IH as (Len & Val).
    destruct (k_boundary ws R (o_k o0) HP Hws (oreach_kreach true ws R o0 HR))
      as (Ee & Ep & Lk).
    destruct Hst as [o1 m rest Ho Eh Hsk HRc|o1 e' s' Hne Hk].
    + cbn [o_k o_starts k_ends k_pos] in *. rewrite !length_app. cbn [length].
      assert (E0 : k_pos (o_k o1) = xlen (length (k_ends (o_k o1))) ws)
        by (rewrite Ep, (Hsk eq_refl); lia).
      split; [lia|].
      intros j Lj. destruct (Nat.lt_ge_cases j (length (k_ends (o_k o1)))) as [Lt|Ge].
      * rewrite app_nth1 by lia. exact (Val j Lt).
      * assert (Ej : j = length (k_ends (o_k o1))) by lia. subst j.
        rewrite app_nth2 by lia. rewrite Len, Nat.sub_diag. cbn [nth]. exact E0.
    + cbn [o_k o_starts]. rewrite (kstep_ends_other true ws R (o_k o1) e' s' Hne Hk).
      split; [exact Len|exact Val].
Qed.

Corollary o_contiguous_strict ws R o :
  ProtoRel R -> Forall SpecSends ws -> OReach true ws R o -> Contiguous o.
Proof.
  intros HP Hws HR j Lj.
  destruct (o_starts_strict ws R o HP Hws HR) as (Len & Val).
  destruct (k_boundary ws R (o_k o) HP Hws (oreach_kreach true ws R o HR)) as (Ee & _ & Lk).
  remember (length (k_ends (o_k o))) as n eqn:En.
  rewrite (Val j Lj). unfold ms. rewrite Ee.
  rewrite prev_firstn_lt by lia. rewrite xc_prev by lia. reflexivity.
Qed.

(** ** HS129: the witness of HS-IV-C2, read under both observations

    [HSKeep.ks_bad] is the state the fourth binary conclusion's YES comes
    from.  Here it is again, with the start of its one commit written
    down: the commit began at [kg], after [kg] abandoned head bytes. *)

Lemma xc_ws1 : xc ws1 = [kg; kL].
Proof.
  unfold xc, ws1. cbn [length List.seq map]. unfold xlen, kg, kL.
  cbn [firstn]. rewrite xs_ws1.
  assert (E1 : xs [msg_get] = msg_get) by (unfold xs; cbn [flat_map]; apply app_nil_r).
  rewrite E1, length_app. reflexivity.
Qed.

Lemma oreach_other strict ws R s st e s' :
  OReach strict ws R (OS s st) -> (forall m, e <> KCommit m) ->
  KStep strict ws R s e s' -> OReach strict ws R (OS s' st).
Proof.
  intros HO Hne Hk. eapply RNext; [exact HO|].
  exact (OS_other strict ws R (OS s st) e s' Hne Hk).
Qed.

Definition o_bad : ost := OS ks_bad [kg].

Lemma o_bad_reach : OReach false ws1 RelRfc o_bad.
Proof.
  pose proof kg_pos as Lg. pose proof kL_kg as Ekl.
  assert (R1 : OReach false ws1 RelRfc (OS (KS kL 0 0 0 [] true 0 [] 0 0) [])).
  { assert (E : KS kL 0 0 0 [] true 0 [] 0 0 = KS (0 + kL) 0 0 0 [] true 0 [] 0 0)
      by (f_equal; lia).
    rewrite E.
    apply (oreach_other false ws1 RelRfc (KS 0 0 0 0 [] true 0 [] 0 0) [] (KWrite kL)).
    - apply RInit. split; reflexivity.
    - discriminate.
    - exact (KS_write false ws1 RelRfc (KS 0 0 0 0 [] true 0 [] 0 0) kL eq_refl
               ltac:(cbn; unfold kL; lia)). }
  assert (R2 : OReach false ws1 RelRfc (OS (KS kL kL 0 0 [] true 0 [] 0 0) [])).
  { assert (E : KS kL kL 0 0 [] true 0 [] 0 0 = KS kL (0 + kL) 0 0 [] true 0 [] 0 0)
      by (f_equal; lia).
    rewrite E.
    apply (oreach_other false ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0) [] (KDeliver kL)).
    - exact R1.
    - discriminate.
    - exact (KS_deliver false ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0) kL eq_refl
               ltac:(cbn; lia)). }
  assert (R3 : OReach false ws1 RelRfc (OS (KS kL kL kL 0 [] true 0 [] 0 0) [])).
  { assert (E : KS kL kL kL 0 [] true 0 [] 0 0 = KS kL kL (0 + kL) 0 [] true 0 [] 0 0)
      by (f_equal; lia).
    rewrite E.
    apply (oreach_other false ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0) [] (KRead kL)).
    - exact R2.
    - discriminate.
    - exact (KS_read false ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0) kL eq_refl
               ltac:(cbn; lia)). }
  assert (R4 : OReach false ws1 RelRfc (OS (KS kL kL kL 0 [] true 1 [] 0 0) [])).
  { apply (oreach_other false ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0) [] KHead).
    - exact R3.
    - discriminate.
    - exact (KS_head false ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0) eq_refl eq_refl
               ltac:(cbn; lia)). }
  assert (R5 : OReach false ws1 RelRfc (OS (KS kL kL kL 0 [] true 1 [] 1 0) [])).
  { apply (oreach_other false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0) [] (KFinal 0)).
    - exact R4.
    - discriminate.
    - exact (KS_final false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0) 0 eq_refl eq_refl
               ltac:(cbn; lia)). }
  assert (R6 : OReach false ws1 RelRfc (OS (KS kL kL kL kg [] true 1 [] 1 kg) [])).
  { assert (E : KS kL kL kL kg [] true 1 [] 1 kg
                = KS kL kL kL (0 + kg) [] true 1 [] 1 (0 + kg)) by (f_equal; lia).
    rewrite E.
    apply (oreach_other false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0) []
             (KAbandon kg)).
    - exact R5.
    - discriminate.
    - exact (KS_abandon false ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0) kg eq_refl
               eq_refl Lg ltac:(cbn; lia)). }
  destruct (be_spec_lenient_accepts msg_get [] msg_get_sends) as (m & tg & b & He).
  rewrite app_nil_r in He.
  assert (HRc : RelRfc (kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg)) m []).
  { rewrite kbuf_bad. apply rel_rfc_iff. exists tg, b. exact He. }
  eapply RNext; [exact R6|].
  assert (E : o_bad
              = OS (KS kL kL kL
                      (kg + (length (kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg))
                             - length (@nil byte)))
                      ([] ++ [kg + (length (kbuf ws1 (KS kL kL kL kg [] true 1 [] 1 kg))
                                    - length (@nil byte))]) true 1 [] 1 kg)
                   ([] ++ [kg])).
  { rewrite kbuf_bad. unfold o_bad, ks_bad, kg. cbn [length app].
    rewrite Nat.sub_0_r. rewrite Ekl. unfold kg. reflexivity. }
  rewrite E.
  exact (OS_commit false ws1 RelRfc (OS (KS kL kL kL kg [] true 1 [] 1 kg) []) m []
           eq_refl eq_refl ltac:(discriminate) HRc).
Qed.

Lemma ofoot_bad : ofoot o_bad = [RM kg (iv kg kL)].
Proof. unfold ofoot, o_bad, ks_bad. cbn [o_k o_starts k_ends length List.seq map nth].
  reflexivity. Qed.

Lemma opi_bad : opi ws1 o_bad = Hop (h1_w (xc ws1)) [RM kg (iv kg kL)].
Proof.
  assert (L2 : 2 <= xfull ws1 kL).
  { apply xfull_ge; [|unfold ws1; cbn [length]; lia].
    unfold xlen, kL. rewrite firstn_all2 by (unfold ws1; cbn [length]; lia). lia. }
  assert (E2 : firstn (xfull ws1 kL) (xc ws1) = xc ws1).
  { apply firstn_all2. rewrite xc_length. unfold ws1 in *. cbn [length] in *. lia. }
  unfold opi. rewrite ofoot_bad. unfold o_bad, ks_bad. cbn [o_k k_sent].
  rewrite E2. reflexivity.
Qed.

(** Under the execution's own footprint the hop is structurally sound:
    the reader message is owned by the second written message, the one it
    really came from. *)
Theorem opi_bad_sound : HopSI (opi ws1 o_bad) /\ Exclusive (hr (opi ws1 o_bad)).
Proof.
  rewrite opi_bad. split.
  - unfold HopSI. cbn [hw hr]. intros m Hm.
    cbn [In] in Hm. destruct Hm as [Em|[]]. subst m.
    exists (WM 1 kg (iv kg kL)). split.
    + unfold h1_w. apply in_map_iff. exists 1. split.
      * rewrite xc_ws1. cbn [nth]. unfold ms, prev. reflexivity.
      * apply in_seq. rewrite xc_length. unfold ws1. cbn [length]. lia.
    + unfold Owns. cbn [r_anchor w_anchor r_foot w_foot]. split; [reflexivity|auto].
  - cbn [hr]. intros j k a b Hj Hk _.
    destruct j as [|[|j]]; destruct k as [|[|k]]; cbn [nth_error] in Hj, Hk;
      try reflexivity; discriminate.
Qed.

(** The two observations of the same state disagree, and [kpi] is the one
    that is wrong about it: [kpi] reconstructs the start of the commit
    from the previous end ([0]), while the commit really began at [kg].
    So HS-IV-C2's YES is, as it stands, a MODEL_OBSERVATION_VIOLATION:
    the violation is in the observation map, not in the execution. *)
Theorem keep_yes_observation_artifact :
  ~ HopSI (kpi ws1 (o_k o_bad)) /\ HopSI (opi ws1 o_bad)
  /\ Exclusive (hr (opi ws1 o_bad)) /\ ~ Contiguous o_bad.
Proof.
  split; [exact kpi_bad_violates|].
  split; [exact (proj1 opi_bad_sound)|].
  split; [exact (proj2 opi_bad_sound)|].
  intros C. pose proof kg_pos as Lg.
  specialize (C 0 ltac:(unfold o_bad, ks_bad; cbn [o_k k_ends length]; lia)).
  revert C. unfold o_bad, ks_bad, ms, prev. cbn [o_k o_starts k_ends nth]. lia.
Qed.

(** The abandoned prefix belongs to no reader message of the faithful
    observation: the bytes are dropped, not re-attributed. *)
Theorem skip_unclaimed u :
  u < kg -> ~ (exists m, In m (ofoot o_bad) /\ r_foot nat m u).
Proof.
  intros Lu (m & Hm & Hf). rewrite ofoot_bad in Hm.
  cbn [In] in Hm. destruct Hm as [Em|[]]. subst m.
  cbn [r_foot] in Hf. unfold iv in Hf. lia.
Qed.

(** ** HS125, HS129: the positive result under the faithful observation

    In the guarded domain the two observations coincide
    ([o_contiguous_strict]), so the NO result survives the change of
    observation. *)
Theorem opi_boundary_strict ws R o :
  Forall SpecSends ws -> ProtoRel R -> OReach true ws R o ->
  HopSI (opi ws o) /\ Exclusive (hr (opi ws o)).
Proof.
  intros Hws HP HR.
  rewrite (opi_kpi_of_contiguous ws o (o_contiguous_strict ws R o HP Hws HR)).
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach ws (be_spec lenient_req) (kerase (o_k o))).
  { apply rel_in_proto.
    exact (rreach_mono ws R RelRfc HP (kerase (o_k o))
             (kreach_erase ws R (o_k o) (oreach_kreach true ws R o HR))). }
  rewrite kpi_erase.
  exact (cpi_boundary ws (be_spec lenient_req) SpecSends spec_sends_frames
           spec_sends_nonempty Hws Hbd Hrs (kerase (o_k o)) HC).
Qed.

Record oexec := OE {
  oe_n : nat;
  oe_ws : nat -> list bytes;
  oe_R : nat -> rrel;
  oe_st : nat -> ost }.

Definition OKeepExec (strict : bool) (t : oexec) : Prop :=
  forall k, k <= oe_n t ->
    Forall SpecSends (oe_ws t k) /\ ProtoRel (oe_R t k) /\
    OReach strict (oe_ws t k) (oe_R t k) (oe_st t k).

Definition oobs (t : oexec) : forall k, hop nat :=
  fun k => opi (oe_ws t k) (oe_st t k).

Theorem hs_keep_no_faithful : HSNo (OKeepExec true) oe_n oobs.
Proof.
  apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & HP & HR).
  exact (opi_boundary_strict (oe_ws t k) (oe_R t k) (oe_st t k) Hws HP HR).
Qed.

Corollary hs_keep_not_yes_faithful : ~ HSYes (OKeepExec true) oe_n oobs.
Proof. apply hs_no_iff. exact hs_keep_no_faithful. Qed.

(** ** HS126: the head stage marker is not a parsed header

    [KS_head] asks only that one unread byte be in the buffer, so the
    marker is reachable when a single byte of the stream has arrived.  It
    cannot entail a complete request line, let alone a complete header
    section.  HS-O17b stays open.

    HS-F58 fixes the scope of what *is* proved about responses and
    arrival: [HSKeep.k_resp_arrived] says that when a response has been
    sent, some byte has been read on the connection (any domain, no
    premises); [HSKeep.k_head_arrival] says that the request being marked
    has begun to arrive, but only in the guarded domain and only under its
    own state premises.  "Every response implies that the request it
    answers has begun to arrive" is, in the general domain, not proved. *)
Theorem k_head_one_byte ws R :
  0 < length (xs ws) -> KReach true ws R (KS 1 1 1 0 [] true 1 [] 0 0).
Proof.
  intros L.
  assert (R1 : KReach true ws R (KS 1 0 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [apply RInit; reflexivity|].
    assert (E : KS 1 0 0 0 [] true 0 [] 0 0 = KS (0 + 1) 0 0 0 [] true 0 [] 0 0)
      by (f_equal; lia).
    rewrite E.
    exact (KS_write true ws R (KS 0 0 0 0 [] true 0 [] 0 0) 1 eq_refl
             ltac:(cbn; lia)). }
  assert (R2 : KReach true ws R (KS 1 1 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R1|].
    assert (E : KS 1 1 0 0 [] true 0 [] 0 0 = KS 1 (0 + 1) 0 0 [] true 0 [] 0 0)
      by (f_equal; lia).
    rewrite E.
    exact (KS_deliver true ws R (KS 1 0 0 0 [] true 0 [] 0 0) 1 eq_refl
             ltac:(cbn; lia)). }
  assert (R3 : KReach true ws R (KS 1 1 1 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R2|].
    assert (E : KS 1 1 1 0 [] true 0 [] 0 0 = KS 1 1 (0 + 1) 0 [] true 0 [] 0 0)
      by (f_equal; lia).
    rewrite E.
    exact (KS_read true ws R (KS 1 1 0 0 [] true 0 [] 0 0) 1 eq_refl
             ltac:(cbn; lia)). }
  eapply RNext; [exact R3|].
  exact (KS_head true ws R (KS 1 1 1 0 [] true 0 [] 0 0) eq_refl eq_refl
           ltac:(cbn; lia)).
Qed.

Lemma k_head_one_byte_buf ws :
  0 < length (xs ws) -> length (kbuf ws (KS 1 1 1 0 [] true 1 [] 0 0)) = 1.
Proof.
  intros L. unfold kbuf, cbuf, c_of_k. cbn [c_pos c_read k_pos k_read].
  cbn [skipn]. rewrite length_firstn. lia.
Qed.
