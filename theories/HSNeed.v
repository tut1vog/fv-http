(** * HS-IV-R: is the invariant stronger than the safety property?

    HS-F168 put the question this round turns on.  The attribution
    theorems take [HFMulti.Framings], and HS-IV-Q found where the
    existing proof last uses it ([HSMinv.ServerNeeds],
    [HSTimeout.ServerNeedsPre]).  That is not the same as finding the
    last condition the safety property needs, and the two must not be
    confused: what the induction asks for may be strictly stronger than
    what holds.

    This file takes the first step by separating three things on one
    state:

    - [HFMulti.Framings], the framing condition the induction takes;
    - [HSIdle.MInvC], the invariant it carries;
    - [HFMulti.StrictAttrib], the property to be proved.

    On the witness family of [HSFixed.but_not_enough] -- a client at
    [Should] that never drifts, and the connection's own 408 at an index
    the client sent a HEAD at -- the framing condition fails
    ([HSClose.idle_head_breaks]) while the invariant and strict
    attribution both hold ([idle_head_minvc], [need_not_framings]).  So
    [HFMulti.Framings] is not necessary for either: it is what the
    induction needs to go through, not what the states satisfy.

    What this does NOT show: that the induction can be redone without it.
    One state is not a run, and the client step of [HSIdle] uses the
    condition at every index it reads (HS-F169).  Nor does it decide
    whether the whole of [HSIdle.MInvC] is needed; that is HS370 to
    HS371, still open.  No new execution domain is added. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HSAhead HSTimeout HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The invariant on the idle-head state

    Everything in [HSIdle.MInvC] is settled by computation there: no
    record has been filed, nothing has been written, and the client's
    own index is the one the server has reached, so
    [HSIdle.aheadc_none] gives the text ahead. *)
Lemma idle_head_minvc m : MInvC dk3 (ref_s2 m).
Proof.
  split; [|split; [|split]].
  - intros i [N|Lt]; [cbn [c_got dk3 got_of] in N; destruct (N eq_refl)|cbn in Lt; lia].
  - cbn [s_pre ref_s2]. intros N. destruct (N eq_refl).
  - unfold c_owner, vdone. cbn [c_sent c_wait dk3 s_done pre_final s_pre ref_s2 length]. lia.
  - intros _. exists [], []. split; [reflexivity|]. split; [reflexivity|].
    left. exact (aheadc_none chain_laterX dk3 (ref_s2 m) 0 eq_refl eq_refl eq_refl).
Qed.

(** ** HS369: the framing condition is not necessary for the invariant

    Nor for strict attribution.  The run is the one of
    [HSFixed.but_not_enough]: both sides at [Should], the client never
    drifts, and the server's every step keeps the refusal condition and
    the 408 policy. *)
Theorem need_not_framings : exists c d k s ss,
  DomShould c d (k, s) ss /\ obeys (c_lv c) Should /\
  ~ Framings k s /\ ~ HeadKnown k s /\ MInvC k s /\ StrictAttrib k s /\ GotInv k s.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_path m Am) as G.
  pose proof (jpathg_jrun NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late
                (dk3, ref_s2 m) [ref_s2 m; sfresh] G) as J.
  destruct (idle_head_breaks cl_should origin_late dk3 (ref_s2 m) 0 m head_q J eq_refl eq_refl
              ltac:(vm_compute; reflexivity)) as (NH & NF & _).
  pose proof (idle_head_minvc m) as Mi.
  exists cl_should, origin_late, dk3, (ref_s2 m), [ref_s2 m; sfresh].
  split; [split; [split; [cbn [k_lim origin_late]; exact no_limits_ok|exact G]|exact I]|].
  split; [exact I|]. split; [exact NF|]. split; [exact NH|]. split; [exact Mi|].
  split; [exact (gotinv_strict cl_should origin_late dk3 (ref_s2 m) J (proj1 Mi))|exact (proj1 Mi)].
Qed.

(** So on the frozen domains the framing condition is a premise of the
    proof, not a property of the states: there is a run of
    [HSFixed.DomShould] where it fails and attribution holds anyway.
    Whether the induction can be carried with less is the open part, and
    the next statements say exactly which part of the invariant each side
    of it uses. *)
Theorem strict_needs_only_gotinv c d k s : JRun c d jfresh (k, s) -> GotInv k s -> StrictAttrib k s.
Proof. intros R G. exact (gotinv_strict c d k s R G). Qed.

Theorem minvc_gotinv k s : MInvC k s -> GotInv k s.
Proof. intros (G & _). exact G. Qed.

(** ** HS370: what the other three components are for

    They are not used by the property; they are used by the step.  Stated
    as the two directions, so the next round can weaken the step rather
    than the property: the client step of [HSIdle] takes the whole of
    [HSIdle.MInvC] and gives it back ([HSMinv.client_step_idle]), and the
    server step likewise ([HSIdle.server_step_free]).  [GotInv] alone is
    not known to be preserved by either, and this file does not claim it
    is. *)
Definition GotInvKept (c : ccfg) (d : scfg) : Prop :=
  forall k k' s, JRun c d jfresh (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> IdleFramings k' s ->
    GotInv k s -> GotInv k' s.

Theorem gotinv_kept_of_minvc c d : obeys (c_lv c) Should ->
  (forall k s, JRun c d jfresh (k, s) -> GotInv k s -> MInvC k s) -> GotInvKept c d.
Proof.
  intros Ob W k k' s R H Bg Fn Fr G.
  exact (minvc_gotinv k' s (client_step_idle c d k k' s Ob R H Fr (W k s R G))).
Qed.

(** The hypothesis of [gotinv_kept_of_minvc] is what HS370 has to
    decide, and it is not free: [idle_head_minvc] shows it holds at the
    idle-head state, while nothing yet shows it in general.  Its shape is
    the question HS-F168 asks -- whether the three components beyond
    [GotInv] follow from the run, or are a real strengthening. *)
Theorem minvc_at_idle_head : exists k s, GotInv k s /\ MInvC k s /\ ~ Framings k s.
Proof.
  destruct need_not_framings as (c & d & k & s & ss & _ & _ & NF & _ & Mi & _ & G).
  exists k, s. split; [exact G|]. split; [exact Mi|exact NF].
Qed.

(** ** HS371: which steps can break [GotInv] at all

    Since the property needs only [GotInv] ([strict_needs_only_gotinv]),
    the question for HS372 to HS374 is which steps can break that one
    predicate.  It mentions three things only -- the groups, the records
    filed, and the client's own index -- so a step that leaves all three
    as they were cannot break it, whatever it does to the octets.  That
    leaves the filing steps on the client's side
    ([HSAlign.kstep_got] says which they are) and the answering steps on
    the server's. *)
Theorem gotinv_server_same k s s' : vgroups s' = vgroups s -> GotInv k s -> GotInv k s'.
Proof. intros E G. unfold GotInv. rewrite E. exact G. Qed.

Theorem gotinv_client_same k k' s : c_got k' = c_got k -> c_owner k' = c_owner k -> GotInv k s -> GotInv k' s.
Proof. intros Eg Eo G. unfold GotInv. rewrite Eg, Eo. exact G. Qed.

(** And on the server's side the groups are what [HFServerConn.vgroups]
    reads off, so a step that touches neither [HFServerConn.s_said] nor
    [HFServerConn.s_pre] leaves [GotInv] standing. *)
Corollary gotinv_server_quiet k s s' : s_said s' = s_said s -> s_pre s' = s_pre s ->
  GotInv k s -> GotInv k s'.
Proof.
  intros Es Ep. apply gotinv_server_same. unfold vgroups. rewrite Es, Ep. reflexivity.
Qed.
