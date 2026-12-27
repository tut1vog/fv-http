(** * HS431 to HS435: what happens to the client after the server idles a HEAD

    [HSIdleAnswer] decided both sides of the idled index.  What was left
    was the run level: can the client actually reach the state where it
    files something there, and what do the frozen domains say.

    This file settles the run-level half on the route HS-O52 opened, and
    says exactly where the domains still differ from it.

    The pivot is [HFServerConn.idle_framed], which HS-IV-O already used:
    a record the server made on blank input is **never** framed for a
    HEAD.  So at an index where the client sent a HEAD, the idled entry's
    framing method is not HEAD, and therefore:

    - [HSMinv.IdleFramings] fails at that state, on **every**
      [HFConn.JRun] ([idle_head_not_idle_framings]);
    - so a client step out of such a state cannot satisfy the last premise
      of [HSDrift.LD_client] ([locrund_no_client_step_at_idle_head]): on
      [HSDrift.LocRunD] the client is frozen once the server has idled a
      HEAD, which is why that route never has to attribute anything
      there;
    - and attribution on that route holds outright anyway, since #751
      discharged the interface assumption ([locrund_idle_head_strict]).

    What this does **not** settle: [HSFixed.DomShould] and
    [HSFixed.DomKeep] do not ask for [HSMinv.IdleFramings], so the freeze
    above does not apply to them.  HS434 and HS435 stay OPEN, and the gap
    is now a single named question: can a run of those domains take a
    client step at an index whose entry is an idled HEAD, and file a
    record there?  [HSIdleAnswer.idle_record_408] says what such a record
    would have to be; nothing here says the step exists or that it does
    not.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS431: the idled HEAD index refutes [HSMinv.IdleFramings] *)
Theorem idle_head_not_idle_framings c d k s i m q :
  JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> ~ IdleFramings k s.
Proof.
  intros R Nl Q Hq If.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (log_idled _ _ _ R2 (nth_error_In _ _ Nl)) as (x & Bl & _ & Af).
  destruct (idle_framed _ _ Bl Af) as (Nh & _).
  apply Nh. apply (proj1 (bytes_eqb_eq m s_HEAD)).
  rewrite (If i m q Nl Q), Hq. exact (proj2 (bytes_eqb_eq s_HEAD s_HEAD) eq_refl).
Qed.

(** The client's request list keeps what it has, so the refutation holds
    of the state after a client step as well. *)
Lemma kstep_sent_at c k k' i q : KStep c k k' -> nth_error (c_sent k) i = Some q ->
  nth_error (c_sent k') i = Some q.
Proof.
  intros St N. destruct (kstep_sent_pre c k k' St) as (w & Ew). rewrite Ew.
  rewrite nth_error_app1; [exact N|apply (proj1 (nth_error_Some (c_sent k) i)); rewrite N; discriminate].
Qed.

(** ** HS432: so no client step out of that state meets [LD_client]'s last
       premise *)
Theorem locrund_no_client_step_at_idle_head c d k k' s i m q :
  JRun c d jfresh (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) ->
  nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q ->
  req_method q = s_HEAD -> ~ IdleFramings k' s.
Proof.
  intros R St Bg Fn Nl Q Hq.
  apply (idle_head_not_idle_framings c d k' s i m q).
  - exact (JR_step _ _ _ _ _ R (J_client c d k k' s St Bg Fn)).
  - exact Nl.
  - exact (kstep_sent_at c k k' i q St Q).
  - exact Hq.
Qed.

(** Said of the run relation itself: a [HSDrift.LocRunD] that has reached
    such a state does not continue with a client step. *)
Corollary locrund_idle_head_frozen c d k k' s i m q :
  LocRunD c d (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) ->
  nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q ->
  req_method q = s_HEAD -> ~ IdleFramings k' s.
Proof.
  intros M St Bg Fn Nl Q Hq.
  exact (locrund_no_client_step_at_idle_head c d k k' s i m q
           (locrund_jrun c d (k, s) M) St Bg Fn Nl Q Hq).
Qed.

(** ** HS433: and on that route attribution holds anyway

    Not because of the freeze -- #751 discharged the interface assumption,
    so this is unconditional.  The freeze says only what it says
    (HS-F200): from this state on, no client step of that route follows.
    It does **not** say the client never filed at that index earlier in
    the run; that would need its own proof. *)
Corollary locrund_idle_head_strict c d k s i m q :
  LocRunD c d (k, s) -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD ->
  StrictAttrib k s /\ ~ IdleFramings k s.
Proof.
  intros M Nl Q Hq.
  split; [exact (locrund_strict_now c d k s M)|].
  exact (idle_head_not_idle_framings c d k s i m q (locrund_jrun c d (k, s) M) Nl Q Hq).
Qed.

(** So a [LocRunD] reaching an idled HEAD index is one whose **own**
    client condition fails at that state: the run is there, and it cannot
    go on with a client step.  [HSTimeout.IdleHead] is exactly that
    state.

    HS-F200 again, on scope: the prefix of the run before that state is
    untouched by this, and [HSDrift.LocRunD] applies to it as before, with
    whatever the prefix established. *)
Theorem locrund_idle_head_is_frozen c d k s :
  LocRunD c d (k, s) -> IdleHead k s -> StrictAttrib k s /\ ~ IdleFramings k s.
Proof.
  intros M (i & m & q & Nl & Q & Hq).
  exact (locrund_idle_head_strict c d k s i m q M Nl Q Hq).
Qed.

(** ** HS434 and HS435: what the gap is not

    [HSFixed.DomShould] and [HSFixed.DomKeep] do not carry
    [HSMinv.IdleFramings], so none of the above freezes their runs.  The
    theorem below assembles the two halves that are settled **under
    [HFMulti.GotInv]** -- it is a conditional analysis and not a step
    towards the domains, since [HSIdle.gotinv_strict] already derives the
    whole attribution goal from that invariant (HS-F201). *)
Theorem idle_head_domain_gap d k s i m q r2 :
  SRun d sfresh s -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD ->
  i < length (s_said s) -> GotInv k s -> got_of i (c_got k) = [r2] ->
  rsp_status r2 = 408 /\ (exists r, RespDecided s i r /\ SentAs r r2 /\ rsp_status r = 408).
Proof.
  intros R Nl Q Hq Lt Gi Eg.
  split; [exact (idle_record_408 d k s i m r2 R Nl Lt Gi Eg)|].
  exact (idle_index_strict d k s i m q r2 R Nl Lt Gi Q Eg).
Qed.

(** ** HS434 and HS435: where the route stops, and a case split

    First, the negative half is not "unknown" but proved, with the scope
    HS-F200 asks for: **from this state on**, the [HSDrift.LocRunD] route
    has no client step available, because the state that defines the
    branch refutes that route's own client condition.  The prefix of the
    run before that state is untouched, and [HSDrift.LocRunD] applies to
    it as before. *)
Theorem idle_head_rules_out_locrund_route c d k s :
  JRun c d jfresh (k, s) -> IdleHead k s -> ~ IdleFramings k s.
Proof.
  intros R (i & m & q & Nl & Q & Hq).
  exact (idle_head_not_idle_framings c d k s i m q R Nl Q Hq).
Qed.

(** Second, a case split, **not** a reduction of the frozen branch.  If
    the client has filed a single record at an idled HEAD index, then
    either the server had already said that group -- and then
    [HSIdleAnswer.idle_record_408] pins the record to the 408 it decided
    -- or the index is the front one and [HFServerConn.s_pre] is not
    empty.

    Three things this does not do (HS-F201).  It assumes [HFMulti.GotInv],
    from which [HSIdle.gotinv_strict] already gives the whole goal, so it
    cannot carry the frozen proposition down to [HFServerConn.s_pre].  The
    right side says only that an early group exists, not that it is
    unfinished: nothing here gives [HFServerConn.pre_final (s_pre s) =
    false].  And [HSFixed.DomShould] and [HSFixed.DomKeep] stay OPEN with
    their gap unchanged: obtaining [HFMulti.GotInv] on those domains is
    itself the whole question. *)
Theorem idle_head_gap_is_the_pre_group d k s i m q r2 :
  SRun d sfresh s -> GotInv k s -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD ->
  got_of i (c_got k) = [r2] ->
  rsp_status r2 = 408 \/ (i = length (s_said s) /\ s_pre s <> []).
Proof.
  intros R Gi Nl Q Hq Eg.
  assert (Nz : got_of i (c_got k) <> []) by (rewrite Eg; discriminate).
  destruct (filed_needs_group i k s Gi Nz) as (ws & Nw).
  destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
  - left. exact (idle_record_408 d k s i m r2 R Nl Lt Gi Eg).
  - right. pose proof (vgroups_tail_one s i ws Ge Nw) as Ei.
    split; [exact Ei|]. intros Ep.
    rewrite (vgroups_nopre s Ep), Ei in Nw.
    rewrite (proj2 (nth_error_None (s_said s) (length (s_said s))) (Nat.le_refl _)) in Nw.
    discriminate.
Qed.
