(** * HS-IV-Q: where the remaining obligation of the two domains sits

    HS363 ([theories/HSAhead.v]) closed the read point's side of
    attribution: given the invariant, the record the client files is the
    group's next unfiled response, with no framing condition.  What the
    invariant itself still needs is [HFMulti.Framings], and
    [theories/HSMinv.v] pinned that to one index of one step
    ([HSMinv.ServerNeeds]).

    This file asks what is left of that on the two frozen domains.  On
    [HSFixed.DomKeep] the framing of a refusal is settled by the domain's
    own conditions wherever the server had the request-line in
    ([HSFixed.path_refusal_method], [HSFixed.refusal_line]), so the only
    entries left are the ones a timeout makes: a [Refused 408] and an
    [HFSeq.Idled] at an index the client sent a HEAD at, with the late
    400 of [HSAlign.Seen400Step] a third class on [HSFixed.DomKeep]
    (HS-F170).  Those two are
    exactly the gap [HSAlign.dom_keep_400_strict] excludes by hypothesis.

    What is proved here: on these domains a 408 is terminal in the log
    ([HFLimits.late_halts] through [dom_keep_408_terminal]), and the
    verdict, stated with every premise it actually has, is
    [keep400_noidlehead_strict_or_timeout].  [keep400_cases] turns that
    into a covering of the cases -- a covering, not a split into
    exclusive ones (HS-F171).

    What is NOT proved, and was claimed too widely in the first version
    of this file (HS-F165 to HS-F169):

    - The disjunction is about [HSAlign.DomKeep400] together with
      [NoIdleHead], not about [HSFixed.DomKeep].  Three classes of run
      are left unsettled: a request's own 408 refusal, an [Idled] at an
      index the client sent a HEAD at, and a 400 made after the read
      side closed -- [HSAlign.Seen400Step] is what rules the third out,
      and [HSFixed.DomKeep] does not give it (HS-F165, HS-F170).
    - [keep400_cases] covers the cases; its three disjuncts are NOT
      proved exclusive, and [Terminal408] can hold alongside
      [HSParse.StrictAttrib] (HS-F171).
    - A halted server appends no further log entry, and that is all
      [dom_keep_408_log_closed] says.  [HFServerConn.W_answer] and
      [HFServerConn.W_write] still let it answer records already
      registered and write out the octets it owes, so "no response after
      the 408" and "the client files nothing more" are open (HS-F166).
    - Localizing [HFMulti.Framings] has to be done at the index of the
      step before the transition, [FramingsAt (s_done s) k s'], since
      [s_done s'] has already grown ([ServerNeedsPre]); and even granted,
      it still asks for agreement at the answered index, which is exactly
      what the last one may not have (HS-F167).
    - [HSIdle.AheadC] itself requires the remaining group to be a legal
      write for the client's method ([aheadc_wrote]), so taking
      [HFMulti.Framings] out of a signature does not take the framing
      requirement out of the invariant (HS-F168).
    - [HSMinv.MixRun] still asks the client to be at [Should] and asks
      [HSMinv.IdleFramings] of every client step, while the frozen
      domains ask only that the client not drift; and [IdleFramings] is
      exactly what an [Idled] at a HEAD index breaks
      ([idle_head_breaks_framings]) (HS-F169).

    So the remaining work is not one obligation.  No new execution domain
    is added. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HSAhead HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The server side of a guarded path is a [HFLimits.KeepPath]

    [HSLimit.jpath_refusal] is this for [HFLimits.RefusalStep] alone.
    With the condition a parameter it reads off any of them, which is
    what the domains' [HFLimits.CloseOn408] component needs. *)
Lemma jpathg_keep P Q c d b ss : JPathG P Q c d b ss -> KeepPath Q d ss.
Proof.
  intros G. induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq].
  - apply KP_one.
  - exact IH.
  - destruct (jpathg_head P Q c d (k, s) ss0 G) as (ss1 & E). cbn [snd] in E. subst ss0.
    exact (KP_step Q d s ss1 s' IH H Hq).
Qed.

(** ** HS364: a 408 on these domains is the log's last entry *)
Theorem dom_keep_408_terminal c d k s ss f : DomKeep c d (k, s) ss -> In (Refused 408 f) (s_log s) ->
  (exists l, s_log s = l ++ [Refused 408 f]) /\ s_mode s = Halted /\ s_due s = true.
Proof.
  intros (_ & G) I0.
  destruct (jpathg_head NoDriftStep (BothStep RefusalStep CloseOn408) c d (k, s) ss G) as (ss0 & E).
  cbn [snd] in E. subst ss.
  exact (late_halts d s ss0 f
           (jpathg_keep NoDriftStep CloseOn408 c d (k, s) (s :: ss0)
              (jpathg_both_right NoDriftStep RefusalStep CloseOn408 c d (k, s) (s :: ss0) G)) I0).
Qed.

(** A halted server appends no further log entry.  That is the whole of
    it (HS-F166): [HFServerConn.W_answer] and [HFServerConn.W_write] are
    available to a halted server, so it may still answer records already
    registered in [HFServerConn.s_pre] and write out the octets of
    [HFServerConn.s_left].  "No further response" and "the client files
    nothing more" do not follow, and are not claimed. *)
Corollary dom_keep_408_log_closed c d k s ss s' f : DomKeep c d (k, s) ss -> In (Refused 408 f) (s_log s) ->
  SRun d s s' -> s_log s' = s_log s /\ s_mode s' = Halted.
Proof.
  intros D I0 R. destruct (dom_keep_408_terminal c d k s ss f D I0) as (_ & Hm & _).
  exact (server_shut d s s' Hm R).
Qed.

(** ** The verdict, with the premises it actually has

    The names carry the premises (HS-F165): the disjunction is about
    [HSAlign.DomKeep400] -- [HSFixed.DomKeep] with [HSAlign.Seen400Step]
    on top -- together with [NoIdleHead], and not about
    [HSFixed.DomKeep] or [HSFixed.DomShould] as such. *)
Definition NoIdleHead (k : cconn) (s : sconn) : Prop :=
  forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD.
Definition IdleHead (k : cconn) (s : sconn) : Prop :=
  exists i m q, nth_error (s_log s) i = Some (Idled m) /\ nth_error (c_sent k) i = Some q /\ req_method q = s_HEAD.
Definition Terminal408 (s : sconn) : Prop :=
  exists l f, s_log s = l ++ [Refused 408 f] /\ s_mode s = Halted /\ s_due s = true.

Theorem no_idle_head_iff k s : NoIdleHead k s <-> ~ IdleHead k s.
Proof.
  split.
  - intros N (i & m & q & Nl & Q & Hq). exact (N i m q Nl Q Hq).
  - intros N i m q Nl Q Hq. apply N. exists i, m, q. split; [exact Nl|]. split; [exact Q|exact Hq].
Qed.

Theorem keep400_noidlehead_strict_or_timeout c d k s ss : DomKeep400 c d (k, s) ss -> NoIdleHead k s ->
  (Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s)) \/ Terminal408 s.
Proof.
  intros D Id.
  destruct (existsb (fun a => match a with Refused st _ => Nat.eqb st 408 | _ => false end) (s_log s)) eqn:Ex.
  - right. destruct (proj1 (existsb_exists _ _) Ex) as (a & I0 & Ea).
    destruct a as [q0|st f|m0]; try discriminate Ea.
    apply Nat.eqb_eq in Ea. subst st.
    assert (Dk : DomKeep c d (k, s) ss).
    { destruct D as (Lo & G). split; [exact Lo|].
      refine (jpathg_weaken NoDriftStep NoDriftStep
                (BothStep (BothStep RefusalStep CloseOn408) Seen400Step)
                (BothStep RefusalStep CloseOn408) c d (k, s) ss _ _ G);
        [intros c0 k0 k' Hp; exact Hp|intros d0 s0 s1 (Hq & _); exact Hq]. }
    destruct (dom_keep_408_terminal c d k s ss f Dk I0) as ((l & El) & Hm & Hd).
    exists l, f. split; [exact El|]. split; [exact Hm|exact Hd].
  - left. refine (dom_keep_400_strict c d k s ss D _ Id).
    intros i st f N E8. subst st.
    assert (I0 : In (Refused 408 f) (s_log s)) by exact (nth_error_In _ _ N).
    assert (B : existsb (fun a => match a with Refused st0 _ => Nat.eqb st0 408 | _ => false end) (s_log s) = true).
    { apply (proj2 (existsb_exists _ _)). exists (Refused 408 f). split; [exact I0|reflexivity]. }
    rewrite B in Ex. discriminate Ex.
Qed.

(** The same on [HSFixed.DomShould].  Note what it still carries: the
    [HSAlign.Seen400Step] path is a premise of its own, because
    [HSFixed.DomShould] does not give it, and [NoIdleHead] is a premise
    too.  It is not a verdict about [HSFixed.DomShould] (HS-F165). *)
Corollary should400_noidlehead_strict_or_timeout c d k s ss : DomShould c d (k, s) ss ->
  JPathG NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) Seen400Step) c d (k, s) ss ->
  NoIdleHead k s ->
  (Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s)) \/ Terminal408 s.
Proof.
  intros Ds G Id. destruct (dom_should_keep c d (k, s) ss Ds) as (Lo & _).
  exact (keep400_noidlehead_strict_or_timeout c d k s ss (conj Lo G) Id).
Qed.

(** ** HS366: the classification on [HSAlign.DomKeep400]

    Whether the client sent a HEAD at an index the connection idled at is
    decidable, so [NoIdleHead] can be dropped from the premises and the
    cases covered three ways.  They are the classes HS-F165 names, less
    the third: a 400 made after the read side closed is ruled out of
    [HSAlign.DomKeep400] by [HSAlign.Seen400Step], so on
    [HSFixed.DomKeep] it stays a class of its own that no theorem here
    covers.  The three disjuncts are not proved exclusive (HS-F171). *)
Definition idle_head_b (k : cconn) (s : sconn) : bool :=
  existsb (fun i => match nth_error (s_log s) i, nth_error (c_sent k) i with
                    | Some (Idled _), Some q => bytes_eqb (req_method q) s_HEAD
                    | _, _ => false
                    end) (List.seq 0 (length (s_log s))).

Lemma idle_head_b_false k s : idle_head_b k s = false -> NoIdleHead k s.
Proof.
  intros E i m q Nl Q Hq.
  assert (Li : i < length (s_log s)) by (apply nth_error_Some; rewrite Nl; discriminate).
  assert (Is : In i (List.seq 0 (length (s_log s)))) by (apply in_seq; lia).
  assert (B : idle_head_b k s = true).
  { apply (proj2 (existsb_exists _ _)). exists i. split; [exact Is|].
    rewrite Nl, Q. exact (proj2 (bytes_eqb_eq _ _) Hq). }
  rewrite B in E. discriminate E.
Qed.

Lemma idle_head_b_true k s : idle_head_b k s = true -> IdleHead k s.
Proof.
  intros E. destruct (proj1 (existsb_exists _ _) E) as (i & _ & Eb).
  destruct (nth_error (s_log s) i) as [[q0|st f|m0]|] eqn:Nl; try discriminate Eb.
  destruct (nth_error (c_sent k) i) as [q|] eqn:Q; [|discriminate Eb].
  exists i, m0, q. split; [exact Nl|]. split; [exact Q|exact (proj1 (bytes_eqb_eq _ _) Eb)].
Qed.

Theorem keep400_cases c d k s ss : DomKeep400 c d (k, s) ss ->
  (Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s))
  \/ Terminal408 s \/ IdleHead k s.
Proof.
  intros D. destruct (idle_head_b k s) eqn:E; [right; right; exact (idle_head_b_true k s E)|].
  destruct (keep400_noidlehead_strict_or_timeout c d k s ss D (idle_head_b_false k s E))
    as [H|H]; [left; exact H|right; left; exact H].
Qed.

(** ** HS-F167: localizing the framing condition, as an interface

    The index has to be the one of the state before the transition: after
    an answer [s_done] has grown, so [HSMinv.ServerNeeds k s'] is not what
    [HFMulti.server_step_q] uses.  [ServerNeedsPre] is.  HS does not
    change HF's file, so the weakening itself is stated here as a
    hypothesis ([ServerStepLocal]) and used as one. *)
Definition ServerNeedsPre (k : cconn) (s s' : sconn) : Prop := FramingsAt (s_done s) k s'.

Theorem server_needs_pre_of_framings k s s' : Framings k s' -> ServerNeedsPre k s s'.
Proof. intros F a m q N Fa Q. exact (F (s_done s) a m q N Fa Q). Qed.

Definition ServerStepLocal : Prop :=
  forall c d k s s', JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
    ServerNeedsPre k s s' -> MInvC k s -> MInvC k s'.

Theorem server_step_local_holds_of_framings : (forall c d k s s', JRun c d jfresh (k, s) -> SStep d s s' ->
  Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  Framings k s' -> MInvC k s -> MInvC k s').
Proof. exact server_step_free. Qed.

(** The run whose client steps ask only [HSMinv.IdleFramings] and whose
    server steps ask only the local condition.  Granted the weakening, it
    keeps the invariant -- and therefore strict attribution.  This does
    not close the goal: the local condition still asks for agreement at
    the answered index, which is what the last index may not have. *)
Inductive LocRun (c : ccfg) (d : scfg) : cconn * sconn -> Prop :=
| LR_here : LocRun c d jfresh
| LR_client k k' s : LocRun c d (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> IdleFramings k' s ->
    LocRun c d (k', s)
| LR_server k s s' : LocRun c d (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> ServerNeedsPre k s s' ->
    LocRun c d (k, s').

Lemma locrun_jrun c d b : LocRun c d b -> JRun c d jfresh b.
Proof.
  induction 1 as [|k k' s _ IH H Bg Fn _|k s s' _ IH H Bg Fn _];
    [apply JR_here
    |exact (JR_step c d jfresh (k, s) (k', s) IH (J_client c d k k' s H Bg Fn))
    |exact (JR_step c d jfresh (k, s) (k, s') IH (J_server c d k s s' H Bg Fn))].
Qed.

Theorem locrun_minvc c d b : ServerStepLocal -> obeys (c_lv c) Should -> LocRun c d b -> MInvC (fst b) (snd b).
Proof.
  intros Sl Ob. induction 1 as [|k k' s M IH H Bg Fn Fr|k s s' M IH H Bg Fn Fr]; cbn [fst snd] in *.
  - exact (minvx0_minvc _ _ minvx0_fresh).
  - exact (client_step_idle c d k k' s Ob (locrun_jrun c d (k, s) M) H Fr IH).
  - exact (Sl c d k s s' (locrun_jrun c d (k, s) M) H Bg Fn Fr IH).
Qed.

Theorem locrun_strict c d k s : ServerStepLocal -> obeys (c_lv c) Should -> LocRun c d (k, s) -> StrictAttrib k s.
Proof.
  intros Sl Ob M.
  exact (gotinv_strict c d k s (locrun_jrun c d (k, s) M) (proj1 (locrun_minvc c d (k, s) Sl Ob M))).
Qed.

(** ** HS-F168: the invariant asks for the framing itself

    Dropping [HFMulti.Framings] from a signature is not the invariant
    dropping it.  [HSIdle.AheadC]'s second disjunct carries a
    [HFMulti.Wrote] for the client's own method, so the remaining group
    has to be a legal write for that method -- which is just what a
    disagreeing last index need not give. *)
Theorem aheadi_wrote k s T : AheadI k s T ->
  exists q rest w dd kk, nth_error (c_sent k) (c_owner k) = Some q /\
    Wrote (req_method q) (offers_upgrade q) rest w dd kk.
Proof.
  intros (_ & q & ws & rest & w & dd & kk & gs & Q & _ & _ & _ & Wr & _).
  exists q, rest, w, dd, kk. split; [exact Q|exact Wr].
Qed.

Theorem aheadc_wrote k s T : AheadC chain_laterX k s T -> c_owner k < vdone s ->
  exists q rest w dd kk, nth_error (c_sent k) (c_owner k) = Some q /\
    Wrote (req_method q) (offers_upgrade q) rest w dd kk.
Proof.
  intros A Lt. destruct (aheadc_aheadi k s T A) as [Ah|Ai];
    [exact (aheadi_wrote k s T (ahead_aheadi k s T Ah Lt))|exact (aheadi_wrote k s T Ai)].
Qed.

(** ** HS-F169: what the client side still asks

    [HSMinv.MixRun] and [LocRun] ask the client to be at [Should], while
    the frozen domains ask only that it not drift; that gap is HS375 to
    HS377.  And the client-side condition that was weakened is exactly
    what an [Idled] at a HEAD index breaks, so the two cannot be counted
    as settled on the server's side. *)
Theorem idle_head_breaks_framings k s i m q : nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> m <> s_HEAD -> ~ IdleFramings k s.
Proof.
  intros Nl Q Hq Nm F. pose proof (F i m q Nl Q) as E.
  rewrite (proj2 (bytes_eqb_eq _ _) Hq) in E.
  destruct (bytes_eqb m s_HEAD) eqn:Eb; [exact (Nm (proj1 (bytes_eqb_eq _ _) Eb))|discriminate E].
Qed.
