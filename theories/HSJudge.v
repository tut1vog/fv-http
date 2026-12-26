(** * HS-IV-R (sixth batch): HS381 to HS385, where the two counterexamples live

    The frozen domains ([HSFixed.DomFree], [HSFixed.DomKeep],
    [HSFixed.DomShould]) carry two verdicts and two holes.  [DomFree] is
    settled NO ([HSFixed.dom_free_not_strict]); [DomKeep] and [DomShould]
    are open (HS-F152, HS-F153).  This batch asks what the open part is
    made of, and answers it by locating the two known counterexamples.

    The answer is that neither of them is in [DomKeep], and for two
    different reasons:

    - the run of [HSIdle.should_head_desync] -- the one on which
      attribution actually fails at a client that obeys [Should] -- needs
      a 414 refused before the method is fixed, and [HFLimits.LimitsOk]
      forbids exactly that (HS381);
    - the run of [HSFixed.dom_free_should_not_strict] -- the one that
      settles [DomFree] -- drifts at its first client step, and
      [HSClose.NoDriftStep] forbids exactly that (HS382).

    So within the frozen domains every state known to break the
    sufficient condition still satisfies the property, and the one state
    known to break the property is provably outside.  That is the
    judgement, and it is not a verdict (HS383).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS381: the desync witness is outside all three domains

    [HSIdle.srv_lim] refuses with a 414 when it has read [HSIdle.pre2],
    the first two octets of a HEAD's request line.  Those two octets are
    "HE", and with "HE" in, the request line can still be a HEAD's or
    another's ([HFLimits.he_unfixed]), so the limit has no basis
    ([HFLimits.Basis414]).  [HFLimits.short_not_ok] is that argument. *)
Theorem pre2_he : pre2 = B "HE".
Proof. vm_compute. reflexivity. Qed.

Theorem lim_pre2_not_ok : ~ LimitsOk lim_pre2.
Proof.
  apply (short_not_ok lim_pre2 414); [right; left; reflexivity|].
  unfold lim_pre2. split; [reflexivity|exact (eq_sym pre2_he)].
Qed.

Corollary srv_lim_not_ok : ~ LimitsOk (k_lim srv_lim).
Proof. cbn [k_lim srv_lim]. exact lim_pre2_not_ok. Qed.

(** So no state of that server is in any of the three domains: they all
    carry [HFLimits.LimitsOk] on the configuration, which is about the
    configuration alone. *)
Theorem desync_not_free b ss : ~ DomFree cl_should srv_lim b ss.
Proof. intros (Lo & _). exact (srv_lim_not_ok Lo). Qed.

Corollary desync_not_keep b ss : ~ DomKeep cl_should srv_lim b ss.
Proof. intros K. exact (desync_not_free b ss (dom_keep_free cl_should srv_lim b ss K)). Qed.

Corollary desync_not_should b ss : ~ DomShould cl_should srv_lim b ss.
Proof. intros S. exact (desync_not_keep b ss (dom_should_keep cl_should srv_lim b ss S)). Qed.

(** In particular for the state of [HSIdle.should_head_desync] itself,
    where strict attribution fails. *)
Corollary head_desync_outside ss : JRun cl_should srv_lim jfresh (dk6, ds4) /\
  ~ StrictAttrib dk6 ds4 /\ ~ DomFree cl_should srv_lim (dk6, ds4) ss.
Proof.
  split; [exact head_desync_run|].
  split; [|exact (desync_not_free (dk6, ds4) ss)].
  intros H.
  assert (Rr : RespRead dk6 1 smug_r) by (cbn [RespRead c_got dk6 In]; tauto).
  destruct (H 1 smug_r Rr) as (q & r & _ & (ws & N & _) & _). vm_compute in N. discriminate N.
Qed.

(** ** HS382: the [DomFree] witness drifts

    [HSFixed.dom_free_should_not_strict] runs [HSIdle.cl_lax] on
    [HSRefuse.origin_late], whose limits are [HFServerRead.no_limits] and
    so trivially sound ([HFLimits.no_limits_ok]): HS381's reason does not
    apply to it.  What keeps it out of [DomKeep] is the client's first
    step, which throws away input that is not blank with nothing
    outstanding -- the footprint [HSIdle.Drifts] names. *)
Theorem drifts_km1_km2 : Drifts km1 km2.
Proof.
  unfold Drifts, km1, km2. cbn [c_wait c_in c_all c_end c_sent c_got c_out c_left c_mode].
  split; [reflexivity|]. split; [vm_compute; reflexivity|reflexivity].
Qed.

Corollary km1_km2_not_nodrift : ~ NoDriftStep cl_lax km1 km2.
Proof. intros N. exact (N drifts_km1_km2). Qed.

(** The two exclusions are by different causes: that server's limits are
    sound, and the desync run's client never drifts. *)
Theorem two_causes : LimitsOk (k_lim origin_late) /\ ~ LimitsOk (k_lim srv_lim) /\
  Drifts km1 km2 /\ (forall b b', JStep cl_should srv_lim b b' -> ~ Drifts (fst b) (fst b')).
Proof.
  split; [cbn [k_lim origin_late]; exact no_limits_ok|].
  split; [exact srv_lim_not_ok|].
  split; [exact drifts_km1_km2|].
  intros b b' S. exact (should_no_drift cl_should srv_lim b b' I S).
Qed.

(** ** HS383: what the open part of [DomKeep] is made of

    A [DomKeep] path is a run that never drifts, so everything the
    no-drift induction proves holds on it with no level asked of either
    side.  [HSClose.jpathg_jpathd] and [HSClose.jpathd_jrund] are the
    bridge; this states it for the domain. *)
Theorem dom_keep_jrund c d b ss : DomKeep c d b ss -> JRunD c d jfresh b.
Proof.
  intros (_ & G).
  exact (jpathd_jrund c d b ss (proj1 (jpathg_jpathd c d b ss) (jpathg_close_refusal NoDriftStep c d b ss G))).
Qed.

Corollary dom_keep_framings_strict c d k s ss : DomKeep c d (k, s) ss -> Framings k s -> StrictAttrib k s.
Proof. intros K F. exact (strict_attrib_nodrift c d k s (dom_keep_jrund c d (k, s) ss K) F). Qed.

Corollary dom_should_framings_strict c d k s ss : DomShould c d (k, s) ss -> Framings k s -> StrictAttrib k s.
Proof.
  intros S F.
  exact (dom_keep_framings_strict c d k s ss (dom_should_keep c d (k, s) ss S) F).
Qed.

(** And a client step the domain allows carries the invariant with no
    level asked of either side: the step condition [DomKeep] puts on its
    own client steps is exactly the one [HSDrift.client_step_idle_nodrift]
    needs.  So what is left open on [DomKeep] is the framing condition at
    the indices those runs use, not the level and not the drift. *)
Theorem keep_client_step c d k k' s ss : DomKeep c d (k, s) ss -> NoDriftStep c k k' ->
  KStep c k k' -> IdleFramings k' s -> MInvC k s -> MInvC k' s.
Proof.
  intros K Nd H Fr M.
  exact (client_step_idle_nodrift c d k k' s Nd
           (jrund_jrun c d jfresh (k, s) (dom_keep_jrund c d (k, s) ss K)) H Fr M).
Qed.

(** The step it extends to stays in the domain, so the statement is about
    the domain's own steps and not about steps it forbids. *)
Corollary keep_client_stays c d k k' s ss : DomKeep c d (k, s) ss -> NoDriftStep c k k' ->
  KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> DomKeep c d (k', s) ss.
Proof.
  intros (Lo & G) Nd H Bg Fn. split; [exact Lo|].
  exact (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) c d k k' s ss G H Bg Fn Nd).
Qed.

(** ** HS384: in the seen-refusal domain a disagreeing refusal is a 408

    [HSFixed.path_refusal_method] says that on a [HSFixed.DomKeepSeen]
    path a logged refusal other than a 408 names the method of the
    request at its index.  So the mechanism the desync witness uses -- a
    refusal blind to the method, whose framing the client then reads
    against its own -- is confined there to the 408, and a 408 ends the
    connection ([HFLimits.CloseOn408], [HSTimeout.dom_keep_408_terminal]). *)
Theorem keep_seen_disagree_408 c d k s ss i st f q : DomKeepSeen c d (k, s) ss ->
  nth_error (s_log s) i = Some (Refused st f) -> nth_error (c_sent k) i = Some q ->
  f <> req_method q -> st = 408.
Proof.
  intros (Lo & G) N Q Ne.
  destruct (Nat.eq_dec st 408) as [E|N8]; [exact E|].
  destruct (Ne (path_refusal_method c d k s ss i st f q Lo
                  (jpathg_weaken NoDriftStep NoDriftStep
                     (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep)
                     (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss
                     (fun _ _ _ H => H)
                     (fun _ _ _ H => conj (proj1 (proj1 H)) (proj2 H)) G)
                  N N8 Q)).
Qed.

(** ** HS385: the judgement, as one statement

    Nothing here is a verdict on [DomKeep] or [DomShould].  What it says
    is where the open part is not: not in the level, not in the drift,
    and not in the known failure, which is outside. *)
Theorem keep_judgement :
  (* the failure is outside *)
  (forall b ss, ~ DomFree cl_should srv_lim b ss) /\
  (* the [DomFree] witness is kept out by the step condition, not the limits *)
  Drifts km1 km2 /\ LimitsOk (k_lim origin_late) /\
  (* and inside, the sufficient condition still closes the question *)
  (forall c d k s ss, DomKeep c d (k, s) ss -> Framings k s -> StrictAttrib k s).
Proof.
  split; [exact desync_not_free|].
  split; [exact drifts_km1_km2|].
  split; [cbn [k_lim origin_late]; exact no_limits_ok|].
  exact (fun c d k s ss K F => dom_keep_framings_strict c d k s ss K F).
Qed.
