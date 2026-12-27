(** * HS451 to HS453: the candidate, the execution domain and the
      interpretation, fixed for HS-V

    HS-V judges [RHccI.HCCI] on HF's single-connection HTTP/1.1 runs.  This
    file fixes the three things the rest of HS-V will refer to, and nothing
    else: it proves no safety property.

    **HS451, the candidate.**  [RHccI]'s single-connection candidate as it
    stands on main after SD-II's #755: [RHccI.HCCI] with the response
    instances [RHccI.iobs] carries, observation well-formedness
    [RHccI.ObsWF] kept apart from it, and the four verdicts
    [RHccI.ISafe], [RHccI.IViol], [RHccI.IGap], [RHccI.IIll].  The
    decomposition HS-V-B and HS-V-C will use is [RHccI.hcci_local]:
    with the writer's messages known, [RHccI.HCCI] is
    [RHccI.ILAlign] and [RHccI.ILSem] and [RHccI.LRespI].  [RHop3] and the
    later multi-hop interfaces are **not** used here.  SD-II's rulings that
    come with this version: the [HFMultiEx.idle_crosses] difference is a
    candidate misjudgement (R-III-7), not a protocol defect; and "no
    smuggling" is written [SDCore.ChainSmuggling], never "SD 1.0".

    **HS452, the execution domain**, in three layers that HS-V keeps
    apart, because what each one buys is a different claim:

    - [ExecBase]: an HF joint run, [HFConn.JRun] from [HFConn.jfresh], and
      nothing more.  What HS proves here is a property of the formal
      protocol.
    - [ExecRfc]: the corrected subdomain of #709 -- [HFLimits.LimitsOk] and
      [HFLimits.RefusalStep] on the run's server steps.  These stand for
      RFC obligations.
    - [ExecPolicy]: [ExecRfc] with [HFLimits.CloseOn408] as well.  That one
      is an **extra deployment policy**, already so ruled, so a result that
      needs this layer is not a guarantee of the standard itself.

    [HSFixed.DomKeep] and [HSFixed.DomShould] sit inside [ExecPolicy]
    ([dom_keep_policy]); they add conditions on the client and on the
    server's compliance level, which HS-V states where it uses them.

    **HS453, the interpretation.**  [hok] is [SpRun.req_sim] and the
    observation's value type is the whole [Spec.request], as SD-II ruled:
    method, target, version, fields and their order, content, trailers and
    their order.  Approved **for this domain only**.  Registered with it,
    G3: [SpRun.sq] compresses every run of spaces, not only the one an
    obs-fold expands to (SD-II-N's [SNField.quote_missed] is the control),
    so [hok] is not a general semantic equivalence and this file claims no
    more.  Whether, with no obs-fold in the run, the raw bytes force field
    values to be equal outright is open and recorded as a limitation.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** HS453: the value type and the interpretation *)
Definition hok : request -> request -> Prop := req_sim.
Notation hobs := (@RHccI.iobs request).

Lemma hok_refl q : hok q q.
Proof. exact (req_sim_refl q). Qed.
Lemma hok_sym q q' : hok q q' -> hok q' q.
Proof. exact (req_sim_sym q q'). Qed.
Lemma hok_trans q1 q2 q3 : hok q1 q2 -> hok q2 q3 -> hok q1 q3.
Proof. exact (req_sim_trans q1 q2 q3). Qed.

(** ** HS451: the candidate, at this instance *)
Definition HSafe (o : hobs) : Prop := ISafe hok o.
Definition HViol (o : hobs) : Prop := IViol hok o.
Definition HGap (o : hobs) : Prop := IGap hok o.
Definition HIll (o : hobs) : Prop := IIll o.

Theorem hverdicts_disjoint o :
  ~ (HSafe o /\ HViol o) /\ ~ (HGap o /\ HViol o) /\ ~ (HSafe o /\ HGap o) /\
  ~ (HIll o /\ (HSafe o \/ HViol o \/ HGap o)).
Proof. exact (iverdicts_disjoint hok o). Qed.

(** The decomposition HS-V-B and HS-V-C will discharge. *)
Theorem hcci_parts o w : iw o = Some w -> ObsWF o -> Known o w ->
  (HCCI hok o <-> ILAlign o w /\ ILSem hok o w /\ LRespI o w).
Proof. exact (hcci_local hok o w). Qed.

(** ** HS452: the three layers of the execution domain *)
Definition ExecBase (c : ccfg) (d : scfg) (k : cconn) (s : sconn) : Prop :=
  JRun c d jfresh (k, s).

Definition ExecRfc (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  LimitsOk (k_lim d) /\ JPathG AnyStep RefusalStep c d b ss.

Definition ExecPolicy (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  LimitsOk (k_lim d) /\ JPathG AnyStep (BothStep RefusalStep CloseOn408) c d b ss.

Theorem exec_policy_rfc c d b ss : ExecPolicy c d b ss -> ExecRfc c d b ss.
Proof.
  intros (Lo & G). split; [exact Lo|].
  exact (jpathg_both_left AnyStep RefusalStep CloseOn408 c d b ss G).
Qed.

Theorem exec_rfc_base c d k s ss : ExecRfc c d (k, s) ss -> ExecBase c d k s.
Proof. intros (_ & G). exact (jpathg_jrun _ _ c d (k, s) ss G). Qed.

Corollary exec_policy_base c d k s ss : ExecPolicy c d (k, s) ss -> ExecBase c d k s.
Proof. intros P. exact (exec_rfc_base c d k s ss (exec_policy_rfc c d (k, s) ss P)). Qed.

(** The frozen domains of HS-IV sit in the policy layer: they add
    conditions on the client ([HSClose.NoDriftStep]) and, for
    [HSFixed.DomShould], on the server's compliance level. *)
Theorem dom_keep_policy c d b ss : DomKeep c d b ss -> ExecPolicy c d b ss.
Proof.
  intros (Lo & G). split; [exact Lo|].
  refine (jpathg_weaken NoDriftStep AnyStep (BothStep RefusalStep CloseOn408)
            (BothStep RefusalStep CloseOn408) c d b ss _ _ G);
    [intros; exact I|intros d0 s s' Hq; exact Hq].
Qed.

Corollary dom_should_policy c d b ss : DomShould c d b ss -> ExecPolicy c d b ss.
Proof. intros S0. exact (dom_keep_policy c d b ss (dom_should_keep c d b ss S0)). Qed.

(** And the layers are not empty: HS319's witness is in all of them. *)
Theorem exec_layers_nonempty : exists c d b ss,
  ExecPolicy c d b ss /\ ExecRfc c d b ss /\ ExecBase c (snd (c, d)) (fst b) (snd b).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  exists cl_should, origin_late, (dk3, ref_s2 m), [ref_s2 m; sfresh].
  assert (P : ExecPolicy cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh]).
  { exact (dom_keep_policy cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh]
             (conj ltac:(cbn [k_lim origin_late]; exact no_limits_ok) (idle_head_path m Am))). }
  split; [exact P|]. split; [exact (exec_policy_rfc _ _ _ _ P)|].
  cbn [fst snd]. exact (exec_policy_base cl_should origin_late dk3 (ref_s2 m) _ P).
Qed.
