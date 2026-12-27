(** * HS543: are the missing premises needed to exclude a violation?

    HS536-HS542 reduced [RResolve.Resolves0] to response attribution and
    left [RResolve.FinalOK] standing on a status range the grammar does
    not give.  The question the review put to both is whether a premise
    that is missing blocks a **sufficient** condition only, or whether
    HCC v1 then calls the connection a violation.  For a connection whose
    last response is the connection's own and which the client archived,
    the answer is the second one.

    [tail_breaks_plain]: on that shape the candidate's ordinary route
    fails, because the client holds a record under a request for which
    the server's table has no instance ([RHccI.LRespI]).  So consistency
    can only come from the 408 exception.

    [tail_viol_without_resolves]: and if the exception's whole package --
    [RResolve.Resolves0], the candidate's judgement on the stripped
    history, [RResolve.StatOK] and [RResolve.FinalOK] -- fails for every
    candidate solution, the verdict is [HCCv1.Viol], not a gap.
    [low_status_tail_viol] is that with the one failure this development
    has a witness for: an earlier response whose recorded status is below
    200, which the grammar allows ([HSResolve.final_status_needs_range]).

    What is necessary is the package, **not** the premises this
    development uses to get it: [HFMulti.Framings] and [HFMulti.Steady]
    are sufficient premises of [HSResolve.resolves_of_run], and nothing
    here shows either is necessary -- [HSClose.idle_head_witness] is a run
    where [HFMulti.Framings] fails and attribution holds all the same.
    Whether they are necessary is open.  Also open is whether an HF
    execution can reach the observation [low_status_tail_viol] is about,
    which is the run-level half and needs a server that writes such a
    status.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSShould HSBoth HSAfter HSPrefix HSDomRun HSResolve.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The ordinary route fails on this shape

    [HSProjNone.lrespi_fails] says it for the request-valued observation;
    the argument is the same whatever the value type. *)

Lemma lrespi_fails_q (o : @RHccI.iobs qview) (w : list (span * qview)) (i : nat) :
  i < length w -> RHccI.inst_at (RHccI.ig o) i = [] ->
  RHccI.recs_at (RHccI.ic o) i <> [] -> ~ RHccI.LRespI o w.
Proof.
  intros Li Ei Ne Lr. destruct (Lr i Li) as (Pf & _). unfold RHccI.Prefix in Pf.
  rewrite Ei in Pf. destruct (RHccI.recs_at (RHccI.ic o) i) as [|r rs] eqn:Er;
    [exact (Ne eq_refl)|].
  cbn [firstn length] in Pf. discriminate Pf.
Qed.

(** No entry of the server's table is tagged with a request it did not
    read, so at the index the client filed the connection's own response
    under there is no instance at all. *)
Lemma inst_at_above (o : @RHccI.iobs qview) (i : nat) :
  (forall sp j, In (sp, Some j) (RHccI.ig o) -> j < i) -> RHccI.inst_at (RHccI.ig o) i = [].
Proof.
  intros Ht. unfold RHccI.inst_at.
  destruct (map fst (filter _ (RHccI.ig o))) as [|sp rest] eqn:Em; [reflexivity|].
  exfalso.
  assert (I : In sp (map fst (filter (fun x => match snd x with Some j' => Nat.eqb j' i | None => false end) (RHccI.ig o))))
    by (rewrite Em; left; reflexivity).
  apply in_map_iff in I. destruct I as ((sp0, t0) & E0 & I0). cbn [fst] in E0. subst sp0.
  apply filter_In in I0. destruct I0 as (I0 & Et). cbn [snd] in Et.
  destruct t0 as [j0|]; [|discriminate Et]. apply Nat.eqb_eq in Et. subst j0.
  pose proof (Ht sp i I0). lia.
Qed.

Theorem tail_breaks_plain (o : @RHccI.iobs qview) (w : list (span * qview)) (i : nat) :
  RHccI.iw o = Some w -> RHccI.ObsWF o -> RHccI.Known o w ->
  (forall sp j, In (sp, Some j) (RHccI.ig o) -> j < i) ->
  RHccI.recs_at (RHccI.ic o) i <> [] -> i < length w ->
  ~ RHccI.HCCI qok o.
Proof.
  intros Ew Wf Kn Ht Ne Li Hc.
  destruct (proj1 (RHccI.hcci_local qok o w Ew Wf Kn) Hc) as (_ & _ & Lr).
  exact (lrespi_fails_q o w i Li (inst_at_above o i Ht) Ne Lr).
Qed.

Corollary tail_breaks_plainx (o : @RHccI.iobs qview) (w : list (span * qview)) (i : nat) :
  RHccI.iw o = Some w -> RHccI.ObsWF o -> RHccI.Known o w ->
  (forall sp j, In (sp, Some j) (RHccI.ig o) -> j < i) ->
  RHccI.recs_at (RHccI.ic o) i <> [] -> i < length w ->
  ~ RHccI.HCCIx qok o [].
Proof.
  intros Ew Wf Kn Ht Ne Li X.
  exact (tail_breaks_plain o w i Ew Wf Kn Ht Ne Li (proj1 (RHccI.hccix_nil qok o) X)).
Qed.

(** ** HS543: so the exception is the only route, and its failure is a
       violation *)

Theorem cons_needs_resolves (o : @RHccI.iobs qview) (b : bool)
                            (sts : list (span * nat)) (wv rv : list (span * rview)) :
  ~ RHccI.HCCIx qok o [] ->
  HCCv1.Consistent (one o [] b sts wv rv) ->
  exists c i s, Resolves0 o b c i s /\ RHccI.HCCIx qok (strip o c) [] /\
                StatOK sts s /\ FinalOK c i sts.
Proof.
  intros Np Cs. destruct (proj1 (one_cons o [] b sts wv rv) Cs) as (X & _).
  destruct X as [X|X]; [exact (match Np X with end)|exact X].
Qed.

Theorem tail_viol_without_resolves (o : @RHccI.iobs qview) (w : list (span * qview))
                                   (b : bool) (i : nat)
                                   (sts : list (span * nat)) (wv rv : list (span * rview)) :
  RHccI.iw o = Some w -> RHccI.ObsWF o -> RHccI.Known o w ->
  (forall sp j, In (sp, Some j) (RHccI.ig o) -> j < i) ->
  RHccI.recs_at (RHccI.ic o) i <> [] -> i < length w ->
  (forall c j s, ~ (Resolves0 o b c j s /\ RHccI.HCCIx qok (strip o c) [] /\
                    StatOK sts s /\ FinalOK c j sts)) ->
  HCCv1.WF (one o [] b sts wv rv) ->
  HCCv1.Viol (one o [] b sts wv rv).
Proof.
  intros Ew Wf Kn Ht Ne Li Hno W. split; [exact W|].
  intros Cs.
  destruct (cons_needs_resolves o b sts wv rv
              (tail_breaks_plainx o w i Ew Wf Kn Ht Ne Li) Cs) as (c & j & s & R & X & S1 & F1).
  exact (Hno c j s (conj R (conj X (conj S1 F1)))).
Qed.

(** The failure this development has a witness for: a status the grammar
    allows and [RResolve.FinalOK] rejects.  With one connection-level
    response the solution is unique ([HSPrefix.resolves_unique]), so one
    such status in the table settles every solution at once. *)

Theorem low_status_tail_viol (o : @RHccI.iobs qview) (w : list (span * qview)) (i : nat)
                             (c : list (nat * span)) (s sp' : span) (st : nat) (j : nat)
                             (sts : list (span * nat)) (wv rv : list (span * rview)) :
  RHccI.iw o = Some w -> RHccI.ObsWF o -> RHccI.Known o w ->
  (forall sp k, In (sp, Some k) (RHccI.ig o) -> k < i) ->
  RHccI.recs_at (RHccI.ic o) i <> [] -> i < length w ->
  OneTail o s -> Resolves0 o true c i s ->
  j < i -> lastr (RHccI.recs_at c j) = Some sp' -> In (sp', st) sts -> st < 200 ->
  HCCv1.WF (one o [] true sts wv rv) ->
  HCCv1.Viol (one o [] true sts wv rv).
Proof.
  intros Ew Wf Kn Ht Ne Li (In0 & Un) R Lj El Ist Lst W.
  apply (tail_viol_without_resolves o w true i sts wv rv Ew Wf Kn Ht Ne Li); [|exact W].
  intros c' j' s' (R' & _ & _ & F').
  destruct (resolves_unique o c i s c' j' s' Un R R') as (<- & <- & _).
  pose proof (F' j sp' st Lj El Ist). lia.
Qed.
