(** * HS544: where a run files its last record

    To judge the stripped history on a run, the candidate needs the state
    the connection was in before the client filed the connection-level
    response: there the archive is the prefix and nothing of the
    exception is in play.  [run_split_last_record] says every run reaches
    such a state, and reaches the end from it.

    The proof is the obvious induction and nothing more: a step either
    files one record ([SORead.JRec]) or files none ([SORead.JNone]), so
    the archive the run's own labels give grows one record at a time.
    What the lemma does not do is say that the earlier state is a normal
    connection -- that still needs [HSSafe4.Normal], attribution
    included, and so is where the open premise of [HSResolve] sits.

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
  HSEnd HSGap HSDomains HSEvent HSShould HSBoth HSAfter HSPrefix HSDomRun HSResolve HSNeeded.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The labels' archive grows one record at a time *)

Lemma ic_ev_snoc (l : list jev) (x : jev) :
  ic_ev (l ++ [x]) = ic_ev l ++ match x with JRec i a e => [(i, (a, e))] | JNone => [] end.
Proof.
  unfold ic_ev. rewrite recs_snoc, map_app.
  destruct x; reflexivity.
Qed.

(** ** HS544: the state before the last record *)

Theorem run_split_last_record c d l b (cpre : list (nat * span)) (i : nat) (sp : span) :
  STRun c d l b -> ic_ev l = cpre ++ [(i, sp)] ->
  exists l0 b0, STRun c d l0 b0 /\ ic_ev l0 = cpre /\ JRun c d b0 b.
Proof.
  intros T. revert cpre i sp.
  induction T as [|l b b' T IH H Dn]; intros cpre i sp Ec.
  - cbn in Ec. destruct cpre; discriminate Ec.
  - rewrite ic_ev_snoc in Ec. destruct (jlab b b') as [i0 a0 e0|] eqn:El.
    + apply app_inj_tail in Ec. destruct Ec as (<- & _).
      exists l, b. split; [exact T|]. split; [reflexivity|].
      exact (JR_step c d b b b' (JR_here c d b) H).
    + rewrite app_nil_r in Ec.
      destruct (IH cpre i sp Ec) as (l1 & b1 & T1 & Ec1 & R1).
      exists l1, b1. split; [exact T1|]. split; [exact Ec1|].
      exact (JR_step c d b1 b b' R1 H).
Qed.

Corollary run_split_pair c d l k s (cpre : list (nat * span)) (i : nat) (sp : span) :
  STRun c d l (k, s) -> ic_ev l = cpre ++ [(i, sp)] ->
  exists l0 k0 s0, STRun c d l0 (k0, s0) /\ ic_ev l0 = cpre /\ JRun c d (k0, s0) (k, s).
Proof.
  intros T Ec. destruct (run_split_last_record c d l (k, s) cpre i sp T Ec) as (l0 & (k0, s0) & T0 & Ec0 & R0).
  exists l0, k0, s0. split; [exact T0|]. split; [exact Ec0|exact R0].
Qed.

(** ** Appending requests the server never read

    [HSPrefix.hcci_snoc_none] extends a judged observation by one such
    request.  [RHccI.Seq] is prefix-closed, so the step can be iterated,
    and the writer's whole tail of unread requests can be appended at
    once. *)

Lemma seq_app_left (xs ys : list span) : RHccI.Seq (xs ++ ys) -> RHccI.Seq xs.
Proof.
  intros (Ex & Ne). split.
  - intros i j Lij Lj.
    rewrite <- (app_nth1 xs ys (0, 0) (Nat.lt_trans i j (length xs) Lij Lj)),
            <- (app_nth1 xs ys (0, 0) Lj).
    apply Ex; [exact Lij|rewrite length_app; lia].
  - intros j Lj. rewrite <- (app_nth1 xs ys (0, 0) Lj).
    apply Ne. rewrite length_app; lia.
Qed.

Lemma hcci_iw_app (o : @RHccI.iobs qview) (w ws : list (span * qview)) :
  RHccI.iw o = Some w -> RHccI.ip o = None ->
  (forall i s0, In (i, s0) (RHccI.ic o) -> i < length w) ->
  RHccI.Seq (map fst (w ++ ws)) ->
  RHccI.HCCI qok o ->
  RHccI.HCCI qok (RHccI.IObs (Some (w ++ ws)) (RHccI.ir o) (RHccI.ip o) (RHccI.ig o) (RHccI.ic o)).
Proof.
  intros Ew Ep Hi. revert ws.
  refine (rev_ind _ _ _); [|intros x ws IH].
  - intros _ Hc. rewrite app_nil_r.
    apply (hcci_transfer o); [cbn [RHccI.iw]; exact (eq_sym Ew)|reflexivity|reflexivity|reflexivity| |exact Hc].
    intros j. reflexivity.
  - intros Sq Hc.
    assert (Sq1 : RHccI.Seq (map fst (w ++ ws))).
    { apply (seq_app_left _ (map fst [x])).
      rewrite <- map_app, <- app_assoc. exact Sq. }
    pose proof (IH Sq1 Hc) as Hc1.
    apply (hcci_snoc_none
             (RHccI.IObs (Some (w ++ ws)) (RHccI.ir o) (RHccI.ip o) (RHccI.ig o) (RHccI.ic o))
             _ (w ++ ws) (fst x) (snd x));
      [reflexivity| | | | | | | |exact Hc1].
    + cbn [RHccI.iw]. rewrite <- app_assoc.
      destruct x as (sp, v). reflexivity.
    + reflexivity.
    + cbn [RHccI.ip]. exact Ep.
    + reflexivity.
    + intros j. reflexivity.
    + cbn [RHccI.ic]. intros i s0 I. pose proof (Hi i s0 I). rewrite length_app. lia.
    + cbn [RHccI.iw]. destruct x as (sp, v). rewrite <- app_assoc. exact Sq.
Qed.

(** ** HS545: the stripped history, from the earlier state's judgement

    What the exception asks of the history with the connection-level
    record taken out is settled by the state before that record was
    filed, plus the requests the server never read.  So the remaining
    run-level obligation is only that the earlier state's projection is
    judged -- [HSSafe4.conn_projection_gs], attribution included. *)

Theorem strip_hcci (o o0 : @RHccI.iobs qview) (w0 ws : list (span * qview))
                   (cpre : list (nat * span)) :
  RHccI.iw o0 = Some w0 -> RHccI.iw o = Some (w0 ++ ws) ->
  RHccI.ir o = RHccI.ir o0 -> RHccI.ip o = None -> RHccI.ip o0 = None ->
  RHccI.ic o0 = cpre ->
  (forall j, RHccI.inst_at (RHccI.ig o) j = RHccI.inst_at (RHccI.ig o0) j) ->
  (forall i s0, In (i, s0) cpre -> i < length w0) ->
  RHccI.Seq (map fst (w0 ++ ws)) ->
  RHccI.HCCI qok o0 -> RHccI.HCCI qok (strip o cpre).
Proof.
  intros Ew0 Ew Er Ep Ep0 Ec Eg Hi Sq Hc.
  assert (Hi0 : forall i s0, In (i, s0) (RHccI.ic o0) -> i < length w0)
    by (rewrite Ec; exact Hi).
  pose proof (hcci_iw_app o0 w0 ws Ew0 Ep0 Hi0 Sq Hc) as Hc1.
  apply (hcci_transfer
           (RHccI.IObs (Some (w0 ++ ws)) (RHccI.ir o0) (RHccI.ip o0) (RHccI.ig o0) (RHccI.ic o0)));
    [| | | | |exact Hc1].
  - cbn [RHccI.iw strip RResolve.strip]. rewrite Ew. reflexivity.
  - cbn [RHccI.ir strip RResolve.strip]. exact Er.
  - cbn [RHccI.ip strip RResolve.strip]. rewrite Ep, Ep0. reflexivity.
  - cbn [RHccI.ic strip RResolve.strip]. exact (eq_sym Ec).
  - intros j. cbn [RHccI.ig strip RResolve.strip]. exact (Eg j).
Qed.
