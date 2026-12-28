(** * HS546 to HS549: attribution without [HFMulti.Framings]

    HS536-HS545 left one bottleneck under two of the five obligations:
    response attribution, which this development has only ever got from
    [HFMulti.Framings] -- and [HSBoth.DomBoth] does not give that
    ([HSResolve.dom_both_framings_no]).  HS543 also showed that
    [HFMulti.Framings] is not known to be necessary, so a route that does
    without it is as good as supplying it.

    REF-X's [RefRefusals.brief_minv] is such a route: [HFMulti.Steady],
    [RefRefusals.plainly] (every refusal answered by a single response
    with no transfer coding and a zero content length) and
    [HFMulti.NoIdled] give [HFMulti.MInv], attribution included, with no
    agreement on the request method anywhere in the premises.  Its
    [HFMulti.NoIdled] excludes exactly the connection-level 408 this line
    is about -- but not the **prefix** before it, and the prefix is where
    the obligations need attribution.

    So: [run_split_before_idle] splits the run at the step that logged
    the connection's own response, and [idle_prefix_minv] runs REF-X's
    theorem on the state before it.  The result is
    [HFMulti.GotInv] for the whole prefix, with no [HFMulti.Framings].

    What it does not give is the span-level agreement
    [HSResolve.prefix_tables] needs: that comes from [HFMulti.XInv]
    ([HFMulti.steady_xinv]), which still arrives through
    [HFMulti.Framings].  [minv_not_tables] records the division.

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
  HSEnd HSGap HSDomains HSEvent HSShould HSBoth HSAfter HSPrefix HSDomRun HSResolve HSNeeded HSSplit RefRefusals.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** [RefRefusals.plainly] holds back along a whole run

    [RefRefusals.plainly_back] is the statement for one server step; the
    client's steps do not touch the server's state at all. *)

Lemma plainly_jstep c d b b' : JStep c d b b' -> plainly (snd b') -> plainly (snd b).
Proof.
  intros H P. inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [snd] in *;
    [exact P|exact (plainly_back d _ _ S1 P)].
Qed.

Lemma plainly_run c d b b' : JRun c d b b' -> plainly (snd b') -> plainly (snd b).
Proof.
  induction 1 as [|x y R IH H]; intros P; [exact P|exact (IH (plainly_jstep c d x y H P))].
Qed.

(** ** HS546: the state before the connection's own response was logged *)

Theorem run_split_before_idle c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b.
Proof.
  intros T. revert lg m.
  induction T as [|l b b' T IH H Dn]; intros lg m El.
  - cbn in El. destruct lg; discriminate El.
  - inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [snd] in *.
    + destruct (IH lg m El) as (l1 & b1 & T1 & El1 & R1).
      exists l1, b1. split; [exact T1|]. split; [exact El1|].
      exact (JR_step c d b1 (k0, s0) (k', s0) R1 H).
    + destruct (HFLimits.sstep_log d s0 s' S1) as [E|(a & E)].
      * rewrite E in El. destruct (IH lg m El) as (l1 & b1 & T1 & El1 & R1).
        exists l1, b1. split; [exact T1|]. split; [exact El1|].
        exact (JR_step c d b1 (k0, s0) (k0, s') R1 H).
      * rewrite E in El. apply app_inj_tail in El. destruct El as (El & _).
        exists l, (k0, s0). split; [exact T|]. split; [exact El|].
        exact (JR_step c d (k0, s0) (k0, s0) (k0, s') (JR_here c d (k0, s0)) H).
Qed.

(** ** HS547 and HS548: attribution for the prefix, without [HFMulti.Framings]

    The premises are [RefRefusals.plainly] -- a condition on how the
    server answers a refusal, not on what either side knows of the
    request -- and that the prefix logs no idle 408 of its own.  Neither
    mentions [HFMulti.Framings]. *)

Theorem idle_prefix_minv c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> NoIdled lg -> plainly (snd b) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    MInv (fst b0) (snd b0).
Proof.
  intros T El Ni Pl.
  destruct (run_split_before_idle c d l b lg m T El) as (l0 & b0 & T0 & El0 & R0).
  exists l0, b0. split; [exact T0|]. split; [exact El0|]. split; [exact R0|].
  apply (brief_minv c d b0 (strun_steady _ _ _ _ T0) (plainly_run c d b0 b R0 Pl)).
  rewrite El0. exact Ni.
Qed.

Corollary idle_prefix_gotinv c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> NoIdled lg -> plainly (snd b) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    GotInv (fst b0) (snd b0).
Proof.
  intros T El Ni Pl.
  destruct (idle_prefix_minv c d l b lg m T El Ni Pl) as (l0 & b0 & T0 & El0 & R0 & M).
  exists l0, b0. split; [exact T0|]. split; [exact El0|]. split; [exact R0|exact (proj1 M)].
Qed.

(** ** The two witnesses of this line meet the condition

    Neither run logs a refusal at all, so [RefRefusals.plainly] is the
    vacuous case; what the route buys on them is attribution for the
    prefix with no agreement on the request method. *)

Lemma plainly_no_refusal (s : sconn) :
  (forall i st a, nth_error (s_log s) i <> Some (Refused st a)) -> plainly s.
Proof. intros H i st a g N _. destruct (H i st a N). Qed.

Theorem after_prefix_gotinv : exists m l0 b0,
  STRun cl2 origin_idle l0 b0 /\ s_log (snd b0) = [Took gq] /\
  JRun cl2 origin_idle b0 (ak8, as7 m) /\ GotInv (fst b0) (snd b0).
Proof.
  pose proof after_run as T. pose ([] : bytes) as m. exists m.
  assert (Pl : plainly (as7 m)).
  { apply plainly_no_refusal. intros [|[|i]] st a N; cbn [s_log as7 nth_error] in N;
      [discriminate N|discriminate N|destruct i; discriminate N]. }
  destruct (idle_prefix_gotinv cl2 origin_idle l_after (ak8, as7 m) [Took gq] m T
              eq_refl ltac:(intros [|i] m0 N; cbn [nth_error] in N;
                            [discriminate N|destruct i; discriminate N]) Pl)
    as (l0 & b0 & T0 & El0 & R0 & G).
  exists l0, b0. split; [exact T0|]. split; [exact El0|]. split; [exact R0|exact G].
Qed.

(** ** HS549: what this route does not reach

    [HFMulti.GotInv] attributes each archived response to a group of the
    server's.  What [HSResolve.prefix_tables] asks for is the agreement
    of the client's **intervals** with the server's, which this
    development takes from [HFMulti.XInv] through
    [HSProjSeq.gs_build] -- and [HFMulti.steady_xinv] still asks for
    [HFMulti.Framings].  So this route closes the response-level half of
    the bottleneck and not the span-level half; the file states nothing
    beyond that, because nothing beyond that is proved. *)

(** ** HS549: one piece of the bottleneck, removed

    [HSResolve.prefix_nonempty] -- a request the client has finished has
    a record -- was proved from [HFMulti.received_recorded], which asks
    for [HFMulti.Framings].  [HFMulti.GotInv] gives it on its own: the
    invariant ties the number of records under a request to the length of
    that group, and a group of a run is never empty
    ([HFMulti.vgroups_nonempty]). *)

Theorem gotinv_recorded d k s i : SRun d sfresh s -> GotInv k s -> i < c_owner k ->
  got_of i (c_got k) <> [].
Proof.
  intros R G Li. destruct (G i (or_intror Li)) as (ws & Nw & _ & Lc).
  pose proof (vgroups_nonempty d s i ws R Nw) as Ne.
  intros E. rewrite E in Lc. cbn [length] in Lc.
  destruct ws as [|x xs]; [exact (Ne eq_refl)|cbn [length] in Lc; lia].
Qed.

Theorem idle_prefix_records c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> NoIdled lg -> plainly (snd b) ->
  exists l0 k0 s0, STRun c d l0 (k0, s0) /\ s_log s0 = lg /\ JRun c d (k0, s0) b /\
    (forall j, j < c_owner k0 -> RHccI.recs_at (ic_ev l0) j <> []).
Proof.
  intros T El Ni Pl.
  destruct (idle_prefix_minv c d l b lg m T El Ni Pl) as (l0 & (k0, s0) & T0 & El0 & R0 & M).
  cbn [fst snd] in El0, M.
  exists l0, k0, s0. split; [exact T0|]. split; [exact El0|]. split; [exact R0|].
  intros j Lj E.
  destruct (conn_ends c d k0 s0 (steady_run _ _ _ (strun_steady _ _ _ _ T0))) as (_ & Rs & _).
  pose proof (ic_ev_count c d l0 k0 s0 j T0) as Lc. rewrite E in Lc. cbn [length] in Lc.
  destruct (got_of j (c_got k0)) as [|x xs] eqn:Eg;
    [exact (gotinv_recorded d k0 s0 j Rs (proj1 M) Lj Eg)|cbn [length] in Lc; lia].
Qed.

(** ** HS550: the span-level half, by the same route

    [HFMulti.steady_xinv] uses [HFMulti.Framings] for one thing only: to
    get [HFMulti.MInv] at each state, which [HFMulti.client_xstep] and
    [HFMulti.server_xstep] then take.  So the same induction goes through
    with [RefRefusals.plainly] and [HFMulti.NoIdled] in its place -- the
    interval invariant [HFMulti.XInv] needs no agreement on the request
    method either. *)

Lemma noidled_back d s s' : SStep d s s' -> NoIdled (s_log s') -> NoIdled (s_log s).
Proof.
  intros H N i m X.
  exact (N i m (grows_nth _ _ _ _ (proj1 (sstep_grows _ _ _ H)) X)).
Qed.

Theorem brief_xinv c d b : Steady c d b -> plainly (snd b) -> NoIdled (s_log (snd b)) ->
  XInv (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros P N; [exact xinv_fresh|].
  pose proof (steady_run _ _ _ Sy) as R. pose proof Sy as Sy'.
  destruct b as [k s]. apply steady_done in Sy'.
  inversion H as [k0 k' s0 S1 B|k0 s0 s' S1 B]; subst; cbn [fst snd] in *.
  - pose proof (IH P N) as X. pose proof (brief_minv c d _ Sy P N) as M.
    cbn [fst snd] in M.
    exact (client_xstep _ _ _ _ _ R S1 Sy' M X).
  - pose proof (plainly_back d _ _ S1 P) as P0.
    pose proof (noidled_back d _ _ S1 N) as N0.
    pose proof (IH P0 N0) as X. pose proof (brief_minv c d _ Sy P0 N0) as M.
    cbn [fst snd] in M.
    exact (server_xstep _ _ _ _ _ R S1 M X).
Qed.

(** So both invariants [HFMulti.Framings] is used for are available by
    this route, and on the prefix of a run that ends with the
    connection's own response as well. *)

Theorem idle_prefix_invs c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> NoIdled lg -> plainly (snd b) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    MInv (fst b0) (snd b0) /\ XInv (fst b0) (snd b0).
Proof.
  intros T El Ni Pl.
  destruct (idle_prefix_minv c d l b lg m T El Ni Pl) as (l0 & b0 & T0 & El0 & R0 & M).
  exists l0, b0. split; [exact T0|]. split; [exact El0|]. split; [exact R0|].
  split; [exact M|].
  apply (brief_xinv c d b0 (strun_steady _ _ _ _ T0) (plainly_run c d b0 b R0 Pl)).
  rewrite El0. exact Ni.
Qed.

(** ** Two roads to the same pair of invariants

    Everything [HFMulti.Framings] is used for inside HF is this pair, and
    [RefRefusals.plainly] with [HFMulti.NoIdled] reaches it too.  What is
    **not** done here is restating this development's own theorems --
    [HSProjSeq.gs_build], [HSProjSeq.tables_of_run],
    [HSResolve.prefix_tables] and the [SOResp] family -- over the pair
    instead of over [HFMulti.Framings].  Until that is done the second
    road cannot be plugged into them, and this file says no more than
    that the road exists. *)

Definition Attrib (k : cconn) (s : sconn) : Prop := MInv k s /\ XInv k s.

Theorem framings_attrib c d b : Steady c d b -> Framings (fst b) (snd b) ->
  Attrib (fst b) (snd b).
Proof.
  intros Sy F. split; [exact (steady_minv c d b Sy F)|exact (steady_xinv c d b Sy F)].
Qed.

Theorem brief_attrib c d b : Steady c d b -> plainly (snd b) -> NoIdled (s_log (snd b)) ->
  Attrib (fst b) (snd b).
Proof.
  intros Sy P N. split; [exact (brief_minv c d b Sy P N)|exact (brief_xinv c d b Sy P N)].
Qed.

(** ** HS550: where the main proposition stands

    On an execution of [HSBoth.DomBoth] whose last response is the
    connection's own, the five obligations give what the open
    proposition asks for.  All five are premises, and the domain premise
    is **not used in the proof** -- the theorem is where the work stands,
    written down, and not a step towards the proposition.  What would
    make it one is deriving the five from the domain, and
    [HSResolve.dom_both_framings_no] says the route of [HSResolve] cannot
    start there. *)

Theorem dom_both_tail_noviol c d b ss (o : @RHccI.iobs qview)
                             (cpre : list (nat * span)) (i : nat) (s : span)
                             (sts : list (span * nat)) (wv rv : list (span * rview)) :
  DomBoth c d b ss ->
  Resolves0 o true cpre i s -> RHccI.HCCI qok (strip o cpre) ->
  StatOK sts s -> FinalOK cpre i sts -> Agree rokc (wv, rv) ->
  ~ HCCv1.Viol (one o [] true sts wv rv).
Proof.
  intros _ R X S1 F1 Ag. exact (tail_noviol o cpre i s sts wv rv R X S1 F1 Ag).
Qed.
