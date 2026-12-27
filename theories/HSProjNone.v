(** * HS462: connection-level responses, and what they cost the candidate

    A response the server wrote without having read a request for it is a
    connection-level response: [RHccI.ig] tags it [None].  In HF the plain
    case is an [HFSeq.Idled] record -- the 408 of RFC 9110 S15.5.9 and
    RFC 9112 S9.5 -- and SD-II has ruled (R-III-7) that such a response's
    causal source is the connection, not the request that happens to sit
    at the same index: a client may well have sent one.

    Two things follow, and the second is a correction to HS459.

    - At an idle index the server read no request, so the projection has
      no read event there ([idle_no_read]): [HSProjReq.ir_of] stops at the
      first record that is not a [HFSeq.Took].
    - [HSProjIg.IgSpec] ties a tag [Some i] to the group
      [HFServerConn.s_said] holds at [i], and an idle group **has** such an
      entry, so [IgSpec] alone would let the 408 be tagged with the
      request at that index.  That is not faithful.  [IgTagOk] adds the
      missing condition -- a tag names a request the server really read --
      and [idle_forces_none] shows it forces [None] at an idle index.
      [igspec_tagok] says when HS459's list satisfies it.

    Then the candidate's verdict follows from the shape alone: with no
    instance for that request and a record of the client's under it,
    [RHccI.LRespI] fails ([lrespi_fails], [idle_record_breaks_lrespi]) and
    so does [RHccI.HCCI] ([idle_record_not_hcci]).  **Per SD-II that is
    the candidate misjudging the execution (R-III-7), not a flaw of the
    protocol**, and nothing here is arranged to avoid it: the condition is
    stated and the verdict is reported as it falls.  What is still owed is
    a run in which the client really does file such a record; HS-IV left
    that open and it is HS464's and HS465's.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjWf.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** At an idle index there is no read *)
Lemma took_prefix_stops l : forall i a, nth_error l i = Some a -> (forall q, a <> Took q) ->
  length (took_prefix l) <= i.
Proof.
  induction l as [|x l IH]; intros i a N Na; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error] in N.
  - injection N as <-. destruct x as [q| |]; cbn [took_prefix length]; [exfalso; exact (Na q eq_refl)|lia|lia].
  - cbn [took_prefix]. destruct x as [q| |]; cbn [length]; [|lia|lia].
    pose proof (IH i a N Na). lia.
Qed.

Theorem idle_no_read c d k s i m : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some (Idled m) ->
  nth_error (ir_of k s) i = None /\ (forall q', nth_error (s_log s) i <> Some (Took q')).
Proof.
  intros R N. split.
  - rewrite (ir_of_nth k s i).
    assert (Ln : length (took_prefix (s_log s)) <= i)
      by exact (took_prefix_stops (s_log s) i (Idled m) N ltac:(discriminate)).
    rewrite (proj2 (nth_error_None (took_prefix (s_log s)) i) Ln). reflexivity.
  - intros q' E. rewrite N in E. discriminate.
Qed.

(** ** A tag has to name a request the server read *)
Definition IgTagOk (s : sconn) (g : list (span * option nat)) : Prop :=
  forall sp i, In (sp, Some i) g -> exists q', nth_error (s_log s) i = Some (Took q').

Theorem idle_forces_none s g i m : IgTagOk s g -> nth_error (s_log s) i = Some (Idled m) ->
  inst_at g i = [].
Proof.
  intros Tk N. unfold inst_at. destruct (map fst (filter _ g)) as [|sp rest] eqn:Em; [reflexivity|].
  exfalso.
  assert (I : In sp (map fst (filter (fun x => match snd x with Some j' => Nat.eqb j' i | None => false end) g)))
    by (rewrite Em; left; reflexivity).
  apply in_map_iff in I. destruct I as ((sp0, t0) & E0 & I0). cbn [fst] in E0. subst sp0.
  apply filter_In in I0. destruct I0 as (I0 & Et). cbn [snd] in Et.
  destruct t0 as [i0|]; [|discriminate]. apply Nat.eqb_eq in Et. subst i0.
  destruct (Tk sp i I0) as (q' & Nt). rewrite N in Nt. discriminate.
Qed.

Lemma igspec_tagok qs rs v g s : IgSpec qs rs v g ->
  (forall i, i < length rs -> exists q', nth_error (s_log s) i = Some (Took q')) -> IgTagOk s g.
Proof.
  intros (_ & Tg & _) H sp i I. exact (H i (Tg sp i I)).
Qed.

(** ** What a connection-level response costs the fixed candidate *)
Lemma lrespi_fails (o : hobs) (w : list (span * request)) i : i < length w -> inst_at (ig o) i = [] -> recs_at (ic o) i <> [] ->
  ~ LRespI o w.
Proof.
  intros Li Ei Ne Lr. destruct (Lr i Li) as (Pf & _). unfold Prefix in Pf.
  rewrite Ei in Pf. destruct (recs_at (ic o) i) as [|r rs] eqn:Er; [exact (Ne eq_refl)|].
  cbn [firstn length] in Pf. discriminate Pf.
Qed.

Theorem idle_record_breaks_lrespi c d k s (o : hobs) (w : list (span * request)) i m : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some (Idled m) -> IgTagOk s (ig o) ->
  recs_at (ic o) i <> [] -> i < length w -> ~ LRespI o w.
Proof.
  intros R N Tk Ne Li.
  exact (lrespi_fails o w i Li (idle_forces_none s (ig o) i m Tk N) Ne).
Qed.

Corollary idle_record_not_hcci c d k s (o : hobs) (w : list (span * request)) i m : JRun c d jfresh (k, s) ->
  iw o = Some w -> ObsWF o -> Known o w ->
  nth_error (s_log s) i = Some (Idled m) -> IgTagOk s (ig o) ->
  recs_at (ic o) i <> [] -> i < length w -> ~ HCCI hok o.
Proof.
  intros R Ew Wf Kn N Tk Ne Li Hc.
  destruct (proj1 (hcci_parts o w Ew Wf Kn) Hc) as (_ & _ & Lr).
  exact (idle_record_breaks_lrespi c d k s o w i m R N Tk Ne Li Lr).
Qed.
