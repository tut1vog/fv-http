(** * HS463: one observation for a whole connection, and when it is complete

    The pieces are in place: request intervals (HS454-457), response
    instances (HS458), the connection's [RHccI.ig] (HS459), the client's
    records (HS460), well-formedness and [RHccI.Known] (HS461), and the
    [None] tag with its cost (HS462).  This file assembles them into one
    observation of one execution, and states the conditions under which
    that observation leaves nothing out.

    [respspan_gtexts] extends a [HSAnswer.RespSpan] at group [n] into the
    [HFMulti.GTexts] of groups [0 .. n], so HS459's construction covers
    every group the server wrote once [S n = s_done s] and nothing is in
    flight ([s_pre s = []]).  [ic_of] then reads the client's side off the
    same list -- the entries are in the order written and carry the same
    intervals -- which is faithful exactly when the client really did read
    them, so the per-group counts of [HFMulti.got_of] are proved, not
    assumed.

    [conn_projection] gives the observation and shows [RHccI.HCCI] holds of
    it; [conn_projection_safe] reads that as the candidate's verdict
    [HSHccFix.HSafe].  The conditions are listed in full and none of them
    is cosmetic: every group was read as a request (no [HFSeq.Idled] and no
    [HFSeq.Refused] -- with one of those the verdict goes the other way,
    HS462), the client finished all of them and recorded nothing beyond,
    the server has no partial read, and the connection has no
    connection-level response.  An execution that breaks one of these is
    not covered here, and no such execution is quietly removed from the
    domain.

    What is still owed: a concrete execution satisfying the conditions
    (HS464) and the differential regression against SD-II's ruling
    (HS465).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjWf HSProjNone.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

Lemma nth_error_firstn_lt {A : Type} (l : list A) k i : i < k ->
  nth_error (firstn k l) i = nth_error l i.
Proof.
  revert l i. induction k as [|k IH]; intros l i Li; [lia|].
  destruct l as [|x l]; [destruct i; reflexivity|].
  destruct i as [|i]; cbn [firstn nth_error]; [reflexivity|].
  apply IH. lia.
Qed.

(** ** One more group than [HSAnswer.RespSpan] carries *)
Lemma respspan_gtexts k s n a b : RespSpan k s n a b ->
  exists v, GTexts (firstn (S n) (c_sent k)) (firstn (S n) (s_said s)) v /\ length v = b.
Proof.
  intros (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & Gt & Rp & Nq & Ne & Nw & Wr & Rd & Ea & Eb).
  exists (v0 ++ w). split.
  - rewrite (firstn_cons_nth (c_sent k) n q Nq), (firstn_snoc (s_said s) n ws Nw).
    exact (GT_snoc _ _ _ _ _ _ _ Gt Wr).
  - rewrite length_app. lia.
Qed.

(** ** The client's side, read off the server's list *)
Definition ic_of (g : list (span * option nat)) : list (nat * span) :=
  map (fun x => (match snd x with Some i => i | None => 0 end, fst x)) g.

Lemma ic_of_snd g : map snd (ic_of g) = map fst g.
Proof. unfold ic_of. rewrite map_map. cbn [snd]. reflexivity. Qed.

Lemma recs_at_ic_of g i : (forall sp, ~ In (sp, None) g) -> recs_at (ic_of g) i = inst_at g i.
Proof.
  induction g as [|(sp, t) g IH]; intros Nn; [reflexivity|].
  assert (Ng : forall sp0, ~ In (sp0, None) g) by (intros sp0 I; exact (Nn sp0 (or_intror I))).
  specialize (IH Ng).
  destruct t as [j|]; [|exfalso; exact (Nn sp (or_introl eq_refl))].
  unfold ic_of, recs_at, inst_at in IH |- *.
  cbn [map filter fst snd].
  destruct (Nat.eqb j i); cbn [map snd fst]; rewrite IH; reflexivity.
Qed.

(** ** HS463: the observation of a whole connection *)
Theorem conn_projection c d k s n a b : JRun c d jfresh (k, s) -> HeadKnown k s ->
  Steady c d (k, s) -> reads k -> NoPartial s -> RespSpan k s n a b ->
  S n = s_done s -> S n <= c_owner k ->
  (forall i, i <= n -> exists q', nth_error (s_log s) i = Some (Took q')) ->
  (forall j r, In (j, r) (c_got k) -> j <= n) ->
  exists g o,
    iw o = Some (iw_of k) /\ ir o = ir_of k s /\ ip o = None /\
    ig o = g /\ ic o = ic_of g /\
    ObsWF o /\ Known o (iw_of k) /\ IgTagOk s g /\
    (forall i ws, i <= n -> nth_error (s_said s) i = Some ws -> length (inst_at g i) = length ws) /\
    (forall i, recs_at (ic o) i = inst_at (ig o) i) /\
    (forall i, i <= n -> length (got_of i (c_got k)) = length (recs_at (ic o) i)) /\
    HCCI hok o.
Proof.
  intros R Hk Sy Rk Np S0 Edone Lown Htook Hbound.
  destruct (respspan_gtexts k s n a b S0) as (v & Gt & Lv).
  destruct (gtexts_ig _ _ _ Gt) as (g & Ig).
  pose proof Ig as (Nn & Tg & Sq & Bd & Ct & Oc).
  pose (o := @IObs request (Some (iw_of k)) (ir_of k s) None g (ic_of g)).
  assert (Lrs : length (firstn (S n) (s_said s)) <= S n) by (rewrite length_firstn; lia).
  assert (Ltag : forall sp i, In (sp, Some i) g -> i < length (iw_of k)).
  { intros sp i I. pose proof (Tg sp i I) as Li. rewrite iw_of_length.
    pose proof (owner_le k) as Lo. lia. }
  assert (Eq : forall i, recs_at (ic_of g) i = inst_at g i)
    by (intros i; exact (recs_at_ic_of g i Nn)).
  assert (Pr : ReqProj k s o).
  { unfold ReqProj, o; cbn [iw ir ip]. split; [exact Np|].
    split; [reflexivity|]. split; reflexivity. }
  assert (Wf : ObsWF o).
  { unfold ObsWF, o; cbn [iw ir ig ic].
    split; [intros w E; injection E as <-; exact (iw_of_seq c d k s R)|].
    split; [exact (ir_of_seq c d k s R)|].
    split; [exact Sq|]. rewrite ic_of_snd. exact Sq. }
  assert (Kn : Known o (iw_of k)).
  { unfold Known, o; cbn [ig ic]. split; [exact Ltag|].
    intros i sp I. unfold ic_of in I. apply in_map_iff in I.
    destruct I as ((sp0, t0) & E & I0). injection E as <- <-. cbn [snd fst] in *.
    destruct t0 as [j|]; [exact (Ltag sp0 j I0)|exfalso; exact (Nn sp0 I0)]. }
  assert (Tk : IgTagOk s g).
  { intros sp i I. pose proof (Tg sp i I) as Li.
    apply Htook. rewrite length_firstn in Li. lia. }
  assert (Lr : LRespI o (iw_of k)).
  { intros i Li. cbn [ig ic] in *. unfold o; cbn [ig ic].
    rewrite (Eq i). split; [exact (prefix_refl _)|intros j sp _ _; reflexivity]. }
  exists g, o.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact Wf|]. split; [exact Kn|]. split; [exact Tk|].
  split.
  { intros i ws Li Nws. apply (Ct i ws). rewrite (nth_error_firstn_lt (s_said s) (S n) i ltac:(lia)). exact Nws. }
  split; [intros i; unfold o; cbn [ig ic]; exact (Eq i)|].
  split.
  { intros i Li. unfold o; cbn [ic]. rewrite (Eq i).
    destruct (resp_span_parsed c d k s i Sy Hk Rk ltac:(lia) ltac:(lia))
      as (a1 & b1 & w1 & q1 & ws1 & _ & _ & _ & _ & _ & Nw1 & F1).
    rewrite <- (Forall2_length F1).
    symmetry. apply (Ct i ws1).
    rewrite (nth_error_firstn_lt (s_said s) (S n) i ltac:(lia)). exact Nw1. }
  apply (proj2 (hcci_parts o (iw_of k) ltac:(reflexivity) Wf Kn)).
  split; [exact (proj_align c d k s o R Pr)|].
  split; [exact (proj_sem c d k s o R Pr)|exact Lr].
Qed.

(** The candidate's verdict on that observation. *)
Corollary conn_projection_safe c d k s n a b : JRun c d jfresh (k, s) -> HeadKnown k s ->
  Steady c d (k, s) -> reads k -> NoPartial s -> RespSpan k s n a b ->
  S n = s_done s -> S n <= c_owner k ->
  (forall i, i <= n -> exists q', nth_error (s_log s) i = Some (Took q')) ->
  (forall j r, In (j, r) (c_got k) -> j <= n) ->
  exists o, iw o = Some (iw_of k) /\ ir o = ir_of k s /\ HSafe o.
Proof.
  intros R Hk Sy Rk Np S0 Ed Lo Ht Hb.
  destruct (conn_projection c d k s n a b R Hk Sy Rk Np S0 Ed Lo Ht Hb)
    as (g & o & Ew & Eir & _ & _ & _ & Wf & _ & _ & _ & _ & _ & Hc).
  exists o. split; [exact Ew|]. split; [exact Eir|].
  unfold HSafe, ISafe. split; [exact Wf|]. split; [exists (iw_of k); exact Ew|exact Hc].
Qed.
