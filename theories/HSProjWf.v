(** * HS461: the observation is well formed, and names only known requests

    [RHccI.ObsWF] is kept apart from the candidate on purpose (SD-II F152,
    F154): each component's own record has to be a sequential use of the
    connection -- intervals in order, disjoint, not empty -- and a record
    that no sequential reader or writer could produce is an ill-formed
    observation ([RHccI.IIll]), not a violation.  So it has to be proved,
    not assumed.

    On the request side it follows from HF's own cut positions:
    [HSJoint.texts_ncut_lt] says a request's interval is not empty and
    [HSJoint.texts_ncut_mono] says the next one starts no earlier than
    this one ends, both from [HSJoint.Texts] of the client's stream, which
    [HSJoint.client_texts] gives for any [HFConn.JRun].  On the response
    side the group's intervals were already shown to be [RHccI.Seq]
    (HS458, HS459, HS460).

    [RHccI.Known] asks that only requests the writer wrote are answered or
    recorded.  For one group that is [i < c_owner k], and
    [HFClientConn.c_owner] is at most the number of requests sent, so the
    bound is immediate.

    What is **not** here: assembling the pieces into one observation of a
    whole execution.  A single group's [ig] and [ic] would say the server
    answered no other request and the client recorded nothing else, which
    is false of a connection with more groups, so no such observation is
    built; that assembly is HS462 and HS463.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** Request intervals are a sequential use of the connection *)
Lemma withspans_fst_nth f l : forall j, nth_error (map fst (withspans f 0 l)) j =
  option_map (fun _ : request => f j) (nth_error l j).
Proof.
  intros j. rewrite nth_error_map, (withspans_nth f l 0 j).
  destruct (nth_error l j); reflexivity.
Qed.

Lemma qspan_seq c d k s (l : list request) : JRun c d jfresh (k, s) ->
  length l <= length (c_sent k) -> Seq (map fst (withspans (qspan k) 0 l)).
Proof.
  intros R Ll. destruct (conn_ends _ _ _ _ R) as (R1 & _).
  pose proof (client_texts _ _ R1) as T.
  assert (Ln : length (map fst (withspans (qspan k) 0 l)) = length l)
    by (rewrite length_map, withspans_length; reflexivity).
  assert (Nj : forall j, j < length l -> nth j (map fst (withspans (qspan k) 0 l)) (0, 0) = qspan k j).
  { intros j Lj. apply nth_error_nth. rewrite (withspans_fst_nth (qspan k) l j).
    destruct (nth_error l j) as [q|] eqn:Nq; [reflexivity|].
    exfalso. apply nth_error_None in Nq. lia. }
  split.
  - intros i j Lij Lj. rewrite Ln in Lj.
    rewrite (Nj i ltac:(lia)), (Nj j Lj). cbn [qspan fst snd].
    destruct (Nat.eq_dec (S i) j) as [E|Ne]; [rewrite E; lia|].
    pose proof (texts_ncut_mono _ _ (S i) j T ltac:(lia) ltac:(lia)). lia.
  - intros j Lj. rewrite Ln in Lj. rewrite (Nj j Lj). cbn [qspan fst snd].
    exact (texts_ncut_lt _ _ j T ltac:(lia)).
Qed.

Theorem iw_of_seq c d k s : JRun c d jfresh (k, s) -> Seq (map fst (iw_of k)).
Proof. intros R. exact (qspan_seq c d k s (c_sent k) R (Nat.le_refl _)). Qed.

Lemma took_prefix_bound c d k s : JRun c d jfresh (k, s) ->
  length (took_prefix (s_log s)) <= length (c_sent k).
Proof.
  intros R. destruct (length (took_prefix (s_log s))) as [|m] eqn:El; [lia|].
  destruct (nth_error (took_prefix (s_log s)) m) as [q0|] eqn:Nm.
  - pose proof (took_prefix_nth (s_log s) m q0 Nm) as Nl.
    destruct (conn_requests c d k s m q0 R Nl) as (q & Nq & _).
    assert (Lq : m < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
    lia.
  - exfalso. apply nth_error_None in Nm. lia.
Qed.

Theorem ir_of_seq c d k s : JRun c d jfresh (k, s) -> Seq (map fst (ir_of k s)).
Proof.
  intros R. exact (qspan_seq c d k s (took_prefix (s_log s)) R (took_prefix_bound c d k s R)).
Qed.

(** The two components of [RHccI.ObsWF] that the request projection owns. *)
Corollary reqproj_obswf c d k s o : JRun c d jfresh (k, s) -> ReqProj k s o ->
  (forall w, iw o = Some w -> Seq (map fst w)) /\ Seq (map fst (ir o)).
Proof.
  intros R (_ & Ew & Eir & _). split.
  - intros w E. rewrite Ew in E. injection E as <-. exact (iw_of_seq c d k s R).
  - rewrite Eir. exact (ir_of_seq c d k s R).
Qed.

(** ** Only requests the client wrote are answered or recorded *)
Lemma iw_of_length k : length (iw_of k) = length (c_sent k).
Proof. unfold iw_of. exact (withspans_length (qspan k) 0 (c_sent k)). Qed.

Lemma owner_le k : c_owner k <= length (c_sent k).
Proof. unfold c_owner. lia. Qed.

Theorem group_known c d k s i : JRun c d jfresh (k, s) -> HeadKnown k s ->
  Steady c d (k, s) -> reads k -> i < c_owner k -> i < s_done s ->
  exists sps, Seq (map fst (tagged i sps)) /\ Seq (map snd (tagged_ic i sps)) /\
    (forall sp j, In (sp, Some j) (tagged i sps) -> j < length (iw_of k)) /\
    (forall n sp, In (n, sp) (tagged_ic i sps) -> n < length (iw_of k)).
Proof.
  intros R Hk Sy Rk L Ld.
  destruct (group_records_spans c d k s i R Hk Sy Rk L Ld)
    as (q & ws & sps & _ & _ & Sq & _ & _ & _ & _ & _ & _).
  assert (Em : map fst (tagged i sps) = sps).
  { unfold tagged. rewrite map_map. cbn [fst]. apply map_id. }
  assert (Em2 : map snd (tagged_ic i sps) = sps).
  { unfold tagged_ic. rewrite map_map. cbn [snd]. apply map_id. }
  pose proof (owner_le k) as Lo.
  exists sps. rewrite Em, Em2. split; [exact Sq|]. split; [exact Sq|].
  split.
  - intros sp j I. unfold tagged in I. apply in_map_iff in I.
    destruct I as (sp0 & E & _). injection E as _ <-. rewrite iw_of_length. lia.
  - intros n sp I. unfold tagged_ic in I. apply in_map_iff in I.
    destruct I as (sp0 & E & _). injection E as <- _. rewrite iw_of_length. lia.
Qed.
