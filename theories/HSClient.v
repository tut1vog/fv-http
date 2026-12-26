(** * HS-IV-T (second batch): HS406 to HS417, the client's own steps

    Three things, all asked for by the review of the first batch.

    - HS-F184.  The witness that a **real** final response gets filed had
      been split from the step that files it: one theorem computed the
      index change at [HSIdle.dk4] and [HSIdle.dk5], another gave a run
      reaching [HSIdle.dk6].  Here the two are bound together, once in
      general ([jrun_final_step]) and once on that witness
      ([final_filing_step]), so the run, the adjacent [HFConn.JStep] and
      the two equations stand in a single statement.

    - HS-F186.  [HSBody.AlignedAt] says the two byte strings are
      prefix-comparable and no more.  The stronger reading -- that the
      client's unused input *starts* where the server's write starts --
      is [SameStart] below, and the implication goes one way only.

    - HS415 to HS417.  Every client transition is one of the four client
      constructors of [HSInduct.ButRun], and which one it is follows from
      the step alone.  Put with HS414 that gives [butrun_step]: one real
      joint step extends the separated induction, asking only for the
      owner bound on a server step and the clause at the owner's index
      when the client files or moves on.  No new run relation is added,
      as HS-F181 required.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The queue invariant, from the run

    [HSFiled.owner_advance] asks for the waiting queue to be a suffix of
    what was sent.  On a real run that is not an assumption. *)
Lemma jrun_queue c d k s : JRun c d jfresh (k, s) ->
  exists done, c_sent k = done ++ c_wait k.
Proof.
  intros R. destruct (conn_ends c d k s R) as (Kr & _ & _ & _).
  destruct (client_waits c k Kr) as (Eq & _).
  exists (firstn (c_owner k) (c_sent k)). rewrite Eq at 1. symmetry. apply firstn_skipn.
Qed.

(** ** HS406: a real final read, its step, and the index change

    HS-F184 asked for the four facts in one statement.  The step is the
    client's [HFClientConn.K_final]: it files the response under the
    owner's index and takes the request off the waiting queue, which is
    exactly why the index moves on. *)
Theorem jrun_final_step c d k s q os r x' kk :
  JRun c d jfresh (k, s) -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' kk) ->
  is_final q r = true ->
  exists k', JRun c d jfresh (k', s) /\ JStep c d (k, s) (k', s) /\
    c_got k' = c_got k ++ [(c_owner k, r)] /\ c_owner k' = S (c_owner k).
Proof.
  intros R Rd Ew Cs Ft.
  destruct (conn_ends c d k s R) as (Kr & _ & _ & Bg).
  pose (k' := mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)])
         (c_out k) (c_left k)
         (match kk with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)).
  assert (St : JStep c d (k, s) (k', s)).
  { apply (J_client c d k k' s).
    - exact (K_final c k q os r x' kk Rd Ew Cs Ft).
    - exact Bg.
    - apply fin_same. }
  exists k'. split; [exact (JR_step _ _ _ _ _ R St)|].
  split; [exact St|]. split; [reflexivity|].
  exact (owner_advance k k' q os (jrun_queue c d k s R) Ew eq_refl eq_refl).
Qed.

(** The witness the review named, with the step kept.  [HSStrong] now
    stops one step short ([head_desync_at4]) and takes that step on its
    own ([head_desync_step45]), so the reachable state before the filing
    and the filing itself are both available here. *)
Theorem final_filing_step :
  JRun cl_should srv_lim jfresh (dk4, ds4) /\
  JStep cl_should srv_lim (dk4, ds4) (dk5, ds4) /\
  c_got dk5 = c_got dk4 ++ [(c_owner dk4, r414head)] /\
  c_owner dk5 = S (c_owner dk4).
Proof.
  split; [exact head_desync_at4|]. split; [exact head_desync_step45|].
  split; [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

(** ** HS407: what [AlignedAt] does not say (HS-F186)

    Three readings of "the client is at the server's write", from weakest
    to strongest:

    - the two byte strings are prefix-comparable -- [HSBody.AlignedAt];
    - they begin at the same offset of the connection -- [SameStart];
    - the record the client parsed came from that write -- which is the
      correspondence SD-II needs, and is not a statement about bytes at
      all ([HSTail.GotAt] is where it is carried).

    [SameStart] implies [AlignedAt] on a connection whose client has read
    a prefix of what the server wrote.  Nothing here proves the converse,
    and with a repeated write it should not: comparable text can sit at
    two offsets. *)
Definition SameStart (k : cconn) (s : sconn) (w : bytes) : Prop :=
  exists before tail, c_all k = before ++ c_in k /\ s_out s ++ s_left s = before ++ w ++ tail.

Theorem same_start_aligned k s w : Begins (c_all k) (s_out s) ->
  SameStart k s w -> AlignedAt k w.
Proof.
  intros (b & Eo) (before & tail & Ea & Es).
  rewrite Eo, Ea, <- !app_assoc in Es.
  apply app_inv_head in Es.
  destruct (app_eq_app _ _ _ _ Es) as (l & [(E1 & _)|(E1 & _)]).
  - left. exists l. exact E1.
  - right. exists l. exact E1.
Qed.

(** So the only part of the three that [HSBody.starts_at_sentas] uses is
    the first, and the only part [SameStart] adds is the offset. *)
Theorem aligned_is_the_weak_reading k s w :
  SameStart k s w -> Begins (c_all k) (s_out s) -> AlignedAt k w.
Proof. intros S B. exact (same_start_aligned k s w B S). Qed.

(** ** HS408 to HS411: the filing step's version of [HSBody.starts_at_gotat]

    [HSBody.starts_at_gotat] covered the step that leaves the index
    where it was.  At a final response the index moves on, and then
    [HSTail.GotAt]'s last clause is live: the group must be *finished*,
    not merely begun.  It is, because a write whose first response is
    final has nothing after it. *)
Lemma wrote_tail_nil m up ws w dd kk r t : Wrote m up ws w dd kk -> ws = r :: t ->
  interim (rsp_status r) = false -> t = [].
Proof.
  intros W. revert r t. induction W as [r0 u k0 Ro Nc Hd|r0 u Bc|r0 u k0 ws0 w0 d0 k1 Ro Ni Nc W2 IH];
    intros r t E Nf.
  - injection E as <- <-. reflexivity.
  - injection E as <- <-. reflexivity.
  - injection E as <- <-. rewrite Ni in Nf. discriminate Nf.
Qed.

Theorem starts_at_gotat_advance ro e k k' s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  interim (rsp_status r') = false ->
  got_of (c_owner k) (c_got k) = [] ->
  c_got k' = c_got k ++ [(c_owner k, r')] -> c_owner k' = S (c_owner k) ->
  GotAt (c_owner k) k' s.
Proof.
  intros S Hr Nf Eg Eg' Eo.
  destruct (starts_at_sentas_open ro e k s q ws w kk r' x' ck S Hr) as (r & t & Ews & V).
  assert (Nt : t = []).
  { apply (wrote_tail_nil (req_method q) (offers_upgrade q) ws w false kk r t
             (proj2 (proj2 (proj1 S))) Ews).
    rewrite (proj1 (proj2 V)). exact Nf. }
  subst t. exists ws. split; [exact (proj1 (proj1 S))|].
  rewrite (filed_once (c_owner k) k k' r' Eg Eg'). cbn [length firstn].
  rewrite Ews. cbn [firstn length].
  split; [constructor; [exact V|constructor]|].
  intros _. reflexivity.
Qed.

(** ** HS415 to HS417: every client step is one of the four

    The classification is read off [HFClientConn.KStep] itself.  Three
    constructors touch what the induction tracks:

    - [K_interim] files under the owner's index and leaves it ([BR_file]);
    - [K_final] files and moves the index on ([BR_advance]);
    - [K_skip] either does nothing at all, when the status is an upgrade
      kept open, or moves the index on without filing ([BR_move]).

    Every other constructor changes neither ([BR_quiet]).  [K_start]
    appends to the sent list and to the waiting queue at once, which is
    why it does not move the owner. *)
Theorem kstep_got_owner c k k' : KStep c k k' ->
  (exists done, c_sent k = done ++ c_wait k) ->
  (c_got k' = c_got k /\ c_owner k' = c_owner k)
  \/ (exists r, c_got k' = c_got k ++ [(c_owner k, r)] /\ c_owner k' = c_owner k)
  \/ (exists r, c_got k' = c_got k ++ [(c_owner k, r)] /\ c_owner k' = S (c_owner k))
  \/ (c_got k' = c_got k /\ c_owner k' = S (c_owner k)).
Proof.
  intros St Q. destruct St as [y E1 E2|e E1 E2|q u cl M L E1 V Sa Wq|v u Rd L
    |q os r x' kk Rd Ew Cs Fn|q os r x' kk Rd Ew Cs Ft
    |q os st x' Rd Ew Cs Sk|n Rd Ew Un Nn|M|].
  - left. split; reflexivity.
  - left. split; reflexivity.
  - left. split; [reflexivity|].
    unfold c_owner. cbn [c_sent c_wait]. rewrite !length_app. cbn [length]. lia.
  - left. split; reflexivity.
  - right. left. exists r. split; reflexivity.
  - right. right. left. exists r. split; [reflexivity|].
    apply (owner_advance k _ q os Q Ew); reflexivity.
  - destruct (interim_up (offers_upgrade q) st).
    + left. split; reflexivity.
    + right. right. right. split; [reflexivity|].
      apply (owner_advance k _ q os Q Ew); reflexivity.
  - left. split; [reflexivity|].
    unfold c_owner. cbn [c_sent c_wait]. rewrite Ew. reflexivity.
  - left. split; reflexivity.
  - left. split; reflexivity.
Qed.

(** So a client step extends the separated induction as soon as the
    clause at the owner's index is in hand -- and for the steps that
    change nothing, not even that. *)
Theorem butrun_client_step c d n k k' s : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s) ->
  (c_owner k <> n -> GotAt (c_owner k) k' s) ->
  ButRun c d n (k', s).
Proof.
  intros Br St Hn.
  assert (Q : exists done, c_sent k = done ++ c_wait k)
    by exact (jrun_queue c d k s (butrun_jrun c d n (k, s) Br)).
  inversion St as [k0 k1 s0 Ks Bg Ff|k0 s0 s1 Ss Bg Ff]; subst.
  - destruct (kstep_got_owner _ _ _ Ks Q)
      as [(Eg & Eo)|[(r & Eg & Eo)|[(r & Eg & Eo)|(Eg & Eo)]]].
    + exact (BR_quiet _ _ _ _ _ _ Br St Eg Eo).
    + exact (BR_file _ _ _ _ _ _ r Br St Eg Eo Hn).
    + exact (BR_advance _ _ _ _ _ _ r Br St Eg Eo Hn).
    + exact (BR_move _ _ _ _ _ _ Br St Eg Eo Hn).
  - exact (BR_quiet _ _ _ _ _ _ Br St eq_refl eq_refl).
Qed.

(** ** HS417: one real step, either side

    With HS414 for the server side this is the whole step case of the
    separated induction.  Nothing is assumed about the run beyond the two
    things the review has been asking to see named: the owner bound, which
    is the third component of [HFMulti.MInv] and [HSIdle.MInvC] and which
    [HSGroups.owner_bound_not_free] shows a bare [HFConn.JRun] does not
    give, and the clause at the owner's index at a step that files or
    moves on, which is HS-F181's remaining obligation. *)
Theorem butrun_step c d n k k' s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s') ->
  c_owner k <= vdone s ->
  (c_owner k <> n -> GotAt (c_owner k) k' s') ->
  ButRun c d n (k', s').
Proof.
  intros Br St Ob Hn.
  inversion St as [k0 k1 s0 Ks Bg Ff|k0 s0 s1 Ss Bg Ff]; subst.
  - exact (butrun_client_step _ _ _ _ _ _ Br St Hn).
  - exact (butrun_server_step _ _ _ _ _ _ Br St Ob).
Qed.

(** ** What is left, said exactly

    [HSInduct.butrun_jrun] sends [ButRun] into [HFConn.JRun];
    [butrun_step] sends a [JRun] step back, under the two conditions
    above.  So the separated induction is not a weaker object than the
    run: it is the run with those two conditions attached at each step,
    and HS418 to HS425 are about discharging them on the frozen domains,
    not about the induction's shape. *)
Theorem step_obligations_named c d n k k' s s' :
  ButRun c d n (k, s) -> JStep c d (k, s) (k', s') ->
  (c_owner k <= vdone s /\ (c_owner k <> n -> GotAt (c_owner k) k' s')) ->
  ButRun c d n (k', s') /\ JRun c d jfresh (k', s').
Proof.
  intros Br St (Ob & Hn).
  assert (B' : ButRun c d n (k', s')) by exact (butrun_step c d n k k' s s' Br St Ob Hn).
  split; [exact B'|exact (butrun_jrun c d n (k', s') B')].
Qed.
