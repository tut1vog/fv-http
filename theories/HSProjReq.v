(** * HS454 to HS457: the request side of the projection

    The observation [RHccI.iobs] wants, on the request side, three things:
    the writer's messages with their byte intervals ([iw]), the reader's
    complete reads with theirs ([ir]), and the reader's last read if it
    stopped early ([ip]).  HF already fixes the intervals, so none of them
    is invented here:

    - [HSJoint.ncut] computes the cut positions from the client's stream
      alone -- it runs the specification's own reader over the bytes -- so
      [qspan] is a function of the run, not a choice of ours;
    - [HSJoint.conn_write_at] says the client's i-th request really
      occupies [qspan k i] ([HSJoint.WriteSpan]);
    - [HSJoint.conn_read_at] says a complete read at log index j occupies
      the same interval ([HSJoint.ReadSpan]), which is HS175's
      [HSJoint.conn_span_match] again.

    With that, [ILAlign] and [ILSem] hold of every [HFConn.JRun]
    ([proj_align], [proj_sem]): alignment because both lists carry the same
    [qspan], semantic agreement because [HFConn.conn_requests] gives
    [SpRun.req_sim] between the request sent and the request read, which is
    exactly [HSHccFix.hok].  Per SD-II's ruling this is **HF's** doing, not
    SD 1.0's.

    Two restrictions are stated, not hidden, because dropping either would
    make the candidate easier to satisfy:

    - [NoPartial]: the server is in no [HFSeq.Bodying] state, so there is
      no partial read to record and [ip] is honestly [None].  A run with a
      partial read needs [ip] filled in; that is HS457 and it is **not**
      done here.
    - [NoLateTook]: no complete read sits after a refusal or an idle
      record.  [took_prefix] stops at the first entry that is not a
      [HFSeq.Took], so under that condition [ir_of] holds every complete
      read ([ir_of_complete], the read side of HS463); without it the
      projection would omit read events, and nothing here claims anything
      about such a run.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** HS454: the intervals, as HF already fixes them *)
Definition qspan (k : cconn) (i : nat) : span :=
  (ncut (c_out k ++ c_left k) i, ncut (c_out k ++ c_left k) (S i)).

Fixpoint withspans (f : nat -> span) (i : nat) (l : list request) : list (span * request) :=
  match l with [] => [] | q :: t => (f i, q) :: withspans f (S i) t end.

Lemma withspans_nth f l : forall i j,
  nth_error (withspans f i l) j = option_map (fun q => (f (i + j), q)) (nth_error l j).
Proof.
  induction l as [|q t IH]; intros i j; [destruct j; reflexivity|].
  destruct j as [|j]; cbn [withspans nth_error option_map].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH (S i) j). rewrite Nat.add_succ_comm. reflexivity.
Qed.

Lemma withspans_length f i l : length (withspans f i l) = length l.
Proof. revert i. induction l as [|q t IH]; intros i; [reflexivity|cbn [withspans length]; rewrite IH; reflexivity]. Qed.

(** ** HS455: the writer's messages *)
Definition iw_of (k : cconn) : list (span * request) := withspans (qspan k) 0 (c_sent k).

Lemma iw_of_nth k i : nth_error (iw_of k) i = option_map (fun q => (qspan k i, q)) (nth_error (c_sent k) i).
Proof. unfold iw_of. rewrite (withspans_nth (qspan k) (c_sent k) 0 i). reflexivity. Qed.

Theorem iw_of_faithful c d k s i sp q : JRun c d jfresh (k, s) ->
  nth_error (iw_of k) i = Some (sp, q) ->
  nth_error (c_sent k) i = Some q /\ WriteSpan k i (fst sp) (snd sp).
Proof.
  intros R N. rewrite (iw_of_nth k i) in N.
  destruct (nth_error (c_sent k) i) as [q0|] eqn:Nq; [|discriminate].
  cbn [option_map] in N. injection N as Es Eq. subst sp. subst q0. cbn [fst snd qspan].
  split; [reflexivity|exact (conn_write_at c d k s i q R Nq)].
Qed.

(** ** HS456: the reader's complete reads *)
Fixpoint took_prefix (l : list entry) : list request :=
  match l with Took q :: t => q :: took_prefix t | _ => [] end.

Lemma took_prefix_nth l : forall j q, nth_error (took_prefix l) j = Some q ->
  nth_error l j = Some (Took q).
Proof.
  induction l as [|a t IH]; intros j q N; [destruct j; discriminate|].
  destruct a as [q0| | ]; try (destruct j; discriminate).
  destruct j as [|j]; cbn [took_prefix nth_error] in N |- *; [injection N as <-; reflexivity|].
  exact (IH j q N).
Qed.

Definition ir_of (k : cconn) (s : sconn) : list (span * request) :=
  withspans (qspan k) 0 (took_prefix (s_log s)).

Lemma ir_of_nth k s j :
  nth_error (ir_of k s) j = option_map (fun q => (qspan k j, q)) (nth_error (took_prefix (s_log s)) j).
Proof. unfold ir_of. rewrite (withspans_nth (qspan k) (took_prefix (s_log s)) 0 j). reflexivity. Qed.

Theorem ir_of_faithful c d k s j sp q' : JRun c d jfresh (k, s) ->
  nth_error (ir_of k s) j = Some (sp, q') ->
  nth_error (s_log s) j = Some (Took q') /\ ReadSpan d s j (fst sp) (snd sp).
Proof.
  intros R N. rewrite (ir_of_nth k s j) in N.
  destruct (nth_error (took_prefix (s_log s)) j) as [q0|] eqn:Nq; [|discriminate].
  cbn [option_map] in N. injection N as Es Eq. subst sp. subst q0. cbn [fst snd qspan].
  pose proof (took_prefix_nth (s_log s) j q' Nq) as Nl.
  split; [exact Nl|exact (conn_read_at c d k s j q' R Nl)].
Qed.

(** The read side of HS463: with no complete read after a refusal or an
    idle record, [ir_of] omits none of them. *)
Definition NoLateTook (s : sconn) : Prop :=
  forall i a j q, nth_error (s_log s) i = Some a -> (forall q0, a <> Took q0) -> i < j ->
    nth_error (s_log s) j <> Some (Took q).

Lemma took_prefix_all l j q : (forall i a, i < j -> nth_error l i = Some a -> exists q0, a = Took q0) ->
  nth_error l j = Some (Took q) -> nth_error (took_prefix l) j = Some q.
Proof.
  revert l. induction j as [|j IH]; intros l H N.
  - destruct l as [|a t]; [discriminate|]. cbn [nth_error] in N. injection N as E. subst a.
    cbn [took_prefix nth_error]. reflexivity.
  - destruct l as [|a t]; [discriminate|].
    destruct (H 0 a ltac:(lia) eq_refl) as (q0 & ->).
    cbn [took_prefix nth_error] in N |- *.
    apply IH; [|exact N]. intros i a0 Li Ni. exact (H (S i) a0 ltac:(lia) Ni).
Qed.

Theorem ir_of_complete k s j q : NoLateTook s -> nth_error (s_log s) j = Some (Took q) ->
  nth_error (ir_of k s) j = Some (qspan k j, q).
Proof.
  intros Nt N. rewrite (ir_of_nth k s j).
  assert (H : forall i a, i < j -> nth_error (s_log s) i = Some a -> exists q0, a = Took q0).
  { intros i a Li Ni. destruct a as [q0|st m|m]; [exists q0; reflexivity| |].
    - exfalso. exact (Nt i (Refused st m) j q Ni ltac:(discriminate) Li N).
    - exfalso. exact (Nt i (Idled m) j q Ni ltac:(discriminate) Li N). }
  rewrite (took_prefix_all (s_log s) j q H N). reflexivity.
Qed.

(** ** HS457: no partial read to record

    The only state in which HF has read part of a request is
    [HFSeq.Bodying]; with none of those, [ip] is [None] and nothing is
    dropped.  A run with a partial read needs [ip] filled in, which this
    file does not do. *)
Definition NoPartial (s : sconn) : Prop := forall q, s_mode s <> Bodying q.

Definition ReqProj (k : cconn) (s : sconn) (o : hobs) : Prop :=
  NoPartial s /\ iw o = Some (iw_of k) /\ ir o = ir_of k s /\ ip o = None.

(** The restriction is part of the definition, so a run that did read part
    of a request has no request projection here at all: nothing is quietly
    recorded as [None]. *)
Theorem bodying_not_reqproj k s o q : s_mode s = Bodying q -> ~ ReqProj k s o.
Proof. intros E (Np & _). exact (Np q E). Qed.

(** ** The payoff: request alignment and semantic agreement *)
Theorem proj_align c d k s o : JRun c d jfresh (k, s) -> ReqProj k s o ->
  ILAlign o (iw_of k).
Proof.
  intros R (_ & _ & Eir & Eip). split.
  - intros j sp v N. rewrite Eir in N.
    destruct (ir_of_faithful c d k s j sp v R N) as (Nl & _).
    destruct (conn_requests c d k s j v R Nl) as (q & Nq & _).
    exists q. rewrite (iw_of_nth k j), Nq. cbn [option_map].
    rewrite (ir_of_nth k s j) in N.
    destruct (nth_error (took_prefix (s_log s)) j) as [q0|] eqn:Nt; [|discriminate].
    cbn [option_map] in N. injection N as Es _. rewrite <- Es. reflexivity.
  - intros sp E. rewrite Eip in E. discriminate.
Qed.

Theorem proj_sem c d k s o : JRun c d jfresh (k, s) -> ReqProj k s o ->
  ILSem hok o (iw_of k).
Proof.
  intros R (_ & _ & Eir & _) j sp v sp0 v0 N Nw. rewrite Eir in N.
  destruct (ir_of_faithful c d k s j sp v R N) as (Nl & _).
  destruct (conn_requests c d k s j v R Nl) as (q & Nq & Sim & _).
  rewrite (iw_of_nth k j), Nq in Nw. cbn [option_map] in Nw. injection Nw as _ <-.
  exact Sim.
Qed.

(** Both are HF's doing: the premise is [HFConn.JRun] alone, with no
    compliance layer and no appeal to [SDCore.ChainSmuggling]. *)
Corollary proj_request_side c d k s o : ExecBase c d k s -> ReqProj k s o ->
  ILAlign o (iw_of k) /\ ILSem hok o (iw_of k).
Proof.
  intros R P. split; [exact (proj_align c d k s o R P)|exact (proj_sem c d k s o R P)].
Qed.

(** The premises are satisfiable: HS428's run is a [HFConn.JRun] with no
    partial read, so the two theorems above are not vacuous.  Its [ir] is
    empty -- its one log entry is an [HFSeq.Idled] -- so a witness with a
    complete read in it is still owed; that is HS464. *)
Theorem reqproj_nonvacuous m : AnswersFor [] m ->
  exists c d k s o, JRun c d jfresh (k, s) /\ ReqProj k s o /\
    ILAlign o (iw_of k) /\ ILSem hok o (iw_of k).
Proof.
  intros Am. pose proof (idle_head_answered m Am) as R.
  pose (o := @IObs request (Some (iw_of dk3)) (ir_of dk3 (ref_s3 m)) None [] []).
  assert (P : ReqProj dk3 (ref_s3 m) o).
  { unfold ReqProj, o; cbn [iw ir ip].
    split; [unfold NoPartial, ref_s3; cbn [s_mode]; intros q; discriminate|].
    split; [reflexivity|]. split; reflexivity. }
  exists cl_should, origin_late, dk3, (ref_s3 m), o.
  split; [exact R|]. split; [exact P|].
  split; [exact (proj_align _ _ _ _ _ R P)|exact (proj_sem _ _ _ _ _ R P)].
Qed.
