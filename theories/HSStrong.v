(** * HS-IV-R: a reachable run that has the property but not the invariant

    The question this round turns on, in the review's own words: is there
    a reachable run that satisfies [HSParse.StrictAttrib] but not the
    whole of [HSIdle.MInvC]?  [theories/HSNeed.v] did not answer it --
    its witness has [HFMulti.Framings] failing while the invariant holds,
    which is the other direction.

    The answer is yes, and the witness is already in the library: the
    middle of [HSIdle.head_desync_run].  After the client has read the
    414's header as the whole of its HEAD's answer and filed it, and
    before it reads the content as the pipelined GET's answer, the record
    it holds is the one the server decided ([desync_gotinv], so
    [desync_strict]), while the octets still ahead are that content --
    which the invariant cannot place, since the client sits at the
    server's frontier and the text ahead is not the frontier's
    ([desync_not_minvc]).

    So the invariant is strictly stronger than the property on reachable
    runs, and the induction of [HSIdle] cannot be the last word on which
    runs are safe.  What this does NOT say: that this run is safe.  One
    step later the same client files the smuggled response and
    [HFMulti.GotInv] fails ([HSIdle.lax_adrift] is that family) -- the
    point is only about the two predicates, not about the run's fate.  No
    new execution domain is added. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HSAhead HSTimeout HSNeed HSTail HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The state in the middle of the HEAD desync

    [HSIdle.head_desync_run] proves the run to its last state; the state
    one step before it is what this file is about, so the script to it is
    repeated here (the original keeps it as a local [assert]). *)
(** HS-F184: the run is split one step before the filing, so that the
    state before the client's [HFClientConn.K_final] and the step itself
    are each available on their own.  [head_desync_mid] is the two put
    back together. *)
Lemma head_desync_at4 : JRun cl_should srv_lim jfresh (dk4, ds4).
Proof.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Bp : Begins pre2 head_u) by (exists pre_rest; exact head_u_split).
  assert (J1 : JRun cl_should srv_lim jfresh (dk1, sfresh)).
  { eapply JR_step; [apply JR_here|]. apply (J_client cl_should srv_lim cfresh dk1 sfresh).
    - exact (K_start cl_should cfresh head_q head_u false eq_refl eq_refl eq_refl head_u_octets ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J2 : JRun cl_should srv_lim jfresh (dk2, sfresh)).
  { eapply JR_step; [exact J1|]. apply (J_client cl_should srv_lim dk1 dk2 sfresh).
    - exact (K_write cl_should dk1 head_u [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J3 : JRun cl_should srv_lim jfresh (dk3, sfresh)).
  { eapply JR_step; [exact J2|]. apply (J_client cl_should srv_lim dk2 dk3 sfresh).
    - exact (K_start cl_should dk2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J4 : JRun cl_should srv_lim jfresh (dk3, ds1)).
  { eapply JR_step; [exact J3|]. apply (J_server cl_should srv_lim dk3 sfresh ds1).
    - exact (W_arrive srv_lim sfresh pre2 eq_refl ltac:(discriminate)).
    - exact Bp.
    - apply fin_same. }
  assert (J5 : JRun cl_should srv_lim jfresh (dk3, ds2)).
  { eapply JR_step; [exact J4|]. apply (J_server cl_should srv_lim dk3 ds1 ds2).
    - refine (W_take srv_lim ds1 (Refused 414 as_get) Passing pre2 false eq_refl _ ends_pre2).
      apply (R1_refuse false lim_pre2 Should 414 as_get Passing pre2 pre2); [|left; split; [reflexivity|left; reflexivity]].
      exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|].
      split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|].
      apply SS_refuse. exact refusal_pre2.
    - exact Bp.
    - apply fin_same. }
  assert (J6 : JRun cl_should srv_lim jfresh (dk3, ds3)).
  { eapply JR_step; [exact J5|]. apply (J_server cl_should srv_lim dk3 ds2 ds3).
    - refine (W_answer srv_lim ds2 (Refused 414 as_get) [r414body] t414body CKeep false eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exists r414body, false. split; [reflexivity|]. split; [reflexivity|exact r414body_wrote].
      + discriminate.
      + intros E. discriminate E.
      + intros E. discriminate E.
      + intros _ E. discriminate E.
      + intros E. discriminate E.
      + intros E. discriminate E.
    - exact Bp.
    - apply fin_same. }
  assert (J7 : JRun cl_should srv_lim jfresh (dk3, ds4)).
  { eapply JR_step; [exact J6|]. apply (J_server cl_should srv_lim dk3 ds3 ds4).
    - exact (W_write srv_lim ds3 t414body [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exact Bp.
    - apply fin_same. }
  assert (J8 : JRun cl_should srv_lim jfresh (dk4, ds4)).
  { eapply JR_step; [exact J7|]. apply (J_client cl_should srv_lim dk3 dk4 ds4).
    - exact (K_arrive cl_should dk3 t414body eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  exact J8.
Qed.

(** The step itself: the client reads the 414's header and files it as the
    answer to its HEAD, which takes that request off the waiting queue. *)
Lemma head_desync_step45 : JStep cl_should srv_lim (dk4, ds4) (dk5, ds4).
Proof.
  assert (Cs1 : ClientSays (c_role cl_should) (c_end dk4) (req_method head_q) (c_in dk4) (CRead r414head smug_t CKeep)).
  { cbn [c_role c_end c_in cl_should dk4]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  apply (J_client cl_should srv_lim dk4 dk5 ds4).
  - exact (K_final cl_should dk4 head_q [gq] r414head smug_t CKeep ltac:(left; reflexivity) eq_refl Cs1 ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

Lemma head_desync_mid : JRun cl_should srv_lim jfresh (dk5, ds4).
Proof. exact (JR_step _ _ _ _ _ head_desync_at4 head_desync_step45). Qed.

(** ** The record the client holds is the one the server decided *)
Lemma desync_sentas : SentAs r414body r414head.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply fs_sim_refl|]. exists smug_t. reflexivity.
Qed.

Theorem desync_gotinv : GotInv dk5 ds4.
Proof.
  intros i H. destruct i as [|i].
  - exists [r414body]. split; [reflexivity|]. split.
    + cbn. constructor; [exact desync_sentas|constructor].
    + intros _. reflexivity.
  - exfalso. destruct H as [N|Lt].
    + apply N. cbn. reflexivity.
    + revert Lt. unfold c_owner. cbn [c_sent c_wait dk5 length]. lia.
Qed.

Theorem desync_strict : StrictAttrib dk5 ds4.
Proof. exact (gotinv_strict cl_should srv_lim dk5 ds4 head_desync_mid desync_gotinv). Qed.

(** ** HS369 answered in the direction the review asked for

    The invariant fails: the client is at the server's frontier
    ([c_owner] equals [HFServerConn.vdone]), so the only disjunct of
    [HSIdle.AheadC] available asks the text ahead to be the frontier's
    own, which is empty here, while the text ahead is the 414's content.
    The crossing disjunct is closed because the client has a request at
    that index ([HSIdle.crossing_no_read]). *)
Theorem desync_not_minvc : ~ MInvC dk5 ds4.
Proof.
  intros (_ & _ & _ & P). destruct (P (or_introl eq_refl)) as (consumed & T & E1 & E2 & A).
  assert (ET : T = smug_t).
  { cbn [s_out s_left ds4] in E2. rewrite app_nil_r in E2.
    cbn [c_all c_in dk5] in E1. rewrite E1 in E2. exact (eq_sym (app_inv_head consumed _ _ E2)). }
  assert (Ne : smug_t <> []) by (vm_compute; discriminate).
  destruct A as [[(J & _ & Ea)|(Lt & _)]|C].
  - apply Ne. rewrite <- ET, Ea. reflexivity.
  - assert (Eo : c_owner dk5 = 1) by (vm_compute; reflexivity).
    assert (Ev : vdone ds4 = 1) by (vm_compute; reflexivity).
    rewrite Eo, Ev in Lt. lia.
  - exact (crossing_no_read dk5 ds4 T gq (crossing0_crossing _ _ _ C) eq_refl).
Qed.

(** The answer, as one statement. *)
Theorem strict_without_minvc : exists c d k s,
  JRun c d jfresh (k, s) /\ GotInv k s /\ StrictAttrib k s /\ ~ MInvC k s.
Proof.
  exists cl_should, srv_lim, dk5, ds4.
  split; [exact head_desync_mid|]. split; [exact desync_gotinv|].
  split; [exact desync_strict|exact desync_not_minvc].
Qed.

(** ** What follows for the induction

    [HSNeed.GotInvKept]'s premise -- that [HFMulti.GotInv] implies
    [HSIdle.MInvC] on a run -- is now settled, in the negative: the
    witness has the first and not the rest.  So an induction that carries
    the whole of [HSIdle.MInvC] cannot decide every run that satisfies
    the property, and the separated invariant of [theories/HSTail.v] is
    the way on. *)
Theorem gotinv_not_minvc : ~ (forall c d k s, JRun c d jfresh (k, s) -> GotInv k s -> MInvC k s).
Proof.
  intros W. exact (desync_not_minvc (W cl_should srv_lim dk5 ds4 head_desync_mid desync_gotinv)).
Qed.
