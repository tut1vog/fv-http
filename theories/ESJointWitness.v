(** * ES179 (file ESJointWitness): joint runs on full HTTP

    [ESTermRFC]'s full HTTP instance (requests written by the RFC
    serialiser and committed by the RFC parser, responses written by
    [RSer.rser] and read by [Response.spec_resp]), read with [ESJoint]'s
    six states.

    [jt_run_normal]: a HEAD and a GET pipelined and both completed, a
    third request submitted and never dispatched (queued), and no fourth
    (not submitted).
    [jt_run_stopped]: a GET answered with "Connection: close" while a
    second GET is pipelined; after the reader stops, the front end
    dispatches a third request to the same connection, whose request side
    is still open: it goes from queued straight to terminated, without
    ever waiting ([INVJLife.jdispatch_stopped]).  The model allows this
    write; it is a lead, not a claim about any implementation.
    [jt_run_eof]: the back end commits a GET and closes without answering;
    a second request stays queued.  The request is waiting; in every
    finite continuation that does not open the slot again it is never
    completed and the slot is never read ([ESJoint.drained_never_done]);
    and there is an infinite execution (empty flushes,
    [ESJoint.idle_forever]) along which it waits at every step.  The
    infinite execution exists; it is not claimed that every infinite
    execution waits (the slot may be wiped, which terminates the request).
    Model witnesses only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig INVJoint ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESTermWitness ESJoint.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.
Local Abbreviation BSt := (BStep byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx).
Local Abbreviation BB := (bstate byte qwrite Q3 qwrite response byte bytes).
Local Abbreviation BI := (fun b : BB => b = binit byte qwrite Q3 qwrite 1 response byte bytes).
Local Abbreviation js := (jstat byte qwrite Q3 qwrite response byte bytes).
Local Abbreviation BRn := (BRun byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx).

Ltac disp2 := eapply BSReq; [eapply FReq; [eapply VDispatch with (k := 0) (g := 2); try reflexivity;
                  [not_in|intros g0 r0 Lt E0; destruct g0 as [|[|g0]]; [cbn in E0; injection E0 as E0; discriminate E0
                                                                         |cbn in E0; injection E0 as E0; discriminate E0|lia]|qsolve]
                  |not_open]|not_open].

Theorem jt_run_normal : exists b, Reach _ _ BI BSt b /\
  js b 0 = JDone /\ js b 1 = JDone /\ js b 2 = JQueued /\ js b 3 = JNone.
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_head))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 w_get))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 2 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  fn H (disp0 1).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_head ++ qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_head)); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (gen0 0 rhead ok_rhead).
  fn H (gen0 1 r200 ok_r200).
  fn H (eapply BSFlush with (k := 0) (n := 1000)).
  fn H read0.
  fn H read0.
  eexists. split; [exact H|]. repeat split; vm_compute; reflexivity.
Qed.

Theorem jt_run_stopped : exists b1, Reach _ _ BI BSt b1 /\
  b_stop _ _ _ _ _ _ _ b1 0 = true /\ js b1 0 = JDone /\ js b1 1 = JTerm /\ js b1 2 = JQueued /\
  exists b2, BSt b1 (BReq qwrite qwrite response (UEDispatch qwrite qwrite 0 2)) b2 /\
    js b2 0 = JDone /\ js b2 1 = JTerm /\ js b2 2 = JTerm.
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_get))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 w_get))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 2 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  fn H (disp0 1).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_get ++ qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (gen0 0 r200close ok_r200close).
  fn H (gen0 1 r200 ok_r200).
  fn H (eapply BSFlush with (k := 0) (n := 1000)).
  fn H read0.
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  eexists. split; [exact H|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  eexists. split; [disp2|]. repeat split; vm_compute; reflexivity.
Qed.

Theorem jt_run_eof : exists b, Reach _ _ BI BSt b /\
  Drained byte qwrite Q3 qwrite response byte bytes b 0 /\ js b 0 = JWait /\ js b 1 = JQueued /\
  (forall es b', BRn b es b' -> ~ In (BReq qwrite qwrite response (UEOpen qwrite qwrite 0)) es ->
     js b' 0 <> JDone /\ ~ In (BRead qwrite qwrite response 0) es) /\
  forall n, Reach _ _ BI BSt (idle byte qwrite Q3 qwrite response byte bytes 0 n b) /\
    BSt (idle byte qwrite Q3 qwrite response byte bytes 0 n b) (BFlush qwrite qwrite response 0 0)
        (idle byte qwrite Q3 qwrite response byte bytes 0 (S n) b) /\
    js (idle byte qwrite Q3 qwrite response byte bytes 0 n b) 0 = JWait.
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_get))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (eapply BSClose with (k := 0); reflexivity).
  eexists. split; [exact H|].
  match type of H with Reach _ _ _ _ ?s =>
    assert (D : Drained byte qwrite Q3 qwrite response byte bytes s 0) by (split; [reflexivity|split; reflexivity]);
    assert (W0 : js s 0 = JWait) by (vm_compute; reflexivity) end.
  split; [exact D|split; [exact W0|split; [vm_compute; reflexivity|split]]].
  - intros es b' Rn Ni.
    eapply (drained_never_done byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) 1 response rfin byte bytes
              ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx rd_rfc_nil _ 0 0 es b'); [exact H|exact D| | |exact Rn|exact Ni].
    + exists 0, 0, 0. split; vm_compute; reflexivity.
    + rewrite W0. discriminate.
  - intros n. split; [exact (idle_reach byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) 1 response rfin byte bytes
                                ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx _ 0 n H)|].
    match type of H with Reach _ _ _ _ ?s =>
      destruct (idle_forever byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes
                  ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx s 0 n) as (S & E) end.
    split; [exact S|]. rewrite E. exact W0.
Qed.
