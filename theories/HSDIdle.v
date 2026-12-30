(** * HSD-II-B: the idle 408 on one HTTP/1.1 connection, under SD 2.0

    A server that has read nothing says 408 when it has waited long
    enough, and closes.  A client has a request on its way; it reads the
    408 as the response to it, its one outstanding request.  The
    execution is [TRNeed.stray_], built for SD 2.0 on one connection with
    HF's own rules at both ends ([TRNeed.stray_run]).

    The review of HSD-I asked for five things before a verdict:

    - (1) one connection, and reachable: [stray_xrun] is an execution of
      HF, client [HFMultiEx.cl2] and server [HFMultiEx.origin_idle], and
      [stray_jrun] its run; no intermediary is in it;
    - (2) both ends keep to the obligations of the domain: [stray_both]
      puts its run in [HSBoth.DomBoth] (both ends at [HFContext.Should],
      the RFC obligations of [HSHccFix.ExecRfc], no extra policy), so in
      [HSHccFix.ExecRfc] too ([stray_rfc]).  [rfc_path] is how: a run in
      which the server refused nothing is a path of [ExecRfc], since
      [HFLimits.RefusalStep] says nothing of other entries.  That the
      client may put the 408 to its one request is a reading of RFC 9112
      section 9.2 that this file does not prove; the model's client does;
    - (3) the frozen desync: [stray_desync1] is [HSDOne.Desync1], which is
      [TRUnits.Desync_u] with the pledges; the core is broken
      ([stray_not_core], by [HSDOne.one_core]);
    - (4) no intermediary: the execution is [XRun] of one connection;
    - (5) the desync is of the use: what it is made of is that the client
      took octets of the 408 for part of the answer to its request 0
      ([TRDesync.H_used], from its read), and the server made the 408 when
      it had come upon no request ([TRDesync.H_unasked]).  The same
      execution without the client's read is no desync by the deeds of
      [TRDesync] ([TRNeed.unread_fine]).

    [idle_verdict] is all of it in one statement.  Whether this answers
    the MUST and SHOULD cells is a ruling, not a theorem: see
    docs/hs-domain-audit-v1.md, section 5.7. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Spec Exec HFContext HFSeq HFServerConn HFConn HFLimits HFMultiEx HFXRun TRCommon TRDesync TRNeed HSDOne.
From FvHttp Require HSClose HSHccFix HSBoth.
Import ListNotations.
Set Default Goal Selector "!".

(** ** A run without refusals is a path of [ExecRfc] *)
Lemma rfc_path c d b : JRun c d jfresh b ->
  (forall i st f, nth_error (s_log (snd b)) i <> Some (Refused st f)) ->
  exists ss, HSClose.JPathG HSClose.AnyStep RefusalStep c d b ss.
Proof.
  intros J. induction J as [|b1 b2 J IH S]; intros Nr.
  - exists [sfresh]. apply HSClose.JG_here.
  - destruct S as [k k' s H Bg Fn|k s s' H Bg Fn]; cbn [snd] in Nr.
    + destruct (IH Nr) as (ss & G). exists ss. exact (HSClose.JG_client _ _ c d k k' s ss G H Bg Fn I).
    + assert (Nr0 : forall i st f, nth_error (s_log s) i <> Some (Refused st f)).
      { intros i st f N. apply (Nr i st f).
        destruct (sstep_log d s s' H) as [E|(a & E)]; rewrite E; [exact N|].
        rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact N. }
      destruct (IH Nr0) as (ss & G). exists (s' :: ss). refine (HSClose.JG_server _ _ c d k s s' ss G H Bg Fn _).
      intros a E. destruct a as [|st f|]; try exact I. exfalso. apply (Nr (length (s_log s)) st f).
      rewrite E, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** ** The execution *)
Lemma stray_xrun : XRun cl2 origin_idle stray_ (replay stray_).
Proof. destruct stray_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma stray_jrun : JRun cl2 origin_idle jfresh (replay stray_).
Proof. exact (xrun_jrun _ _ _ _ stray_xrun). Qed.
Lemma stray_no_refusal : forall i st f, nth_error (s_log (snd (replay stray_))) i <> Some (Refused st f).
Proof. intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.

Theorem stray_both : exists ss, HSBoth.DomBoth cl2 origin_idle (replay stray_) ss.
Proof.
  destruct (rfc_path _ _ _ stray_jrun stray_no_refusal) as (ss & G). exists ss.
  split; [split; [exact no_limits_ok|exact G]|]. split; exact I.
Qed.
Corollary stray_rfc : exists ss, HSHccFix.ExecRfc cl2 origin_idle (replay stray_) ss.
Proof. destruct stray_both as (ss & D). exists ss. exact (HSBoth.dom_both_rfc _ _ _ _ D). Qed.

(** ** The frozen desync, and the core *)
Theorem stray_desync1 : Desync1 cl2 origin_idle stray_.
Proof.
  apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ stray_desync).
  intros d0 H. left. exact H.
Qed.
Theorem stray_not_core : ~ Core (Src1 cl2 origin_idle stray_).
Proof. intros C. exact (proj1 (one_core _ _ _ _ stray_xrun) C stray_desync1). Qed.

(** ** All of it *)
Theorem idle_verdict : exists ss,
  XRun cl2 origin_idle stray_ (replay stray_) /\
  HSBoth.DomBoth cl2 origin_idle (replay stray_) ss /\
  HSHccFix.ExecRfc cl2 origin_idle (replay stray_) ss /\
  Desync1 cl2 origin_idle stray_ /\ ~ Core (Src1 cl2 origin_idle stray_) /\
  ~ Desync (deeds1 (firstn 6 stray_)).
Proof.
  destruct stray_both as (ss & D). exists ss.
  split; [exact stray_xrun|]. split; [exact D|]. split; [exact (HSBoth.dom_both_rfc _ _ _ _ D)|].
  split; [exact stray_desync1|]. split; [exact stray_not_core|]. exact (proj2 (proj2 unread_fine)).
Qed.
