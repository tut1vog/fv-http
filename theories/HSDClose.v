(** * HSD-F09: the idle 408, and the close that it announces

    The review of HSD-F05 found that [HSDIdle2.idle2_] ends with the text
    of the 408 written and the server in [HFServerConn.WLast]: it is bound
    to close, and has not.  RFC 9112 section 9.6: a server that sends a
    "close" connection option MUST initiate closure of the connection
    after it sends the response with it, and MUST NOT process any further
    request received on it; a client that receives one MUST cease sending
    requests and close the connection after reading the response.

    [closed_] is [idle2_] and then the closing, in the stages section 9.6
    describes: the server ends its write side ([XsShut]); the client sees
    the end; the request that was on its way comes in, and is not read;
    the client's end comes in; the server closes the rest ([XsGone]).

    - [closed_run]: an execution of HF, one connection;
    - [closed_shut]: when the server ends its write side, the 408 is out,
      whole; [closed_end]: at the end both ends are closed, the server has
      made one response, and has taken no request;
    - [closed_both], [closed_rfc], [closed_desync1], [closed_not_core]:
      what [idle2_] has, [closed_] has;
    - [closed_zadmit], [closed_zcounter]: of the readings of
      [HSDInterp], it is admitted unless the server may make no 408 at all
      for a wait without an octet, or the client is strict; so the two
      cells are NO where such a 408 may be made always, or at the first
      entry;
    - [closed_verdict]: all of it.

    [idle2_open]: [idle2_] itself does not get as far.  Its server may
    only close ([HFServerConn.closing_ends]), but [WLast] is the duty and
    not the act. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitchEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv QABound TRSettled TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRCheck TRDesync TRHistEx TRPledge HSDOne HSDIdle HSDIdle2 HSDInterp.
From FvHttp Require HSBoth HSHccFix.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition closing_ : list xev := [XsShut; XcEnd EFin; XsArrive gu2; XsEnd EFin; XsGone].
Definition closed_ : list xev := idle2_ ++ closing_.

Local Ltac close_ e := match goal with R : XRun ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in
  let X := fresh "X" in assert (X : XStep c d b e b');
  [split; [|split; [vm_compute; reflexivity|exact I]]; split; [|split]
  |let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; rewrite <- ?app_assoc in R'; cbn [app] in R'] end.
Theorem closed_run : XRun cl2 origin_idle closed_ (replay closed_).
Proof.
  assert (X : exists b, XRun cl2 origin_idle closed_ b).
  { pose proof idle2_xrun as R. let b := eval vm_compute in (replay idle2_) in change (replay idle2_) with b in R.
    unfold closed_, closing_.
    close_ XsShut; [discriminate|exists gu2; reflexivity|exact (fin_same _ _ _ _)|].
    close_ (XcEnd EFin); [split; [reflexivity|discriminate]|exists []; vm_compute; reflexivity|intros _ _; split; [vm_compute; auto|vm_compute; reflexivity]|].
    close_ (XsArrive gu2); [split; [reflexivity|discriminate]|exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)|].
    close_ (XsEnd EFin); [split; [reflexivity|discriminate]|exists []; vm_compute; reflexivity|intros _ _; split; [vm_compute; auto|vm_compute; reflexivity]|].
    close_ XsGone; [reflexivity|exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)|].
    match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end. }
  destruct X as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R.
Qed.

(** ** Section 9.6 *)
Theorem idle2_open : s_write (snd (replay idle2_)) = WLast /\ s_left (snd (replay idle2_)) = [].
Proof. vm_compute. split; reflexivity. Qed.
Theorem closed_shut : nth_error closed_ 7 = Some XsShut /\
  s_out (snd (replay (firstn 7 closed_))) = late2_t /\ s_left (snd (replay (firstn 7 closed_))) = [] /\
  s_write (snd (replay (firstn 8 closed_))) = WShut.
Proof. vm_compute. repeat split. Qed.
Theorem closed_end :
  let k := fst (replay closed_) in let s := snd (replay closed_) in
  s_write s = WGone /\ c_mode k = MClosed /\ c_end k = EFin /\ s_end s = EFin /\
  s_log s = [Idled (B "GET")] /\ s_said s = [[late2_r]] /\ s_all s = gu2 /\ s_in s = gu2.
Proof. vm_compute. repeat split. Qed.

(** ** In the domains *)
Lemma closed_no_refusal : forall i st f, nth_error (s_log (snd (replay closed_))) i <> Some (Refused st f).
Proof. intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Lemma closed_trace L : Base L cl2 origin_idle closed_.
Proof.
  assert (T : TraceRfc cl2 origin_idle closed_) by (split; [exact no_limits_ok|split; [exact closed_run|exact (xrun_refusal _ _ _ _ closed_run closed_no_refusal)]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Theorem closed_both : exists ss, HSBoth.DomBoth cl2 origin_idle (replay closed_) ss.
Proof. exact (trace_both _ _ _ (closed_trace LShould)). Qed.
Corollary closed_rfc : exists ss, HSHccFix.ExecRfc cl2 origin_idle (replay closed_) ss.
Proof. exact (trace_exec _ _ _ (closed_trace LMust)). Qed.

(** ** The desync is still there *)
Theorem closed_desync : Desync (deeds1 closed_).
Proof.
  right. right. left. refine (DA_none _ false 0 (len late2_t) Over 0 0 _ _ _ _); [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply closed_ late2_g true false); [vm_compute; now left|exists (B "GET"), CClose; exact late2_text].
  - apply (H_unasked closed_ late2_g true false); vm_compute; tauto.
  - apply (H_used closed_ 0 0 (len late2_t) true false 0); [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.
Theorem closed_desync1 : Desync1 cl2 origin_idle closed_.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ closed_desync). intros d0 H. left. exact H. Qed.
Theorem closed_not_core : ~ Core (Src1 cl2 origin_idle closed_).
Proof. intros C. exact (proj1 (one_core _ _ _ _ closed_run) C closed_desync1). Qed.

(** ** Under the readings of [HSDInterp] *)
Lemma closed_answers n j gs w : nth_error closed_ n = Some (XsAnswer j gs w) -> n = 3 /\ j = 0.
Proof. intros N. do 12 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- _ _; split; reflexivity|]). destruct n; discriminate N. Qed.
Lemma closed_zero : AnswersZero (firstn 3 closed_) (XsAnswer 0 [late2_g] true) 0.
Proof. split; [exists [late2_g], true; reflexivity|]. exists 2, (B "GET"), 0, 0, Halted, true. split; vm_compute; reflexivity. Qed.
Lemma closed_not_client : ~ ClientStrict closed_.
Proof.
  intros C. unfold ClientStrict in C. rewrite Forall_forall in C.
  apply (C (fst (replay (firstn 6 closed_)), XcRead 0 late2_r 0 (len late2_t) true MClosed)); [vm_compute; tauto|].
  exists 0, late2_r, 0, (len late2_t), MClosed. split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.
Theorem closed_zadmit L z cx : AdmitZ L z cx cl2 origin_idle closed_ <-> z <> ZNone /\ cx = Lax.
Proof.
  split.
  - intros (_ & S & C). split; [intros ->; exact (S 3 _ 0 eq_refl closed_zero)|destruct cx; [reflexivity|destruct (closed_not_client C)]].
  - intros (Nz & ->). split; [apply closed_trace|split; [|exact I]]. intros n e j N ((gs & w & ->) & _).
    destruct (closed_answers _ _ _ _ N) as (_ & ->). destruct z; [exact I|reflexivity|destruct (Nz eq_refl)].
Qed.
Corollary closed_zcounter L z : z <> ZNone -> CounterZ L z Lax.
Proof. intros Nz. exists cl2, origin_idle, closed_. split; [apply (proj2 (closed_zadmit _ _ _)); auto|exact closed_desync1]. Qed.

(** ** All of it.  The four obligations of HSD-F05 are those of the same
    two messages: [HSDIdle2.idle2_fields]. *)
Theorem closed_verdict : exists ss,
  XRun cl2 origin_idle closed_ (replay closed_) /\
  HSBoth.DomBoth cl2 origin_idle (replay closed_) ss /\
  HSHccFix.ExecRfc cl2 origin_idle (replay closed_) ss /\
  Desync1 cl2 origin_idle closed_ /\ ~ Core (Src1 cl2 origin_idle closed_) /\
  s_out (snd (replay (firstn 7 closed_))) = late2_t /\ nth_error closed_ 7 = Some XsShut /\
  s_write (snd (replay closed_)) = WGone /\ c_mode (fst (replay closed_)) = MClosed /\
  s_log (snd (replay closed_)) = [Idled (B "GET")] /\
  (forall L z, z <> ZNone -> AdmitZ L z Lax cl2 origin_idle closed_).
Proof.
  destruct closed_both as (ss & D0). exists ss. destruct closed_shut as (Sh & Ot & _). destruct closed_end as (Wg & Mc & _ & _ & Lg & _).
  split; [exact closed_run|]. split; [exact D0|]. split; [exact (HSBoth.dom_both_rfc _ _ _ _ D0)|].
  split; [exact closed_desync1|]. split; [exact closed_not_core|]. split; [exact Ot|]. split; [exact Sh|]. split; [exact Wg|]. split; [exact Mc|]. split; [exact Lg|].
  intros L z Nz. apply (proj2 (closed_zadmit L z Lax)). auto.
Qed.
