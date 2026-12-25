(** * IV239: the state of the next request, from what nginx hands over

    [NgxInit.ReuseInit] still says itself that the next request starts on
    the bytes that the last one left.  Here that, too, is a consequence of a
    C theorem.

    - [HR] is a parameter: [Handoff.HandRun] of the unit
      ngx_http_create_request-proof, "a call of [ngx_http_set_keepalive]
      returned, not through [ngx_http_close_connection], and [h] is what its two ends read";
      its contract is [Handoff.hand_model]: [HR h] only for [handed h];
    - [HandInit HR K s s']: the first run ended in [s] with [b->pos] at
      [pos] in [W]; the buffer at the call holds the same rest
      ([Left], what remains to be shown of the code between the two); [s']
      reads the bytes and the fields that [h] gives.  [K], the bytes before
      [b->pos] in the next request's buffer, is the consumed part of the
      same buffer: it is not free any more;
    - [hand_reuse], [two_hand]: a case of [ReuseInit], and of
      [NgxEntry.TwoIn].

    As with [IR] of [NgxInit], the C theorem and this file meet at the
    record and at the statement of the contract.  No axiom. *)
From Stdlib Require Import String ZArith List Lia.
From NginxFV Require SpecRequestInit SpecHandoff.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit.
Import ListNotations.
Local Open Scope Z_scope.

Module SH := NginxFV.SpecHandoff.

(** The bytes of the buffer behind its [pos], at the call, are those that
    the first request has not consumed. *)
Definition Left (W : list Z) (pos : Z) (h : SH.handoff) : Prop :=
  skipn (SH.hd_used h) (SH.hd_before h) = skipn (Z.to_nat pos) W.

Section Hand.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IR_model : forall i, IR i -> i = SI.new_request.
  Variable HR : SH.handoff -> Prop.
  Hypothesis HR_model : forall h, HR h -> SH.handed h.

  Definition HandInit (K : list Z) (s s' : cst) : Prop :=
    exists W pos out h q0, c_ph s = PEnd (EAcc W pos out) /\ Q.rq_keep (c_rq s) <> 0 /\ HR h /\ Left W pos h /\ InitRep (SH.hd_init h) q0 /\
      K = firstn (SH.hd_used h) (SH.hd_before h) /\ s' = start_in K (SH.hd_next h) q0.

  Theorem hand_reuse K s s' : HandInit K s s' -> ReuseInit (fun i => i = SI.new_request) K s s'.
  Proof.
    intros (W & pos & out & h & q0 & E & N & H & L & R & _ & ->). destruct (HR_model h H) as [Eb Ei]. exists W, pos, out, (SH.hd_init h), q0.
    split; [exact E|]. split; [exact N|]. split; [exact Ei|]. split; [exact R|]. rewrite Eb, L. reflexivity.
  Qed.

  (** The next request's buffer is the one that the last request used, whole. *)
  Theorem hand_whole K s s' : HandInit K s s' -> exists h q0, HR h /\ K ++ SH.hd_next h = SH.hd_before h /\ s' = start_in K (SH.hd_next h) q0.
  Proof.
    intros (W & pos & out & h & q0 & _ & _ & H & _ & _ & -> & ->). destruct (HR_model h H) as [Eb _]. exists h, q0. split; [exact H|].
    split; [rewrite Eb; apply firstn_skipn|reflexivity].
  Qed.

  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** [NgxEntry.TwoIn], with the first request's fields from
      [ngx_http_create_request] and the step between the two requests from
      [ngx_http_set_keepalive]. *)
  Definition TwoHand (K w : list Z) (s1 s2 : cst) : Prop :=
    exists w1 i1 q1 s' W pos out z1 z2, IR i1 /\ InitRep i1 q1 /\ Star (start w1 q1) s1 /\ c_ph s1 = PEnd (EAcc W pos out) /\ HandInit K s1 s' /\ Star s' s2 /\
      w = W ++ z1 /\ K ++ skipn (Z.to_nat pos) w = got (c_ph s2) ++ z2.

  Theorem two_hand K w s1 s2 : TwoHand K w s1 s2 -> TwoIn C V Call Disp PCall KR K w s1 s2.
  Proof.
    intros (w1 & i1 & q1 & s' & W & pos & out & z1 & z2 & I1 & R1 & St1 & E & H & St2 & Ew & Er).
    apply (two_init (fun i => i = SI.new_request) (fun i X => X)). exists w1, i1, q1, s', W, pos, out, z1, z2.
    split; [exact (IR_model _ I1)|]. split; [exact R1|]. split; [exact St1|]. split; [exact E|]. split; [exact (hand_reuse _ _ _ H)|]. auto.
  Qed.
End Hand.
