(** * DELTA-F10: between nginx and nginx no octet of a response is dropped

    [NgxProxyOctets] says for any server that an octet which came to the
    proxy is read as a response, dropped, or left, and that only
    [NgxProxy.PLeave] drops.  In the executions of [ReuseAgree.Domain]:
    - [none_dropped]: no octet is ever dropped, on any server connection;
    - [came_read]: so an octet that came is read in a response, or is still
      in the buffer.

    This is of the origin that never refuses and writes a response only for a
    request; for other servers it can fail.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module OC := DMNgxProxy.NgxProxyOctets.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (ReqLineStep.zs hostv)) (sized_origin cd2)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).

Lemma one_fed (j : Jt) u cs : Dom j -> X.p_cs (jo_px j) = u :: cs -> Forall (fun v => X.u_got v = []) cs.
Proof using Type. intros (J & _) E. destruct (RR.nginx_nginx _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ J)) as (_ & C & _). cbn [jo_px] in C. unfold X.up_covers in C. rewrite E in C. exact (proj2 C). Qed.
Theorem none_dropped (j : Jt) k u a : Dom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> ~ OC.OctetDropped u a.
Proof using Ct1 Ct2 Nh Ex.
  intros Do E D. destruct k as [|k]; cycle 1.
  { destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [discriminate E|]. pose proof (one_fed _ _ _ Do Ec) as Fo. rewrite Forall_forall in Fo. destruct D as (L & _). rewrite (Fo u (nth_error_In cs k E)) in L. cbn in L. lia. }
  destruct Do as (J & Rc). revert u a Rc E D. induction J as [p o I _ _|j j' J IH S]; intros u a Rc E D; [cbn in I; subst p; discriminate E|].
  pose proof (domain_front _ _ _ _ _ _ _ J S (conj (JoStep _ _ _ _ _ _ J S) Rc)) as Do0. destruct (step_px _ _ _ _ _ _ S) as [Q|P]; [rewrite Q in *; exact (IH _ _ (proj2 Do0) E D)|]. pose proof (px_of _ _ _ _ _ _ J) as R.
  destruct (nth_error (X.p_cs (jo_px j)) 0) as [v|] eqn:Ev.
  - destruct (OC.drop_only _ _ _ _ _ _ _ R P Ev E _ D) as [D0|(L & _ & (_ & _ & _ & no & x & Et))]; [exact (IH _ _ (proj2 Do0) eq_refl D0)|].
    destruct (X.p_cs (jo_px j)) as [|v' cs] eqn:Ec; [discriminate Ev|]. injection Ev as ->. pose proof (done_clean _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ Do0 Ec Et eq_refl) as N.
    unfold X.there in N. destruct L as (L1 & L2). apply (f_equal (@length Z)) in N. rewrite length_skipn in N. cbn in N. lia.
  - destruct (OC.new_conn _ _ _ _ P _ _ E Ev) as (_ & G). destruct D as (L & _). rewrite G in L. cbn in L. lia.
Qed.
Theorem came_read (j : Jt) k u a : Dom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> a < length (X.u_got u) -> OC.OctetRead u a \/ OC.OctetLeft u a.
Proof using Ct1 Ct2 Nh Ex. intros Do E L. pose proof (none_dropped _ _ _ a Do E) as N. destruct (OC.octet_class _ _ _ _ _ _ (px_of _ _ _ _ _ _ (proj1 Do)) E L) as [(A & _)|[(_ & A & _)|(_ & _ & A)]]; tauto. Qed.
End PAIR.
