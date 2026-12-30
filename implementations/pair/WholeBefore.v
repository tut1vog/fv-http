(** * DELTA-F25 (file WholeBefore): the domain before DELTA-O13-B and O13-C

    [WholeSafe.whole_safe] is frozen; its text did not change when the two
    bounds on the octets of a connection were taken out, but the domain that
    it speaks of did.  Here are the definitions as they were before that
    change (commit 0a860ac), under names of their own:
    - [Reach_before_O13B]: what the client asked can be passed on, and the
      octets of all requests on the server connection can be counted;
    - [Domain_before_O13B]: DELTA's domain with it;
    - [Domain_w_before_O13BC]: that, and the octets of the client can be
      counted.

    [domain_before_included]: each execution state of the old domain is in the
    new one.  [whole_safe_before_O13BC]: so the theorem as it was follows from
    the theorem as it is.  Nothing here says that the inclusion is strict.
    Nothing else uses the old definitions.

    [Sized] is that of today: since DELTA-O13-D the bound on the length of a
    response is a rule of the origin ([NgxOrigin.counted]), and [sized_origin]
    is a name for it.  The step that it was before had the same premises, one
    by one; that is seen from the definitions and is no theorem here.
    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require TRUnits.
From FvHttp Require Import Bytes HFClientConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientRun.
From IVPair Require WholeSafe.
Import ListNotations.
Module X := DMNgxProxy.NgxProxy.
Module D := DMNginx.NgxSide.
Local Abbreviation zs := ReqLineStep.zs.

Definition Reach_before_O13B (hostv : bytes) (p : X.pst) : Prop := Forall (fun l => InDomain hostv (D.l_end l)) (D.s_lives (X.p_n p)) /\ NgxHF.Short (concat (map X.a_text (asked p))).
Lemma reach_before_included hostv p : Reach_before_O13B hostv p -> Reach hostv p.
Proof. exact (@proj1 _ _). Qed.

Section BEFORE.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Definition Domain_before_O13B (j : joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)) : Prop := jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Free [] j /\ Reach_before_O13B hostv (jo_px j).
Definition Domain_w_before_O13BC (w : whole cd1 cd2 hostv) : Prop := Domain_before_O13B (w_j w) /\ NgxHF.Short (c_out (w_k w) ++ c_left (w_k w)).
Theorem domain_before_included w : Domain_w_before_O13BC w -> Domain_w cd1 cd2 hostv w.
Proof. intros ((S & R) & _). exact (conj S (reach_before_included _ _ R)). Qed.

Theorem whole_safe_before_O13BC c : Contracts cd1 -> Contracts cd2 -> hostv <> [] -> Expecting cd2 -> forall h M, whist c cd1 cd2 hostv h M -> Domain_w_before_O13BC (h M) ->
  ~ TRUnits.Desync_u (Did (Upto_w c cd1 cd2 hostv h M)) (Took_all (Upto_w c cd1 cd2 hostv h M)) (Unsent_all (Upto_w c cd1 cd2 hostv h M)).
Proof. intros Ct1 Ct2 Nh Ex h M H Do. exact (WholeSafe.whole_safe c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H (domain_before_included _ Do)). Qed.
End BEFORE.
