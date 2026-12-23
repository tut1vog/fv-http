(** * IV159: a client of both implementation semantics

    A research line that uses what IV proved about nginx and HAProxy loads
    their interfaces and says in its own words what it observes.  This file
    does so for both at once, in an environment that has the two semantics
    and nothing else of this repository: scripts/check-iv-clients.sh.

    It is an example of use, not a common semantics.  The question asked
    here, whether the octets a request leaves are the end of the input, is
    this client's; neither implementation's files know of it, and nothing
    says that it is the right one, or enough, for a profile.

    - [Leaves]: whatever is accepted, the rest is the end of the input;
    - [Settled]: what is accepted does not depend on how the input came:
      two acceptances on compatible inputs agree, and stop at one octet.

    nginx: [ngx_leaves], for every accepted request with a header, and it
    is not empty ([ngx_leaves_used]).  HAProxy: [hap_leaves] and
    [hap_settled], if no octet was rewritten; if some may have been, a
    request leaves the end of the input under the condition in
    [hap_leaves_past], which keeps the history it depends on.  That nginx's results are [Settled] is not proved
    (N8u2 of docs/pc-evidence.tsv), so there is no such theorem here.

    No axiom. *)
From Stdlib Require Import String List ZArith Lia.
From NginxFV Require SpecTarget SpecRequestLine.
From FvNgxBridge Require IVNgxReqState IVNgxSemCall IVNgxSemRun IVNgxSemObs.
From HapFV Require HapOct HapState HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
Import ListNotations.

Definition Leaves {A X} (R : list A -> X -> list A -> Prop) : Prop := forall w x rest, R w x rest -> exists p, w = p ++ rest.
Definition Settled {A X} (R : list A -> X -> list A -> Prop) : Prop :=
  forall w1 x1 rest1 w2 x2 rest2 z1 z2, R w1 x1 rest1 -> R w2 x2 rest2 -> w1 ++ z1 = w2 ++ z2 -> x1 = x2 /\ rest1 ++ z1 = rest2 ++ z2.

(** ** nginx: octets are integers; what is accepted is an observation and a body *)
Module N := FvNgxBridge.IVNgxSemObs.
Module Q := FvNgxBridge.IVNgxReqState.

Section NGINX.
Variables (C : Q.conf) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : NginxFV.SpecHeadersIn.CallR) (Disp : NginxFV.SpecHeadersIn.DispR).
Variables (PCall : NginxFV.SpecPrhHeader.prh_in -> NginxFV.SpecPrhHeader.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : NginxFV.SpecKeepalive.ka_in -> Z -> Prop).

Definition ngx_accepts (w : list Z) (x : N.obs * list Z) (rest : list Z) : Prop := N.WRun C Srv V Call Disp PCall TgtR KR w (N.RsAcc (fst x) (snd x) rest).

Theorem ngx_leaves : Leaves ngx_accepts.
Proof.
  intros w [r body] rest H. unfold ngx_accepts in H. cbn [fst snd] in H.
  remember (N.RsAcc r body rest) as x eqn:E. destruct H as [| w1 c1 z j _ _ _ _ [-> |(t & ->)]| | | |w1 c1 k1 c2 kh m r3 out e3 z q t o c _ _ _ _ _ W _ _];
    try discriminate E. injection E as _ _ <-.
  rewrite W. unfold N.stream.
  exists (firstn (Z.to_nat (NginxFV.SpecLineCaller.c_d c1)) (NginxFV.SpecLineCaller.c_w c1) ++
    firstn (Z.to_nat (NginxFV.SpecHeaderCaller.h_d c2)) (NginxFV.SpecHeaderCaller.h_w c2) ++ firstn (Z.to_nat e3) (r3 ++ z)).
  rewrite <- !app_assoc, firstn_skipn. reflexivity.
Qed.
End NGINX.

(** The request of [IVNgxSemObs.wire_example]: "GET" is left. *)
Theorem ngx_leaves_used : exists x, ngx_accepts Q.conf_default Q.any_srv IVNgxSemCall.gHost (IVNgxSemCall.gCall 1001) (IVNgxSemCall.gDisp IVNgxSemRun.gT) IVNgxSemCall.gPrh
  NginxFV.SpecTarget.TargetP IVNgxSemCall.gKeep N.ex_post x (NginxFV.SpecRequestLine.str "GET"%string).
Proof. exists (N.ex_post_obs, NginxFV.SpecRequestLine.str "hi"%string). exact N.wire_example. Qed.

(** ** HAProxy: octets are [byte]; what is accepted is [hreq] *)
Import HapFV.HapInc HapFV.HapIncObs HapFV.HapDemuxSem HapFV.HapFinal.

Section HAPROXY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
Hypothesis OK : IncOk K Kok C.
Hypothesis QOK : QuietOk K Kok C Kq.
Hypothesis UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b.

Theorem hap_leaves : Leaves (QuietReports K Kq C cap).
Proof.
  intros w r rest H. destruct (quiet_exact K Kok Kq C cap OK QOK _ _ _ H) as (c & wb & -> & _). exists (c ++ wb). apply app_assoc.
Qed.

Theorem hap_settled : Settled (QuietReports K Kq C cap).
Proof. intros w1 r1 s1 w2 r2 s2 z1 z2. exact (quiet_same K Kok Kq C cap OK QOK w1 r1 s1 w2 r2 s2 z1 z2). Qed.

(** Calls that rewrote.  The history is that of this input and this
    request: [h0] of [w] had been received when the header section
    finished, [b] was then in the buffer, by the receptions, waiting calls
    and undone sections of the [HPoint], which determine [m]; and [r] was
    read off that buffer and what came after.  If the message does not end
    before [m], what it leaves is the end of [w]. *)
Theorem hap_leaves_past w r rest : Reports K C rk cap w r rest -> exists k h0 b sv m more c wb,
  Kok k /\ w = h0 ++ more /\ HPoint K C rk h0 b sv m /\ b ++ more = c ++ wb ++ rest /\ Reads (whole K C k) c wb r /\
  (m <= length (c ++ wb) -> w = firstn (length (c ++ wb)) w ++ rest).
Proof.
  intros H. destruct (reports_history K Kok C rk cap OK UNDO _ _ _ H) as (k & h0 & b & sv & m & more & c & wb & Hk & -> & P & E & Rd).
  exists k, h0, b, sv, m, more, c, wb. do 5 (split; [assumption || reflexivity|]). intros B.
  destruct (point_account K Kok C rk OK UNDO _ _ _ _ P) as (_ & L & _ & S).
  assert (S' : skipn m (h0 ++ more) = skipn m (b ++ more)) by (rewrite !skipn_app, S, L; reflexivity).
  rewrite <- (firstn_skipn (length (c ++ wb)) (h0 ++ more)) at 1. f_equal.
  replace (length (c ++ wb)) with (length (c ++ wb) - m + m) by lia.
  rewrite <- skipn_skipn, S', skipn_skipn. replace (length (c ++ wb) - m + m) with (length (c ++ wb)) by lia.
  rewrite E, app_assoc, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
End HAPROXY.
