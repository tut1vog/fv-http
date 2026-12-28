(** * SD-II-U-II: the Kettle 24 units on the frozen HCC-X v0.1

    New results here are only those the review of the 24 units needs
    beyond [UHist1] and [UHist1F]: a safe history for the first-request
    units PH-11 (F-048, F-049) and PH-12 (F-050, F-051), with the facts
    kept in a supplementary record beside the observation.  Both proxies
    forward a second request for another host down the same connection,
    and both sides of that connection agree on every message: the
    phenomenon is a per-connection authorization or routing policy, not
    an inconsistency of the communication history.  The frozen candidate
    does not change. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 RHop4 RField5 RResp5 XOneView XOne XOneDec XOneH1B XOneH1Ex UHist1 UHist1F.
From FvHttp Require SNTarget.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** The second request, for another host. *)
Definition tv_int : tview := tview_of SNTarget.cxh (HFUri.B "GET", HFUri.B "/", [(HFUri.B "Host", HFUri.B "internal")], []).
Definition q_int : hv := HV (Some QReq) (Some (HFUri.B "GET")) (Some tv_int) (Some [(HFUri.B "Host", HFUri.B "internal")]) (Some []) (Some []) (h1st qa) None None None.

(** The proxy's policy, kept beside the observation: the host each
    request names, whether the whitelist was applied, and the back-end
    connection each request went to. *)
Record policyobs := PL { allowed : list bytes; host1 : bytes; host2 : bytes; checked1 : bool; checked2 : bool; conn1 : nat; conn2 : nat }.

(** PH-11 (F-048, F-049): the whitelist applied to the first request
    only; the second, for a host not allowed, forwarded down the same
    connection.  PH-12 (F-050): the back end chosen by the first
    request's host, every later request of the client connection down the
    same back-end connection.  On the observation: two requests on one
    connection, for different targets, each taken as written. *)
Definition FirstReq (o : hobs) (s : policyobs) : Prop :=
  In (host1 s) (allowed s) /\ ~ In (host2 s) (allowed s) /\ checked1 s = true /\ checked2 s = false /\ conn1 s = conn2 s /\
  exists y1 y2, nth_error (bw (hq o)) 0 = Some y1 /\ nth_error (bw (hq o)) 1 = Some y2 /\ h1t (bval y1) <> h1t (bval y2) /\
    In y1 (br (hq o)) /\ In y2 (br (hq o)).

Definition o_first : hobs := two_obs qa q_int (0, 10) (10, 20).
Definition s_first : policyobs := PL [HFUri.B "a"] (HFUri.B "a") (HFUri.B "internal") true false 0 0.

Theorem w_first : FirstReq o_first s_first /\ HSafe o_first.
Proof.
  split.
  - split; [left; reflexivity|]. split; [intros [E|[]]; discriminate E|]. repeat split.
    exists ((0, 10), Some 0, qa), ((10, 20), Some 1, q_int). split; [reflexivity|split; [reflexivity|split]].
    + vm_compute. discriminate.
    + split; [left; reflexivity|right; left; reflexivity].
  - apply hsafe_of_safe.
    + apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
    + meth.
    + reflexivity.
    + reflexivity.
    + excl.
    + excl.
    + nobound.
    + nobound.
    + nocomp.
Qed.
