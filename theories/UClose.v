(** * SD-II-V-2, V-C1: a candidate record of a legally abandoned request

    HCC-X v0.1 on one HTTP/1.1 connection ([XOneH1B]) cannot call safe an
    observation in which the server answered a request, stopped reading its
    body and closed the connection (RFC 9112 9.3 and 9.6 allow this): the
    partial read stays in [bp], and [HFinished] asks for [bp = None]
    ([XOneH1B.partial_not_safe]).  IV PR #845 showed it on an execution
    ([HccXRun.closed_never_safe]).

    This file writes a candidate for the next version.  v0.1 is not changed:
    everything here is a new definition over [XOneH1B.hobs].

    - [Abandoned o k]: the last request the client wrote is exchange [k]; the
      server took only a part of it and never a whole one; the server's
      record says that it gave the request up ([Aborted]); the server wrote a
      final response for [k], and the client read a final response for [k].
    - [settle o]: the observation without the abandoned request: its partial
      read and its written instance are left out.  The response records are
      kept as they are.
    - [HSafeA o]: [HWF o], no conflict of v0.1 on [o] itself, and either
      [HComplete o] or [HComplete (settle o)] for an abandoned exchange.

    What is proved here:

    - [safe_safeA]: every v0.1 Safe is a candidate Safe (the candidate only
      adds Safe verdicts);
    - [viol_not_safeA]: no v0.1 Viol becomes a candidate Safe, because the
      conflict is still checked on [o] itself, not on [settle o].  So every
      HViol witness keeps its verdict, among them
      [XOneH1Ex.h1b_early_inside] (PH-19's shape);
    - [safeA_new]: a candidate Safe that v0.1 does not call Safe is an
      abandoned exchange: it has a partial read keyed [k], the server's
      Aborted, and final responses written and read for [k];
    - [abandoned_server_answered]: so in such an observation the client
      received a final response for the request it was writing, and the
      server says it gave the request up: what the client sent of [k] was
      not taken as another request (the conflict check on [o] says this).

    The regression is on v0.1's own control of an early response (end of
    this file).  The one on IV's execution cannot be in this repository's
    libraries: IV's layering check lets no file outside its library load
    it, and none inside load this file; it is handed to IV.  No axiom. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneDec XOneH1B.
From FvHttp Require XOneH1Ex.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The candidate *)

Definition Abandoned (o : hobs) (k : nat) : Prop :=
  exists pre y p,
    bw (hq o) = pre ++ [y] /\ bkey y = Some k /\
    bp (hq o) = Some p /\ bkey p = Some k /\
    (forall x, In x (br (hq o)) -> bkey x <> Some k) /\
    (forall x, In x pre -> bkey x <> Some k) /\
    lookup (hsq o) k = Some Aborted /\
    (exists z, In z (bw (hr o)) /\ bkey z = Some k /\ hfinal (bval z) = true) /\
    (exists x, In x (br (hr o)) /\ bkey x = Some k /\ hfinal (bval x) = true).

Definition settle (o : hobs) : hobs :=
  HObs (BDir (removelast (bw (hq o))) (br (hq o)) None (bwc (hq o)) (brc (hq o))) (hr o)
       (hcomp o) (hcq o) (hcr o) (hsq o) (hsr o) (hpc o) (hps o) (hclose o).

Definition HCompleteA (o : hobs) : Prop := HComplete o \/ exists k, Abandoned o k /\ HComplete (settle o).

Definition HSafeA (o : hobs) : Prop := HWF o /\ ~ HConflict o /\ HCompleteA o.

(** ** Conservative over v0.1 *)

Theorem safe_safeA o : HSafe o -> HSafeA o.
Proof. intros (W & N & C). exact (conj W (conj N (or_introl C))). Qed.

Theorem viol_not_safeA o : HViol o -> ~ HSafeA o.
Proof. intros (_ & C) (_ & N & _). exact (N C). Qed.

Corollary early_inside_kept : ~ HSafeA (XOneH1Ex.early 5 10).
Proof. apply viol_not_safeA. exact XOneH1Ex.h1b_early_inside. Qed.

Theorem safeA_new o : HSafeA o -> ~ HSafe o -> exists k, Abandoned o k /\ HComplete (settle o).
Proof.
  intros (W & N & [C|A]) S; [exfalso; exact (S (conj W (conj N C)))|exact A].
Qed.

Theorem abandoned_server_answered o k : Abandoned o k ->
  (exists p, bp (hq o) = Some p /\ bkey p = Some k) /\ lookup (hsq o) k = Some Aborted /\
  (exists x, In x (br (hr o)) /\ bkey x = Some k /\ hfinal (bval x) = true) /\
  ~ (exists x, In x (br (hq o)) /\ bkey x = Some k).
Proof.
  intros (pre & y & p & _ & _ & P & Kp & Nr & _ & Ab & _ & R). split; [exists p; auto|]. split; [exact Ab|]. split; [exact R|].
  intros (x & X & K). exact (Nr x X K).
Qed.

(** The partial read is the only thing the candidate forgives: an
    abandoned observation whose settled form is complete has no other
    partial read. *)
Theorem settled_no_partial o : bp (hq (settle o)) = None /\ bp (hr (settle o)) = bp (hr o).
Proof. split; reflexivity. Qed.

Theorem settle_complete_resp o : HComplete (settle o) -> bp (hr o) = None.
Proof. intros (_ & _ & F). exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F))))))). Qed.

(** A decision help for concrete observations. *)
Lemma hcomplete_run o : completeb hfinal hfullb (xone o) = true -> MethFull o -> bp (hq o) = None -> bp (hr o) = None -> HComplete o.
Proof.
  intros C M Pq Pr. destruct (completeb_ok hfull hfinal hfullb hfullb_ok _ C) as (E & F).
  exact (conj E (conj M (hfinished_of o F Pq Pr))).
Qed.

(** ** Regression on v0.1's own control of an early response

    [XOneH1Ex.early 0 10] is v0.1's control "early response: the server
    read the headers only, answered and aborted": Gap ([XOneH1Ex.h1b_early]).
    Under the candidate it is Safe.  The same partial read starting inside
    the request ([XOneH1Ex.early 5 10], PH-19's shape) stays Viol
    ([early_inside_kept]).  With the server's record saying [Going] instead
    of [Aborted] (the connection still open, the body not given up), it
    stays not Safe ([early_going_kept]). *)
Theorem early_safeA : HSafeA (XOneH1Ex.early 0 10) /\ ~ HSafe (XOneH1Ex.early 0 10).
Proof.
  destruct XOneH1Ex.h1b_early as (W & N & C). split; [|intros (_ & _ & C'); exact (C C')].
  split; [exact W|split; [exact N|right; exists 0; split]].
  - exists [], ((0, 30), Some 0, XOneH1Ex.qa), ((0, 10), Some 0, XOneH1Ex.vnone).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    split; [intros x []|split; [intros x []|split; [reflexivity|]]].
    split; exists ((0, 5), Some 0, XOneH1Ex.r200 true); split; [left; reflexivity|split; reflexivity|left; reflexivity|split; reflexivity].
  - apply hcomplete_run; [vm_compute; reflexivity|XOneH1Ex.meth|reflexivity|reflexivity].
Qed.

Definition early_going : hobs :=
  let o := XOneH1Ex.early 0 10 in
  HObs (hq o) (hr o) (hcomp o) (hcq o) (hcr o) [(0, Going)] (hsr o) (hpc o) (hps o) (hclose o).

Theorem early_going_kept : ~ HSafeA early_going.
Proof.
  intros (_ & _ & [(_ & _ & F)|(k & A & _)]).
  - destruct F as (_ & _ & _ & _ & _ & _ & P & _). discriminate P.
  - destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ab & _). destruct k; discriminate Ab.
Qed.
