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

(** ** V-C7 (O-RT-5): a request sent whole that the reader never consumed

    v0.1 asks, of a request written and never read, that its writer abort
    it ([HFinished]: [lookup (cq e) k = Some Aborted]) or the connection's
    408 resolve it.  A writer that sent the request whole cannot know
    whether the reader consumed it (RT PR #853, [RTAbortEx.gateway_cannot_say]),
    so it cannot give that record.  The reader can: its read record is
    complete and has no read of [k], and it says that it will read no
    more.  v0.1 has no place for that: the reader's state list may name
    only exchanges it read ([StWF (sq o) (rkeys ...)]).

    The candidate gives the reader that place: [u], the exchanges the
    reader declares never consumed, with the connection over.  [Unconsumed]
    is what such a declaration must agree with: the reader's read record is
    complete, and has neither a whole nor a partial read of [k].  A
    declaration cannot hide a read that happened.  The conflict is still
    judged by v0.1 on the observation itself, and the writer's records are
    taken as they are: the writer is not asked to change them.

    - [safeU_nil]: with no declaration, the candidate is exactly v0.1's Safe
      (only the writer's evidence: Gap stays Gap);
    - [viol_not_safeU]: no Viol becomes Safe;
    - [sent_unread_safeU]: the shape of [RTAbortEx.closed_untaken_gap] on one
      HTTP/1.1 hop, the request sent whole and never read, the connection
      over: Gap for v0.1, Safe with the reader's declaration;
    - [read_not_unconsumed]: the same with the request read by the reader:
      the declaration is refused. *)

Definition TakenQU (u : list nat) (o : hobs) : Prop :=
  let d := xdir (hq o) in
  forall y, In y (w d) -> (exists x, In x (r d) /\ rs x = Some (wi y)) \/
    (exists k, wk y = Some k /\ (lookup (hcq o) k = Some Aborted \/ lookup (hsq o) k = Some Aborted \/ Res408 o k \/ In k u)).

Definition HFinishedU (u : list nat) (o : hobs) : Prop :=
  let e := xone o in let ks := wkeys (rqs e) in let rd := rkeys (rqs e) in
  Closed (cq e) ks /\ Closed (cr e) ks /\
  (forall k, In k ks -> (In k rd /\ Closed (sq e) [k] /\ Closed (sr e) [k]) \/ (~ In k rd /\ (lookup (cq e) k = Some Aborted \/ Res408 o k \/ In k u))) /\
  TakenQU u o /\ TakenR o /\
  (forall k, lookup (cr e) k = Some Ended -> exists x, In x (r (rsp e)) /\ rk x = Some k /\ hfinal (rv x) = true) /\
  bp (hq o) = None /\ bp (hr o) = None.

Definition Unconsumed (o : hobs) (u : list nat) : Prop :=
  forall k, In k u -> brc (hq o) = true /\ ~ In k (rkeys (rqs (xone o))).

Definition HSafeU (u : list nat) (o : hobs) : Prop :=
  HWF o /\ ~ HConflict o /\ Unconsumed o u /\ Evidence hfull (xone o) /\ MethFull o /\ HFinishedU u o.

Theorem safeU_nil o : HSafeU [] o <-> HSafe o.
Proof.
  split.
  - intros (W & N & _ & E & M & (A & B & C & D & T & F & P & Q)). split; [exact W|split; [exact N|]]. split; [exact E|split; [exact M|]].
    refine (conj A (conj B (conj _ (conj _ (conj T (conj F (conj P Q))))))).
    + intros k K. destruct (C k K) as [X|(X & [Y|[Y|[]]])]; [left; exact X|right; split; [exact X|left; exact Y]|right; split; [exact X|right; exact Y]].
    + intros y Y. destruct (D y Y) as [X|(k & K & [Z|[Z|[Z|[]]]])]; [left; exact X|right; exists k; auto|right; exists k; auto|right; exists k; auto].
  - intros (W & N & E & M & (A & B & C & D & T & F & P & Q)). split; [exact W|split; [exact N|split; [intros k []|]]]. split; [exact E|split; [exact M|]].
    refine (conj A (conj B (conj _ (conj _ (conj T (conj F (conj P Q))))))).
    + intros k K. destruct (C k K) as [X|(X & [Y|Y])]; [left; exact X|right; split; [exact X|left; exact Y]|right; split; [exact X|right; left; exact Y]].
    + intros y Y. destruct (D y Y) as [X|(k & K & [Z|[Z|Z]])]; [left; exact X|right; exists k; auto|right; exists k; auto|right; exists k; auto].
Qed.

Theorem viol_not_safeU u o : HViol o -> ~ HSafeU u o.
Proof. intros (_ & C) (_ & N & _). exact (N C). Qed.

(** One HTTP/1.1 hop: request 0 written whole ([Ended] at the writer), no
    read of it at the reader, no response, the writer's exchange over
    without a response ([Aborted] on its response side). *)
Definition sent_unread : hobs :=
  HObs (BDir [((0, 10), Some 0, XOneH1Ex.qa)] [] None true true) (BDir [] [] None true true)
       [] [(0, Ended)] [(0, Aborted)] [] [] External External false.

Theorem sent_unread_safeU : HGap sent_unread /\ ~ HSafeU [] sent_unread /\ HSafeU [0] sent_unread.
Proof.
  assert (W : HWF sent_unread) by XOneH1Ex.hwf.
  assert (N : ~ HConflict sent_unread) by (intros (C & _); revert C; XOneH1Ex.noconf0).
  assert (G : ~ HComplete sent_unread).
  { intros (_ & _ & (_ & _ & C & _)). destruct (C 0 (or_introl eq_refl)) as [(X & _)|(_ & [Y|Y])]; [exact X|discriminate Y|].
    destruct Y as (pre & z & _ & _ & E & _). destruct pre as [|? []]; discriminate E. }
  split; [exact (conj W (conj N G))|split; [rewrite safeU_nil; intros (_ & _ & C); exact (G C)|]].
  split; [exact W|split; [exact N|split; [intros k [<-|[]]; split; [reflexivity|intros []]|]]].
  assert (E : Evidence hfull (xone sent_unread)) by (apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity).
  split; [exact E|split; [XOneH1Ex.meth|]].
  split; [intros k [<-|[]]; eexists; split; reflexivity|split; [intros k [<-|[]]; eexists; split; reflexivity|]].
  split; [intros k [<-|[]]; right; split; [intros []|right; right; left; reflexivity]|].
  split; [intros y [<-|[]]; right; exists 0; split; [reflexivity|right; right; right; left; reflexivity]|].
  split; [intros y Y; vm_compute in Y; destruct Y|split; [intros [|k] L; vm_compute in L; discriminate L|split; reflexivity]].
Qed.

Definition sent_read : hobs :=
  HObs (BDir [((0, 10), Some 0, XOneH1Ex.qa)] [((0, 10), Some 0, XOneH1Ex.qa)] None true true) (BDir [] [] None true true)
       [] [(0, Ended)] [(0, Aborted)] [(0, Ended)] [(0, Aborted)] External External false.

Theorem read_not_unconsumed : ~ Unconsumed sent_read [0] /\ forall o, ~ Unconsumed o [0] -> ~ HSafeU [0] o.
Proof.
  split; [intros U; destruct (U 0 (or_introl eq_refl)) as (_ & N); apply N; left; reflexivity|].
  intros o U (_ & _ & U' & _). exact (U U').
Qed.
