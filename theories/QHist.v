(** * SD-II-Q-I: non-emptiness of the request event predicates on DCore v0.3

    The historical units of SD-II-Q-I reuse the frozen theorems
    [RCB.ph01_03] ([SLHist.StartInside]) and [RCB.boundary_03]
    ([SNSource.Straddles]).  This file adds no definition: it shows that
    each predicate, together with the span evidence [RCCore.SpansOK] it is
    read against, has a member, so the correspondence is not vacuous.  The
    normal control is [RCB.req_aligned]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RCCore.
From FvHttp Require SOEvent SLHist SNSource SMCore H1Joint RCReg RCB.
Import ListNotations.

(** [StartInside] with span evidence: the server's second message starts
    inside the client's first (the shape of PH-01, PH-03, PH-05, PH-07,
    PH-18, PH-19). *)
Theorem start_inside_inhabited : exists o w, SpansOK o w /\ SLHist.StartInside w (SOEvent.msgs (o_ls o)).
Proof.
  exists (RCB.oreq [(0, 1); (1, 4)]), RCB.w24. split; [apply RCB.oreq_ok|]. exists 1, 0. vm_compute. lia.
Qed.

(** [Straddles] with span evidence: one server message runs from the
    client's first message into its second (the shape of PH-06). *)
Theorem straddles_inhabited : exists o w, SpansOK o w /\ SNSource.Straddles w (SOEvent.msgs (o_ls o)).
Proof.
  exists (RCB.oreq [(0, 3)]), RCB.w24. split; [apply RCB.oreq_ok|]. exists 0, 1. vm_compute. lia.
Qed.

(** The [Straddles] member is a violation of DCore v0.3 through
    [RCB.boundary_03], and it is judged on the request clause. *)
Theorem req_straddles : OViol RCReg.cx0 t0 (RCB.oreq [(0, 3)]) /\ ReqJudged (RCB.oreq [(0, 3)]).
Proof.
  split; [|apply RCB.oreq_judged].
  apply (RCB.boundary_03 RCReg.cx0 t0 (RCB.oreq [(0, 3)]) RCB.w24 (RCB.oreq_ok _)).
  - intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia.
  - intros [|[|j]] L; cbn in *; lia.
  - right. exists 0, 1. vm_compute. lia.
Qed.
