(** The two-message early-final path: the first response was sent
    before its content arrived. Replay consumes that content before
    delivering the second message. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Grammar Spec HFServerConn HFExpectEx HFExpectConn
  HFExpectConnEx HFIngress HFIngressRun HFIngressJoint.
Import ListNotations.

Definition plain (fs : list field) (raw data : bytes) :=
  field_values s_transfer_encoding fs = [] /\ raw = data.
Definition still_http (q : request) (_ : handling) := q = q_e.
Definition no_refusal (_ : request) := False.
Definition pair := [(q_e, Accepted bd); (q_n, Accepted [])].

Example after_early_reply :
  recorded plain still_http no_refusal oe f9 pair.
Proof.
  eapply server.
  - apply (spath_srun _ _ _ (epath_spath _ _ _ _ (proj1 early_final_read))).
  - change (accepted plain still_http [HFSeq.Took q_e; HFSeq.Took q_n] pair).
    constructor.
    + intros M. discriminate.
    + split; [split; reflexivity|discriminate].
    + intros _. reflexivity.
    + constructor.
      * intros M. discriminate.
      * split; [split; reflexivity|discriminate].
      * contradiction.
      * constructor.
Qed.

Theorem drained_before_next established by_head :
  exists m, m <> Tunnel /\
    trace plain still_http false no_refusal established (k_lim oe) (k_lv oe) by_head
      fresh [HFIngressDecisionRun.BytesIn (s_all f9);
             HFIngressDecisionRun.Process q_e (Accepted bd);
             HFIngressDecisionRun.Process q_n (Accepted [])]
      (State (s_all f9) pair [] m) /\
    reachable plain still_http false no_refusal established (State (s_all f9) pair [] m).
Proof.
  exact (replay _ _ _ _ established (k_lim oe) (k_lv oe) by_head _ _ _ after_early_reply).
Qed.
