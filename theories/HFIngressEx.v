(** A persistent input split and coalesced across two message boundaries. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Grammar Spec H1Ser HFSeq HFPersist HFH1Detail HFH1DetailEx
  HFIngress HFIngressRun.
Import ListNotations.

Definition identity (_ : list field) (raw data : bytes) := raw = data.
Definition plain (_ : request) (_ : handling) := True.
Definition never (_ : request) := False.
Definition no_switch (_ : request) (_ : handling) := False.
Definition runs := reachable identity plain false never no_switch.
Definition item := (q,Accepted []).
Definition text := ser q.
Definition once := State (text ++ text) [item] text Open.

Example one_arrival : runs once.
Proof.
  eapply Advance.
  - eapply Advance; [apply Begin|exact (Feed _ _ _ _ _ [] [] [] (text ++ text))].
  - refine (Commit _ _ _ _ _ _ _ _ strict q text false (Accepted []) Open _ _ _ _).
    + reflexivity.
    + exact (proj2 self_delimited text).
    + split; [reflexivity|intros; reflexivity].
    + split; [split; [reflexivity|apply persists_iff; vm_compute; auto]|exact I].
Qed.

Example two_arrivals : runs once.
Proof.
  eapply Advance.
  - eapply Advance.
    + eapply Advance; [apply Begin|exact (Feed _ _ _ _ _ [] [] [] text)].
    + refine (Commit _ _ _ _ _ _ _ _ strict q [] false (Accepted []) Open _ _ _ _).
      * reflexivity.
      * exact parsed_request.
      * split; [reflexivity|intros; reflexivity].
      * split; [split; [reflexivity|apply persists_iff; vm_compute; auto]|exact I].
  - exact (Feed _ _ _ _ _ (text) [item] [] text).
Qed.
Example both_messages : runs (State (text ++ text) [item;item] [] Ended).
Proof.
  eapply Advance; [exact two_arrivals|].
  apply (Commit _ _ _ _ _ _ [item] text strict q [] false (Accepted []) Ended).
  - reflexivity.
  - exact parsed_request.
  - split; [reflexivity|intros; reflexivity].
  - exact I.
Qed.
