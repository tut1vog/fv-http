(** Role-specific end conditions layered on the selected incoming
    head and the framing case it actually chooses. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response RRole HFContext HFOctets
  HFGiven HFSend HFH1Detail HFH1CoverageTransfer HFServerRead HFClientRead
  HFClientConn HFIngress HFIngressRun HFIngressDecisionRun HFIngressResponse.
Import ListNotations.

Inductive ending_reason := PeerEnd | Lost | TimedOut.
Definition ending_of reason :=
  match reason with PeerEnd => EFin | Lost | TimedOut => ELost end.
Definition too_short k fs (data : bytes) :=
  k = KCount /\ exists n, Announces fs n /\ length data < n.

Theorem missing_octets p k fs data b tr rest :
  too_short k fs data -> ~ ReadsAs p k fs data b tr rest.
Proof.
  intros [-> [n [A L]]] [E [_ [N D]]].
  pose proof (announces_one fs _ (length b) A
    (conj N (conj (proj1 (proj2 A)) D))) as Q.
  subst data. rewrite length_app in L. lia.
Qed.

Theorem request_short p minor fs data b tr rest forced :
  too_short (request_kind fs) fs data ->
  ~ Body p minor fs data b tr rest forced.
Proof. intros S B. eapply missing_octets; [exact S|exact (method_independent _ _ _ _ _ _ _ _ B)]. Qed.
Theorem response_short p eof m st minor fs data b tr rest c :
  too_short (rsp_kind m st fs) fs data ->
  ~ RBody p eof m st minor fs data b tr rest c.
Proof. intros S B. eapply missing_octets; [exact S|exact (proj1 (rsp_kind_reads _ _ _ _ _ _ _ _ _ _ _ B))]. Qed.

(** A failed decode is separate from a temporary shortage of input.
    The transfer decoder provides the failure fact. *)
Inductive partial (p : Profile) (k : kind) fs data : Prop :=
| Short (reason : ending_reason) : too_short k fs data -> partial p k fs data
| BrokenChunks : k = KChunks ->
    (forall more b tr rest, ~ Chunked p (data ++ more) b tr rest) ->
    partial p k fs data
| CutChunks (reason : ending_reason) : k = KChunks ->
    (forall b tr rest, ~ Chunked p data b tr rest) -> partial p k fs data.

Theorem unfinished p k fs data b tr rest :
  partial p k fs data -> ~ ReadsAs p k fs data b tr rest.
Proof.
  intros I. inversion I; subst.
  - now apply missing_octets.
  - specialize (H0 [] b tr rest). now rewrite app_nil_r in H0.
  - apply H0.
Qed.

Definition interrupted p k fs data reason :=
  match k with
  | KClosing => ending_of reason = ELost
  | _ => partial p k fs data end.
Definition record_end p k fs data reason actions :=
  interrupted p k fs data reason ->
  In MarkIncomplete actions /\ (k = KCount -> In ClosePeer actions).

Theorem short_actions p k fs data reason actions n :
  k = KCount -> Announces fs n -> length data < n ->
  record_end p k fs data reason actions ->
  In MarkIncomplete actions /\ In ClosePeer actions.
Proof.
  intros -> A L R. destruct (R (Short _ _ _ _ reason (conj eq_refl (ex_intro _ n (conj A L))))) as [M C].
  auto.
Qed.

Definition recorded m x st minor rs fs data reason actions :=
  RHead rlenient x (1,minor) st rs fs data /\
  record_end (rp_base rlenient) (rsp_kind m st fs) fs data reason actions.

Theorem chunk_error m x st minor rs fs data reason actions :
  recorded m x st minor rs fs data reason actions ->
  rsp_kind m st fs = KChunks ->
  (forall b tr rest, ~ Chunked (rp_base rlenient) data b tr rest) ->
  In MarkIncomplete actions.
Proof.
  intros [_ R] E N. rewrite E in R.
  exact (proj1 (R (CutChunks _ _ _ _ reason eq_refl N))).
Qed.

Theorem by_close_complete ro m x r :
  ByClose rlenient m x r ->
  ClientSays ro EFin m x (CRead r [] CClose).
Proof.
  intros (minor & st & rs & fs & h & H & _ & _ & E & T & N & B).
  apply CS_read. rewrite E at 1.
  econstructor; [exact H|reflexivity| |].
  - destruct B as [A|[A D]]; [apply RB_te_close|apply RB_eof]; auto.
  - reflexivity.
Qed.

(** Faulty framing must affect the post-processing phase even in
    cases where the body length is independent of these fields. *)
Definition old_transfer version fs :=
  version = (1,0) /\ field_values s_transfer_encoding fs <> [].
Definition after_request q marked phase :=
  old_transfer (req_version q) (req_fields q) -> marked = true /\ phase = Ended.
Definition after_response r marked mode :=
  old_transfer (rsp_version r) (rsp_fields r) -> marked = true /\ mode = MClosed.

Theorem client_fault r marked mode :
  old_transfer (rsp_version r) (rsp_fields r) ->
  after_response r marked mode -> Faulty10 marked (match mode with MClosed => true | _ => false end).
Proof. intros O P. destruct (P O) as [-> ->]. split; reflexivity. Qed.
Theorem server_fault q marked mode :
  old_transfer (req_version q) (req_fields q) ->
  after_request q marked mode -> Faulty10 marked (match mode with Ended => true | _ => false end).
Proof. intros O P. destruct (P O) as [-> ->]. split; reflexivity. Qed.

Theorem no_reuse px x q rest close :
  FramedRequest lenient_req x q rest close ->
  old_transfer (req_version q) (req_fields q) ->
  ~ HFSeq.MayGoOn px q close.
Proof.
  intros R [V T]. eapply forced_stop; [exact R|].
  split; [exact T|right; rewrite V; reflexivity].
Qed.

Theorem stop_reading c s r marked :
  old_transfer (rsp_version r) (rsp_fields r) ->
  after_response r marked (c_mode s) ->
  forall t, KRun c s t -> c_got t = c_got s /\ c_sent t = c_sent s.
Proof.
  intros O P t R. destruct (closed_ends _ _ _ (proj2 (P O)) R) as [G [_ [S _]]]. auto.
Qed.

From FvHttp Require Import HFUri.
From Stdlib Require String.
Import String.StringSyntax.

Definition legacy := mkResponse (1,0) 204 [] [(s_transfer_encoding,s_chunked)] [] [].
Example empty_but_faulty :
  rsp_kind (B "GET") 204 (rsp_fields legacy) = KEmpty /\
  ~ after_response legacy true MSend /\ after_response legacy true MClosed.
Proof.
  split; [reflexivity|]. split; [|intros _; auto].
  intros A. destruct (A ltac:(split; [reflexivity|discriminate])). discriminate.
Qed.

Example timed_short p actions :
  record_end p KCount [(s_content_length,B "2")] (B "a") TimedOut actions ->
  In MarkIncomplete actions /\ In ClosePeer actions.
Proof.
  intros R. eapply short_actions with (n:=2); [reflexivity| | |exact R].
  - split; [discriminate|]. split; constructor; [apply Abnf.matchb_spec|constructor| |constructor]; reflexivity.
  - cbn. lia.
Qed.
