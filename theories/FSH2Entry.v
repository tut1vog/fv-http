(** * FS-II-C, FS-F10: HTTP/2 conformance with the rules on messages

    [FSH2Conf.Conf] has frames, field blocks, streams, flow control and
    SETTINGS.  What a message must be is apart from it
    ([FSH2Msg.Asks], [Answers]), so [FSH2Use.Conf21] has runs in which a
    message is ill formed ([FSH2Resp.fine_but_ill]).  [MessageConf21] is
    [Conf21] with both, for SK to start from.  [c] is HF's parameter for
    the checks on fields.

    - [msg_proper]: it has fewer runs than [Conf21];
    - [msg_there]: at every level and under every reading it has a run
      with two requests, their answers, right sources and right uses;
    - [msg_verdict]: with it, a desync is [Astray] and nothing else;
    - [msg_source], [msg_use]: it has a run with a desync by the source
      alone, and one by the use alone.  So no rule on messages gives
      [TRMade2.Own_source] or [By_filing];
    - [msg_answers]: every response that is finished answers, by its
      method, the request on its stream;
    - [msg_mono], [msg_all_formal]: as [FSH2Use.within21_mono] and
      [all_formal21];
    - [msg_ends]: each end may be shown to conform by itself.

    [LShould] adds one duty to [LMust], GOAWAY before a close (RFC 9113
    §6.8).  It is not all that HTTP/2 has a SHOULD for, and [Asks] and
    [Answers] are the same at both levels.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp.
From FvHttp Require HFH2Fields HFH2Message HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation base := HFH2Fields.base.

Definition MessageConf21 (c : HFH2Fields.policy) v r pol limit (rt : list rev2) : Prop := Conf21 v r pol limit rt /\ Asks c (conn rt) /\ Answers c (conn rt).
Theorem msg_verdict c v r pol limit rt : MessageConf21 c v r pol limit rt -> (Desync_plus rt <-> Astray rt).
Proof. intros (C & _). exact (conf21_verdict _ _ _ _ _ C). Qed.
Theorem msg_answers c v r pol limit rt i : MessageConf21 c v r pol limit rt -> finished (said_on Server i (conn rt)) = true ->
  exists m, method_of (said_on Client i (conn rt)) = Some m /\ (m <> s_CONNECT -> exists st fs, HFH2Message.response c m st fs (said_on Server i (conn rt))).
Proof. intros ((_ & C) & A & S) F. exact (answers_right _ _ _ _ _ _ _ _ C A S F). Qed.

(** ** Runs *)
Lemma msg_on rt v r : goes_r rt = true -> conn rt = pair_c -> MessageConf21 base v r lims tops rt.
Proof. intros G E. split; [split; [exact (goes_run _ G)|rewrite E; apply crossing_conf]|]. rewrite E. split; [exact asks_pair|exact answers_pair]. Qed.
Theorem msg_there v r : exists rt, MessageConf21 base v r lims tops rt /\ Grounded2 rt /\ By_filing rt /\ Own_source rt /\ (exists p n, Takes rt p n) /\ ~ Desync_plus rt.
Proof.
  exists right_. assert (C : MessageConf21 base v r lims tops right_) by (apply msg_on; vm_compute; reflexivity).
  assert (G : Grounded2 right_) by (apply grounded_ok; vm_compute; reflexivity). assert (F : By_filing right_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source right_) by (apply ownb_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [exact G|]. split; [exact F|]. split; [exact O|]. split; [exists 24, 3; vm_compute; tauto|]. exact (given21 v r _ _ _ (proj1 C) (conj G (conj O F))).
Qed.
Theorem msg_source v r : exists rt, MessageConf21 base v r lims tops rt /\ Grounded2 rt /\ By_filing rt /\ ~ Own_source rt /\ Desync_plus rt.
Proof.
  exists wrong_source. assert (C : MessageConf21 base v r lims tops wrong_source) by (apply msg_on; vm_compute; reflexivity).
  assert (G : Grounded2 wrong_source) by (apply grounded_ok; vm_compute; reflexivity). assert (F : By_filing wrong_source) by (apply filedb_ok; vm_compute; reflexivity).
  assert (D : Desync_plus wrong_source) by (rewrite (msg_verdict _ _ _ _ _ _ C); apply (astray_at _ 24 3 3); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [exact C|]. split; [exact G|]. split; [exact F|]. split; [|exact D]. intros O. exact (given21 v r _ _ _ (proj1 C) (conj G (conj O F)) D).
Qed.
Theorem msg_use v r : exists rt, MessageConf21 base v r lims tops rt /\ Grounded2 rt /\ Own_source rt /\ ~ By_filing rt /\ Desync_plus rt.
Proof.
  exists wrong_use. assert (C : MessageConf21 base v r lims tops wrong_use) by (apply msg_on; vm_compute; reflexivity).
  assert (G : Grounded2 wrong_use) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_source wrong_use) by (apply ownb_ok; vm_compute; reflexivity).
  assert (D : Desync_plus wrong_use) by (rewrite (msg_verdict _ _ _ _ _ _ C); apply (astray_at _ 24 1 3); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [exact C|]. split; [exact G|]. split; [exact O|]. split; [|exact D]. intros F. exact (given21 v r _ _ _ (proj1 C) (conj G (conj O F)) D).
Qed.
Theorem msg_proper v r : (forall c pol limit rt, MessageConf21 c v r pol limit rt -> Conf21 v r pol limit rt) /\ exists rt, Conf21 v r lims tops rt /\ forall c, ~ MessageConf21 c v r lims tops rt.
Proof. split; [intros c pol limit rt (C & _); exact C|]. destruct (fine_but_ill v r) as (rt & C & _ & _ & _ & _ & _ & N). exists rt. split; [exact C|]. intros c (_ & _ & A). exact (N c A). Qed.

(** ** For SK, and for DELTA *)
Definition MsgWithin21 c v r (P : list rev2 -> Prop) : Prop := forall pol limit rt, MessageConf21 c v r pol limit rt -> P rt.
Theorem msg_mono c v r v' r' P : conf_le v r v' r' -> MsgWithin21 c v' r' P -> MsgWithin21 c v r P.
Proof. intros L W pol limit rt ((R & C) & M). exact (W pol limit rt (conj (conj R (conf_mono _ _ _ _ _ _ _ L C)) M)). Qed.
Theorem msg_all_formal c v P : (forall r, Formals r -> MsgWithin21 c v r P) <-> MsgWithin21 c v widest P.
Proof. split; [intros H; exact (H _ widest_formal)|intros W r _; exact (msg_mono _ _ _ _ _ _ (below_widest _ _) W)]. Qed.
Theorem within_msg c v r P : Within21 v r P -> MsgWithin21 c v r P.
Proof. intros W pol limit rt (C & _). exact (W _ _ _ C). Qed.
Theorem msg_ends c v r pol limit rt s : RRun rt s ->
  EndConf (v Client) (r Client) (pol Client) (limit Client) Client (FSH2Local.own Client (conn rt)) -> Asks c (FSH2Local.own Client (conn rt)) ->
  EndConf (v Server) (r Server) (pol Server) (limit Server) Server (FSH2Local.own Server (conn rt)) -> Answers c (FSH2Local.own Server (conn rt)) -> MessageConf21 c v r pol limit rt.
Proof.
  intros R Ec A Es B. split; [split; [now exists s|exact (ends_fit _ _ _ _ _ _ (rrun_i _ _ R) Ec Es)]|]. split; [now apply asks_own|now apply answers_own].
Qed.
