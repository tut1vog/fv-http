(** A complete finite witness at the HTTP/2 boundary for a single
    GET/204 exchange after empty initial settings in both directions.
    This schedule is one permitted ordering, not a synchronization rule. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2ControlSettings
  HFH2ControlSync HFH2State HFH2Fields HFH2Message HFH2Examples
  HFH2DetailExamples HFH2DetailWire HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition starting := publish HFH2ControlSync.fresh defaults.
Definition received_first := adopt starting HFH2ControlSettings.initial.
Definition ready := confirm received_first defaults [].
Definition one_side who wire application :=
  exists rest,
  progress who HFH2ControlSync.fresh (Advertise []) [Settings []] starting /\
  consume who starting 16384%Z false wire rest [Ack] received_first /\
  consume who received_first 16384%Z false rest application [] ready.
Definition open_wire sender app := prefix sender ++ empty_settings ++ ack_frame ++ app.
Lemma opened who app : one_side who (open_wire (other who) app) app.
Proof.
  exists (ack_frame ++ app). split.
  - apply (Outgoing who HFH2ControlSync.fresh [] HFH2ControlSettings.initial). reflexivity.
  - split.
    + exists (Settings []). split.
      * destruct who; reflexivity.
      * apply (Adopt who starting [] HFH2ControlSettings.initial). reflexivity.
    + exists Ack. split; [reflexivity|]. apply (Confirm who received_first defaults []); reflexivity.
Qed.
Lemma settings_settled :
  started ready = true /\ received ready = true /\
  awaiting ready = [] /\ confirmed ready = defaults.
Proof. repeat split; reflexivity. Qed.

Definition client_side := write blank 1 HalfLocal.
Definition finished := write client_side 1 Closed.
Lemma sent_headers :
  transition Client defaults blank Local 1 (Headers true) client_side.
Proof.
  split; [|intros intermediate ht _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |].
  - split; [unfold in_range; lia|]. intros _.
    split; [split; [unfold in_range; lia|reflexivity]|]. intros j I. contradiction.
  - intros _. exact I.
Qed.
Lemma final_headers :
  transition Client defaults client_side Remote 1 (Headers true) finished.
Proof.
  split; [|intros intermediate ht _; exact I].
  apply (Take _ _ _ _ _ _ Closed); [reflexivity| |].
  - split; [unfold in_range; lia|discriminate].
  - intros _. exact I.
Qed.
Lemma stream_done : history Client blank finished /\ view finished 1 = Closed.
Proof.
  split; [|reflexivity].
  eapply Go; [eapply Go; [constructor|exact sent_headers]|exact final_headers].
Qed.

Definition scenario outbound inbound :=
  exists req rsp out back,
  one_side Server outbound req /\ one_side Client inbound rsp /\
  strict_wire req out HFHpack.initial /\ strict_wire rsp back HFHpack.initial /\
  exchange base [] 1 (B "GET") 204 get empty_reply out back /\
  history Client blank finished /\ view finished 1 = Closed.
Theorem from_preface :
  scenario (open_wire Client req_bytes) (open_wire Server rsp_bytes).
Proof.
  exists req_bytes,rsp_bytes,req_events,rsp_events.
  split; [exact (opened Server req_bytes)|].
  split; [exact (opened Client rsp_bytes)|].
  exact (conj req_decodes (conj rsp_decodes (conj simple_exchange stream_done))).
Qed.
