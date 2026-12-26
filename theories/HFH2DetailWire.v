(** RFC 9113 §§2, 4, 8.8 and RFC 7541. Post-preface witnesses
    at default settings, with distinct directional HPACK histories. *)
From Stdlib Require Import List ZArith NArith.
From FvHttp Require Import Bytes Spec HFUri HFH2Fields HFH2Frames HFH2Message
  HFH2Examples HFH2DetailExamples HFH2Envelope HFHpackTable HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition strict_wire x events u :=
  decoded_wire (HFHpack.decode arbitrary) true 16384%Z HFHpack.initial x events u.

(** Indexed method, scheme and path. The authority is an unindexed
    literal with a static name. *)
Definition request_block := [x82;x87;x01;x01;x61;x84].
Definition req_bytes := [x00;x00;x06;x01;x05;x00;x00;x00;x01] ++ request_block.
Definition rsp_bytes := [x00;x00;x01;x01;x05;x00;x00;x00;x01;x89].
Definition req_events := [(1,Fields (Headers true) get)].
Definition rsp_events := [(1,Fields (Headers true) empty_reply)].
Lemma req_decodes : strict_wire req_bytes req_events HFHpack.initial.
Proof.
  exists [First 1 (Headers true) true request_block]. split.
  - eapply Next with (rest:=[]) (pl:=request_block); [reflexivity|reflexivity|constructor].
  - eapply Consume with (x:=Some (1,Fields (Headers true) get))
         (t':=HFHpack.initial) (w':=None); [vm_compute; reflexivity|constructor].
Qed.
Lemma rsp_decodes : strict_wire rsp_bytes rsp_events HFHpack.initial.
Proof.
  exists [First 1 (Headers true) true [x89]]. split.
  - eapply Next with (rest:=[]) (pl:=[x89]); [reflexivity|reflexivity|constructor].
  - eapply Consume with (x:=Some (1,Fields (Headers true) empty_reply))
         (t':=HFHpack.initial) (w':=None); [vm_compute; reflexivity|constructor].
Qed.
Theorem request_and_response : exists out back,
  strict_wire req_bytes out HFHpack.initial /\ strict_wire rsp_bytes back HFHpack.initial /\
  exchange base [] 1 (B "GET") 204 get empty_reply out back.
Proof. exists req_events,rsp_events. exact (conj req_decodes (conj rsp_decodes simple_exchange)). Qed.

(** Every successful decoder update keeps the table within its bound,
    including updates on streams whose fields the application ignores. *)
Theorem decode_space p c b c' fs :
  fits (current c) -> HFHpack.decode p c b = Some (c',fs) -> fits (current c').
Proof.
  unfold HFHpack.decode. destruct (HFHpack.receive p c b) as [r|] eqn:E; [|discriminate].
  intros F H. inversion H; subst. eapply received_fits; eauto.
Qed.
Theorem bad_index :
  block (HFHpack.decode arbitrary) HFHpack.initial 1 (Headers true) true [x80] =
    ConnectionError CompressionError.
Proof. apply connection_fault. vm_compute. reflexivity. Qed.
