(** Reachability and cross-layer regression cases. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Examples
  HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2StateErrors HFH2StateEx
  HFH2EnvelopeSignals HFH2Audit HFH2AuditSession.
Import ListNotations String.StringSyntax.

(** [first] and [zero_reservation] reach this reserved stream. The
    stored destination alone loses its intermediate half-closed state. *)
Example instant_close :
  endpoint_step Client zero reserved Remote 2 (Headers true) (write reserved 2 Closed) /\
  (forall n, ~ checked Client zero reserved Remote 2 (Headers true) n) /\
  opening_error Client zero reserved 2 true (Stream,ProtocolError) /\
  opening_error Client zero reserved 2 true (Stream,Refused).
Proof.
  split.
  - apply (Take _ _ _ _ _ _ Closed); [reflexivity| |].
    + split; [unfold in_range; lia|discriminate].
    + intros [_ E]. discriminate.
  - apply immediate_push_limit; [reflexivity|unfold in_range; lia|reflexivity|].
    apply zero_exhausted. reflexivity.
Qed.

Definition one := Values 4096 1 (Some 1%Z) 65535 16384 None.
Example slot_available :
  checked Client one reserved Remote 2 (Headers true) (write reserved 2 Closed).
Proof.
  split.
  - apply (Take _ _ _ _ _ _ Closed); [reflexivity| |].
    + split; [unfold in_range; lia|discriminate].
    + intros [_ E]. discriminate.
  - intros t H. inversion H; subst. intros _. reflexivity.
Qed.

Definition normal := Limits defaults defaults.
Definition cut := Notice 3 0 [].
Definition outbound := Frame Local 3 (Fields (HFH2Frames.Headers true) get).
Definition finish := Frame Remote 3 (Payload true (B "hi") 2).
Definition incoming := Frame Remote 3 (Fields (HFH2Frames.Headers false) ok).
Definition ending := Snap (write (write req 3 HalfLocal) 3 Closed) (Some cut) [].

Lemma sent : move normal start outbound (Snap req None []).
Proof.
  apply (Ordinary normal start Local 3 (Fields (HFH2Frames.Headers true) get) (Headers true) req); [reflexivity|reflexivity|].
  exact first.
Qed.

Example finish_existing :
  session_exchange normal base [] 3 (B "GET") 200 get ok
    [outbound; Drain cut; incoming; finish] ending.
Proof.
  exists start. split; [constructor|].
  split; [reflexivity|]. split; [exists true,[Drain cut; incoming; finish]; reflexivity|].
  split.
  - eapply Next; [exact sent|].
    eapply Next; [apply Shutdown; cbn [received cut last limit_of]; lia|].
    eapply Next.
    + apply (Ordinary normal _ Remote 3 (Fields (HFH2Frames.Headers false) ok) (Headers false) (write req 3 HalfLocal)); [reflexivity|discriminate|].
      split.
      * apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |].
        -- split; [unfold in_range; lia|discriminate].
        -- intros _. exact I.
      * intros t H _. exact I.
    + eapply Next.
      * apply (Ordinary normal _ Remote 3 (Payload true (B "hi") 2) (Data true) (write (write req 3 HalfLocal) 3 Closed));
          [reflexivity|discriminate|].
        split; [|exact I]. apply (Take _ _ _ _ _ _ Closed); [reflexivity| |].
        -- split; [unfold in_range; lia|discriminate].
        -- intros _. exact I.
      * constructor.
  - split; [reflexivity|]. split; [cbn [ending received limit_of cut last]; lia|].
    split; [split; [intros H; contradiction|discriminate]|].
    split; [exact complete_get|]. split; [exact valid_ok|]. split; [lia|].
    split; [reflexivity|]. exists [],false,[Chunk true (B "hi")].
    split; [reflexivity|]. split; [constructor|]. split; [constructor|].
    split; [unfold trailer_free; lia|].
    change (check_length ok [Chunk true (B "hi")]).
    intros n [_ [_ F]]. inversion F; subst. reflexivity.
Qed.

Definition cancelled := Snap done None [3].
Lemma cancelled_request : run normal start [outbound; Control Local 3 Reset] cancelled.
Proof.
  eapply Next; [exact sent|]. eapply Next.
  - apply (Manage normal _ Local 3 Reset done); [auto|]. split; [|exact I].
    apply (Take _ _ _ _ _ _ Closed); [reflexivity| |].
    + split; [unfold in_range; lia|discriminate].
    + intros _. exact I.
  - constructor.
Qed.

Example crossed_data a :
  move normal cancelled (InFlight 3 (Payload true (B "hi") 2) a) cancelled
    <-> charged a 2.
Proof.
  split.
  - intros M. exact (proj2 (retained_effects _ _ _ _ _ _ M)).
  - intros C. apply (DiscardLate normal cancelled 3 (Payload true (B "hi") 2) a done);
      [left; reflexivity|reflexivity|exact C|reflexivity].
Qed.

(** The content-only projection needs an independent stream lifecycle.
    The exact same messages on stream 2 pass that projection alone. *)
Example isolated_even :
  exchange base [] 2 (B "GET") 200 get ok
    [(2,Fields (HFH2Frames.Headers true) get)]
    [(2,Fields (HFH2Frames.Headers false) ok); (2,Payload true (B "hi") 2)] /\
  (forall l prefix os t,
    ~ session_exchange l base prefix 2 (B "GET") 200 get ok os t).
Proof.
  split.
  - destruct finish_existing as [s [_ [_ [_ [_ [_ [_ [_ [Q R]]]]]]]]].
    split; [split; [intros H; contradiction|discriminate]|]. split; assumption.
  - intros l prefix os t H. pose proof (client_only _ _ _ _ _ _ _ _ _ _ H) as O.
    apply Nat.odd_spec in O. discriminate.
Qed.
