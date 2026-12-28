(** * HS-VI-B, second group, addendum: the request instance under a
      legal interleaving of frames

    This round was done before the review of HS639 to HS642 arrived.
    The table then numbered it HS643; the adjusted table gives HS643 to
    F286 to F288 (the frozen domain, the order-keeping projection and
    the independent coverage check), which are fixed in the earlier
    pull requests.  The two are independent: those ask whether the
    projection keeps the order of an execution, this asks whether the
    interleaving changes a stream's message at all.

    A stream's message is made of its own frames, and HTTP/2 lets the
    frames of other streams sit between them.  This file says that the
    interleaving does not reach the message.

    - [weave_stream] and [weave_events]: whatever other streams' units
      are woven into a stream's units, in any positions, the stream's
      own units - and so its events - are the ones it would have had
      alone.  This is about unit lists, which is where the frames of a
      run turn into messages;
    - [woven_exchange]: a concrete run where the header section of
      stream 1 comes in two frames and its content in two more, with the
      frames of stream 3 in between (HF-X's [crossing], here answered on
      both streams); each stream has its own pair of instances by HS640,
      and the answers come back in the reverse order;
    - [woven_asks]: the two requests the server read are the two
      different messages the client meant, assembled across the
      interleaving;
    - [woven_alone]: on stream 1 the server reads the same request
      message whether or not the frames of stream 3 are interleaved with
      its own.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ex HSH2Origin HSH2Pair.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Weaving in other streams' units changes nothing on this one *)

Inductive Weave {A : Type} : list A -> list A -> list A -> Prop :=
| W_nil : Weave [] [] []
| W_left x a b c : Weave a b c -> Weave (x :: a) b (x :: c)
| W_right x a b c : Weave a b c -> Weave a (x :: b) (x :: c).

Theorem weave_stream (i : nat) (a b c : list uinst) :
  Weave a b c -> Forall (fun u => u_sid u <> i) b -> stream_units i c = stream_units i a.
Proof.
  induction 1 as [|x a b c W IH|x a b c W IH]; intros F; [reflexivity| |].
  - unfold stream_units in *. cbn [filter]. rewrite (IH F). reflexivity.
  - inversion F as [|y l N F']; subst. unfold stream_units in *. cbn [filter].
    apply Nat.eqb_neq in N. rewrite N. cbn [andb]. exact (IH F').
Qed.

Corollary weave_events (i : nat) (a b c : list uinst) :
  Weave a b c -> Forall (fun u => u_sid u <> i) b ->
  events_of (stream_units i c) = events_of (stream_units i a).
Proof. intros W F. rewrite (weave_stream i a b c W F). reflexivity. Qed.

(** ** A run whose frames are interleaved, answered on both streams *)

(** [HFXH2Ex.crossing]: the header section of stream 1 in two frames and
    its content in two more, with the frames of stream 3 between them.
    Here the server answers stream 3 first. *)
Definition woven : list act :=
  crossing ++
  pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (data_ 3 1 (B "ho")) ++
  pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "hi")).

Theorem woven_goes : goes woven = true.
Proof. vm_compute. reflexivity. Qed.

Theorem woven_exchange : WRun lim top (told woven) (ends_in woven) /\
  Exchange (told woven) 1 0 (kept_units Server 1 (told woven)) (kept_units Client 1 (told woven)) /\
  Exchange (told woven) 3 0 (kept_units Server 3 (told woven)) (kept_units Client 3 (told woven)).
Proof.
  pose proof (told_runs woven woven_goes) as R.
  assert (D : forall who i, nth_error (parts (kept_units who i (told woven))) 0 = Some (kept_units who i (told woven)) ->
    (match rev (kept_units who i (told woven)) with u :: _ => fin_of (u_item u) | [] => false end) = true ->
    Delivered (told woven) who i 0 (kept_units who i (told woven)))
    by (intros who i N F; split; [exact N|apply whole_last; exact F]).
  split; [exact R|]. split.
  - apply (wire_exchange _ _ _ _ _ _ _ _ R); apply D; vm_compute; reflexivity.
  - apply (wire_exchange _ _ _ _ _ _ _ _ R); apply D; vm_compute; reflexivity.
Qed.

(** The two requests the server read: each assembled across the
    interleaving, and the two contents are different. *)
Theorem woven_asks :
  events_of (kept_units Server 1 (told woven)) =
    [HFH2Frames.Head false (ask_ (B "POST")); HFH2Frames.Chunk false (B "one-"); HFH2Frames.Chunk true (B "two")] /\
  events_of (kept_units Server 3 (told woven)) =
    [HFH2Frames.Head false (ask_ (B "POST")); HFH2Frames.Chunk true (B "three")].
Proof. split; vm_compute; reflexivity. Qed.

(** ** The same request, interleaved or not *)

(** The frames of stream 1 alone, in the same order. *)
Definition alone : list act :=
  pass_ Client magic_len (head_ 1 0 (post_ ++ [o 65])) ++ pass_ Client 0 (more_ 1 4 (o 1 :: B "a")) ++
  pass_ Client 0 (data_ 1 0 (B "one-")) ++ pass_ Client 0 (data_ 1 1 (B "two")).

Theorem alone_goes : goes alone = true.
Proof. vm_compute. reflexivity. Qed.

(** On stream 1 the server reads the same request message either way. *)
Theorem woven_alone :
  events_of (kept_units Server 1 (told woven)) = events_of (kept_units Server 1 (told alone)) /\
  Delivered (told alone) Server 1 0 (kept_units Server 1 (told alone)).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity].
Qed.
