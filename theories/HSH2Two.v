(** * HS642: two concurrent streams, different content, answers in the
      other order

    HS641 showed one exchange.  This file shows two at once, and makes
    the point HTTP/2 is for: the server answers stream 3 before stream
    1, and nothing about the attribution moves.  In HTTP/1.1 the order
    of the answers is what carries the attribution (that is what the
    first group's [HSXConv.normal_match] had to rebuild from the byte
    intervals and the filing order); here the stream carries it, so the
    answers may come in any order.

    - [two_goes]: the driver of [HFXH2Ex] accepts the acts;
    - [two_exchange]: it is a [HFXH2Wire.WRun]; both requests are whole
      at the server and both responses whole at the client, so by HS640
      each stream has its own pair of instances;
    - [two_asks]: the two requests the server read are the two different
      field sections the client meant - the authority of stream 1 is not
      the authority of stream 3, so the streams did not mix.

    No axiom; no file of HF, of HCC-X or of another line is changed.
    HTTP/2 to HTTP/1.1 conversion is out of scope here. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ex HSH2Origin HSH2Pair HSH2One.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Two GETs, answered in the other order *)

Definition two : list act :=
  pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++
  pass_ Client 0 (head_ 3 5 (get_ ++ auth (B "b"))) ++
  pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (data_ 3 1 (B "ho")) ++
  pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "hi")).

Theorem two_goes : goes two = true.
Proof. vm_compute. reflexivity. Qed.

Theorem two_exchange : WRun lim top (told two) (ends_in two) /\
  Exchange (told two) 1 0 (kept_units Server 1 (told two)) (kept_units Client 1 (told two)) /\
  Exchange (told two) 3 0 (kept_units Server 3 (told two)) (kept_units Client 3 (told two)).
Proof.
  pose proof (told_runs two two_goes) as R.
  assert (D : forall who i, nth_error (parts (kept_units who i (told two))) 0 = Some (kept_units who i (told two)) ->
    (match rev (kept_units who i (told two)) with u :: _ => fin_of (u_item u) | [] => false end) = true ->
    Delivered (told two) who i 0 (kept_units who i (told two)))
    by (intros who i N F; split; [exact N|apply whole_last; exact F]).
  split; [exact R|]. split.
  - apply (wire_exchange _ _ _ _ _ _ _ _ R);
      apply D; vm_compute; reflexivity.
  - apply (wire_exchange _ _ _ _ _ _ _ _ R);
      apply D; vm_compute; reflexivity.
Qed.

(** The two requests are the two different field sections the client
    meant: the streams did not mix. *)
Theorem two_asks :
  events_of (kept_units Server 1 (told two)) = [HFH2Frames.Head true (ask_ (B "GET"))] /\
  events_of (kept_units Server 3 (told two)) =
    [HFH2Frames.Head true [(B ":method", B "GET"); (B ":path", B "/"); (B ":scheme", B "http"); (B ":authority", B "b")]].
Proof. split; vm_compute; reflexivity. Qed.

(** ** F286: this execution too is in the frozen domain *)

Lemma two_small : forallb smallb (told two) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem two_normal : exists s,
  H2Normal (fun _ => lim) (fun _ => top) (map shape (told two)) s (loc_of (ends_in two)).
Proof.
  destruct (from_wire lim top (told two) (ends_in two) (told_runs two two_goes)
    (smallb_sized _ two_small)) as (s & I & _ & B).
  exists s. split; [exact I|exact B].
Qed.
