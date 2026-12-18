(** * SD49: more negative controls

    [SDControls] has four negative controls.  This file adds normal
    endings and integrity errors that are not smuggling, and checks the
    five candidates on them.  Upstream: requests of 10 bytes with 4-byte
    heads unless stated otherwise.

    Normal behaviour:
    - [n_reject]: the downstream rejects the first request after reading
      part of it; nothing is committed.
    - [n_abort_last]: the client stops sending in the middle of the second
      request; the downstream commits what arrived of it, then the
      connection closes.
    - [n_nobody]: three requests of different lengths, one without a body.
    - [n_tailclose2]: a closing read after the first of three requests.

    Integrity errors that are not smuggling:
    - [i_trunc_mid]: the first message loses its last three body bytes,
      which are consumed and discarded; the next message starts where the
      next request starts.

    [neg_controls]: K3 and K4 are false on all of them; K1 is true on
    [n_abort_last] and [n_tailclose2], K2 on [n_tailclose2]. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import SDPoint SDControls.
Import ListNotations.

Definition n_reject := mk [10; 20] [4; 14] [] [] [].
Definition n_abort_last := mk [10; 20] [4; 14] [10; 15] [10; 15] [4; 14].
Definition n_nobody := mk [5; 12; 20] [5; 8; 14] [5; 12; 20] [5; 12; 20] [5; 8; 14].
Definition n_tailclose2 := mk [10; 20; 30] [4; 14; 24] [30] [10] [4].
Definition i_trunc_mid := mk [10; 20] [4; 14] [10; 20] [7; 20] [4; 14].

Theorem neg_controls :
  wfb n_reject = true /\ classify n_reject = V false false false false false false true /\
  wfb n_abort_last = true /\ classify n_abort_last = V true false false false false true true /\
  wfb n_nobody = true /\ classify n_nobody = V false false false false false false true /\
  wfb n_tailclose2 = true /\ classify n_tailclose2 = V true true false false false false true /\
  wfb i_trunc_mid = true /\ classify i_trunc_mid = V false false false false false true true.
Proof. repeat split; vm_compute; reflexivity. Qed.
