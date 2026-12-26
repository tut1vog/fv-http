(** * SD-II-O, O-O1-6: the early response as its own event

    [SOEvent.lab] gives a step that writes a response before its
    request's record ([W_early], HF-R4) the event [EvEarly i], [i] the
    place of the request ([s_done]), not [EvQuiet].  This file checks the
    label on the HF witnesses of [HFExpectConnEx]:

    - [early_event]: a [100 Continue] written with the header section of
      an [Expect] request read: [EvEarly 0], the log still empty;
    - [early_close_event]: a [417] that closes: [EvEarly 0], the group
      complete ([vdone] 1), and no record for the request, ever;
    - [drop_quiet]: the request dropped after its early final response
      ([R1_drop]): the step is still [EvQuiet]; its trace event is
      obligation O-O2-4. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec HFSeq HFServerConn HFMulti HFExpectConn HFExpectEx HFExpectConnEx SOEvent.
Import ListNotations.

Theorem early_event : SStep oe e2 c3 /\ lab e2 c3 = EvEarly 0 /\ s_log c3 = [].
Proof. split; [apply early_c3|]. split; vm_compute; reflexivity. Qed.

Theorem early_close_event : SStep oe e2 x3 /\ lab e2 x3 = EvEarly 0 /\ s_log x3 = [] /\ vdone x3 = 1 /\
  forall s', SRun oe x3 s' -> s_log s' = [].
Proof.
  destruct early_close as (P & _ & Lg & Vd & Nv). split.
  - inversion P as [|? ? ? Pe Hs _ _]; subst. exact Hs.
  - split; [vm_compute; reflexivity|]. auto.
Qed.

Theorem drop_quiet : lab f4 d5 = EvQuiet /\ s_mode f4 = Bodying q_e /\ s_mode d5 = Halted /\ s_log d5 = [].
Proof. vm_compute. auto. Qed.
