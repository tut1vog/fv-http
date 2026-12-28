(** * HS641: one real HTTP/2 exchange, and what an observation would need

    HS639 froze the domain and HS640 read the instances off the stream
    number and the place.  Neither showed an execution, so this file
    gives one: a single GET on stream 1, answered with a header section
    and one DATA frame, built with the driver of [HFXH2Ex] so every step
    is computed, not assumed.

    - [one_goes]: the driver accepts the list of acts;
    - [one_exchange]: it is a [HFXH2Wire.WRun]; the request is whole at
      the server and the response is whole at the client; so by HS640
      the two ends hold the same pair of instances on stream 1, place 0;
    - [one_asks]: what the server made of the request is the field
      section the client meant, field for field.

    The execution is not yet projected into any safety observation:
    HTTP/2 has none in this project.  What such an observation would
    need from HS is in the report - the per-stream instances are now
    there, the transaction reason is not. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ex HSH2Origin HSH2Pair.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

(** ** One GET, answered *)

Definition one : list act :=
  pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++
  pass_ Server 0 (head_ 1 4 ok_) ++
  pass_ Server 0 (data_ 1 1 (B "hi")).

Theorem one_goes : goes one = true.
Proof. vm_compute. reflexivity. Qed.

Theorem one_exchange : WRun lim top (told one) (ends_in one) /\
  Delivered (told one) Server 1 0 (kept_units Server 1 (told one)) /\
  Delivered (told one) Client 1 0 (kept_units Client 1 (told one)) /\
  Exchange (told one) 1 0 (kept_units Server 1 (told one)) (kept_units Client 1 (told one)).
Proof.
  pose proof (told_runs one one_goes) as R.
  assert (Dq : Delivered (told one) Server 1 0 (kept_units Server 1 (told one)))
    by (split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]).
  assert (Dr : Delivered (told one) Client 1 0 (kept_units Client 1 (told one)))
    by (split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]).
  split; [exact R|]. split; [exact Dq|]. split; [exact Dr|].
  exact (wire_exchange _ _ _ _ _ _ _ _ R Dq Dr).
Qed.

(** What the server made of the request is what the client meant. *)
Theorem one_asks : events_of (kept_units Server 1 (told one)) = [HFH2Frames.Head true (ask_ (B "GET"))].
Proof. vm_compute. reflexivity. Qed.

(** ** F286: the execution is in the frozen domain

    HS639 froze the target domain as [HSH2Origin.H2Normal]: an interface
    run ([HFXH2Free.IRun]) with both ends conforming.  The driver of
    [HFXH2Ex] produces a wire run instead, and
    [HSH2Origin.h2_stream_origin] goes from the domain to the wire, so
    by itself it does not put a wire run back into the domain.  HF-X's
    [HFXH2Into.from_wire] goes the other way, asking only that every
    table-size choice in the run is within what SETTINGS can say. *)

Definition smallb (e : wev) : bool :=
  match choice_of e with None => true | Some n => (n <=? HFXH2Into.top)%N end.

Lemma smallb_sized (h : list wev) :
  forallb smallb h = true -> Forall (fun e => sized (choice_of e)) h.
Proof.
  induction h as [|e h IH]; intros F; [constructor|].
  cbn [forallb] in F. apply andb_true_iff in F as [Fe Fh]. constructor; [|exact (IH Fh)].
  intros n E. unfold smallb in Fe. rewrite E in Fe. apply N.leb_le. exact Fe.
Qed.

Lemma one_small : forallb smallb (told one) = true.
Proof. vm_compute. reflexivity. Qed.

(** So this run is the wire side of an execution of the frozen domain. *)
Theorem one_normal : exists s,
  H2Normal (fun _ => lim) (fun _ => top) (map shape (told one)) s (loc_of (ends_in one)).
Proof.
  destruct (from_wire lim top (told one) (ends_in one) (told_runs one one_goes)
    (smallb_sized _ one_small)) as (s & I & _ & B).
  exists s. split; [exact I|exact B].
Qed.
