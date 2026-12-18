(** * Observation semantics for HTTP/1.1 request parsers (AA01).

    A closed-source implementation is seen only through what an outside
    party can observe.  The full outcome of the reference parser
    ([Spec.outcome]: accept with request, remainder and close flag; reject
    with a status; wait for more) is projected along independent
    dimensions, chosen by a [lens]:

    | dimension      | field of [obsv] | what it shows                     |
    |----------------|-----------------|-----------------------------------|
    | acceptance     | [o_verdict]     | accepted, rejected, still waiting |
    | status         | [o_status]      | the status code of a rejection    |
    | interpretation | [o_req]         | the request read                  |
    | boundary       | [o_rest]        | where the message ended           |
    | lifecycle      | [o_close]       | whether the connection closes     |

    Acceptance (which includes completion: [VWait] is "not complete yet")
    is always visible; the other four are switched by the lens.  Two more
    dimensions of the design note are outside this file: serialization
    belongs to writers, not parsers, and a multi-message trace is the
    iteration of one-message observations ([Stream.stream]).

    [project_coarsen]: a coarser lens sees a function of what a finer one
    sees, so (by [ObsEquiv.coarser_equiv]) it can only merge
    observational classes.  The back-end view of the composition theorems
    ([ReqFwd.backend]: method, target, content, remainder, or nothing) is
    one more such projection ([bview_of_full]). *)

From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec Exec ReqFwd.
Import ListNotations.

Inductive verdict := VAccept | VReject | VWait.

Record lens := mkLens {
  l_status : bool;
  l_interp : bool;
  l_bound : bool;
  l_close : bool;
}.

Record obsv := mkObsv {
  o_verdict : verdict;
  o_status : option nat;
  o_req : option request;
  o_rest : option bytes;
  o_close : option bool;
}.

Definition gate {A} (b : bool) (a : option A) : option A := if b then a else None.

Definition project (L : lens) (o : outcome) : obsv :=
  match o with
  | OAccept r rest c =>
      mkObsv VAccept None (gate (l_interp L) (Some r)) (gate (l_bound L) (Some rest))
             (gate (l_close L) (Some c))
  | OReject s => mkObsv VReject (gate (l_status L) (Some s)) None None None
  | ONeedMore => mkObsv VWait None None None None
  end.

(** The lenses used below. *)
Definition L_accept : lens := mkLens false false false false.
Definition L_status : lens := mkLens true false false false.
Definition L_frame : lens := mkLens false true true false.
Definition L_full : lens := mkLens true true true true.

(** The reference semantics of a profile seen through a lens. *)
Definition fobs (L : lens) (p : Profile) (x : bytes) : obsv := project L (spec p x).

(** ** The lens order *)

Definition lens_le (L1 L2 : lens) : Prop :=
  (l_status L1 = true -> l_status L2 = true) /\
  (l_interp L1 = true -> l_interp L2 = true) /\
  (l_bound L1 = true -> l_bound L2 = true) /\
  (l_close L1 = true -> l_close L2 = true).

Definition coarsen (L : lens) (v : obsv) : obsv :=
  mkObsv (o_verdict v) (gate (l_status L) (o_status v)) (gate (l_interp L) (o_req v))
         (gate (l_bound L) (o_rest v)) (gate (l_close L) (o_close v)).

Lemma gate_gate {A} (b1 b2 : bool) (a : option A) :
  (b1 = true -> b2 = true) -> gate b1 (gate b2 a) = gate b1 a.
Proof. destruct b1, b2; cbn; auto. intros H. discriminate (H eq_refl). Qed.

Lemma gate_none {A} b : @gate A b None = None.
Proof. destruct b; reflexivity. Qed.

Theorem project_coarsen L1 L2 o :
  lens_le L1 L2 -> project L1 o = coarsen L1 (project L2 o).
Proof.
  intros (H1 & H2 & H3 & H4). destruct o as [r rest c|s|]; unfold project, coarsen; cbn;
    rewrite ?gate_none; try reflexivity.
  - rewrite (gate_gate _ _ _ H2), (gate_gate _ _ _ H3), (gate_gate _ _ _ H4). reflexivity.
  - rewrite (gate_gate _ _ _ H1). reflexivity.
Qed.

Lemma lens_le_full L : lens_le L L_full.
Proof. repeat split. Qed.

Lemma lens_le_accept L : lens_le L_accept L.
Proof. repeat split; discriminate. Qed.

(** ** The back-end view *)

Definition bview := option (bytes * bytes * bytes * bytes).

Definition bview_of (v : obsv) : bview :=
  match o_verdict v, o_req v, o_rest v with
  | VAccept, Some r, Some rest => Some (req_method r, req_target r, req_body r, rest)
  | _, _, _ => None
  end.

Theorem bview_of_frame p x : be_spec p x = bview_of (fobs L_frame p x).
Proof. unfold be_spec, fobs. destruct (spec p x); reflexivity. Qed.

Corollary bview_of_full p x : be_spec p x = bview_of (fobs L_full p x).
Proof.
  rewrite bview_of_frame. unfold fobs.
  rewrite (project_coarsen L_frame L_full); [|apply lens_le_full].
  destruct (spec p x); reflexivity.
Qed.
