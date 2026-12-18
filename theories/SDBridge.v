(** * SD46: configurations read off the byte-level models

    The controls of [SDControls] are configurations written by hand: which
    published class a control stands for is a modelling judgement.  This
    file removes one step of that judgement for the body-framing family.
    The upstream and downstream offsets are not written down; they are
    computed by running the byte-level readers of [Spec] and [BodyDev] on
    the Kettle payload [Kettle.w_cl] (a POST whose 31-byte content is the
    request [GET /evil]).

    - [rd d]: one read of the back end [be_xspec d strict]: the head length
      and the consumed length.  [splits d] reads a whole connection.
    - [cfg_of up down]: the configuration whose upstream requests are the
      reads [up] (what the writer meant to send) and whose downstream
      messages are the reads [down] (what the reader took).
    - [bridge_rfc]: both sides read by the RFC reader: every candidate is
      false.
    - [bridge_cl0]: upstream read by the RFC reader, downstream by the CL.0
      deviation [cl0_all] (it does not read the content): message
      provenance (K3) and the reference (K4) are violated, the shape of
      [p_cl0].
    - [bridge_0cl]: the roles swapped -- the writer believed the request
      had no content (0.CL front end) and the reader reads it: K3 and K4
      are violated, and the second request is swallowed (K5), the shape of
      [p_0cl].

    What stays a judgement: that [cl0_all] and the RFC reader are the two
    hops of a CL.0 or 0.CL pair.  What is computed: the offsets, and from
    them every verdict. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Stream ReqFwd Kettle BodyDev SDPoint SDControls.
Import ListNotations.

(** One read: head length and consumed length.  Content-Length framing
    keeps the content contiguous, so the head is what precedes it. *)
Definition rd (d : BodyDev) (x : bytes) : option (nat * nat) :=
  match be_xspec d strict x with
  | Some (_, _, b, r) => Some (length x - length b - length r, length x - length r)
  | None => None
  end.

Fixpoint splits (d : BodyDev) (fuel : nat) (x : bytes) : list (nat * nat) :=
  match fuel with
  | 0 => []
  | S f =>
      match x with
      | [] => []
      | _ => match rd d x with
             | Some (h, n) => if n =? 0 then [] else (h, n) :: splits d f (skipn n x)
             | None => []
             end
      end
  end.

(** Ends and head ends, from a base offset. *)
Fixpoint offs (base : nat) (l : list (nat * nat)) : list nat * list nat :=
  match l with
  | [] => ([], [])
  | (h, n) :: t => let '(es, hs) := offs (base + n) t in (base + n :: es, base + h :: hs)
  end.

Definition cfg_of (up down : list (nat * nat)) : Cfg :=
  let '(cs, hs) := offs 0 up in let '(es, gs) := offs 0 down in mk cs hs es es gs.

Theorem bridge_rfc :
  let c := cfg_of (splits rfc_bdev 3 w_cl) (splits rfc_bdev 3 w_cl) in
  wfb c = true /\ classify c = V false false false false false false true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem bridge_cl0 :
  let c := cfg_of (splits rfc_bdev 3 w_cl) (splits cl0_all 3 w_cl) in
  wfb c = true /\ classify c = V true true true true false true true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem bridge_0cl :
  let c := cfg_of (splits cl0_all 3 w_cl) (splits rfc_bdev 3 w_cl) in
  wfb c = true /\ classify c = V true true true true true false true.
Proof. split; vm_compute; reflexivity. Qed.

(** The computed configurations themselves, for the record. *)
Example bridge_cl0_cfg :
  cfg_of (splits rfc_bdev 3 w_cl) (splits cl0_all 3 w_cl) = mk [80] [49] [49; 80] [49; 80] [49; 80].
Proof. vm_compute. reflexivity. Qed.

(** The hand-written controls give the same verdicts as the computed
    configurations. *)
Corollary bridge_matches_controls :
  classify (cfg_of (splits rfc_bdev 3 w_cl) (splits cl0_all 3 w_cl)) = classify p_cl0 /\
  classify (cfg_of (splits cl0_all 3 w_cl) (splits rfc_bdev 3 w_cl)) = classify p_0cl.
Proof. split; vm_compute; reflexivity. Qed.
