(** * HS654: the HTTP/2 protocol facts, as one interface (F308)

    What an SD instance for HTTP/2 needs from this line, in one place and
    in HTTP/2's own words: streams, units, messages, instances, resets.
    Nothing in the statements below mentions a candidate core, a phase
    machine or any definition of SD's, so a later version of the core can
    be instantiated against them without touching this file.

    [h2_protocol_facts] gathers, for every execution, every end and every
    stream:

    - delivery: a whole message an end took is the message of that stream
      and of that number that the other end generated
      ([HFXH2Msg.delivered_said]);
    - the layers: what was kept is a beginning of what was read, which is
      a beginning of what the other end said, and a non-empty read-but-
      not-kept residue means this end itself reset that stream
      ([HSH2Layer.layers_and_their_gaps]);
    - the cutting: the messages of a stream put back together are that
      stream, at most one of them is final in kind and two such are the
      same one, and nothing is said after the unit that ends the stream
      ([HSH2Cut.cut_on_a_run]);
    - growth: a longer execution only adds units to a stream
      ([HSH2Cut.said_units_more]), and with the fact above that is the
      whole of what an observer may assume about how the record grows.

    What this interface does *not* carry, and an instance must get
    elsewhere:

    - the origin of a response.  [HSH2Bound.origin_not_from_conns] says
      no predicate of the connection events decides HF-X's [Right2], so
      a core that asks which upstream read a message was made of is
      asking for a fact of the endpoint's own record ([HFXH2Front.h2_origin]).
      How that stands to any particular candidate's notion of a source is
      not proved either way (F308): what is registered is evidence of
      unrecoverability, with the correspondence itself open.
    - an endpoint's own idea of a response instance.  The cutting is of
      what was said on the stream (HS653).
    - attribution of a response to a request instance, which is a theorem
      only under a faithfulness condition on the audit
      ([HSH2Cond.attribution_forced], with [wfb]).

    No axiom; no file of HF, HF-X, HCC-X, SD-2.0 or another line is
    changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ends HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Proj HSH2Src HSH2Both HSH2Stop HSH2Layer HSH2Cut.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** One execution, one end, one stream: what is on record *)
Theorem h2_protocol_facts pol limit t s : WRun pol limit t s -> forall who i,
  (forall k m, Delivered t who i k m -> Generated t (other who) i k m) /\
  (exists dropped unread,
     heard_units who i t = kept_units who i t ++ dropped /\
     said_units (other who) i t = heard_units who i t ++ unread /\
     (dropped <> [] -> ResetBy who i (units_of t))) /\
  (List.concat (parts (said_units who i t)) = said_units who i t /\
   (forall k m k' m', nth_error (parts (said_units who i t)) k = Some m ->
      nth_error (parts (said_units who i t)) k' = Some m' ->
      FinalResp m = true -> FinalResp m' = true -> k = k' /\ m = m') /\
   (forall m0 u r, said_units who i t = m0 ++ u :: r -> fin_of (u_item u) = true -> r = [])) /\
  (forall t', exists vs, said_units who i (t ++ t') = said_units who i t ++ vs).
Proof.
  intros R who i. split; [intros k m D; exact (delivered_said _ _ _ _ _ _ _ _ R D)|].
  split; [exact (layers_and_their_gaps _ _ _ _ who i R)|].
  split.
  - destruct (cut_on_a_run _ _ _ _ who i R) as (C1 & _ & C3 & C4). split; [exact C1|]. split; [exact C3|exact C4].
  - intros t'. exact (said_units_more who i t t').
Qed.

(** ** The same, for the observation the audit reads *)
(** The request half of the observation is the events of what the client
    framed on that stream, and the response half is what the client kept
    there; what the server kept of the request, and what the server said
    of the response, stand to them as beginnings
    ([HSH2Both.e1_general], [HSH2Both.e2_general]).  So an instance that
    wants the two ends' agreement does not have to go back to the
    frames. *)
Theorem h2_observation_facts pol limit t s : WRun pol limit t s -> forall i,
  XH2.sreq (obs_wire t) i = events_of (said_units Client i t) /\
  XH2.srsp (obs_wire t) i = events_of (kept_units Client i t) /\
  (exists rest, XH2.sreq (obs_wire t) i = sreq_evs t i ++ rest) /\
  (exists rest, srsp_evs t i = XH2.srsp (obs_wire t) i ++ rest).
Proof.
  intros R i. rewrite wire_sreq, wire_srsp.
  split; [exact (chrono_sreq _ _ _ _ _ R)|]. split; [exact (chrono_srsp _ _ _ _ _ R)|].
  split; [exact (e1_general _ _ _ _ _ R)|exact (e2_general _ _ _ _ _ R)].
Qed.
