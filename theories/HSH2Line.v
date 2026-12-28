(** * HS648: where the protocol's own guarantee stops

    The stage's question: how far up does HTTP/2's formal rule set carry
    transaction consistency by itself, and from which layer on does it
    take a fact about an endpoint's own processing?

    This file states the line, with each side of it cited:

    - below it, what the connection's events decide.  The audit
      observation is a function of those events ([obs_from_events]), so
      every verdict on it is too ([verdict_from_events]); and on those
      events the protocol gives delivery to the right stream, the two
      ends' agreement, and the classification of a residue
      ([what_the_protocol_gives]);
    - at it, what needs conditions on the audit's faithfulness: the
      attribution of a response to a request instance, which is a
      theorem under [HSH2Cond.Faithful] and not without it;
    - above it, what the frames do not fix at all.  HF-X's own pair of
      proxy stories has the same frames on the connections and differs
      in which request the response was made for
      ([frames_do_not_fix_origin], from [HFXH2PairEx]).  Put beside
      [verdict_from_events], this is the argument of the stage: a
      judgement that reads the connection's events cannot decide the
      origin of a response, because the events are the same in both
      stories.

    So P3c is not open because nobody has proved it yet.  It is open
    because the single-connection execution does not record the fact it
    is about; HF-X's proxy layer does record it ([HFXH2Front.h2_origin]),
    and there it is the proxy's obligation, not a protocol theorem.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ends HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj HSH2Both HSH2Stop HSH2Cond.
From FvHttp Require XH2 HFXH2Front HFXH2PairEx.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Below the line: what the events decide *)

(** The observation is a function of the connection's unit events. *)
Theorem obs_from_events t t' : units_of t = units_of t' -> obs_wire t = obs_wire t'.
Proof. intros E. unfold obs_wire. rewrite E. reflexivity. Qed.

(** So is every verdict on it, for a given server record. *)
Corollary verdict_from_events att t t' ks sv : units_of t = units_of t' ->
  h2obs att (obs_wire t) ks sv = h2obs att (obs_wire t') ks sv.
Proof. intros E. rewrite (obs_from_events t t' E). reflexivity. Qed.

(** And on those events the protocol gives, for every run and every
    stream: the message delivered there was generated there (P1), what
    one end kept is a beginning of what the other said (P2), and a
    residue is either read-and-not-kept or not yet read. *)
Theorem what_the_protocol_gives pol limit t s who i : WRun pol limit t s ->
  (forall k m, Delivered t who i k m -> Generated t (other who) i k m) /\
  (exists rest, events_of (said_units (other who) i t) = events_of (kept_units who i t) ++ rest) /\
  (exists dropped unread,
     heard_units who i t = kept_units who i t ++ dropped /\
     said_units (other who) i t = heard_units who i t ++ unread).
Proof.
  intros R. split; [intros k m D; exact (delivered_said _ _ _ _ who i k m R D)|].
  split; [exact (both_front _ _ _ _ who i R)|exact (residue_cases _ _ _ _ who i R)].
Qed.

(** ** Above the line: what the frames do not fix *)

(** HF-X's two stories: the same frames on the connections, and in one
    of them the response the proxy handed down was made for another
    request. *)
Theorem frames_do_not_fix_origin :
  HFXProxy.conns (HFXH2PairEx.story 0) = HFXProxy.conns (HFXH2PairEx.story 1) /\
  HFXH2Front.Right2 HFXH2Ex.lim HFXH2Ex.top (HFXH2PairEx.story 0) /\
  ~ HFXH2Front.Right2 HFXH2Ex.lim HFXH2Ex.top (HFXH2PairEx.story 1).
Proof.
  split; [exact HFXH2PairEx.same_frames|].
  split; [exact HFXH2PairEx.stream_right|exact (proj1 HFXH2PairEx.stream_wrong)].
Qed.
