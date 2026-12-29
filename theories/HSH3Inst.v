(** * HS656 (file HSH3Inst): the identity of a request stream's two
      directions

    HS655 froze the domain and showed what a stream identifier settles.
    This file puts on it the identity of the two *directions* of a request
    stream, and says plainly what that identity does not yet give.

    A request stream is two lanes.  What the client says on stream [i] is
    the request's direction, what the server says on the same [i] is the
    response's direction (RFC 9114 §4.1: the response is sent on the
    stream that carried the request).  [DirId] names that, and nothing
    more:

    | object             | identity                      | where          |
    |--------------------|-------------------------------|----------------|
    | stream             | the identifier                | HS655          |
    | direction          | [DirId]: identifier and side  | here           |
    | message instance   | identifier, side and ordinal  | HS661          |
    | a transaction's origin | a causal relation of its own | open        |

    HTTP/3 allows several interim responses and one final response on one
    request stream (RFC 9114 §4.1), so [DirId] is **not** a message
    instance identity: it has no ordinal in it.  Cutting a direction into
    instances is HS661's work.

    - [frames_of], [said_frames], [heard_frames]: the frames of a lane,
      read off the units;
    - [frames_carried]: what an end has read of the frames of a stream is
      the start of what the other end has written there, once both ends
      read with HF's readers.  This is [HSH3Dom.units_carried] carried to
      the frames;
    - [dir_named_by_stream], [request_and_response_differ]: a direction is
      named by the stream and the side, by both ends at once;
    - [exchange_on_one_stream], [exchange_is_on_a_request_stream]: a
      structural property of HF's exchange of a request for a response
      ([HFH3Lifecycle.exchange]), which has [rid = qid] in its own
      definition: anything that satisfies it has its response on the
      request's stream, and on an execution of the domain that stream is a
      request stream.  **This is a property of the definition, not of an
      execution.**  Its [q] and [r] are not tied to the messages of [t]
      here, so the claim that *the response actually received in a
      conforming execution belongs to the request on that stream* is
      **OPEN** (F311);
    - [closed_after_fin], [closed_after_reset], [frames_closed_after_fin],
      [frames_closed_after_reset]: once an end has ended or abandoned its
      lane, nothing is added to what it said there.  That is closure of
      the *written sequence* alone: it does not say the message on the
      lane is complete, and it does not say the other end has finished
      decoding it (F313).

    On the comparison with HTTP/2 (F312): both versions put the response
    on the request's stream (RFC 9113 §8.1, RFC 9114 §4.1).  The earlier
    claim that HTTP/3 needs no attribution function while HTTP/2 does is
    **withdrawn**: it compared two different layers of proof.  What HTTP/3
    does give is per-stream byte delivery from the transport itself, which
    removes some of the proof obligations HTTP/2 has to discharge.  But
    QUIC does not know why a server wrote a given response on a given
    stream, so an attribution map built from the identifier still has to
    be proved to satisfy the safety property it is used for.  Whether
    HTTP/3's stronger stream isolation yields a stronger transaction
    guarantee is one of the questions the HTTP/3 stage must answer.

    The lane's frames ([said_frames]) and HF's message layer (whose
    request and response are lists of [HFH3Frames.event]) are two
    different things here: a frame carries a field *block*, an event
    carries the *fields*.  The bridge between them is QPACK, and it runs
    through another lane.  Connecting them is HS660's work, and it must
    treat the encoder stream's state as part of the execution semantics,
    not as a premise borrowed from HTTP/2.

    [bare_is_a_run] is an execution of [HSH3Dom.H3Dom] in which stream 0
    is a legal request stream that carries no frame whatever, so whether
    the frames of a lane form a message ([HFH3Message.request_message],
    [HFH3Message.final_message]) is a premise of every later result and
    not a property of the domain.  As in HS655, that is a fact about the
    domain's expressive power and about conformance: Safe, Viol and Gap
    all stay **OPEN** on this domain until a safety definition and a
    projection exist (F315). *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle
  HFXH3Free HFXH3Units HSH3Dom.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The frames of a lane *)

Definition frames_of (l : list (bytes * unit3)) : list frame :=
  flat_map (fun x => match snd x with UFrame f => [f] | _ => [] end) l.

Definition said_frames who i t := frames_of (said who i t).
Definition heard_frames who i t := frames_of (heard who i t).

Lemma frames_app a b : frames_of (a ++ b) = frames_of a ++ frames_of b.
Proof. apply flat_map_app. Qed.

Lemma frames_prefix n l : exists z, frames_of l = frames_of (firstn n l) ++ z.
Proof.
  exists (frames_of (skipn n l)).
  rewrite <- frames_app, firstn_skipn. reflexivity.
Qed.

(** What an end has read of a stream's frames is the start of what the
    other end has written there. *)
Theorem frames_carried t s w sid p1 p2 k :
  XRun t s ->
  Units p1 k (said w sid t) ->
  Units p2 k (heard (opposite w) sid t) ->
  exists z, said_frames w sid t = heard_frames (opposite w) sid t ++ z.
Proof.
  intros R A B.
  unfold said_frames, heard_frames.
  rewrite (units_carried t s w sid p1 p2 k R A B).
  apply frames_prefix.
Qed.

(** ** A direction of a request stream *)

Record DirId := MkDir { d_stream : nat; d_side : side }.

Definition request_dir (i : nat) : DirId := MkDir i AtClient.
Definition response_dir (i : nat) : DirId := MkDir i AtServer.

Theorem dir_named_by_stream i j :
  request_dir i = request_dir j -> i = j.
Proof. intros E. injection E as E. exact E. Qed.

Theorem request_and_response_differ i : request_dir i <> response_dir i.
Proof. intros E. injection E as E. discriminate E. Qed.

(** HF's exchange lives on one stream, and that stream is a request
    stream (RFC 9114 §4.1). *)
Theorem exchange_on_one_stream ext hop other qid rid q r m :
  exchange ext hop other qid rid q r m -> rid = qid /\ qid mod 4 = 0.
Proof.
  intros E. split.
  - exact (proj2 (exchange_request ext hop other qid rid q r m E)).
  - apply E.
Qed.

(** On an execution of the domain, an exchange's identifier is a request
    stream, and its two directions carry the same identifier.  This is
    read off HF's definition of an exchange, whose [q] and [r] are given
    here rather than taken from the execution: it does not say that a
    response actually received in a conforming execution belongs to the
    request on that stream (F311, OPEN). *)
Theorem exchange_is_on_a_request_stream t s i ext hop other q r m :
  H3Dom t s -> In i (sids t) ->
  exchange ext hop other i i q r m ->
  HSH3Dom.Request i /\ d_stream (request_dir i) = d_stream (response_dir i).
Proof.
  intros D I E. destruct (exchange_on_one_stream _ _ _ _ _ _ _ _ E) as [_ M].
  split; [split; [exact (d_ids t s D i I)|exact M]|reflexivity].
Qed.

(** ** The written sequence is closed by the end of its lane *)

Lemma said_one who i e :
  (forall txt u fs, e <> XSay who i txt u fs) -> said who i [e] = [].
Proof.
  intros N. destruct e as [w j txt u fs| | | | | | | |]; try reflexivity.
  unfold said. cbn [flat_map].
  destruct (same_side w who && (j =? i)) eqn:Q; [|reflexivity].
  apply andb_true_iff in Q as [Q1 Q2].
  apply same_side_iff in Q1. apply Nat.eqb_eq in Q2. subst.
  exfalso. exact (N txt u fs eq_refl).
Qed.

Lemma said_nil who i t :
  (forall txt u fs, ~ In (XSay who i txt u fs) t) -> said who i t = [].
Proof.
  induction t as [|e t IH]; intros N; [reflexivity|].
  assert (T : said who i t = []).
  { apply IH. intros txt u fs J. exact (N txt u fs (or_intror J)). }
  change (e :: t) with ([e] ++ t). rewrite said_app, T, app_nil_r.
  apply said_one. intros txt u fs Eq. exact (N txt u fs (or_introl Eq)).
Qed.

Lemma split_say t1 t2 a b s who i txt u fs :
  XRun (t1 ++ XFin who i :: t2) s -> t2 = a ++ XSay who i txt u fs :: b -> False.
Proof.
  intros R ->.
  assert (E : t1 ++ XFin who i :: (a ++ XSay who i txt u fs :: b)
              = (t1 ++ XFin who i :: a ++ [XSay who i txt u fs]) ++ b).
  { rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  rewrite E in R. destruct (xrun_prefix _ _ _ R) as [s0 R0].
  exact (no_more_after_fin t1 a s0 who i txt u fs R0).
Qed.

Lemma split_say_reset t1 t2 a b s who i txt u fs :
  XRun (t1 ++ XReset who i :: t2) s -> t2 = a ++ XSay who i txt u fs :: b -> False.
Proof.
  intros R ->.
  assert (E : t1 ++ XReset who i :: (a ++ XSay who i txt u fs :: b)
              = (t1 ++ XReset who i :: a ++ [XSay who i txt u fs]) ++ b).
  { rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  rewrite E in R. destruct (xrun_prefix _ _ _ R) as [s0 R0].
  exact (no_more_after_reset t1 a s0 who i txt u fs R0).
Qed.

Theorem closed_after_fin t1 t2 s who i :
  XRun (t1 ++ XFin who i :: t2) s ->
  said who i (t1 ++ XFin who i :: t2) = said who i t1.
Proof.
  intros R. rewrite said_app.
  assert (Z : said who i (XFin who i :: t2) = []).
  { apply said_nil. intros txt u fs J. destruct J as [Eq|J]; [discriminate Eq|].
    apply in_split in J as (a & b & Ea).
    exact (split_say t1 t2 a b s who i txt u fs R Ea). }
  rewrite Z, app_nil_r. reflexivity.
Qed.

Theorem closed_after_reset t1 t2 s who i :
  XRun (t1 ++ XReset who i :: t2) s ->
  said who i (t1 ++ XReset who i :: t2) = said who i t1.
Proof.
  intros R. rewrite said_app.
  assert (Z : said who i (XReset who i :: t2) = []).
  { apply said_nil. intros txt u fs J. destruct J as [Eq|J]; [discriminate Eq|].
    apply in_split in J as (a & b & Ea).
    exact (split_say_reset t1 t2 a b s who i txt u fs R Ea). }
  rewrite Z, app_nil_r. reflexivity.
Qed.

Corollary frames_closed_after_fin t1 t2 s who i :
  XRun (t1 ++ XFin who i :: t2) s ->
  said_frames who i (t1 ++ XFin who i :: t2) = said_frames who i t1.
Proof. intros R. unfold said_frames. rewrite (closed_after_fin t1 t2 s who i R). reflexivity. Qed.

Corollary frames_closed_after_reset t1 t2 s who i :
  XRun (t1 ++ XReset who i :: t2) s ->
  said_frames who i (t1 ++ XReset who i :: t2) = said_frames who i t1.
Proof. intros R. unfold said_frames. rewrite (closed_after_reset t1 t2 s who i R). reflexivity. Qed.

(** ** The domain does not give a message *)

Definition t_bare : list xev := [XFin AtClient 0].

Theorem bare_is_a_run : exists s, H3Dom t_bare s.
Proof.
  eexists. split.
  - apply xgo_ok. vm_compute. reflexivity.
  - intros i J. cbn in J. destruct J as [<-|[]]. apply legal_small. lia.
Qed.

Theorem bare_has_no_instance :
  In 0 (sids t_bare)
  /\ said_frames AtClient 0 t_bare = []
  /\ said_frames AtServer 0 t_bare = [].
Proof. split; [cbn; left; reflexivity|]. split; reflexivity. Qed.
