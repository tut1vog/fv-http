(** * HS656 (file HSH3Inst): the request stream's identity and the
      message instances on it

    HS655 froze the domain and showed what a stream identifier settles.
    This file puts the message instances of HTTP/3 on it.

    An instance of this domain is a lane of a request stream: the request
    is what the client says on stream [i], the response what the server
    says on the same [i] (RFC 9114 §4.1: the response is sent on the
    stream that carried the request).  So the instance is *named by the
    stream*, by both ends at once, and nothing of either end's own record
    goes into the name.

    - [frames_of], [said_frames], [heard_frames]: the frames of a lane,
      read off the units;
    - [frames_carried]: what an end has read of the frames of a stream is
      the start of what the other end has written there, once both ends
      read with HF's readers.  This is [HSH3Dom.units_carried] carried to
      the frames;
    - [exchange_on_one_stream], [instance_pairing]: HF's exchange of a
      request for a response ([HFH3Lifecycle.exchange]) lives on one
      stream: the response's identifier is the request's, and that
      identifier is a request stream of the domain.  The pairing of the
      two instances therefore needs **no attribution function and no
      endpoint record** - unlike HTTP/2, where the response instance had
      to be attributed ([HSH2Cond.attribution_forced], under audit
      faithfulness).  In HTTP/3 it is a transport fact;
    - [closed_after_fin], [closed_after_reset], [frames_closed_after_fin],
      [frames_closed_after_reset]: once an end has ended or abandoned its
      lane, the instance on it is closed - no frame is added to it later.

    The lane's frames ([said_frames]) and HF's message layer
    ([HFH3Lifecycle.exchange], whose request and response are lists of
    [HFH3Frames.event]) are two different things here: a frame carries a
    field *block*, an event carries the *fields*.  The bridge between them
    is QPACK, and it runs through another lane - which is why
    [instance_pairing] takes the exchange's two sides as given and says
    only what the identifier settles.  Connecting them is HS660's work,
    and it must treat the encoder stream's state as part of the execution
    semantics, not as a premise borrowed from HTTP/2.

    What the domain does *not* give is that an instance exists at all.
    [bare_is_a_run] is an execution of [HSH3Dom.H3Dom] in which stream 0
    is a legal request stream that carries no frame whatever, so whether
    the frames of a lane form a message ([HFH3Message.request_message],
    [HFH3Message.final_message]) is a premise of every later result and
    not a property of the domain. *)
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

(** ** An instance is a lane of a request stream *)

Record Inst := MkInst { i_stream : nat; i_side : side }.

Definition request_inst (i : nat) : Inst := MkInst i AtClient.
Definition response_inst (i : nat) : Inst := MkInst i AtServer.

Theorem instance_named_by_stream i j :
  request_inst i = request_inst j -> i = j.
Proof. intros E. injection E as E. exact E. Qed.

Theorem request_and_response_differ i : request_inst i <> response_inst i.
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

(** So on an execution of the domain the two instances of one exchange
    carry the same name, and that name is the stream identifier itself:
    no attribution function and no record of either end enters it. *)
Theorem instance_pairing t s i ext hop other q r m :
  H3Dom t s -> In i (sids t) ->
  exchange ext hop other i i q r m ->
  HSH3Dom.Request i /\ i_stream (request_inst i) = i_stream (response_inst i).
Proof.
  intros D I E. destruct (exchange_on_one_stream _ _ _ _ _ _ _ _ E) as [_ M].
  split; [split; [exact (d_ids t s D i I)|exact M]|reflexivity].
Qed.

(** ** An instance is closed by the end of its lane *)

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

(** ** The domain does not give an instance *)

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
