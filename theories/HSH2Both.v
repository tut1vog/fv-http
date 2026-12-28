(** * HS645: the two ends of one execution read the same messages
      (F291, F292; proposition B)

    HS-VI-B's addendum showed that the frames of one stream are not
    free of the others: HPACK's table belongs to the connection, so the
    same field block can mean different things after different
    histories ([HSH2Weave.shared_state_matters]).  That rules out an
    unconditional interleaving theorem across executions (proposition
    A).  It does not touch the property the protocol is supposed to
    give, which is about one execution: while both ends keep the shared
    state as the rules say, they make the same thing of what crossed
    the wire (proposition B).  That is HF-X-V's subject
    ([HFXH2Same.same_frames]: two decoders of the same octets, from the
    same table, agree, whatever sizes or limits each chose), and HF-X
    carries it to the unit level in [HFXH2Msg.kept_said].

    This file states proposition B in the form the safety observation
    needs, and then makes E1 and E2 general - they were computed on two
    executions in HS641's addendum:

    - [both_front]: in every wire run, on every stream, what one end
      *kept* is, event for event, the beginning of what the other end
      said there; nothing is asked of the tables, and nothing is
      assumed about the other streams;
    - [chrono_sreq], [chrono_srsp]: the order-keeping projection of a
      run gives, per stream, exactly the client's own said and kept
      events;
    - [e1_general], [e2_general]: so for every run the requests the
      observation shows on a stream are what the server kept there plus
      a tail, and the responses the server framed there are what the
      client kept plus a tail.  With the tail empty these are E1 and E2;
    - [normal_front]: the same two conclusions straight from
      [HSH2Origin.H2Normal], where each end has its own policy and
      limit, on the wire witness that domain gives.

    What the tail is (F297).  It is *not* only what has not been read
    yet.  [kept_units] counts what the reading end kept, so the tail
    holds both the events still to come and the events that end read
    and did not keep - a stream it had reset, for instance:
    [HFXH2Ex.other_goes_on] is such a run, where the client resets
    stream 1 and then goes on reading what the server says there
    without keeping it.  So a non-empty tail is not by itself a loss of
    communication, and the premise of [e1_read_all] and [e2_read_all]
    is only that the two projected event lists are of equal length.

    F292 is respected throughout: executions are compared through
    [events_of], never through [uinst], whose [u_from] and [u_to] are
    positions in one connection's frame sequence.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ex XOne XOneH2 HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj.
From FvHttp Require HFH2Frames XH2.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Proposition B at the event level *)

Lemma events_app a b : events_of (a ++ b) = events_of a ++ events_of b.
Proof. apply flat_map_app. Qed.

Theorem both_front pol limit t s who i :
  WRun pol limit t s ->
  exists rest, events_of (said_units (other who) i t) = events_of (kept_units who i t) ++ rest.
Proof.
  intros R. destruct (kept_said _ _ _ _ who i R) as (r & Er).
  exists (events_of r). rewrite Er. apply events_app.
Qed.

(** ** The order-keeping projection, per stream *)

Definition obs_from (l : list uev) : list observation :=
  flat_map (fun e => match e with
    | USay Client _ i (Msg x) => [Frame Local i x]
    | URead Client _ i (Msg x) true => [Frame Remote i x]
    | _ => [] end) l.

Lemma obs_chrono_from t : obs_chrono t = obs_from (units_of t).
Proof. reflexivity. Qed.

Lemma half_app d a b : half d (a ++ b) = half d a ++ half d b.
Proof. unfold half. apply flat_map_app. Qed.

Lemma obs_from_app a b : obs_from (a ++ b) = obs_from a ++ obs_from b.
Proof. unfold obs_from. apply flat_map_app. Qed.

Lemma says_app who a b : says who (a ++ b) = says who a ++ says who b.
Proof. unfold says. apply flat_map_app. Qed.

Lemma hears_app who a b : hears who (a ++ b) = hears who a ++ hears who b.
Proof. unfold hears. apply flat_map_app. Qed.

Lemma half_local_from l : half Local (obs_from l) = msgs (says Client l).
Proof.
  induction l as [|e l IH]; [reflexivity|].
  change (e :: l) with ([e] ++ l).
  rewrite obs_from_app, half_app, IH, says_app, msgs_app. f_equal.
  destruct e as [who n i x|who n i x kept|who|who];
    [destruct who, x|destruct who, x, kept|destruct who|destruct who]; reflexivity.
Qed.

Lemma half_remote_from l :
  half Remote (obs_from l) = msgs (map fst (filter snd (hears Client l))).
Proof.
  induction l as [|e l IH]; [reflexivity|].
  change (e :: l) with ([e] ++ l).
  rewrite obs_from_app, half_app, IH, hears_app, filter_app, map_app, msgs_app. f_equal.
  destruct e as [who n i x|who n i x kept|who|who];
    [destruct who, x|destruct who, x, kept|destruct who|destruct who]; reflexivity.
Qed.

(** ** From the projection to the client's own events *)

Lemma combine_filter {A B : Type} (f : A -> B) (xs : list A) (ys : list (B * bool)) :
  map f xs = map fst ys ->
  map f (map fst (filter snd (combine xs (map snd ys)))) = map fst (filter snd ys).
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|[y b] ys] E; cbn in E |- *; try discriminate; [reflexivity|].
  injection E as Ef E. destruct b; cbn [filter map fst snd].
  - rewrite Ef. f_equal. exact (IH ys E).
  - exact (IH ys E).
Qed.

(** What the client said on a stream, as the projection shows it. *)
Theorem chrono_sreq pol limit t s i :
  WRun pol limit t s -> XH2.sreq (obs_chrono t) i = events_of (said_units Client i t).
Proof.
  intros R. unfold XH2.sreq. rewrite obs_chrono_from, half_local_from.
  unfold said_units. rewrite events_project, uinsts_carried.
  rewrite (proj1 (carried_units _ _ _ _ R Client)). reflexivity.
Qed.

(** And what it kept there. *)
Theorem chrono_srsp pol limit t s i :
  WRun pol limit t s -> XH2.srsp (obs_chrono t) i = events_of (kept_units Client i t).
Proof.
  intros R. unfold XH2.srsp. rewrite obs_chrono_from, half_remote_from.
  unfold kept_units, flags_of. rewrite events_project.
  rewrite (combine_filter (fun u => (u_sid u, u_item u)) (read_units Client t) (hears Client (units_of t)));
    [reflexivity|].
  unfold read_units. rewrite uinsts_carried, (proj2 (carried_units _ _ _ _ R Client)). reflexivity.
Qed.

(** ** E1 and E2, for every run *)

(** The requests the observation shows on a stream are what the server
    read there, plus whatever has not been read. *)
Theorem e1_general pol limit t s i :
  WRun pol limit t s ->
  exists rest, XH2.sreq (obs_chrono t) i = sreq_evs t i ++ rest.
Proof.
  intros R. destruct (both_front pol limit t s Server i R) as (rest & E).
  exists rest. rewrite (chrono_sreq _ _ _ _ _ R). unfold sreq_evs. exact E.
Qed.

(** The responses the server framed on a stream are what the client
    read there, plus whatever has not been read. *)
Theorem e2_general pol limit t s i :
  WRun pol limit t s ->
  exists rest, srsp_evs t i = XH2.srsp (obs_chrono t) i ++ rest.
Proof.
  intros R. destruct (both_front pol limit t s Client i R) as (rest & E).
  exists rest. rewrite (chrono_srsp _ _ _ _ _ R). unfold srsp_evs. exact E.
Qed.

(** With the two projections of equal length, the tail is empty and
    these are E1 and E2 themselves.  The premise is a count of message
    events on that stream, not a claim that everything was read. *)
Corollary e1_read_all pol limit t s i :
  WRun pol limit t s -> length (XH2.sreq (obs_chrono t) i) = length (sreq_evs t i) ->
  XH2.sreq (obs_chrono t) i = sreq_evs t i.
Proof.
  intros R L. destruct (e1_general _ _ _ _ i R) as (rest & E).
  rewrite E in L |- *. rewrite length_app in L.
  destruct rest as [|x rest]; [apply app_nil_r|cbn in L; lia].
Qed.

Corollary e2_read_all pol limit t s i :
  WRun pol limit t s -> length (srsp_evs t i) = length (XH2.srsp (obs_chrono t) i) ->
  srsp_evs t i = XH2.srsp (obs_chrono t) i.
Proof.
  intros R L. destruct (e2_general _ _ _ _ i R) as (rest & E).
  rewrite E in L |- *. rewrite length_app in L.
  destruct rest as [|x rest]; [apply app_nil_r|cbn in L; lia].
Qed.

(** ** The computed cases are instances of these *)

(** HS641's E1 and HS642's, now out of the general theorem rather than
    out of a computation on the observation. *)
Theorem one_e1_general : XH2.sreq (obs_chrono (told one)) 1 = sreq_evs (told one) 1.
Proof.
  apply (e1_read_all lim top (told one) (ends_in one));
    [apply told_runs; vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

Theorem two_e1_general :
  XH2.sreq (obs_chrono (told two)) 1 = sreq_evs (told two) 1 /\
  XH2.sreq (obs_chrono (told two)) 3 = sreq_evs (told two) 3.
Proof.
  pose proof (told_runs two ltac:(vm_compute; reflexivity)) as R.
  split; apply (e1_read_all lim top (told two) (ends_in two)); solve [exact R|vm_compute; reflexivity].
Qed.

Theorem two_e2_general :
  srsp_evs (told two) 1 = XH2.srsp (obs_chrono (told two)) 1 /\
  srsp_evs (told two) 3 = XH2.srsp (obs_chrono (told two)) 3.
Proof.
  pose proof (told_runs two ltac:(vm_compute; reflexivity)) as R.
  split; apply (e2_read_all lim top (told two) (ends_in two)); solve [exact R|vm_compute; reflexivity].
Qed.

(** ** F298: straight from the domain where each end chooses its own

    [HSH2Origin.H2Normal] is the domain in which each end has its own
    policy and limit; its conversion ([HSH2Origin.h2_stream_front],
    through [HFXH2Msg.kept_said] and the wire invariants behind it)
    hands back a wire run of the same events.  On that same witness
    both prefix conclusions hold, and the correspondence with the
    original execution is kept ([map shape h = filter no_refusal t]). *)

Theorem normal_front pol limit big (wide : forall e, (limit e <= big)%Z) t s L :
  H2Normal pol limit t s L ->
  exists h w, WRun HFHpack.arbitrary big h w /\ map shape h = filter no_refusal t /\
    forall i, (exists rest, XH2.sreq (obs_chrono h) i = sreq_evs h i ++ rest) /\
              (exists rest, srsp_evs h i = XH2.srsp (obs_chrono h) i ++ rest).
Proof.
  intros N. destruct (h2_stream_front pol limit big wide t s L N) as (h & w & Rw & Es & _).
  exists h, w. split; [exact Rw|]. split; [exact Es|].
  intros i. split; [exact (e1_general _ _ _ _ i Rw)|exact (e2_general _ _ _ _ i Rw)].
Qed.

(** ** What is still not proved

    - the agreement here is about what crossed the wire: [HFXH2Wire]
      only has runs in which a frame is read as it was said, which is
      where HF-X put the two ends' table discipline ([HFXH2Same]).  An
      execution in which an end breaks that discipline is outside this
      statement, not shown safe by it;
    - [e1_general] and [e2_general] leave a tail, which may be events
      not read yet or events read and not kept (F297); the corollaries
      close it by a length check on the run, not by a protocol
      argument, and which terminations make it empty is HS646's
      question;
    - nothing here is said about proposition A - whether another
      interleaving of other streams would give the same messages - and
      [HSH2Weave.shared_state_matters] says it is not free;
    - the audit-faithfulness gap of HS641's addendum stays: HF defines
      no map from a run to an observation, so [obs_chrono] is still
      HS's own projection. *)
