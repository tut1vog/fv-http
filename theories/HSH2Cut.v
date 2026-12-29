(** * HS653: the cutting against the execution (F307)

    [HSH2Core.said_living] says what shape the cutting produces, and
    needs no execution to say it.  The obligation the review named is the
    other half: that the messages the cutting hands back are the response
    instances an actual execution has.  Three things were asked for, and
    here they are.

    - Nothing is left out.  [HFXH2Msg.parts_all] already says the
      messages of a stream, put back together, are that stream; so every
      unit an end said there is in exactly one message.
    - Two final responses are not merged into one - in a precise sense,
      and only in that sense.  [at_most_one_final]: the cutting hands
      back at most one message that is final in kind, whatever the list.
      [nothing_after_whole]: on a run nothing is said on a stream after
      the unit that ends it (HF-X's [HFXH2Msg.after_fin], lifted here
      from items to instances), so a second response cannot follow a
      response that ended the stream, and there is nothing after a
      message's end to hide either.
      What this does *not* exclude, and the scope has to say so: a
      second field section while the first response has *not* ended the
      stream.  [nothing_follows_an_end] is the sharp form - a unit that
      has a successor on that stream did not carry END_STREAM - so a
      merged pair could only arise there.  What rules that out is the
      grammar of a message (a response is one field section, then its
      body, then at most a trailer section), and [HFXH2Unit] leaves the
      grammar of messages out by design, so it is not a fact of this
      layer.  HF has the grammar itself ([HFH2Message.response],
      [HFH2Message.informational]); tying it to the cutting is work for
      another round, and until then the merge is excluded after
      END_STREAM and not before it.

    And the use F306 was waiting for: [subs_front_run] discharges
    [HSH2Core.subs_front]'s hypothesis from the execution itself, so on
    any run that grows, the commitments read off a stream only grow -
    the projection keeps the prefix order with no side condition left to
    the reader.

    [cut_on_a_run] is the four facts in one statement.

    What is still not proved, and should not be read into this: that an
    endpoint's own idea of a response instance is this cutting.  The
    cutting is of what was said on the stream; an end that writes two
    final responses on one stream breaks the protocol before it breaks
    the cutting, and that is [nothing_after_whole]'s content, not a fact
    about endpoint internals.

    No axiom; no file of HF, HF-X, HCC-X, SD-2.0 or another line is
    changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Proj HSH2Src HSH2Both HSH2Stop HSH2Core.
From FvHttp Require TRDown HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** At most one message is final in kind, and it is the last *)
Theorem one_final_part us k m :
  nth_error (parts us) k = Some m -> InterimResp m = false -> S k = length (parts us).
Proof.
  revert k. induction us as [|u us IH]; intros k N I; [destruct k; discriminate N|].
  cbn [parts] in *. destruct (interim_unit u) eqn:J.
  - destruct k as [|k]; cbn [nth_error length] in *.
    + injection N as <-. unfold InterimResp in I. cbn [hd] in I. rewrite J in I. discriminate I.
    + f_equal. exact (IH _ N I).
  - destruct k as [|k]; [reflexivity|cbn in N; destruct k; discriminate N].
Qed.

Theorem at_most_one_final us k m k' m' :
  nth_error (parts us) k = Some m -> nth_error (parts us) k' = Some m' ->
  FinalResp m = true -> FinalResp m' = true -> k = k' /\ m = m'.
Proof.
  intros N N' F F'. unfold FinalResp in F, F'.
  apply negb_true_iff in F. apply negb_true_iff in F'.
  pose proof (one_final_part _ _ _ N F) as E. pose proof (one_final_part _ _ _ N' F') as E'.
  assert (K : k = k') by lia. split; [exact K|].
  subst k'. rewrite N in N'. injection N' as <-. reflexivity.
Qed.

(** ** Nothing is said on a stream after the unit that ends it *)
Lemma said_items pol limit t s who i : WRun pol limit t s ->
  on i (says who (units_of t)) = map u_item (said_units who i t).
Proof.
  intros R. unfold said_units.
  rewrite (proj1 (carried_units _ _ _ _ R who)), <- uinsts_carried, <- on_stream. reflexivity.
Qed.

Theorem nothing_after_whole pol limit t s who i m0 u r :
  WRun pol limit t s -> said_units who i t = m0 ++ u :: r -> fin_of (u_item u) = true -> r = [].
Proof.
  intros R E F.
  assert (Es : on i (says who (units_of t)) = map u_item m0 ++ u_item u :: map u_item r).
  { rewrite (said_items _ _ _ _ who i R), E, map_app. reflexivity. }
  destruct (after_fin _ _ _ _ (wire_units _ _ _ _ R) _ _ _ Es F) as [M _].
  destruct r; [reflexivity|discriminate M].
Qed.

(** A unit that has a successor on its stream did not end the stream.
    So the only place two final field sections could be cut into one
    message is before the first response has ended - which this layer's
    rules do not exclude, because the grammar of a message is left out of
    [HFXH2Unit]. *)
Corollary nothing_follows_an_end pol limit t s who i m0 u r :
  WRun pol limit t s -> said_units who i t = m0 ++ u :: r -> r <> [] -> fin_of (u_item u) = false.
Proof.
  intros R E N. destruct (fin_of (u_item u)) eqn:F; [|reflexivity].
  exfalso. exact (N (nothing_after_whole _ _ _ _ _ _ _ _ _ R E F)).
Qed.

(** ** The projection keeps the prefix order, with nothing left to assume *)
Lemma ends_split us : EndsStream us = true -> exists m0 u, us = m0 ++ [u] /\ fin_of (u_item u) = true.
Proof.
  unfold EndsStream. destruct (rev us) as [|u l] eqn:Q; [discriminate|intros F].
  exists (rev l), u. split; [|exact F].
  rewrite <- (rev_involutive us), Q. cbn [rev]. reflexivity.
Qed.

Lemma said_units_more who i t t' : exists vs, said_units who i (t ++ t') = said_units who i t ++ vs.
Proof.
  unfold said_units. rewrite said_app.
  destruct (uscan_more (said_ who t) (said_ who t')) as (us & E).
  rewrite E, stream_app. eexists. reflexivity.
Qed.

Theorem subs_front_run pol limit t t' s' who i :
  WRun pol limit (t ++ t') s' ->
  exists r, said_subs who i (t ++ t') = said_subs who i t ++ r.
Proof.
  intros R. destruct (said_units_more who i t t') as (vs & E).
  unfold said_subs. rewrite E.
  apply subs_front. intros K. destruct (ends_split _ K) as (m0 & u & Eu & F).
  refine (nothing_after_whole _ _ _ _ _ _ m0 u vs R _ F).
  rewrite E, Eu, <- app_assoc. reflexivity.
Qed.

(** ** The four facts in one statement *)
Theorem cut_on_a_run pol limit t s who i : WRun pol limit t s ->
  List.concat (parts (said_units who i t)) = said_units who i t /\
  (forall k m, nth_error (parts (said_units who i t)) k = Some m ->
     (exists u, m = [u] /\ interim_unit u = true) \/ InterimResp m = false) /\
  (forall k m k' m', nth_error (parts (said_units who i t)) k = Some m ->
     nth_error (parts (said_units who i t)) k' = Some m' ->
     FinalResp m = true -> FinalResp m' = true -> k = k' /\ m = m') /\
  (forall m0 u r, said_units who i t = m0 ++ u :: r -> fin_of (u_item u) = true -> r = []).
Proof.
  intros R. split; [apply parts_all|]. split; [intros k m N; exact (parts_head _ _ _ N)|].
  split; [intros k m k' m' N N' F F'; exact (at_most_one_final _ _ _ _ _ N N' F F')|].
  intros m0 u r E F. exact (nothing_after_whole _ _ _ _ _ _ _ _ _ R E F).
Qed.
