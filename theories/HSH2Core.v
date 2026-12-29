(** * HS651: the message life cycle HTTP/2 supplies, and a legal reset
      beside it

    Protocol facts first, as the review asked: these do not depend on a
    candidate core.  What is checked here is the life of an exchange on
    one stream - any number of interim messages, at most one final one -
    against SD-2.0's own phase machine ([TRDown.phase], [TRDown.moves]),
    which is used unchanged.  HTTP/2's own stream state machine does not
    carry that life: a stream stays [Open] while several field sections
    go out.  So the commitments have to be read off the *messages*, which
    HTTP/2 cuts by the status class ([HFXH2Msg.parts],
    [HFXH2Msg.interim_unit]).

    - [said_subs]: the commitments of one end on one stream, read off its
      own message cutting: an [Open] for each message, carrying the
      *kind* of that message - final or interim, which is the status
      class (F306) - and a [Close] where the message is whole.  Ending
      the stream is a different fact, and it is what [Close] says; HS644
      proved the two come apart on a message that is not whole
      ([HSH2Src.final_before_end], and [final_before_end_subs] here is
      the regression for it).
    - [subs_front] (F306): reading more of a stream only adds
      commitments - what was read off before is still a beginning of
      what is read off now.  Its hypothesis is what an execution gives:
      nothing is said on a stream after the unit that ends it.  With the
      flag taken from END_STREAM instead of the kind this would fail:
      an [Open false] already read off would have to become [Open true].
    - [said_living]: that sequence is living in SD-2.0's own sense
      ([TRDown.Living] of the tale that holds just those commitments);
      [sub_phase_tale] says the phase computed here is [TRDown.phase_of]
      itself.  What this says is about the shape the cutting produces;
      that the cutting matches the response instances of an actual
      execution is a separate obligation, not proved here (F307).
    - [phase_ends]: when the last message of the stream carries
      END_STREAM, the phase is [Finished].
    - [subs_shape], [no_tunnel]: the cutting yields openings and
      closings and nothing else - no giving up, no [Tunnel].  A reset is
      in the execution, but beside the messages ([HSH2Proj.own_rst]); a
      tunnel (CONNECT) is not in this layer of the model at all.

    And the case that has to be read carefully (F305).  HF-X's [early] is
    a legal HTTP/2 execution in which the server sends a whole final
    response and *then* RST_STREAM with NO_ERROR on the same stream - RFC
    9113 Section 8.1's own case, where the server asks the client to stop
    sending a request body it does not need, and the client must keep the
    response it already has.  [early_final_then_reset] states what is
    proved: the answer has ended, the reset was sent, and the
    commitments stand at [Finished].  [nothing_after_final] adds that
    out of [Finished] there is no move at all - so *if* that reset were
    recorded as the exchange giving up, the sequence would have no
    phase.  That "if" is not settled here: the server answered in full,
    what it asks to stop is the request direction, and the reading to
    try first is an abort of the request's transmission with the
    response exchange's completion kept.  So nothing in this file says
    that [TRDown.Living] rejects a legal HTTP/2 execution.
    [reset_after_done_allowed] shows the protocol's own state machine
    permits the step.

    Where a response was made is not in the connection events at all:
    [HSH2Bound.origin_not_from_conns] says no predicate of them decides
    HF-X's [Right2].  How that stands to [TRDown.Made], which asks for an
    upstream connection, a read, an exchange and a finality, is not
    proved either way - evidence of unrecoverability, with the
    correspondence itself open (F308).

    No axiom; no file of HF, HF-X, HCC-X, SD-2.0 or another line is
    changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Proj HSH2Src HSH2Both HSH2Stop HSH2Cond.
From FvHttp Require TRDown HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** The phase of one stream, as SD-2.0 computes it *)
(** [TRDown.next] on a tale that holds commitments only. *)
Definition sub_next (i : nat) (o : option TRDown.phase) (s : TRDown.sub) : option TRDown.phase :=
  match o with
  | None => None
  | Some p => if TRDown.sub_to s =? i then TRDown.moves p s else Some p
  end.
Definition sub_phase_at (p : TRDown.phase) (i : nat) (ss : list TRDown.sub) : option TRDown.phase :=
  fold_left (sub_next i) ss (Some p).
Definition sub_phase (i : nat) (ss : list TRDown.sub) : option TRDown.phase := sub_phase_at TRDown.Ready i ss.

Lemma sub_none i ss : fold_left (sub_next i) ss None = None.
Proof. induction ss as [|s ss IH]; [reflexivity|exact IH]. Qed.

Lemma sub_phase_app p i a b :
  sub_phase_at p i (a ++ b) = match sub_phase_at p i a with None => None | Some q => sub_phase_at q i b end.
Proof.
  unfold sub_phase_at. rewrite fold_left_app. destruct (fold_left (sub_next i) a (Some p)) as [q|]; [reflexivity|apply sub_none].
Qed.

(** It is [TRDown]'s own phase, on the tale of those commitments. *)
Lemma sub_phase_tale i ss : sub_phase i ss = TRDown.phase_of i (map TRDown.Sub ss).
Proof.
  unfold sub_phase, sub_phase_at, TRDown.phase_of.
  generalize (Some TRDown.Ready) as o. induction ss as [|s ss IH]; intros o; [reflexivity|].
  cbn [map fold_left]. rewrite <- IH. destruct o as [p|]; reflexivity.
Qed.

(** One commitment on its own stream. *)
Lemma step_open i p l : sub_next i (Some p) (TRDown.Open i l None) = TRDown.moves p (TRDown.Open i l None).
Proof. cbn [sub_next TRDown.sub_to]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma step_close i p : sub_next i (Some p) (TRDown.Close i) = TRDown.moves p (TRDown.Close i).
Proof. cbn [sub_next TRDown.sub_to]. rewrite Nat.eqb_refl. reflexivity. Qed.
(** A message opened and given whole; and one still going. *)
Lemma ready_msg i l : sub_phase_at TRDown.Ready i [TRDown.Open i l None; TRDown.Close i] = Some (if l then TRDown.Finished else TRDown.Ready).
Proof. unfold sub_phase_at. cbn [fold_left]. rewrite step_open. cbn [TRDown.moves]. rewrite step_close. reflexivity. Qed.
Lemma ready_open i l : sub_phase_at TRDown.Ready i [TRDown.Open i l None] = Some (TRDown.Sending l).
Proof. unfold sub_phase_at. cbn [fold_left]. rewrite step_open. reflexivity. Qed.

(** ** The commitments HTTP/2's own cutting of a stream yields *)
(** A message is closed when it ends the stream, or is an interim head
    on its own - which is all an interim response is. *)
Definition closed_b (m : list uinst) : bool := EndsStream m || InterimResp m.
Definition subs_of (i : nat) (ms : list (list uinst)) : list TRDown.sub :=
  flat_map (fun m => TRDown.Open i (FinalResp m) None :: (if closed_b m then [TRDown.Close i] else [])) ms.
Definition said_subs (who : endpoint) (i : nat) (t : list wev) : list TRDown.sub :=
  subs_of i (parts (said_units who i t)).
Lemma subs_nil i : subs_of i [] = [].
Proof. reflexivity. Qed.
Lemma subs_cons i m ms :
  subs_of i (m :: ms) = (TRDown.Open i (FinalResp m) None :: (if closed_b m then [TRDown.Close i] else [])) ++ subs_of i ms.
Proof. reflexivity. Qed.

Lemma subs_to i ms s : In s (subs_of i ms) -> TRDown.sub_to s = i.
Proof.
  induction ms as [|m ms IH]; [intros []|]. cbn [subs_of flat_map]. rewrite in_app_iff.
  intros [I|I]; [|exact (IH I)]. destruct I as [<-|I]; [reflexivity|].
  destruct (closed_b m); [destruct I as [<-|[]]; reflexivity|destruct I].
Qed.

(** The last unit of a stream is the last unit of its last message. *)
Lemma ends_cons u us : us <> [] -> EndsStream (u :: us) = EndsStream us.
Proof.
  destruct us as [|x us]; [intros N; exfalso; exact (N eq_refl)|intros _].
  unfold EndsStream. cbn [rev]. destruct (rev us ++ [x]) as [|a l] eqn:E.
  - exfalso. destruct (rev us); cbn in E; discriminate E.
  - reflexivity.
Qed.

(** ** F306: the projection keeps the prefix order *)
(** More of a stream only adds commitments; what was read off before is
    still a beginning of what is read off now.  The hypothesis is what an
    execution gives: nothing is said on a stream after the unit that ends
    it ([HFXH2Msg.after_fin]).  Without it the last message could gain a
    unit after its END_STREAM, and its [Close] would have to be taken
    back. *)
Theorem subs_front i us vs :
  (EndsStream us = true -> vs = []) ->
  exists r, subs_of i (parts (us ++ vs)) = subs_of i (parts us) ++ r.
Proof.
  revert vs. induction us as [|u us IH]; intros vs H.
  - exists (subs_of i (parts vs)). reflexivity.
  - cbn [app parts]. destruct (interim_unit u) eqn:J.
    + assert (Hi : EndsStream us = true -> vs = []).
      { intros K. destruct us as [|y us']; [discriminate K|].
        apply H. rewrite (ends_cons u (y :: us') ltac:(discriminate)). exact K. }
      destruct (IH vs Hi) as (r & E). exists r.
      rewrite !subs_cons, E, app_assoc. reflexivity.
    + assert (K : FinalResp (u :: (us ++ vs)) = FinalResp (u :: us))
        by (unfold FinalResp, InterimResp; cbn [hd]; reflexivity).
      destruct (EndsStream (u :: us)) eqn:Eu.
      * rewrite (H eq_refl), app_nil_r. exists []. rewrite app_nil_r. reflexivity.
      * exists (if closed_b (u :: (us ++ vs)) then [TRDown.Close i] else []).
        assert (C : closed_b (u :: us) = false)
          by (unfold closed_b, InterimResp; cbn [hd]; rewrite Eu, J; reflexivity).
        rewrite !subs_cons, subs_nil, K, C, !app_nil_r. reflexivity.
Qed.

(** ** The life of a stream is in the execution *)
Lemma living_parts i us : sub_phase i (subs_of i (parts us)) <> None.
Proof.
  induction us as [|u us IH]; [cbn; discriminate|].
  cbn [parts]. destruct (interim_unit u) eqn:J.
  - assert (E : FinalResp [u] = false) by (unfold FinalResp, InterimResp; cbn [hd]; rewrite J; reflexivity).
    assert (C : closed_b [u] = true) by (unfold closed_b, InterimResp; cbn [hd]; rewrite J; apply orb_true_r).
    change (subs_of i ([u] :: parts us)) with ((TRDown.Open i (FinalResp [u]) None :: (if closed_b [u] then [TRDown.Close i] else [])) ++ subs_of i (parts us)).
    rewrite E, C. unfold sub_phase. rewrite sub_phase_app.
    cbn [app]. rewrite ready_msg. exact IH.
  - cbn [subs_of flat_map app]. unfold sub_phase. destruct (closed_b (u :: us)).
    + rewrite ready_msg. destruct (FinalResp (u :: us)); discriminate.
    + rewrite ready_open. discriminate.
Qed.

(** Another stream's phase is untouched. *)
Lemma other_stream p j i ss : (forall s, In s ss -> TRDown.sub_to s = i) -> j <> i -> sub_phase_at p j ss = Some p.
Proof.
  revert p. induction ss as [|s ss IH]; intros p A N; [reflexivity|].
  unfold sub_phase_at. cbn [fold_left sub_next].
  rewrite (A s (or_introl eq_refl)).
  assert (E : (i =? j) = false) by (apply Nat.eqb_neq; intros <-; exact (N eq_refl)).
  rewrite E. apply IH; [intros z Z; exact (A z (or_intror Z))|exact N].
Qed.

(** So the commitments of one end on one stream are living in SD-2.0's
    own sense. *)
Theorem said_living who i t : TRDown.Living (map TRDown.Sub (said_subs who i t)).
Proof.
  intros j. rewrite <- sub_phase_tale. destruct (Nat.eq_dec j i) as [->|N].
  - unfold said_subs. apply living_parts.
  - unfold sub_phase, said_subs. rewrite (other_stream _ _ _ _ (fun s S => subs_to _ _ _ S) N). discriminate.
Qed.

(** When the stream's last message carries END_STREAM, the phase is
    [Finished]: the exchange is over, and SD-2.0 sees that it is. *)
Theorem phase_ends i us : forall ms m, parts us = ms ++ [m] -> EndsStream m = true ->
  sub_phase i (subs_of i (parts us)) = Some TRDown.Finished.
Proof.
  induction us as [|u us IH]; intros ms m E F.
  - cbn [parts] in E. destruct ms; discriminate E.
  - cbn [parts] in E |- *. destruct (interim_unit u) eqn:J.
    + destruct ms as [|m0 ms]; cbn [app] in E; injection E as E1 E2.
      * subst m. unfold EndsStream in F. cbn [rev app] in F. rewrite (interim_not_fin _ J) in F. discriminate F.
      * assert (Ef : FinalResp [u] = false) by (unfold FinalResp, InterimResp; cbn [hd]; rewrite J; reflexivity).
        assert (C : closed_b [u] = true) by (unfold closed_b, InterimResp; cbn [hd]; rewrite J; apply orb_true_r).
        change (subs_of i ([u] :: parts us)) with ((TRDown.Open i (FinalResp [u]) None :: (if closed_b [u] then [TRDown.Close i] else [])) ++ subs_of i (parts us)).
        rewrite Ef, C. unfold sub_phase. rewrite sub_phase_app.
        cbn [app]. rewrite ready_msg. exact (IH _ _ E2 F).
    + destruct ms as [|m0 ms]; cbn [app] in E; [injection E as E1|injection E as E1 E2; destruct ms; discriminate E2].
      subst m. cbn [subs_of flat_map app].
      assert (C : closed_b (u :: us) = true) by (unfold closed_b; rewrite F; reflexivity).
      assert (Fk : FinalResp (u :: us) = true) by (unfold FinalResp, InterimResp; cbn [hd]; rewrite J; reflexivity).
      rewrite C. unfold sub_phase. rewrite ready_msg, Fk. reflexivity.
Qed.

(** ** What the cutting does not hold *)
(** Openings and closings, and nothing else. *)
Theorem subs_shape i ms s : In s (subs_of i ms) -> (exists l, s = TRDown.Open i l None) \/ s = TRDown.Close i.
Proof.
  induction ms as [|m ms IH]; [intros []|]. cbn [subs_of flat_map]. rewrite in_app_iff.
  intros [I|I]; [|exact (IH I)]. destruct I as [<-|I]; [left; exists (FinalResp m); reflexivity|].
  destruct (closed_b m); [destruct I as [<-|[]]; right; reflexivity|destruct I].
Qed.
Theorem no_tunnel i ms j : ~ In (TRDown.Tunnel j) (subs_of i ms).
Proof.
  induction ms as [|m ms IH]; [intros []|]. cbn [subs_of flat_map]. rewrite in_app_iff.
  intros [I|I]; [|exact (IH I)]. destruct I as [E|I]; [discriminate E|].
  destruct (closed_b m); [destruct I as [E|[]]; discriminate E|destruct I].
Qed.

(** ** F306 regression: final in kind, and not ended *)
(** HF-X's [gives_up]: the server's answer on stream 1 is a 200 whose
    body is still going, so it is final in kind and has not ended the
    stream ([HSH2Src.final_before_end]).  The projection now records
    that: one opening, marked final, with no closing yet - where the
    flag read off END_STREAM would have marked it as not final and then
    had to change its mind. *)
Theorem final_before_end_subs :
  said_subs Server 1 (told gives_up) = [TRDown.Open 1 true None] /\
  sub_phase 1 (said_subs Server 1 (told gives_up)) = Some (TRDown.Sending true).
Proof.
  assert (E : said_subs Server 1 (told gives_up) = [TRDown.Open 1 true None]) by (vm_compute; reflexivity).
  split; [exact E|]. rewrite E. unfold sub_phase. apply ready_open.
Qed.

(** ** A legal reset after a complete response (F305) *)
(** RFC 9113 Section 8.1: a server may answer in full before the request
    has ended, and then ask the client to stop sending with RST_STREAM
    (NO_ERROR); the client must not discard the response it already has.
    HF-X's [early] is such an execution, and the protocol's own state
    machine permits that step. *)
Theorem reset_after_done_allowed :
  advance Server HalfLocal Local Reset = Some HFH2Push.Closed /\
  advance Server HFH2Push.Closed Local Reset = None.
Proof. split; reflexivity. Qed.

Theorem early_is_a_run : WRun lim top (told early) (ends_in early).
Proof. exact (proj1 answered_early). Qed.

(** Out of [Finished] there is no move at all, whichever commitment
    comes next on that stream. *)
Theorem nothing_after_final s : TRDown.moves TRDown.Finished s = None.
Proof. destruct s; reflexivity. Qed.
Theorem nothing_after_final_here i s : TRDown.sub_to s = i -> sub_phase_at TRDown.Finished i [s] = None.
Proof.
  intros E. unfold sub_phase_at. cbn [fold_left sub_next]. rewrite E, Nat.eqb_refl.
  apply nothing_after_final.
Qed.

(** What is proved about that execution, and no more (F305): the answer
    on that stream has ended, the server did send a reset there, and the
    commitments read off its messages stand at [Finished].  With
    [nothing_after_final], it follows that *if* that reset were recorded
    as the exchange giving up, the sequence would have no phase.

    That "if" is the whole question, and this file does not settle it.
    The server answered in full; what it asks to stop is the request
    direction, and the response exchange is complete.  So the reading to
    try first is an abort of the request's transmission with the
    response exchange's completion kept - not the exchange giving up.
    Until that mapping is settled, nothing here says that [TRDown.Living]
    rejects a legal HTTP/2 execution; what is registered is the three
    facts below and the conditional step. *)
Theorem early_final_then_reset :
  EndsStream (said_units Server 1 (told early)) = true /\
  own_rst Server (told early) 1 = true /\
  sub_phase 1 (said_subs Server 1 (told early)) = Some TRDown.Finished.
Proof.
  split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.
