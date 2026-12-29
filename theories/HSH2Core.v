(** * HS651, HS652: SD-2.0's core on HTTP/2 executions - what the
      execution semantics keeps, and where it does not fit

    SD-2.0-II settled on [TRDown.Core2] as the core of the judgement.
    The question of this file is the one the review put first: does the
    HTTP/2 execution semantics keep the facts that definition needs?

    The part that can be checked here is [TRDown.Living], the life of an
    exchange: any number of interim messages, at most one final one, and
    nothing after it is over.  HTTP/2's own stream state machine does not
    carry that - a stream stays [Open] while several field sections go
    out - so the commitments have to be read off the *messages*, which
    HTTP/2 cuts by the status class ([HFXH2Msg.parts], [HFXH2Msg.interim_unit]).

    - [said_subs]: the commitments of one end on one stream, read off its
      own message cutting: an [Open] for each message, with its final
      flag, and a [Close] where the message is whole.
    - [said_living]: that sequence is living in SD-2.0's own sense
      ([TRDown.Living] of the tale that holds just those commitments).
      So the fact SD-2.0 needs is in the HTTP/2 execution - but it comes
      from the status class, not from the framing.
    - [phase_ends]: when the last message of the stream carries
      END_STREAM, the phase SD-2.0 computes is [Finished].

    And three places where it does not fit, each with its witness:

    - [subs_shape], [no_tunnel]: the message cutting yields openings and
      closings and nothing else - no giving up, no [Tunnel].  A reset is
      in the execution, but beside the messages ([HSH2Proj.own_rst]); a
      tunnel (CONNECT) is not in this layer of the model at all.
    - [early_breaks_living] (the one that matters): HF-X's [early] is a
      legal HTTP/2 execution in which the server sends a whole final
      response and *then* RST_STREAM with NO_ERROR on the same stream -
      RFC 9113 Section 8.1's own case, where the server asks the client
      to stop sending a request body it does not need.  There is no
      commitment at all that the reset could be recorded as:
      [nothing_after_final] says [TRDown.moves] has no move out of
      [Finished], whichever commitment comes next.  So [Living], as it
      stands, excludes an execution the protocol allows.
      [reset_after_done_allowed] shows the protocol's own state machine
      permits exactly that step.

    This is a finding for SD-2.0, not a repair: nothing of [TRDown] is
    changed here, and no file of another line is touched.  What it says
    is that [Living]'s [Stopped] has to be reachable from [Finished] (or
    the reset has to be some other commitment) if the core is to hold of
    HTTP/2 executions.

    [c2_sourced] is the other half of the answer, and HS649 settled it:
    [TRDown.Made] asks which read of which upstream connection a message
    was made of, and [HSH2Bound.origin_not_from_conns] says no predicate
    of the connection events decides that.  It is a fact of the
    endpoint's own record, which is where HF-X keeps it
    ([HFXH2Front.h2_origin]).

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
  flat_map (fun m => TRDown.Open i (EndsStream m) None :: (if closed_b m then [TRDown.Close i] else [])) ms.
Definition said_subs (who : endpoint) (i : nat) (t : list wev) : list TRDown.sub :=
  subs_of i (parts (said_units who i t)).
Lemma subs_to i ms s : In s (subs_of i ms) -> TRDown.sub_to s = i.
Proof.
  induction ms as [|m ms IH]; [intros []|]. cbn [subs_of flat_map]. rewrite in_app_iff.
  intros [I|I]; [|exact (IH I)]. destruct I as [<-|I]; [reflexivity|].
  destruct (closed_b m); [destruct I as [<-|[]]; reflexivity|destruct I].
Qed.

(** ** The life of a stream is in the execution *)
Lemma living_parts i us : sub_phase i (subs_of i (parts us)) <> None.
Proof.
  induction us as [|u us IH]; [cbn; discriminate|].
  cbn [parts]. destruct (interim_unit u) eqn:J.
  - assert (E : EndsStream [u] = false) by (unfold EndsStream; cbn [rev app]; exact (interim_not_fin _ J)).
    assert (C : closed_b [u] = true) by (unfold closed_b, InterimResp; cbn [hd]; rewrite J; apply orb_true_r).
    change (subs_of i ([u] :: parts us)) with ((TRDown.Open i (EndsStream [u]) None :: (if closed_b [u] then [TRDown.Close i] else [])) ++ subs_of i (parts us)).
    rewrite E, C. unfold sub_phase. rewrite sub_phase_app.
    cbn [app]. rewrite ready_msg. exact IH.
  - cbn [subs_of flat_map app]. unfold sub_phase. destruct (closed_b (u :: us)).
    + rewrite ready_msg. destruct (EndsStream (u :: us)); discriminate.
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
      * assert (Ef : EndsStream [u] = false) by (unfold EndsStream; cbn [rev app]; exact (interim_not_fin _ J)).
        assert (C : closed_b [u] = true) by (unfold closed_b, InterimResp; cbn [hd]; rewrite J; apply orb_true_r).
        change (subs_of i ([u] :: parts us)) with ((TRDown.Open i (EndsStream [u]) None :: (if closed_b [u] then [TRDown.Close i] else [])) ++ subs_of i (parts us)).
        rewrite Ef, C. unfold sub_phase. rewrite sub_phase_app.
        cbn [app]. rewrite ready_msg. exact (IH _ _ E2 F).
    + destruct ms as [|m0 ms]; cbn [app] in E; [injection E as E1|injection E as E1 E2; destruct ms; discriminate E2].
      subst m. cbn [subs_of flat_map app].
      assert (C : closed_b (u :: us) = true) by (unfold closed_b; rewrite F; reflexivity).
      rewrite C. unfold sub_phase. rewrite ready_msg, F. reflexivity.
Qed.

(** ** What the cutting does not hold *)
(** Openings and closings, and nothing else. *)
Theorem subs_shape i ms s : In s (subs_of i ms) -> (exists l, s = TRDown.Open i l None) \/ s = TRDown.Close i.
Proof.
  induction ms as [|m ms IH]; [intros []|]. cbn [subs_of flat_map]. rewrite in_app_iff.
  intros [I|I]; [|exact (IH I)]. destruct I as [<-|I]; [left; exists (EndsStream m); reflexivity|].
  destruct (closed_b m); [destruct I as [<-|[]]; right; reflexivity|destruct I].
Qed.
Theorem no_tunnel i ms j : ~ In (TRDown.Tunnel j) (subs_of i ms).
Proof.
  induction ms as [|m ms IH]; [intros []|]. cbn [subs_of flat_map]. rewrite in_app_iff.
  intros [I|I]; [|exact (IH I)]. destruct I as [E|I]; [discriminate E|].
  destruct (closed_b m); [destruct I as [E|[]]; discriminate E|destruct I].
Qed.

(** ** A legal execution that [Living] excludes *)
(** RFC 9113 Section 8.1: a server may answer in full before the request
    has ended, and then ask the client to stop sending with RST_STREAM
    (NO_ERROR).  HF-X's [early] is such an execution. *)
Theorem reset_after_done_allowed :
  advance Server HalfLocal Local Reset = Some HFH2Push.Closed /\ advance Server HFH2Push.Closed Local Reset = None.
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

Theorem early_breaks_living :
  EndsStream (said_units Server 1 (told early)) = true /\
  own_rst Server (told early) 1 = true /\
  sub_phase 1 (said_subs Server 1 (told early)) = Some TRDown.Finished.
Proof.
  split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.
