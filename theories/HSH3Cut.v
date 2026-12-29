(** * HS666 (file HSH3Cut): a compliant execution in which one stream is
      cancelled while its field section waits, and the other completes

    HS661 proved that an abandoned stream delivers nothing afterwards
    ([HSH3Once.abandoned_not_delivered]), but every witness the domain
    had so far abandons nothing, so that theorem was vacuous on all of
    them.  The review asked (P1, then P0 of HS664's list) for a witness
    with a real cancellation.  This file gives one.

    The execution is HS663's first phase - stream 0 blocked on two
    dynamic entries the reader has not seen, stream 4 static and
    answered whole - and then, instead of unblocking stream 0, the
    server gives it up:
    - it abandons the field section ([HFQpackDecode.Abandon]), which by
      QPACK's rule owes a Stream Cancellation;
    - it stops reading the client's stream 0 ([HFXH3Free.XStop]), so the
      transport layer itself refuses any further read there;
    - it writes [Cancel 0] on its decoder stream, and the client reads it.

    - [final_from_check]: a reusable decision procedure for
      [HFXH3Joint.Final] - the reader's duty not to read a further
      HEADERS frame on a stream it has abandoned.  The earlier witnesses
      discharged [Final] by having no abandon at all; this one has to
      prove it.
    - [cut_is_a_pair]: the execution is in HS660's domain
      [HSH3Fit.H3Fit], so cancelling is compliant behaviour here, not a
      way out of the domain;
    - [cut_waiting_when_abandoned]: the section was still waiting when
      it was given up - the server had read no encoder instruction;
    - [cut_zero_never_delivered], [cut_after_abandon]: nothing of
      stream 0 is ever delivered, and HS661's general theorem applies to
      this execution rather than vacuously;
    - [cut_stops_stream0], [cut_no_more_reads]: after the cancellation
      the lane is stopped, and no further read of it is a run at all;
    - [cut_cancel_sent]: the cancellation is on the wire and read by the
      client;
    - [cut_stream4_whole]: the other stream completed, both ways. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Mix.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Deciding the reader's duty after a cancellation *)

(** The events that [HFXH3Joint.Final] forbids after an abandon: [r]
    reading a HEADERS frame on the stream it gave up. *)
Definition head_read (r : side) (id : nat) (e : xev) : bool :=
  match e with
  | XRead v sid _ (UFrame (FHeaders _)) => same_side v r && (sid =? id)
  | _ => false
  end.

Fixpoint finalb (r : side) (t : list xev) : bool :=
  match t with
  | [] => true
  | e :: rest =>
      match e with
      | XDec v (Abandon id _) _ =>
          (if same_side v r then negb (existsb (head_read r id) rest) else true) && finalb r rest
      | _ => finalb r rest
      end
  end.

Lemma check_cons r x t : finalb r (x :: t) = true -> finalb r t = true.
Proof.
  destruct x as [| | |who op j| | | | |]; cbn; try (intros C; exact C).
  destruct op; cbn; try (intros C; exact C).
  intros C. destruct (same_side who r); apply andb_true_iff in C as [_ C]; exact C.
Qed.

Lemma check_app r t1 t2 : finalb r (t1 ++ t2) = true -> finalb r t2 = true.
Proof.
  induction t1 as [|x t1 IH]; cbn; [intros C; exact C|].
  intros C. exact (IH (check_cons _ _ _ C)).
Qed.

(** So a run whose events pass the check meets the duty. *)
Theorem final_from_check r t : finalb r t = true -> Final r t.
Proof.
  intros C t1 t2 id f j txt blk E I.
  rewrite E in C. apply check_app in C. cbn in C. rewrite same_side_refl in C.
  apply andb_true_iff in C as [C1 _]. rewrite negb_true_iff in C1.
  assert (X : existsb (head_read r id) t2 = true).
  { apply existsb_exists. exists (XRead r id txt (UFrame (FHeaders blk))). split; [exact I|].
    cbn. rewrite same_side_refl, Nat.eqb_refl. reflexivity. }
  rewrite X in C1. discriminate C1.
Qed.

(** ** The execution *)

(** Events 1 to 31 are HS663's first phase: stream 4 is answered whole
    while stream 0's section waits.  Then the server gives stream 0 up. *)
Definition cut_events : list xev :=
  [ XSay AtClient 10 [x00] (UType 0) None
  ; XSay AtClient 10 s_frame (UFrame (FSettings s_pairs)) None
  ; XSay AtServer 11 [x00] (UType 0) None
  ; XSay AtServer 11 s_frame (UFrame (FSettings s_pairs)) None
  ; XArrive AtClient 10 8
  ; XRead AtServer 10 [x00] (UType 0)
  ; XRead AtServer 10 s_frame (UFrame (FSettings s_pairs))
  ; XArrive AtServer 11 8
  ; XRead AtClient 11 [x00] (UType 0)
  ; XRead AtClient 11 s_frame (UFrame (FSettings s_pairs))
  ; XSay AtClient 2 [x02] (UType 2) None
  ; XSay AtClient 2 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtClient 2 b_auth (UIns i_auth) None
  ; XSay AtClient 2 b_path (UIns i_path) None
  ; XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)
  ; XFin AtClient 0
  ; XSay AtClient 4 q4head (UFrame (FHeaders blk4)) (Some q2)
  ; XFin AtClient 4
  ; XSay AtClient 6 [x03] (UType 3) None
  ; XArrive AtClient 0 8
  ; XRead AtServer 0 qhead (UFrame (FHeaders qblk))
  ; XArrive AtClient 4 13
  ; XRead AtServer 4 q4head (UFrame (FHeaders blk4))
  ; XDec AtServer (Deliver sec4 q2 None) 0
  ; XSay AtServer 3 [x02] (UType 2) None
  ; XSay AtServer 7 [x03] (UType 3) None
  ; XSay AtServer 4 r4head (UFrame (FHeaders rb4)) (Some a4)
  ; XFin AtServer 4
  ; XArrive AtServer 4 5
  ; XRead AtClient 4 r4head (UFrame (FHeaders rb4))
  ; XDec AtClient (Deliver rsec4 a4 None) 0
  ; XDec AtServer (Abandon 0 (Some (HFQpackState.Cancel 0))) 0
  ; XStop AtServer 0
  ; XSay AtServer 7 [x40] (UFeed (HFQpackState.Cancel 0)) None
  ; XArrive AtServer 7 2
  ; XRead AtClient 7 [x03] (UType 3)
  ; XRead AtClient 7 [x40] (UFeed (HFQpackState.Cancel 0)) ].

Definition cut_t : list xev := snocs [] cut_events.

Theorem cut_is_a_run : exists s, XRun cut_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** ** Each end plays both of its parts *)

Theorem cut_writes_client : exists o, Out unlimited unlimited 128 1 AtClient cut_t o.
Proof. eexists. cbv beta iota fix delta [cut_t snocs cut_events]. fow. Qed.

Theorem cut_reads_server : exists i, In_ unlimited unlimited 128 1 AtServer cut_t i.
Proof. eexists. cbv beta iota fix delta [cut_t snocs cut_events]. fir. Qed.

Theorem cut_writes_server : exists o, Out unlimited unlimited 128 1 AtServer cut_t o.
Proof. eexists. cbv beta iota fix delta [cut_t snocs cut_events]. fow. Qed.

Theorem cut_reads_client : exists i, In_ unlimited unlimited 128 1 AtClient cut_t i.
Proof. eexists. cbv beta iota fix delta [cut_t snocs cut_events]. fir. Qed.

(** ** The duties that are not about one lane *)

Lemma cut_ids : forall i, In i (sids cut_t) -> in_range i.
Proof.
  intros i I. vm_compute in I.
  repeat (destruct I as [<-|I]; [apply in_range_small; lia|]). destruct I.
Qed.

(** Here [Final] has work to do: the server does abandon a stream. *)
Theorem cut_final r : Final r cut_t.
Proof. apply final_from_check. destruct r; vm_compute; reflexivity. Qed.

Theorem cut_one_control_client : OneControl AtClient cut_t.
Proof.
  assert (K : forall s x rest, said AtClient s cut_t = (x, UType 0) :: rest -> s = 10).
  { intros s x rest E. do 12 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem cut_one_control_server : OneControl AtServer cut_t.
Proof.
  assert (K : forall s x rest, said AtServer s cut_t = (x, UType 0) :: rest -> s = 11).
  { intros s x rest E. do 13 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

(** ** Capacity and budget, announced and adopted *)

Theorem cut_says_both_client : AnnouncesBoth AtClient 10 cut_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem cut_says_both_server : AnnouncesBoth AtServer 11 cut_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem cut_takes_both_client : AdoptsBoth AtClient 11 cut_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Theorem cut_takes_both_server : AdoptsBoth AtServer 10 cut_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

(** ** Nothing dynamic before the peer's SETTINGS *)

Definition cut_early_s : list xev := snocs [] (firstn 6 cut_events).
Definition cut_early_c : list xev := snocs [] (firstn 9 cut_events).
Definition cut_hear_s : xev := XRead AtServer 10 s_frame (UFrame (FSettings s_pairs)).
Definition cut_hear_c : xev := XRead AtClient 11 s_frame (UFrame (FSettings s_pairs)).

Theorem cut_early_writes_server : exists o, Out unlimited unlimited 0 0 AtServer cut_early_s o.
Proof. eexists. cbv beta iota fix delta [cut_early_s snocs cut_events firstn]. fow. Qed.

Theorem cut_early_writes_client : exists o, Out unlimited unlimited 0 0 AtClient cut_early_c o.
Proof. eexists. cbv beta iota fix delta [cut_early_c snocs cut_events firstn]. fow. Qed.

Theorem cut_early_server : EarlyStatic AtServer cut_t.
Proof.
  destruct cut_early_writes_server as (o & O).
  assert (E : cut_t = cut_early_s ++ cut_hear_s :: skipn 7 cut_events) by reflexivity.
  rewrite E. refine (early_until AtServer cut_early_s cut_hear_s _ unlimited unlimited o 10 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem cut_early_client : EarlyStatic AtClient cut_t.
Proof.
  destruct cut_early_writes_client as (o & O).
  assert (E : cut_t = cut_early_c ++ cut_hear_c :: skipn 10 cut_events) by reflexivity.
  rewrite E. refine (early_until AtClient cut_early_c cut_hear_c _ unlimited unlimited o 11 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

(** ** Cancelling is compliant: the execution is in HS660's domain *)

Theorem cut_client_conforms : H3Budgeted AtClient cut_t 128 1 128 1.
Proof.
  split; [destruct cut_writes_client as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct cut_reads_client as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (cut_final AtClient)|]. split; [exact cut_one_control_client|].
  split; [exists 10; exact cut_says_both_client|].
  split; [exists 11; exact cut_takes_both_client|exact cut_early_client].
Qed.

Theorem cut_server_conforms : H3Budgeted AtServer cut_t 128 1 128 1.
Proof.
  split; [destruct cut_writes_server as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct cut_reads_server as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (cut_final AtServer)|]. split; [exact cut_one_control_server|].
  split; [exists 11; exact cut_says_both_server|].
  split; [exists 10; exact cut_takes_both_server|exact cut_early_server].
Qed.

Theorem cut_is_a_pair : exists s, H3Fit cut_t s 128 1 128 1.
Proof.
  destruct cut_is_a_run as (s & R). exists s. constructor.
  - constructor; [exact R|exact cut_ids].
  - exact cut_client_conforms.
  - exact cut_server_conforms.
Qed.

(** ** The stream was given up while it waited *)

(** The server read no encoder instruction at all, so its table is the
    one it started with, and under that table the section waits. *)
Lemma cut_no_instruction_read : forall sid txt c, ~ In (XRead AtServer sid txt (UIns c)) cut_t.
Proof.
  intros sid txt c I. vm_compute in I.
  repeat (destruct I as [E|I]; [discriminate E|]). exact I.
Qed.

Theorem cut_waiting_when_abandoned :
  decode_section (start 128) false qsec = Wait /\ ric qsec = 2
  /\ (forall sid txt c, ~ In (XRead AtServer sid txt (UIns c)) cut_t).
Proof.
  split; [exact (proj1 (proj2 request_block_decodes))|].
  split; [reflexivity|exact cut_no_instruction_read].
Qed.

(** ** Nothing of the abandoned stream is delivered *)

Lemma cut_at k x : nth_error cut_t k = Some x -> cut_t = firstn k cut_t ++ x :: skipn (S k) cut_t.
Proof.
  intros H. rewrite <- (firstn_skipn k cut_t) at 1. f_equal.
  revert H. generalize cut_t. induction k as [|k IH]; intros [|y l] H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - apply IH. exact H.
Qed.

Theorem cut_abandon_at : nth_error cut_t 31 = Some (XDec AtServer (Abandon 0 (Some (HFQpackState.Cancel 0))) 0).
Proof. vm_compute. reflexivity. Qed.

(** HS661's theorem, applied to this execution rather than vacuously:
    after the server gives stream 0 up, it delivers nothing of it. *)
Theorem cut_after_abandon : forall u1 u2 sc fs f k,
  skipn 32 cut_t = u1 ++ XDec AtServer (Deliver sc fs f) k :: u2 -> stream sc <> 0.
Proof.
  intros u1 u2 sc fs f k E.
  destruct cut_reads_server as (i & I).
  refine (abandoned_not_delivered unlimited unlimited 128 1 AtServer cut_t i
    (firstn 31 cut_t) (skipn 32 cut_t) 0 (Some (HFQpackState.Cancel 0)) 0 I (cut_final AtServer)
    (cut_at 31 _ cut_abandon_at) u1 u2 sc fs f k E).
Qed.

(** And in fact no end delivers a section of stream 0 anywhere in it. *)
Theorem cut_zero_never_delivered : forall w sc fs f k,
  In (XDec w (Deliver sc fs f) k) cut_t -> stream sc <> 0.
Proof.
  intros w sc fs f k I. vm_compute in I.
  repeat (destruct I as [E|I]; [inversion E; cbn; lia|]). destruct I.
Qed.

(** ** The cancellation is on the wire, and the lane is stopped *)

Theorem cut_cancel_sent :
  In (XSay AtServer 7 [x40] (UFeed (HFQpackState.Cancel 0)) None) cut_t
  /\ In (XRead AtClient 7 [x40] (UFeed (HFQpackState.Cancel 0))) cut_t.
Proof. split; [apply (nth_error_In _ 33)|apply (nth_error_In _ 36)]; vm_compute; reflexivity. Qed.

Theorem cut_stops_stream0 : exists st, XRun cut_t st /\ x_stop st AtClient 0 = true.
Proof. eexists. split; [apply xgo_ok; vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** The transport layer itself refuses any further read of that lane. *)
Theorem cut_no_more_reads : forall txt u st, ~ XRun (cut_t ++ [XRead AtServer 0 txt u]) st.
Proof.
  intros txt u st R. destruct (xrun_last _ _ _ R) as (s & Rs & S).
  destruct cut_stops_stream0 as (st0 & R0 & St).
  rewrite (xrun_det _ _ _ Rs R0) in S. inversion S; subst.
  match goal with H : x_stop _ _ _ = false |- _ => cbn in H; rewrite St in H; discriminate H end.
Qed.

(** ** The other stream completed, both ways *)

Theorem cut_stream4_whole :
  In (XSay AtClient 4 q4head (UFrame (FHeaders blk4)) (Some q2)) cut_t
  /\ In (XFin AtClient 4) cut_t
  /\ In (XRead AtServer 4 q4head (UFrame (FHeaders blk4))) cut_t
  /\ In (XDec AtServer (Deliver sec4 q2 None) 0) cut_t
  /\ In (XSay AtServer 4 r4head (UFrame (FHeaders rb4)) (Some a4)) cut_t
  /\ In (XFin AtServer 4) cut_t
  /\ In (XRead AtClient 4 r4head (UFrame (FHeaders rb4))) cut_t
  /\ In (XDec AtClient (Deliver rsec4 a4 None) 0) cut_t.
Proof.
  split; [apply (nth_error_In _ 16); vm_compute; reflexivity|].
  split; [apply (nth_error_In _ 17); vm_compute; reflexivity|].
  split; [apply (nth_error_In _ 22); vm_compute; reflexivity|].
  split; [apply (nth_error_In _ 23); vm_compute; reflexivity|].
  split; [apply (nth_error_In _ 26); vm_compute; reflexivity|].
  split; [apply (nth_error_In _ 27); vm_compute; reflexivity|].
  split; [apply (nth_error_In _ 29); vm_compute; reflexivity
         |apply (nth_error_In _ 30); vm_compute; reflexivity].
Qed.

(** ** The cancelled request got no answer at all *)

(** The server read the request's HEADERS frame, so the section really
    was in its queue; and it wrote no frame on that stream, ever. *)
Theorem cut_zero_unanswered :
  In (XRead AtServer 0 qhead (UFrame (FHeaders qblk))) cut_t
  /\ said_frames AtServer 0 cut_t = []
  /\ In (XFin AtClient 0) cut_t.
Proof.
  split; [apply (nth_error_In _ 20); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|apply (nth_error_In _ 15); vm_compute; reflexivity].
Qed.
