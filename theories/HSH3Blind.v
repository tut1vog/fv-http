(** * HS681 (file HSH3Blind): an answer with nothing heard, inside the domain *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HFXBackH3
  HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Byte HSH3Src
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  HSH3Why HSH3Early HSH3Made HSH3Turn TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The execution: the answer is written before the request is read

    [HSH3Fit.fit_events] with two steps moved and nothing else touched: the
    server's read of the request and the delivery of its fields are both
    moved behind the answer, in that order, so that
    [HSH3Src.delivery_source] is kept (the fields are delivered after the
    HEADERS that carries them has been read) while the answer is written
    with nothing heard on that stream.  The section acknowledgement goes
    with them, since it answers that delivery. *)
Definition blind_events : list xev := Eval vm_compute in
  firstn 18 fit_events
  ++ skipn 19 (firstn 24 fit_events)
  ++ skipn 27 (firstn 34 fit_events)
  ++ firstn 1 (skipn 18 fit_events)
  ++ skipn 24 (firstn 27 fit_events)
  ++ skipn 34 fit_events.
Definition blind_t : list xev := snocs [] blind_events.

Theorem blind_is_a_run : exists s, XRun blind_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** ** The duties of the domain, one by one *)

Theorem blind_writes_client : exists o, Out unlimited unlimited 128 1 AtClient blind_t o.
Proof. eexists. cbv beta iota fix delta [blind_t snocs blind_events]. fow. Qed.

Theorem blind_reads_server : exists i, In_ unlimited unlimited 128 1 AtServer blind_t i.
Proof. eexists. cbv beta iota fix delta [blind_t snocs blind_events]. fir. Qed.

Theorem blind_writes_server : exists o, Out unlimited unlimited 128 1 AtServer blind_t o.
Proof. eexists. cbv beta iota fix delta [blind_t snocs blind_events]. fow. Qed.

Theorem blind_reads_client : exists i, In_ unlimited unlimited 128 1 AtClient blind_t i.
Proof. eexists. cbv beta iota fix delta [blind_t snocs blind_events]. fir. Qed.

Lemma blind_ids : forall i, In i (sids blind_t) -> in_range i.
Proof.
  intros i I. vm_compute in I.
  repeat (destruct I as [<-|I]; [apply in_range_small; lia|]). destruct I.
Qed.

Lemma blind_no_abandon : existsb is_abandon blind_t = false.
Proof. vm_compute. reflexivity. Qed.

Theorem blind_final r : Final r blind_t.
Proof.
  intros t1 t2 id f j txt blk E. exfalso.
  assert (I : In (XDec r (Abandon id f) j) blind_t) by (rewrite E; apply in_elt).
  pose proof blind_no_abandon as N.
  rewrite (proj2 (existsb_exists is_abandon blind_t)
    (ex_intro _ (XDec r (Abandon id f) j) (conj I eq_refl))) in N.
  discriminate N.
Qed.

Theorem blind_one_control_client : OneControl AtClient blind_t.
Proof.
  assert (K : forall s x rest, said AtClient s blind_t = (x, UType 0) :: rest -> s = 10).
  { intros s x rest E.
    do 12 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem blind_one_control_server : OneControl AtServer blind_t.
Proof.
  assert (K : forall s x rest, said AtServer s blind_t = (x, UType 0) :: rest -> s = 11).
  { intros s x rest E.
    do 13 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem blind_says_both_client : AnnouncesBoth AtClient 10 blind_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem blind_says_both_server : AnnouncesBoth AtServer 11 blind_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem blind_takes_both_client : AdoptsBoth AtClient 11 blind_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view.
  split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Theorem blind_takes_both_server : AdoptsBoth AtServer 10 blind_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view.
  split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Theorem blind_early_server : EarlyStatic AtServer blind_t.
Proof.
  destruct fit_early_writes_server as (o & O).
  assert (E : blind_t = early_s_t ++ hear_q :: skipn 7 blind_events)
    by (vm_compute; reflexivity).
  rewrite E. refine (early_until AtServer early_s_t hear_q _ unlimited unlimited o 10 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem blind_early_client : EarlyStatic AtClient blind_t.
Proof.
  destruct fit_early_writes_client as (o & O).
  assert (E : blind_t = early_c_t ++ hear_a :: skipn 10 blind_events)
    by (vm_compute; reflexivity).
  rewrite E. refine (early_until AtClient early_c_t hear_a _ unlimited unlimited o 11 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem blind_client_conforms : H3Budgeted AtClient blind_t 128 1 128 1.
Proof.
  split; [destruct blind_writes_client as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct blind_reads_client as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (blind_final AtClient)|]. split; [exact blind_one_control_client|].
  split; [exists 10; exact blind_says_both_client|].
  split; [exists 11; exact blind_takes_both_client|exact blind_early_client].
Qed.

Theorem blind_server_conforms : H3Budgeted AtServer blind_t 128 1 128 1.
Proof.
  split; [destruct blind_writes_server as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct blind_reads_server as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (blind_final AtServer)|]. split; [exact blind_one_control_server|].
  split; [exists 11; exact blind_says_both_server|].
  split; [exists 10; exact blind_takes_both_server|exact blind_early_server].
Qed.

(** ** It is in the compliant domain *)
Theorem blind_is_a_pair : exists s, H3Fit blind_t s 128 1 128 1.
Proof.
  destruct blind_is_a_run as (s & R). exists s. constructor.
  - constructor; [exact R|exact blind_ids].
  - exact blind_client_conforms.
  - exact blind_server_conforms.
Qed.

Definition blind_c : list cev := map CX blind_t ++ acts fit_acts.

(** ** The connection, and what the frozen extraction makes of it *)

Theorem blind_is_a_connection : exists s,
  CRun blind_c s /\ xs blind_c = blind_t /\ Prompted blind_c /\ Done_then blind_c.
Proof.
  destruct (xgo ist0 blind_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. unfold blind_c. apply lift_ends; [exact (xgo_ok _ _ G)|].
  vm_compute in G. injection G as <-.
  repeat (apply Forall_cons; [now vm_compute|]). apply Forall_nil.
Qed.

Lemma blind_starts : exists txt u fs,
  blind_c = map CX (firstn 26 blind_events)
            ++ CX (XSay AtServer 0 txt u fs)
            :: (map CX (skipn 27 blind_events) ++ acts fit_acts)
  /\ of_message u = true.
Proof. do 3 eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** The answer begins at octet 0 of the response lane with nothing heard of
    the request: the stream's read comes later in this execution. *)
Theorem blind_unasked : Unasked_at blind_c 0 0.
Proof.
  destruct blind_starts as (txt & u & fs & E & M).
  exists (map CX (firstn 26 blind_events)). split.
  - exists txt, u, fs, (map CX (skipn 27 blind_events) ++ acts fit_acts).
    split; [exact E|split; [exact M|vm_compute; reflexivity]].
  - intros (x & I & _). vm_compute in I. exact I.
Qed.

(** ** The order of the four moments

    The answer is written at 26.  The read of the request comes at 30, the
    delivery of its fields at 31, and the section acknowledgement at 33:
    the acknowledgement follows the decoding it answers, as RFC 9204
    section 4.4.1 has it, because the read, the delivery and the
    acknowledgement were moved together. *)
Theorem blind_order :
  nth_error blind_events 26 = Some (XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer))
  /\ nth_error blind_events 30 = Some (XRead AtServer 0 qhead (UFrame (FHeaders qblk)))
  /\ nth_error blind_events 31 = Some (XDec AtServer (Deliver qsec query (Some (Ack 0))) 0)
  /\ nth_error blind_events 33 = Some (XSay AtServer 7 [x80] (UFeed (Ack 0)) None).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** The request had arrived whole before the answer began: the client had
    written it, finished the stream, and the eight octets had come.  What
    the server had not done is read them. *)
Theorem blind_request_arrived :
  In (XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)) (firstn 26 blind_events)
  /\ In (XFin AtClient 0) (firstn 26 blind_events)
  /\ In (XArrive AtClient 0 8) (firstn 26 blind_events)
  /\ heard AtServer 0 (xs (map CX (firstn 26 blind_events))) = [].
Proof.
  split; [vm_compute; auto 60|]. split; [vm_compute; auto 60|].
  split; [vm_compute; auto 60|vm_compute; reflexivity].
Qed.

Theorem blind_not_in_turn : ~ In_turn blind_c.
Proof. intros T. exact (T 0 0 eq_refl blind_unasked). Qed.

Theorem blind_stray : Conn3 blind_c (Stray ((0, false), 0)).
Proof.
  exact (N_none blind_c 0 0 12 true false eq_refl ltac:(vm_compute; now left) blind_unasked).
Qed.

(** And the client takes those octets for the answer to its request, so the
    frozen SD 2.0 facts have an attribution desync. *)
Theorem blind_desync3 : Desync3 blind_c.
Proof.
  apply desync_u_is. left. right. right. left.
  apply (DA_none _ (0, false) 0 12 Open_ 0 0); [|lia| |].
  - refine (T_put blind_c false 0 0 12 true false _ _); [reflexivity|vm_compute; now left].
  - refine (T_unasked blind_c 0 0 12 true false _ _ blind_unasked);
      [reflexivity|vm_compute; now left].
  - refine (T_used blind_c 0 blind_c [] (dlv_of AtClient 0 (xs blind_c)) 0 12 true false 0
              _ _ _ _ _);
      [reflexivity|symmetry; apply app_nil_r|apply decodes_dlv|vm_compute; now left|lia].
Qed.

(** ** The state when the answer begins (F376) *)

Definition blind_before : list xev := snocs [] (firstn 26 blind_events).

(** At the moment the answer begins, the request lane (AtClient, 0) holds
    eight octets, all eight have come, none has been taken, the writer has
    finished and nothing is reset or stopped.  HF has no field of its own
    for "the reader has learned the final size": [x_fin] is one bit on the
    lane, set by the writer's [XFin], and the reader's learning of it has
    no event.  The server is not without information about the request
    either - it has read the four instructions on the client's QPACK
    encoder stream, which is what its later decoding will use.  What it has
    not done is read a message frame of this request stream, and decode
    that request's field section. *)
Theorem blind_state_at_answer : exists s1, XRun blind_before s1
  /\ length (x_txt s1 AtClient 0) = 8 /\ x_come s1 AtClient 0 = 8
  /\ x_took s1 AtClient 0 = 0 /\ x_fin s1 AtClient 0 = true
  /\ x_reset s1 AtClient 0 = false /\ x_stop s1 AtClient 0 = false
  /\ heard AtServer 0 blind_before = []
  /\ length (heard AtServer 2 blind_before) = 4.
Proof.
  destruct (xgo ist0 blind_before) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. split; [exact (xgo_ok _ _ G)|]. vm_compute in G. injection G as <-.
  repeat split; vm_compute; reflexivity.
Qed.

Theorem blind_no_delivery_yet :
  ~ In (XDec AtServer (Deliver qsec query (Some (Ack 0))) 0) (firstn 26 blind_events).
Proof.
  intros I. vm_compute in I.
  repeat (destruct I as [E|I]; [discriminate E|]). exact I.
Qed.

(** ** The verdict this execution carries *)
Theorem blind_settled : Settled blind_c.
Proof.
  destruct (xgo ist0 blind_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  unfold blind_c. apply (lift_settled blind_t s fit_acts); [exact (xgo_ok _ _ G)|].
  vm_compute in G. injection G as <-.
  repeat (apply Forall_cons; [now vm_compute|]). apply Forall_nil.
Qed.

Theorem blind_verdict :
  (exists s, H3Fit blind_t s 128 1 128 1)
  /\ (exists s, CRun blind_c s /\ xs blind_c = blind_t /\ Prompted blind_c)
  /\ Settled blind_c
  /\ ~ In_turn blind_c
  /\ Conn3 blind_c (Stray ((0, false), 0))
  /\ Desync3 blind_c.
Proof.
  split; [exact blind_is_a_pair|].
  split; [destruct blind_is_a_connection as (s & R & E & P & _); exists s; auto|].
  split; [exact blind_settled|].
  split; [exact blind_not_in_turn|]. split; [exact blind_stray|exact blind_desync3].
Qed.
