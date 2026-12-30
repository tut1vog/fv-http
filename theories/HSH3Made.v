(** * HS673 (file HSH3Made): the extraction against the provenance (F365, F366) *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HFXBackH3 HXMade3 HXMade3Ex
  HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Byte HSH3Src
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  HSH3Why HSH3Early TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition c_ahead : list cev := under (HXMade3Ex.ahead None).
Definition c_both : list cev := under (HXMade3Ex.both None).

(** ** An HS execution whose response begins before its request is read *)

(** HS660's events, with the server's one read of the request moved after
    its own response: the bytes are the same, the order is not. *)
Definition ahead_events : list xev :=
  firstn 18 fit_events ++ skipn 19 (firstn 34 fit_events)
  ++ firstn 1 (skipn 18 fit_events) ++ skipn 34 fit_events.
Definition ahead_t : list xev := snocs [] ahead_events.
Definition ahead_c : list cev := map CX ahead_t.

(** The execution is reachable, and the response span is still the same
    twelve octets; what changed is that nothing of the request had been
    read when the server began to write. *)
Theorem ahead_is_a_run : exists s, CRun ahead_c s /\ xs ahead_c = ahead_t.
Proof.
  destruct (xgo ist0 ahead_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. exact (xrun_c _ _ (xgo_ok _ _ G)).
Qed.

Definition ahead_before : list cev := map CX (firstn 29 ahead_t).

Lemma ahead_split :
  ahead_c = ahead_before ++ CX (XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)) :: map CX (skipn 30 ahead_t).
Proof. vm_compute. reflexivity. Qed.

Lemma ahead_starts : Starts_at ahead_c 0 0 ahead_before.
Proof.
  exists rhead, (UFrame (FHeaders rblk)), (Some answer), (map CX (skipn 30 ahead_t)).
  split; [exact ahead_split|]. split; [reflexivity|]. vm_compute. reflexivity.
Qed.

Lemma ahead_unread : ~ Asked_by 0 ahead_before.
Proof. intros (x & I & _). vm_compute in I. exact I. Qed.

(** So the frozen extraction calls that response unsourced. *)
Theorem ahead_stray : Conn3 ahead_c (Stray ((0, false), 0)).
Proof.
  apply (stray_from_any_unread ahead_c 0 0 12 true false ahead_before).
  - reflexivity.
  - vm_compute. now left.
  - exact ahead_starts.
  - exact ahead_unread.
Qed.

(** The compliant domain does not hold this execution: moving the read
    leaves the server delivering the request's decoded fields at event 23,
    before it reads the HEADERS they came from at event 33, and
    [HSH3Src.delivery_source] says a compliant execution reads first.  So
    it is a transport-level witness, and cannot stand as a counterexample
    for the compliant domain. *)
Theorem ahead_not_in_domain : ~ exists st c1 b1 d1 e1, H3Fit ahead_t st c1 b1 d1 e1.
Proof.
  intros (st & c1 & b1 & d1 & e1 & F).
  assert (SP : exists sec fs f, ahead_t = firstn 23 ahead_t ++ XDec AtServer (Deliver sec fs f) 0 :: skipn 24 ahead_t
                                /\ stream sec = 0).
  { do 3 eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity]. }
  destruct SP as (sec & fs & f & SP & SS).
  destruct (delivery_source ahead_t st c1 b1 d1 e1 AtServer (firstn 23 ahead_t) (skipn 24 ahead_t) sec fs f 0 F SP)
    as (txt & blk & H & _).
  rewrite SS in H. vm_compute in H. discriminate H.
Qed.

(** ** F366: the same projection, every source *)

(** [HXMade3.any_labels] puts any source over any connection, so each of
    the two projections above admits all three sources of the review's
    table - the request on its own stream, another stream's request, and
    none - and the frozen extraction says the same thing in all three. *)
Theorem any_source_over (c : list cev) s (src : option nat) :
  CRun c s -> Named src -> exists t, MRun t s /\ under t = c /\ makes t = [src].
Proof.
  intros R N.
  destruct (any_labels c s 1 (fun _ _ => 0) (fun _ => src) R (fun _ _ => Nat.lt_0_succ 0) (fun _ => N))
    as (t & M & U & K & _).
  exists t. split; [exact M|]. split; [exact U|exact K].
Qed.

Lemma fit_split :
  fit_c = map CX (firstn 30 fit_t)
          ++ CX (XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer))
          :: (map CX (skipn 31 fit_t) ++ acts fit_acts).
Proof. vm_compute. reflexivity. Qed.

Theorem read_then_answers (src : option nat) : Named src ->
  (exists t s, MRun t s /\ under t = fit_c /\ Source_of t 0 0 src)
  /\ Conn3 fit_c (Answers ((0, false), 0) ((0, true), 0)).
Proof.
  intros N. split; [|exact fit_answers].
  destruct fit_is_a_connection as (s & R & _).
  destruct (wire_blind fit_c s 0 rhead (UFrame (FHeaders rblk)) (Some answer)
              (map CX (firstn 30 fit_t)) (map CX (skipn 31 fit_t) ++ acts fit_acts) src
              R fit_split eq_refl eq_refl N) as (t & M & U & S).
  assert (A0 : at_octet 0 (map CX (firstn 30 fit_t)) = 0) by (vm_compute; reflexivity).
  rewrite A0 in S. exists t, s. split; [exact M|]. split; [exact U|exact S].
Qed.

Theorem unread_then_stray (src : option nat) : Named src ->
  (exists t s, MRun t s /\ under t = ahead_c /\ Source_of t 0 0 src)
  /\ Conn3 ahead_c (Stray ((0, false), 0)).
Proof.
  intros N. split; [|exact ahead_stray].
  destruct ahead_is_a_run as (s & R & _).
  destruct (wire_blind ahead_c s 0 rhead (UFrame (FHeaders rblk)) (Some answer)
              ahead_before (map CX (skipn 30 ahead_t)) src
              R ahead_split eq_refl eq_refl N) as (t & M & U & S).
  assert (A0 : at_octet 0 ahead_before = 0) by (vm_compute; reflexivity).
  rewrite A0 in S. exists t, s. split; [exact M|]. split; [exact U|exact S].
Qed.

(** ** A real second request, not just a legal stream number

    On [HSH3Core.fit_c] there is no request on stream 4 at all:
    [HXMade3.Named (Some 4)] says only that 4 is a legal request-stream
    number, so the label there is "a source label naming another request
    stream", not "another request".  HS663's two-stream execution has the
    other request for real, and the server had read a frame of it before
    it began the response on stream 0. *)
Lemma mix_split : exists txt u fs,
  mix_c = map CX (firstn 40 mix_t) ++ CX (XSay AtServer 0 txt u fs)
          :: (map CX (skipn 41 mix_t) ++ acts mix_acts)
  /\ message_frame u = true.
Proof. do 3 eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

Theorem mix_other_request (src : option nat) : Named src ->
  Heard_of 4 (map CX (firstn 40 mix_t))
  /\ (exists t s, MRun t s /\ under t = mix_c /\ Source_of t 0 0 src)
  /\ Conn3 mix_c (Answers ((0, false), 0) ((0, true), 0)).
Proof.
  intros N. split.
  - eexists. split; [vm_compute; left; reflexivity|vm_compute; reflexivity].
  - split; [|exact mix_answers_zero].
    destruct mix_is_a_connection as (s & R & _). destruct mix_split as (txt & u & fs & SP & MF).
    destruct (wire_blind mix_c s 0 txt u fs (map CX (firstn 40 mix_t))
                (map CX (skipn 41 mix_t) ++ acts mix_acts) src R SP eq_refl MF N) as (t & M & U & S).
    assert (A0 : at_octet 0 (map CX (firstn 40 mix_t)) = 0) by (vm_compute; reflexivity).
    rewrite A0 in S. exists t, s. split; [exact M|]. split; [exact U|exact S].
Qed.

(** ** F365: written before, made before *)

(** The frozen condition is about [TRConn3.Starts_at], the place of the
    [XSay]; [HXMade3.Grounded] is about the making.  The two are not the
    same question, and the second is not answered by the connection: the
    HF line's own witnesses have one projection with two verdicts. *)
Theorem grounded_not_from_wire :
  under (HXMade3Ex.ahead (Some 4)) = under (HXMade3Ex.ahead None)
  /\ under (HXMade3Ex.ahead (Some 0)) = under (HXMade3Ex.ahead None)
  /\ Grounded (HXMade3Ex.ahead (Some 4)) /\ ~ Grounded (HXMade3Ex.ahead (Some 0)).
Proof.
  destruct ahead_all as (_ & _ & A & G4 & _ & G0).
  split; [exact (proj1 (proj2 (A (Some 4) (or_intror (or_introl eq_refl)))))|].
  split; [exact (proj1 (proj2 (A (Some 0) (or_introl eq_refl))))|].
  split; [exact G4|exact G0].
Qed.

(** ** F363 by the shorter route: no desync, without [Done_then]

    HS670's [HSH3Safe.verdict_from_domain] asks for [Prompted],
    [TRConn3.In_turn], [TRExact3.Done_then] and [TRExact3.One_way] on top
    of the domain.  Judging the desync alone needs neither of the last
    two: [TRConn3.conn3_core] gives the core of the connection's facts
    from the domain's soundness with [Prompted] and [In_turn], and
    [TRExact3.exact_no_desync] turns that into no desync of the deeds
    with [TRExact3.Full_frames], which the domain also gives.  The
    unsourced half is [HSH3Safe.no_unsourced], general already.

    What this does **not** give is [Core (Src3 c)]: that way back needs
    the equivalence, hence [Done_then] as well. *)
Theorem no_desync_from_domain (c : list cev) t s1 s c1 b1 d1 e1 :
  xs c = t -> CRun c s -> H3Fit t s1 c1 b1 d1 e1 -> Prompted c -> In_turn c -> ~ Desync3 c.
Proof.
  intros E R F P T.
  assert (Sd : forall w, Sound3 w (xs c)) by (rewrite E; exact (sound3_from_fit t s1 c1 b1 d1 e1 F)).
  assert (FF : Full_frames c) by exact (full_frames_from_fit t s1 c1 b1 d1 e1 c F E).
  intros D. apply desync_u_is in D as [D|D].
  - exact (exact_no_desync c s R FF (conn3_core c s R Sd P T) D).
  - exact (no_unsourced c s R Sd D).
Qed.


