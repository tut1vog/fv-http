(** * HS659: one execution, one reading - the two ends agree on the message

    HS655 to HS658 stayed below the fields: the transport carries the lane
    ([HSH3Dom.read_is_prefix]), the units are the units written
    ([HSH3Dom.units_carried]), and the frames are the frames written
    ([HSH3Inst.frames_carried]).  What a HEADERS frame *means* was left
    out, because in HTTP/3 it is QPACK that says so, and QPACK runs on a
    lane of its own.  This round closes that step, as a theorem with its
    premises in the open: the execution domain is strengthened to the one
    in which each end plays its part by HF's rules
    ([HFXH3Plays.Out], [HFXH3Plays.In_]), with the same largest table
    capacity and the reader's insertion count in the window of the count
    the frame was written with ([HFXH3Plays.CountWindow]).

    - [H3Both]: the domain.  It is [HSH3Dom.H3Dom] with those three
      additions, and it is stated for one direction at a time, because the
      two directions have tables of their own.
    - [units_prefix]: on it, the units read on every lane are the first
      units written there.
    - [fields_as_declared]: every section the reader delivers was written
      as a HEADERS frame that the writer holds to carry exactly those
      fields, on the lane the section names, at the place the delivery
      names.  So within one execution there is one reading of a field
      section, not two.
    - [delivered_frame_was_said], [delivered_frame_in_record]: the block
      behind such a delivery is in the writer's own record, and in its
      frames in the sense of HS656.
    - [delivery_unique]: two deliveries at one place of one lane carry the
      same fields.
    - [both_directions]: a request direction and a response direction in
      one execution, each with its own tables and its own largest
      capacity, agree at once (HS-F326: the two directions negotiate
      their capacities apart, so the statement takes one for each).
    - [ex_is_both], [ex_fields_agree]: the domain is not empty, and on
      that execution the conclusion is the one HF-X reached by hand
      ([HFXH3Ex.example_agrees]).  Per HS-F318 the witness follows this
      round's domain and not a weaker one.

    What this does not say.  The premises are premises: [CountWindow] is
    checked on the execution, not derived, and nothing here says that the
    executions of HS657 and HS658 satisfy this domain - they were built at
    the frame layer (HS-F316), and fitting them with conforming QPACK
    parts is HS660's task.  The witness has no complete exchange on it, so
    [HFH3Lifecycle.exchange] is still out of the strengthened domain.
    Agreement on fields is not attribution: which request a response
    answers remains OPEN (HS-F311). *)

From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFH3Frames
  HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Ex HSH3Dom HSH3Inst.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The domain *)

Record H3Both (t : list xev) (s : ist) (w : side) (m : nat) : Prop := MkBoth {
  b_dom : H3Dom t s;
  b_writes : exists p q b o, Out p q m b w t o;
  b_reads : exists p q b i, In_ p q m b (opposite w) t i;
  b_window : CountWindow m w t }.

Theorem both_is_a_run t s w m : H3Both t s w m -> XRun t s.
Proof. intros H. exact (d_run _ _ (b_dom _ _ _ _ H)). Qed.

(** ** The units, and then the fields *)

Theorem units_prefix t s w m : H3Both t s w m -> forall sid,
  heard (opposite w) sid t = firstn (length (heard (opposite w) sid t)) (said w sid t).
Proof.
  intros H sid. destruct (b_writes _ _ _ _ H) as (p1 & q1 & b1 & o & O).
  destruct (b_reads _ _ _ _ H) as (p2 & q2 & b2 & i & I).
  exact (units_agree t s w p1 q1 m b1 o p2 q2 m b2 i (both_is_a_run _ _ _ _ H) O I sid).
Qed.

Theorem fields_as_declared t s w m : H3Both t s w m ->
  forall t1 t2 sec fs f j, t = t1 ++ XDec (opposite w) (Deliver sec fs f) j :: t2 ->
  exists txt blk, nth_error (sayings w (stream sec) t) j = Some (txt, UFrame (FHeaders blk), Some fs).
Proof.
  intros H t1 t2 sec fs f j E. destruct (b_writes _ _ _ _ H) as (p1 & q1 & b1 & o & O).
  destruct (b_reads _ _ _ _ H) as (p2 & q2 & b2 & i & I).
  exact (fields_agree t s w p1 q1 m b1 o p2 q2 b2 i (both_is_a_run _ _ _ _ H) O I (b_window _ _ _ _ H) t1 t2 sec fs f j E).
Qed.

(** The block behind a delivery is in the writer's record. *)
Lemma said_at who sid t j x u fs : nth_error (sayings who sid t) j = Some (x, u, fs) -> In (x, u) (said who sid t).
Proof.
  intros N. rewrite said_sayings. exact (in_map fst (sayings who sid t) (x, u, fs) (nth_error_In _ _ N)).
Qed.

Theorem delivered_frame_was_said t s w m : H3Both t s w m ->
  forall t1 t2 sec fs f j, t = t1 ++ XDec (opposite w) (Deliver sec fs f) j :: t2 ->
  exists txt blk, In (txt, UFrame (FHeaders blk)) (said w (stream sec) t).
Proof.
  intros H t1 t2 sec fs f j E. destruct (fields_as_declared _ _ _ _ H _ _ _ _ _ _ E) as (txt & blk & N).
  exists txt, blk. exact (said_at _ _ _ _ _ _ _ N).
Qed.

Corollary delivered_frame_in_record t s w m : H3Both t s w m ->
  forall t1 t2 sec fs f j, t = t1 ++ XDec (opposite w) (Deliver sec fs f) j :: t2 ->
  exists blk, In (FHeaders blk) (said_frames w (stream sec) t).
Proof.
  intros H t1 t2 sec fs f j E. destruct (delivered_frame_was_said _ _ _ _ H _ _ _ _ _ _ E) as (txt & blk & I).
  exists blk. unfold said_frames, frames_of. apply in_flat_map. exists (txt, UFrame (FHeaders blk)). split; [exact I|now left].
Qed.

(** ** One place of one lane has one reading *)

Theorem delivery_unique t s w m : H3Both t s w m ->
  forall t1 t2 t3 t4 s1 s2 fs1 fs2 f1 f2 j,
  t = t1 ++ XDec (opposite w) (Deliver s1 fs1 f1) j :: t2 ->
  t = t3 ++ XDec (opposite w) (Deliver s2 fs2 f2) j :: t4 ->
  stream s1 = stream s2 -> fs1 = fs2.
Proof.
  intros H t1 t2 t3 t4 s1 s2 fs1 fs2 f1 f2 j E1 E2 Es.
  destruct (fields_as_declared _ _ _ _ H _ _ _ _ _ _ E1) as (x1 & b1 & N1).
  destruct (fields_as_declared _ _ _ _ H _ _ _ _ _ _ E2) as (x2 & b2 & N2).
  rewrite Es, N2 in N1.
  pose proof (f_equal (fun o => match o with Some (_, _, Some l) => l | _ => [] end) N1) as E. cbn in E. exact (eq_sym E).
Qed.

(** ** Both directions of one execution *)

Theorem both_directions t s m_req m_rsp : H3Both t s AtClient m_req -> H3Both t s AtServer m_rsp ->
  (forall sid, heard AtServer sid t = firstn (length (heard AtServer sid t)) (said AtClient sid t)) /\
  (forall sid, heard AtClient sid t = firstn (length (heard AtClient sid t)) (said AtServer sid t)) /\
  (forall t1 t2 sec fs f j, t = t1 ++ XDec AtServer (Deliver sec fs f) j :: t2 ->
     exists txt blk, nth_error (sayings AtClient (stream sec) t) j = Some (txt, UFrame (FHeaders blk), Some fs)) /\
  (forall t1 t2 sec fs f j, t = t1 ++ XDec AtClient (Deliver sec fs f) j :: t2 ->
     exists txt blk, nth_error (sayings AtServer (stream sec) t) j = Some (txt, UFrame (FHeaders blk), Some fs)).
Proof.
  intros Hc Hs. split; [exact (units_prefix _ _ _ _ Hc)|].
  split; [exact (units_prefix _ _ _ _ Hs)|].
  split; [exact (fields_as_declared _ _ _ _ Hc)|exact (fields_as_declared _ _ _ _ Hs)].
Qed.

(** ** The domain is not empty (HS-F318) *)

Lemma ex_ids : forall i, In i (sids ex_t) -> in_range i.
Proof.
  intros i I. vm_compute in I.
  destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; apply legal_small; lia.
Qed.

Theorem ex_is_both : exists s, H3Both ex_t s AtClient 64.
Proof.
  destruct example_run as (s & R). destruct client_writes as (o & O). destruct server_reads as (i & I).
  exists s. constructor.
  - constructor; [exact R|exact ex_ids].
  - exists unlimited, unlimited, 1, o. exact O.
  - exists unlimited, unlimited, 1, i. exact I.
  - exact ex_window.
Qed.

Theorem ex_fields_agree : exists txt blk,
  nth_error (sayings AtClient 0 ex_t) 0 = Some (txt, UFrame (FHeaders blk), Some [ab]).
Proof.
  destruct ex_is_both as (s & H).
  exact (fields_as_declared _ _ _ _ H [t_type; t_cap; t_ins; t_head; XArrive AtClient 0 5; r_head; XArrive AtClient 2 7; r_type; r_cap; r_ins] [] sec [ab] (Some (Ack 0)) 0 eq_refl).
Qed.
