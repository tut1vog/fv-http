(** * HS664 (file HSH3Src): the unique byte source of a field delivery

    HS661 to HS663 each settled one link of a chain, in files of their
    own.  The review asked for the chain itself, as one theorem SD can
    cite, and for no new theory behind it: this file assembles
    [HFXH3Plays.in_inv], [HFXConform.h3_origin], HS661's
    [HSH3Once.delivered_once] and HS662's [HSH3Byte.place_bytes] and
    [HSH3Byte.place_once] into [delivery_source].

    For every field section delivered in HS660's compliant domain
    [HSH3Fit.H3Fit], that theorem gives, at the moment of the delivery:
    - the place on the stream where the receiving end read the HEADERS
      frame the section came from, and the bytes it read there;
    - the same bytes, at the same place, in the *writer's* own record of
      that lane, with the writer declaring exactly the fields that were
      delivered;
    - those bytes as one interval of the lane's octets, non-empty, which
      no other place of that end on that stream shares;
    - and no second delivery at that place of that stream afterwards.

    So a delivered field section has one source, it is a stretch of
    octets the peer wrote, and reading it again is not possible without
    reading other octets.

    What this does not say.  Attribution is not here: that this response
    was generated for that request is still outside the model (HS-F311,
    HS-F312), and the idle-408 finding registered with HS shows why it
    has to be a proposition of its own.  Nor is a message instance here:
    two places are two unit instances, and what makes them one HTTP
    message is for the message syntax to say (HS-F337).  Safe, Viol and
    Gap on the domain stay OPEN. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Byte HSH3Mix.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What the reader read at the place it delivers *)

(** [HFXH3Plays.in_inv] keeps, for every section still queued, the very
    read that began it.  Here it is as the place in the record. *)
Lemma queued_frame p q m b w t i s j : In_ p q m b w t i -> In (s, j) (i_src i) ->
  exists txt blk, nth_error (heard w (stream s) t) j = Some (txt, UFrame (FHeaders blk)).
Proof.
  intros H Y. destruct (ii_src _ _ _ _ _ (in_inv _ _ _ _ _ _ _ H) s j Y)
    as (t1 & t2 & txt & blk & D0 & E & Ej & _ & _).
  exists txt, blk. rewrite E, Ej. apply heard_at.
Qed.

Lemma delivered_frame p q m b w t1 s fs f j i' :
  In_ p q m b w (t1 ++ [XDec w (Deliver s fs f) j]) i' ->
  exists txt blk, nth_error (heard w (stream s) t1) j = Some (txt, UFrame (FHeaders blk)).
Proof.
  intros H. destruct (in_last_deliver _ _ _ _ _ _ _ _ _ _ _ H) as (i0 & rest & d' & I0 & T & _).
  exact (queued_frame _ _ _ _ _ _ _ _ _ I0 (proj1 (take_src_incl _ _ _ _ T))).
Qed.

(** What the reader holds at a place is what the writer wrote there. *)
Lemma heard_is_said t st w p1 q1 m1 b1 o p2 q2 m2 b2 i sid j x :
  XRun t st -> Out p1 q1 m1 b1 (opposite w) t o -> In_ p2 q2 m2 b2 w t i ->
  nth_error (heard w sid t) j = Some x ->
  exists fs, nth_error (sayings (opposite w) sid t) j = Some (x, fs).
Proof.
  intros R O I N.
  rewrite <- (opposite_twice w) in I at 1.
  pose proof (units_agree t st (opposite w) p1 q1 m1 b1 o p2 q2 m2 b2 i R O I sid) as Ua.
  rewrite opposite_twice in Ua. rewrite Ua in N. apply nth_firstn in N.
  rewrite said_sayings, nth_error_map in N.
  destruct (nth_error (sayings (opposite w) sid t) j) as [y|] eqn:Ny; [|discriminate N].
  cbn in N. injection N as <-. destruct y as [y fs]. exists fs. reflexivity.
Qed.

(** ** The chain *)

Theorem delivery_source t st c b d e w t1 t2 s fs f j :
  H3Fit t st c b d e -> t = t1 ++ XDec w (Deliver s fs f) j :: t2 ->
  exists txt blk,
    nth_error (heard w (stream s) t1) j = Some (txt, UFrame (FHeaders blk))
    /\ nth_error (sayings (opposite w) (stream s) t1) j
       = Some (txt, UFrame (FHeaders blk), Some fs)
    /\ firstn (length txt)
         (skipn (span_start w (stream s) t1 j) (octets (said (opposite w) (stream s) t1))) = txt
    /\ span_start w (stream s) t1 j < span_stop w (stream s) t1 j
    /\ (forall j' txt' u' k, nth_error (heard w (stream s) t1) j' = Some (txt', u') ->
          span_start w (stream s) t1 j <= k < span_stop w (stream s) t1 j ->
          span_start w (stream s) t1 j' <= k < span_stop w (stream s) t1 j' -> j' = j)
    /\ (forall u1 u2 s2 fs2 f2,
          t2 = u1 ++ XDec w (Deliver s2 fs2 f2) j :: u2 -> stream s2 <> stream s).
Proof.
  intros H E.
  (* the two ends' parts, and the run, at the prefix that ends with the delivery *)
  pose proof (fit_pair_run _ _ _ _ _ _ H) as R.
  assert (Ew : t = (t1 ++ [XDec w (Deliver s fs f) j]) ++ t2)
    by (rewrite E, <- app_assoc; reflexivity).
  destruct (xrun_prefix _ _ _ ltac:(rewrite <- Ew; exact R)) as (st1 & R1).
  destruct (xrun_last _ _ _ R1) as (st0 & R0 & _).
  (* the parts of both ends, as the domain gives them *)
  assert (Parts : exists pw qw mw bw o pr qr mr br i,
    Out pw qw mw bw (opposite w) t o /\ In_ pr qr mr br w t i).
  { destruct w.
    - destruct (ft_server _ _ _ _ _ _ H) as ((pw & qw & o & O) & _).
      destruct (ft_client _ _ _ _ _ _ H) as (_ & (pr & qr & i & I) & _).
      exists pw, qw, d, e, o, pr, qr, d, e, i. split; [exact O|exact I].
    - destruct (ft_client _ _ _ _ _ _ H) as ((pw & qw & o & O) & _).
      destruct (ft_server _ _ _ _ _ _ H) as (_ & (pr & qr & i & I) & _).
      exists pw, qw, c, b, o, pr, qr, c, b, i. split; [exact O|exact I]. }
  destruct Parts as (pw & qw & mw & bw & o & pr & qr & mr & br & i & O & I).
  (* restrict them to the prefix *)
  pose proof I as It. rewrite Ew in O, I.
  destruct (out_prefix _ _ _ _ _ _ _ _ O) as (o1 & O1).
  destruct (in_prefix _ _ _ _ _ _ _ _ I) as (i1 & I1).
  destruct (out_last _ _ _ _ _ _ _ _ O1) as (o0 & O0).
  destruct (in_last _ _ _ _ _ _ _ _ I1) as (i0 & I0).
  (* the place, and the frame read there *)
  destruct (delivered_frame _ _ _ _ _ _ _ _ _ _ _ I1) as (txt & blk & Nh).
  exists txt, blk. split; [exact Nh|].
  (* the same place in the writer's record, with the fields declared *)
  assert (Ns : nth_error (sayings (opposite w) (stream s) t1) j
                 = Some (txt, UFrame (FHeaders blk), Some fs)).
  { destruct (heard_is_said t1 st0 w pw qw mw bw o0 pr qr mr br i0 (stream s) j
      (txt, UFrame (FHeaders blk)) R0 O0 I0 Nh) as (fs0 & Ny).
    destruct w; cbn [opposite] in Ny |- *.
    - destruct (fit_origin_client t st c b d e t1 t2 s fs f j H E) as (txt0 & blk0 & N0).
      rewrite Ny in N0. injection N0 as _ _ <-. exact Ny.
    - destruct (fit_origin_server t st c b d e t1 t2 s fs f j H E) as (txt0 & blk0 & N0).
      rewrite Ny in N0. injection N0 as _ _ <-. exact Ny. }
  split; [exact Ns|].
  (* the bytes of the interval, its being non-empty, and nothing sharing it *)
  split; [exact (place_bytes w t1 st0 (stream s) j txt (UFrame (FHeaders blk)) R0 Nh)|].
  split; [exact (span_nonempty pr qr mr br w t1 i0 (stream s) j txt (UFrame (FHeaders blk)) I0 Nh)|].
  split.
  - intros j' txt' u' k N' K K'.
    exact (place_once pr qr mr br w t1 i0 (stream s) j' j txt' u' txt (UFrame (FHeaders blk)) k
      I0 N' Nh K' K).
  - intros u1 u2 s2 fs2 f2 Eu Es.
    refine (delivered_once pr qr mr br w t i t1 u1 u2 s s2 fs fs2 f f2 j It _ (eq_sym Es)).
    rewrite E, Eu. reflexivity.
Qed.

(** ** On the two witnesses of the domain *)

Definition fit_before_request : list xev := firstn 24 fit_t.
Definition mix_before_second : list xev := firstn 23 mix_t.

(** HS660's exchange: the request's field section comes from the eight
    octets of the client's HEADERS frame, place 0 of stream 0. *)
Theorem fit_request_source :
  fit_t = fit_before_request ++ XDec AtServer (Deliver qsec query (Some (Ack 0))) 0 :: skipn 25 fit_t
  /\ nth_error (heard AtServer 0 fit_before_request) 0 = Some (qhead, UFrame (FHeaders qblk))
  /\ nth_error (sayings AtClient 0 fit_before_request) 0
     = Some (qhead, UFrame (FHeaders qblk), Some query)
  /\ span_start AtServer 0 fit_before_request 0 = 0
  /\ span_stop AtServer 0 fit_before_request 0 = 8.
Proof.
  assert (E : fit_t = fit_before_request
                ++ XDec AtServer (Deliver qsec query (Some (Ack 0))) 0 :: skipn 25 fit_t)
    by (vm_compute; reflexivity).
  destruct fit_is_a_pair as (st & H).
  destruct (delivery_source fit_t st 128 1 128 1 AtServer fit_before_request (skipn 25 fit_t)
    qsec query (Some (Ack 0)) 0 H E) as (txt & blk & Nh & Ns & _).
  assert (Eh : nth_error (heard AtServer (stream qsec) fit_before_request) 0
                 = Some (qhead, UFrame (FHeaders qblk))) by (vm_compute; reflexivity).
  rewrite Eh in Nh. injection Nh as <- <-.
  split; [exact E|]. split; [exact Eh|]. split; [exact Ns|].
  split; vm_compute; reflexivity.
Qed.

(** HS663's witness: the second request's field section comes from the
    thirteen octets of its own HEADERS frame, place 0 of stream 4 - a
    different stream, a different frame, a different field list. *)
Theorem mix_second_source :
  mix_t = mix_before_second ++ XDec AtServer (Deliver sec4 q2 None) 0 :: skipn 24 mix_t
  /\ nth_error (heard AtServer 4 mix_before_second) 0 = Some (q4head, UFrame (FHeaders blk4))
  /\ nth_error (sayings AtClient 4 mix_before_second) 0
     = Some (q4head, UFrame (FHeaders blk4), Some q2)
  /\ span_start AtServer 4 mix_before_second 0 = 0
  /\ span_stop AtServer 4 mix_before_second 0 = 13.
Proof.
  assert (E : mix_t = mix_before_second ++ XDec AtServer (Deliver sec4 q2 None) 0 :: skipn 24 mix_t)
    by (vm_compute; reflexivity).
  destruct mix_is_a_pair as (st & H).
  destruct (delivery_source mix_t st 128 1 128 1 AtServer mix_before_second (skipn 24 mix_t)
    sec4 q2 None 0 H E) as (txt & blk & Nh & Ns & _).
  assert (Eh : nth_error (heard AtServer (stream sec4) mix_before_second) 0
                 = Some (q4head, UFrame (FHeaders blk4))) by (vm_compute; reflexivity).
  rewrite Eh in Nh. injection Nh as <- <-.
  split; [exact E|]. split; [exact Eh|]. split; [exact Ns|].
  split; vm_compute; reflexivity.
Qed.
