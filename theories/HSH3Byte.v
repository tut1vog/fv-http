(** * HS662 (file HSH3Byte): a place on a stream is a byte interval of it

    HS661 proved that one place of one stream is delivered at most once,
    and said in its report that whether the *same byte interval* can be
    read twice and registered as two places was not settled there: the
    domain of that file is [HFXH3Plays.In_] alone, with no transport.
    The review (HS-F335) asked for the transport side, and it is short,
    because [HFXH3Free.carried] already holds what is needed.

    A reading end's places on a stream are the entries of
    [HFXH3Free.heard], in the order read.  Place [j] takes the octets
    [span_start j] (inclusive) to [span_stop j] (exclusive) of the lane it
    reads.  The file proves:
    - [place_bytes]: those octets are exactly the bytes the end recorded
      at that place, in the writer's own stream of octets
      ([HFXH3Free.said]) and in the connection's state ([x_txt]);
    - [span_nonempty]: a place is a *non-empty* interval, because every
      unit read parses ([HFQpackWire.read_unit] in each reading rule of
      [HFXH3Plays.In_]) and [HFXH3Units.unit_nonempty] rules out a unit
      read from no bytes at all;
    - [spans_disjoint]: an earlier place stops where a later place has yet
      to start, so the intervals of two places never overlap;
    - [places_apart]: the two together, and [place_once]: an octet of the
      lane belongs to at most one place.

    So in a run of the connection, "the same byte interval read twice and
    registered as two places" does not happen: reading advances [x_took]
    by what it read, and what it read is never empty.  HS661's
    [HSH3Once.delivered_once] rules out the same place twice; this file
    rules out two places over the same octets.

    Two intervals are two *unit instances* read, no more: whether they
    belong to one HTTP message is for the message syntax and the cutting
    into instances to say, not for this file.  [fit_client_spans] shows
    why the care is needed - its three intervals 0-6, 6-9, 9-12 are three
    unit instances (a HEADERS frame and two DATA frames) of one HTTP
    response.  Nor are two places with equal bytes one message: two
    interim responses may carry the same fields.

    What this does not say.  Nothing here is about the fields a place
    carries, nor about what a message is: that is the next step towards
    SD-2.0.  Safe, Viol and Gap on any domain stay OPEN. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HSH3Fit HSH3Once.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Octets of a prefix of the places *)

Lemma octets_nil : octets [] = [].
Proof. reflexivity. Qed.
Lemma octets_cons x l : octets (x :: l) = fst x ++ octets l.
Proof. reflexivity. Qed.

Lemma octets_firstn_mono (l : list (bytes * unit3)) k k' : k <= k' ->
  length (octets (firstn k l)) <= length (octets (firstn k' l)).
Proof.
  intros L. assert (E : firstn k' l = firstn k l ++ skipn k (firstn k' l)).
  { rewrite <- (firstn_skipn k (firstn k' l)) at 1. rewrite firstn_firstn.
    rewrite (Nat.min_l _ _ L). reflexivity. }
  rewrite E, octets_app, length_app. lia.
Qed.

Lemma slice_middle (a c d : bytes) n : n = length a ->
  firstn (length c) (skipn n (a ++ c ++ d)) = c.
Proof.
  intros ->. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Section Pieces.
Variables (l1 l2 : list (bytes * unit3)) (x : bytes * unit3).

Lemma octets_snoc_one : octets (l1 ++ [x]) = octets l1 ++ fst x.
Proof. rewrite octets_app, octets_cons, octets_nil, app_nil_r. reflexivity. Qed.
Lemma octets_mid : octets (l1 ++ x :: l2) = octets l1 ++ fst x ++ octets l2.
Proof. rewrite octets_app, octets_cons. reflexivity. Qed.

End Pieces.

Lemma firstn_at (l1 l2 : list (bytes * unit3)) x j : length l1 = j ->
  firstn j (l1 ++ x :: l2) = l1 /\ firstn (S j) (l1 ++ x :: l2) = l1 ++ [x].
Proof.
  intros <-. split.
  - rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
  - rewrite firstn_app, firstn_all2 by lia.
    replace (S (length l1) - length l1) with 1 by lia. reflexivity.
Qed.

Lemma octets_split (l : list (bytes * unit3)) j x : nth_error l j = Some x ->
  octets (firstn (S j) l) = octets (firstn j l) ++ fst x
  /\ length (octets (firstn j l)) + length (fst x) <= length (octets l).
Proof.
  intros E. destruct (nth_error_split _ _ E) as (l1 & l2 & -> & Hl).
  destruct (firstn_at l1 l2 x j Hl) as [F1 F2].
  rewrite F1, F2, octets_snoc_one. split; [reflexivity|].
  rewrite octets_mid, !length_app. lia.
Qed.

(** The bytes recorded at place [j] are the octets of the places, from
    [length (octets (firstn j l))] on. *)
Lemma nth_slice (l : list (bytes * unit3)) j x : nth_error l j = Some x ->
  firstn (length (fst x)) (skipn (length (octets (firstn j l))) (octets l)) = fst x.
Proof.
  intros E. destruct (nth_error_split _ _ E) as (l1 & l2 & -> & Hl).
  destruct (firstn_at l1 l2 x j Hl) as [F1 _].
  rewrite F1, octets_mid. apply slice_middle. reflexivity.
Qed.

Lemma slice_prefix (a z : bytes) k n : k + n <= length a ->
  firstn n (skipn k (a ++ z)) = firstn n (skipn k a).
Proof.
  intros L. rewrite skipn_app. replace (k - length a) with 0 by lia. cbn [skipn].
  rewrite firstn_app. rewrite length_skipn.
  replace (n - (length a - k)) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

(** ** The interval of a place *)

Section Spans.
Variables (p q : limits) (m b : nat) (w : side).

Definition span_start (sid : nat) (t : list xev) (j : nat) : nat :=
  length (octets (firstn j (heard w sid t))).
Definition span_stop (sid : nat) (t : list xev) (j : nat) : nat :=
  length (octets (firstn (S j) (heard w sid t))).

(** The octets of the interval are the bytes the end read there - in the
    writer's own record of the lane, and so in the connection's state. *)
Theorem place_bytes t s sid j txt u : XRun t s ->
  nth_error (heard w sid t) j = Some (txt, u) ->
  firstn (length txt) (skipn (span_start sid t j) (octets (said (opposite w) sid t))) = txt.
Proof.
  intros R E. destruct (carried t s R (opposite w) sid) as [_ _ [z Z] _].
  rewrite opposite_twice in Z. rewrite Z.
  destruct (octets_split _ _ _ E) as [_ L]. cbn [fst] in L.
  unfold span_start. rewrite slice_prefix by lia.
  exact (nth_slice _ _ _ E).
Qed.

Theorem place_bytes_state t s sid j txt u : XRun t s ->
  nth_error (heard w sid t) j = Some (txt, u) ->
  firstn (length txt) (skipn (span_start sid t j) (x_txt s (opposite w) sid)) = txt.
Proof.
  intros R E. destruct (carried t s R (opposite w) sid) as [T _ _ _].
  rewrite T. exact (place_bytes t s sid j txt u R E).
Qed.

(** A place is never empty: every unit read parses, and no unit parses
    from no bytes. *)

Lemma heard_read_in sid sid0 txt0 u0 txt u t :
  In (txt, u) (heard w sid (t ++ [XRead w sid0 txt0 u0])) ->
  In (txt, u) (heard w sid t) \/ txt = txt0.
Proof.
  rewrite heard_app. intros I. apply in_app_or in I as [I|I]; [left; exact I|right].
  cbn [heard flat_map] in I. destruct (same_side w w && (sid0 =? sid)); cbn [In] in I.
  - destruct I as [I|[]]. injection I as <- <-. reflexivity.
  - exact (False_ind _ I).
Qed.

Lemma heard_say_in sid sid0 txt0 u0 fs txt u t :
  In (txt, u) (heard w sid (t ++ [XSay w sid0 txt0 u0 fs])) -> In (txt, u) (heard w sid t).
Proof. rewrite heard_app. cbn [heard flat_map]. rewrite app_nil_r. exact (fun I => I). Qed.

Lemma heard_dec_in sid op j txt u t :
  In (txt, u) (heard w sid (t ++ [XDec w op j])) -> In (txt, u) (heard w sid t).
Proof. rewrite heard_app. cbn [heard flat_map]. rewrite app_nil_r. exact (fun I => I). Qed.

Theorem heard_nonempty t i sid txt u : In_ p q m b w t i ->
  In (txt, u) (heard w sid t) -> txt <> [].
Proof.
  intros H. induction H as
    [ | t i sid0 txt0 ty H IH U E | t i sid0 txt0 c d' H IH L U D
    | t i sid0 txt0 blk s d' H IH Kp U P D | t i sid0 txt0 f H IH Nh U
    | t i sid0 txt0 f H IH U | t i s fs f j rest d' H IH T D
    | t i id0 f j d' H IH D | t i n j d' H IH D
    | t i sid0 txt0 ty H IH U E | t i sid0 txt0 f owe H IH L U Eo
    | t i sid0 txt0 u0 fs H IH Nt Nf | t i e H IH Q ].
  - cbn [heard flat_map]. exact (False_ind _).
  - intros I. destruct (heard_read_in _ _ _ _ _ _ _ I) as [I2|E2];
      [exact (IH I2)|rewrite E2; intros ->; exact (unit_nonempty _ _ _ _ U)].
  - intros I. destruct (heard_read_in _ _ _ _ _ _ _ I) as [I2|E2];
      [exact (IH I2)|rewrite E2; intros ->; exact (unit_nonempty _ _ _ _ U)].
  - intros I. destruct (heard_read_in _ _ _ _ _ _ _ I) as [I2|E2];
      [exact (IH I2)|rewrite E2; intros ->; exact (unit_nonempty _ _ _ _ U)].
  - intros I. destruct (heard_read_in _ _ _ _ _ _ _ I) as [I2|E2];
      [exact (IH I2)|rewrite E2; intros ->; exact (unit_nonempty _ _ _ _ U)].
  - intros I. destruct (heard_read_in _ _ _ _ _ _ _ I) as [I2|E2];
      [exact (IH I2)|rewrite E2; intros ->; exact (unit_nonempty _ _ _ _ U)].
  - intros I. exact (IH (heard_dec_in _ _ _ _ _ _ I)).
  - intros I. exact (IH (heard_dec_in _ _ _ _ _ _ I)).
  - intros I. exact (IH (heard_dec_in _ _ _ _ _ _ I)).
  - intros I. exact (IH (heard_say_in _ _ _ _ _ _ _ _ I)).
  - intros I. exact (IH (heard_say_in _ _ _ _ _ _ _ _ I)).
  - intros I. exact (IH (heard_say_in _ _ _ _ _ _ _ _ I)).
  - rewrite heard_app, (heard_quiet w sid e Q), app_nil_r. exact IH.
Qed.

Theorem span_nonempty t i sid j txt u : In_ p q m b w t i ->
  nth_error (heard w sid t) j = Some (txt, u) -> span_start sid t j < span_stop sid t j.
Proof.
  intros H E. destruct (octets_split _ _ _ E) as [S _]. cbn [fst] in S.
  assert (N : txt <> []) by (apply (heard_nonempty t i sid txt u H);
    exact (nth_error_In _ _ E)).
  unfold span_start, span_stop. rewrite S, length_app.
  destruct txt as [|x xs]; [exfalso; exact (N eq_refl)|cbn [length]; lia].
Qed.

(** Two places never share an octet. *)
Theorem spans_disjoint t sid j1 j2 : j1 < j2 -> span_stop sid t j1 <= span_start sid t j2.
Proof. intros L. apply octets_firstn_mono. lia. Qed.

Theorem places_apart t i sid j1 j2 txt1 u1 txt2 u2 : In_ p q m b w t i ->
  nth_error (heard w sid t) j1 = Some (txt1, u1) ->
  nth_error (heard w sid t) j2 = Some (txt2, u2) -> j1 < j2 ->
  span_start sid t j1 < span_stop sid t j1 /\ span_stop sid t j1 <= span_start sid t j2
  /\ span_start sid t j2 < span_stop sid t j2.
Proof.
  intros H E1 E2 L. split; [exact (span_nonempty t i sid j1 txt1 u1 H E1)|].
  split; [exact (spans_disjoint t sid j1 j2 L)|].
  exact (span_nonempty t i sid j2 txt2 u2 H E2).
Qed.

(** An octet of the lane belongs to at most one place. *)
Theorem place_once t i sid j1 j2 txt1 u1 txt2 u2 k : In_ p q m b w t i ->
  nth_error (heard w sid t) j1 = Some (txt1, u1) ->
  nth_error (heard w sid t) j2 = Some (txt2, u2) ->
  span_start sid t j1 <= k < span_stop sid t j1 ->
  span_start sid t j2 <= k < span_stop sid t j2 -> j1 = j2.
Proof.
  intros H E1 E2 K1 K2. destruct (lt_eq_lt_dec j1 j2) as [[L|L]|L]; [|exact L|].
  - pose proof (spans_disjoint t sid j1 j2 L). lia.
  - pose proof (spans_disjoint t sid j2 j1 L). lia.
Qed.

End Spans.

(** ** On HS660's compliant exchange *)

(** The client's three places on the request stream: the response's
    HEADERS frame and its two DATA frames, over 0-6, 6-9 and 9-12. *)
Theorem fit_client_spans :
  span_start AtClient 0 fit_t 0 = 0 /\ span_stop AtClient 0 fit_t 0 = 6
  /\ span_start AtClient 0 fit_t 1 = 6 /\ span_stop AtClient 0 fit_t 1 = 9
  /\ span_start AtClient 0 fit_t 2 = 9 /\ span_stop AtClient 0 fit_t 2 = 12.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The server's one place on it: the request's HEADERS frame, over 0-8. *)
Theorem fit_server_span :
  span_start AtServer 0 fit_t 0 = 0 /\ span_stop AtServer 0 fit_t 0 = 8.
Proof. split; vm_compute; reflexivity. Qed.

(** And those octets are the writer's own, byte for byte. *)
Theorem fit_request_bytes :
  firstn (length qhead) (skipn (span_start AtServer 0 fit_t 0) (octets (said AtClient 0 fit_t))) = qhead.
Proof.
  destruct fit_is_a_run as (s & R).
  refine (place_bytes AtServer fit_t s 0 0 qhead (UFrame (FHeaders qblk)) R _).
  vm_compute. reflexivity.
Qed.

Theorem fit_response_bytes :
  firstn (length rhead) (skipn (span_start AtClient 0 fit_t 0) (octets (said AtServer 0 fit_t))) = rhead.
Proof.
  destruct fit_is_a_run as (s & R).
  refine (place_bytes AtClient fit_t s 0 0 rhead (UFrame (FHeaders rblk)) R _).
  vm_compute. reflexivity.
Qed.

(** No two of the client's places on that stream share an octet. *)
Theorem fit_places_apart j1 j2 txt1 u1 txt2 u2 k :
  nth_error (heard AtClient 0 fit_t) j1 = Some (txt1, u1) ->
  nth_error (heard AtClient 0 fit_t) j2 = Some (txt2, u2) ->
  span_start AtClient 0 fit_t j1 <= k < span_stop AtClient 0 fit_t j1 ->
  span_start AtClient 0 fit_t j2 <= k < span_stop AtClient 0 fit_t j2 -> j1 = j2.
Proof.
  intros E1 E2 K1 K2. destruct fit_reads_client as (i & I).
  exact (place_once unlimited unlimited 128 1 AtClient fit_t i 0 j1 j2 txt1 u1 txt2 u2 k I E1 E2 K1 K2).
Qed.
