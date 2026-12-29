(** * SD-2.0-VIII: one HTTP/3 connection, by what each end says and reads

    The executions are HF-X's ([HFXH3Free.XRun], the domain of [HSH3Dom]):
    octets on QUIC streams, and at each end what that end holds them to
    be.  Here is what such an execution gives the common core
    ([TRCommon]).  Nothing of the transport, of frames or of QPACK is
    defined anew.  An end's learning that a half of a stream is over
    ([CEnd]) and its declaring the message there to be whole ([CDone]) are
    the acts of [HFXH3End], shared with HF-X, and so are the executions
    with them ([CRun]) and [Prompted]: no end declares before it has learnt.

    - [place], [msgs]: the messages on one half of a stream, where each
      begins and ends in octets of that stream.  A response is cut by what
      its field section says (interim or not), so a reader that has not
      decoded the section yet has made no claim about the message; it has
      read a frame, and that is on record by itself.  A message is whole
      up to its last octet.  That an end noticed the FIN, and when, is not
      in the facts: who takes the whole message for whole without having
      noticed is right about it, and is without grounds ([TRJust]).  An
      earlier version gave the end of a half a place of its own; see
      [TRFin] for what that called out of step.
    - [Conn3]: the facts of a connection.  Every reading is by the end that
      made it, at the time that it had made it.  A half that was ended
      before it was reset is not broken off.  Only the client names the
      exchange, by its stream.  A response is for the request on its stream
      if its server had read something of that request when it began the
      response, and for none if it had not ([Unasked_at]); later events do
      not change that.
    - [Cuts3]: where each end cuts frames.  These are facts of a connection
      too, but not of its messages, and the core is not asked of them: two
      ends may cut frames differently and hold the same messages
      ([TRDesyncThree.cuts_apart]).  They are there to tell what went on.
    - [conn3_core]: the facts agree if each end reads what the other wrote
      ([HFXH3Life.Consistent3]) and no unit is empty ([Sound3]), is
      [Prompted], and no response is begun before its request ([In_turn]).
      That is where frames and QPACK come in, and all there is of them.
    - [early3_out]: one that holds a message to be whole which its sender
      then gives up by a reset is out of step.
    - [short3_out], [kind3_out], [ahead3_out]: in any list of events, one
      that takes a message to be over where the other goes on, one that
      takes an interim response for a final one, and one that takes for its
      answer what was made for no request, are seen.

    Which stream octets are on is the transport's own contract: a reader
    reads the octets of the stream that it names, or there is no step.  So
    the case [TRVia2Many.unseen] of HTTP/2 cannot be put here.  Nor is it
    shown to be impossible for an implementation of QUIC. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon.
From FvHttp Require Export HFXH3End.
From FvHttp Require HFXH2Front.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation interim := HFXH2Front.interim_fields.

(** ** Messages on one half of a stream *)
Inductive part3 := PHead (o : option (list field)) | PData (b : bytes).
Definition piece := (nat * nat * part3)%type.
(** The frames of messages, each where it is, from octet [a] and unit [n]
    on; [d] has the fields of the section in unit [n], if they are known. *)
Fixpoint place (a n : nat) (d : nat -> option (list field)) (l : list (bytes * unit3)) : list piece := match l with [] => []
  | (txt, u) :: r => let q := place (a + len txt) (S n) d r in
    match u with UFrame (FHeaders _) => (a, a + len txt, PHead (d n)) :: q | UFrame (FData b) => (a, a + len txt, PData b) :: q | _ => q end end.
Fixpoint stop (z : nat) (l : list piece) : nat := match l with [] => z | (_, z', _) :: r => stop z' r end.
Local Abbreviation span3 := (nat * nat * bool * bool)%type.
Fixpoint spans3 (e : bool) (x : nat) (l : list piece) : list span3 := match l with [] => []
  | (a, z, PHead None) :: _ => []
  | (a, z, PHead (Some fs)) :: r => if interim fs then (a, z, false, true) :: spans3 e x r else [(a, stop z r + x, true, e)]
  | (a, z, PData _) :: r => [(a, stop z r + x, true, e)] end.
(** With [e], the last is whole; [x] is added to its length, and is 0 in
    all facts.  A request is one message, and begins with its stream. *)
Definition msgs (up e : bool) (x : nat) (l : list piece) : list span3 := if up then match l with [] => [] | (_, z, _) :: r => [(0, stop z r + x, true, e)] end else spans3 e x l.
Fixpoint cuts (a : nat) (l : list (bytes * unit3)) : list (nat * nat) := match l with [] => [] | (txt, _) :: r => (a, a + len txt) :: cuts (a + len txt) r end.

(** What is less, of the same: fewer frames, and sections not decoded. *)
Inductive Below : list piece -> list piece -> Prop :=
| B_nil l : Below [] l
| B_cons a z p q v l : (p = q \/ p = PHead None /\ exists o, q = PHead o) -> Below v l -> Below ((a, z, p) :: v) ((a, z, q) :: l).
Inductive Sorted3 : nat -> list piece -> Prop :=
| S_nil b : Sorted3 b []
| S_cons b a z p l : b <= a -> a <= z -> Sorted3 z l -> Sorted3 b ((a, z, p) :: l).
Lemma sorted_less b b' l : b' <= b -> Sorted3 b l -> Sorted3 b' l.
Proof. intros L S. destruct S; constructor; auto; lia. Qed.
Lemma place_sorted d l : forall a n, Sorted3 a (place a n d l).
Proof.
  induction l as [|[txt u] l IH]; intros a n; [constructor|]. cbn [place]. pose proof (IH (a + len txt) (S n)) as S. destruct u as [ty|[]|c|f]; try (apply (sorted_less (a + len txt)); [lia|exact S]); constructor; auto; lia.
Qed.
Lemma place_below d d' r l : forall a n, (forall j fs, n <= j < n + len l -> d' j = Some fs -> d j = Some fs) -> Below (place a n d' l) (place a n d (l ++ r)).
Proof.
  induction l as [|[txt u] l IH]; intros a n H; [constructor|]. cbn [app place]. assert (B : Below (place (a + len txt) (S n) d' l) (place (a + len txt) (S n) d (l ++ r))) by (apply IH; intros j fs J; apply H; cbn [List.length]; lia).
  destruct u as [ty|[]|c|f]; try exact B; constructor; auto. destruct (d' n) as [fs|] eqn:E; [left; now rewrite (H n fs ltac:(cbn [List.length]; lia) E)|right; eauto].
Qed.
Lemma place_length d d' l : forall a n, len (place a n d l) = len (place a n d' l).
Proof. induction l as [|[txt u] l IH]; intros a n; [reflexivity|]. cbn [place]. destruct u as [ty|[]|c|f]; cbn [List.length]; auto. Qed.
Lemma stop_far l : forall b z, Sorted3 b l -> z <= b -> z <= stop z l.
Proof. induction l as [|[[a z'] p] l IH]; intros b z S L; [cbn; lia|]. inversion S; subst. cbn [stop]. specialize (IH z' z' ltac:(assumption) ltac:(lia)). lia. Qed.
Lemma below_stop v l : Below v l -> forall z, Sorted3 z l -> stop z v <= stop z l /\ (len v = len l -> stop z v = stop z l).
Proof.
  induction 1 as [l|a z0 p q v l H B IH]; intros z S; [cbn [stop]; split; [apply (stop_far l z); auto|destruct l; [reflexivity|discriminate]]|]. inversion S; subst. cbn [stop List.length]. destruct (IH z0) as [X Y]; [assumption|]. split; [exact X|]. intros [= E]. auto.
Qed.
Lemma spans3_up e e' x x' v l : x <= x' -> Below v l -> forall b k f z la h, Sorted3 b l -> (e = true -> x = x' /\ len v = len l) -> nth_error (spans3 e x v) k = Some (f, z, la, h) ->
  exists z' h', nth_error (spans3 e' x' l) k = Some (f, z', la, h') /\ z <= z' /\ (h = true -> z = z') /\ (la = true -> h = e) /\ (la = false -> h = true).
Proof.
  intros Lx. induction 1 as [l|a z0 p q v l H B IH]; intros b k f z la h S Le N; [destruct k; discriminate N|]. inversion S; subst. assert (Le' : e = true -> x = x' /\ len v = len l) by (intros Q; destruct (Le Q) as [L1 L2]; cbn in L2; split; [exact L1|lia]).
  destruct (below_stop _ _ B z0 ltac:(assumption)) as [St Se]. destruct H as [->|(-> & _)]; [|cbn in N; destruct k; discriminate N]. destruct q as [[fs|]|b0]; cbn [spans3] in *.
  - destruct (interim fs).
    + destruct k as [|k]; [injection N as <- <- <- <-; exists z0, true; repeat split; auto; discriminate|]. exact (IH _ _ _ _ _ _ ltac:(eassumption) Le' N).
    + destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- <- <-. exists (stop z0 l + x'), e'. split; [reflexivity|]. split; [lia|]. split; [intros Q; destruct (Le' Q) as [-> L2]; rewrite (Se L2); reflexivity|]. split; [auto|discriminate].
  - destruct k; discriminate N.
  - destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- <- <-. exists (stop z0 l + x'), e'. split; [reflexivity|]. split; [lia|]. split; [intros Q; destruct (Le' Q) as [-> L2]; rewrite (Se L2); reflexivity|]. split; [auto|discriminate].
Qed.
Lemma msgs_up up e e' x x' v l b k f z la h : x <= x' -> Below v l -> Sorted3 b l -> (e = true -> x = x' /\ len v = len l) -> nth_error (msgs up e x v) k = Some (f, z, la, h) ->
  exists z' h', nth_error (msgs up e' x' l) k = Some (f, z', la, h') /\ z <= z' /\ (h = true -> z = z') /\ (la = true -> h = e) /\ (la = false -> h = true).
Proof.
  intros Lx B S Le N. destruct up; [|exact (spans3_up e e' x x' v l Lx B b k f z la h S Le N)]. destruct B as [l|a z0 p q v l H B]; [destruct k; discriminate N|]. inversion S; subst. cbn [msgs] in *. destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- <- <-. destruct (below_stop _ _ B z0 ltac:(assumption)) as [St Se].
  exists (stop z0 l + x'), e'. split; [reflexivity|]. split; [lia|]. split; [intros Q; destruct (Le Q) as [-> L2]; cbn in L2; rewrite Se; lia|]. split; [auto|discriminate].
Qed.
(** One list has each message in one place, and one final one, its last. *)
Lemma spans3_low e x l : forall b k f z la h, Sorted3 b l -> nth_error (spans3 e x l) k = Some (f, z, la, h) -> b <= f <= z.
Proof.
  induction l as [|[[a z0] p] l IH]; intros b k f z la h S N; [destruct k; discriminate N|]. inversion S; subst. pose proof (stop_far l z0 z0 ltac:(assumption) (le_n _)) as Far. destruct p as [[fs|]|b0]; cbn [spans3] in N.
  - destruct (interim fs); (destruct k as [|k]; [injection N as <- <- <- <-; lia|]); [|destruct k; discriminate N]. specialize (IH _ _ _ _ _ _ ltac:(eassumption) N). lia.
  - destruct k; discriminate N.
  - destruct k as [|k]; [injection N as <- <- <- <-; lia|destruct k; discriminate N].
Qed.
Lemma spans3_one e x l : forall b k k' f z la h f' z' la' h', Sorted3 b l -> nth_error (spans3 e x l) k = Some (f, z, la, h) -> nth_error (spans3 e x l) k' = Some (f', z', la', h') -> (Nat.max f f' < Nat.min z z' -> k = k') /\ (la = true -> f' <= f).
Proof.
  induction l as [|[[a z0] p] l IH]; intros b k k' f z la h f' z' la' h' S N N'; [destruct k; discriminate N|]. inversion S; subst. destruct p as [[fs|]|b0]; cbn [spans3] in N, N'.
  - destruct (interim fs).
    + destruct k as [|k], k' as [|k']; cbn [nth_error] in N, N'.
      * injection N as <- <- <- <-. split; [auto|discriminate].
      * injection N as <- <- <- <-. pose proof (spans3_low _ _ _ _ _ _ _ _ _ ltac:(eassumption) N'). split; [lia|discriminate].
      * injection N' as <- <- <- <-. pose proof (spans3_low _ _ _ _ _ _ _ _ _ ltac:(eassumption) N). split; [lia|intros _; lia].
      * destruct (IH _ _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) N N') as [X Y]. split; [intros M; f_equal; auto|exact Y].
    + destruct k as [|k]; [|destruct k; discriminate N]. destruct k' as [|k']; [|destruct k'; discriminate N']. split; [auto|]. intros _. injection N as <- <- <- <-. injection N' as <- <- <- <-. lia.
  - destruct k; discriminate N.
  - destruct k as [|k]; [|destruct k; discriminate N]. destruct k' as [|k']; [|destruct k'; discriminate N']. split; [auto|]. intros _. injection N as <- <- <- <-. injection N' as <- <- <- <-. lia.
Qed.
Lemma msgs_one up e x l b k k' f z la h f' z' la' h' : Sorted3 b l -> nth_error (msgs up e x l) k = Some (f, z, la, h) -> nth_error (msgs up e x l) k' = Some (f', z', la', h') -> (Nat.max f f' < Nat.min z z' -> k = k') /\ (la = true -> f' <= f).
Proof.
  destruct up; [|apply spans3_one]. intros _ N N'. destruct l as [|[[a z0] p] l]; [destruct k; discriminate N|]. cbn [msgs] in N, N'. destruct k as [|k]; [|destruct k; discriminate N]. destruct k' as [|k']; [|destruct k'; discriminate N']. split; [auto|]. intros _. injection N as <- _ _ _. injection N' as <- _ _ _. lia.
Qed.
Lemma msgs_end up e e' x l : forall k f z h, nth_error (msgs up e 0 l) k = Some (f, z, true, h) -> nth_error (msgs up e' x l) k = Some (f, z + x, true, e').
Proof.
  destruct up; cbn [msgs].
  - destruct l as [|[[a z0] p] l]; intros [|k] f z h N; try discriminate N; [|destruct k; discriminate N]. injection N as <- <- _. cbn. now rewrite Nat.add_0_r.
  - induction l as [|[[a z0] p] l IH]; intros k f z h N; [destruct k; discriminate N|]. destruct p as [[fs|]|b]; cbn [spans3] in *; [destruct (interim fs)| |].
    + destruct k as [|k]; [discriminate N|]. exact (IH _ _ _ _ N).
    + destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- _. cbn. now rewrite Nat.add_0_r.
    + destruct k; discriminate N.
    + destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- _. cbn. now rewrite Nat.add_0_r.
Qed.
Lemma below_refl l : Below l l.
Proof. induction l as [|[[a z] p] l IH]; constructor; auto. Qed.
Lemma flags3 up l b k f z la h : Sorted3 b l -> nth_error (msgs up false 0 l) k = Some (f, z, la, h) -> h = negb la.
Proof.
  intros S N. destruct (msgs_up up false false 0 0 _ _ b _ _ _ _ _ (le_n 0) (below_refl l) S (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & _ & _ & _ & A & B). destruct la; auto.
Qed.
(** The end of a half does not change where its messages are. *)
Lemma ended3 up l : forall k f z la h, nth_error (msgs up true 0 l) k = Some (f, z, la, h) -> h = true /\ nth_error (msgs up false 0 l) k = Some (f, z, la, negb la).
Proof.
  destruct up; cbn [msgs].
  - destruct l as [|[[a z0] p] l]; intros [|k] f z la h N; try discriminate N; [|destruct k; discriminate N]. injection N as <- <- <- <-. auto.
  - induction l as [|[[a z0] p] l IH]; intros k f z la h N; [destruct k; discriminate N|]. destruct p as [[fs|]|b]; cbn [spans3] in *; [destruct (interim fs)| |].
    + destruct k as [|k]; [injection N as <- <- <- <-; auto|]. exact (IH _ _ _ _ _ N).
    + destruct k as [|k]; [injection N as <- <- <- <-; auto|destruct k; discriminate N].
    + destruct k; discriminate N.
    + destruct k as [|k]; [injection N as <- <- <- <-; auto|destruct k; discriminate N].
Qed.
Lemma ended3' up l k f z h : nth_error (msgs up false 0 l) k = Some (f, z, true, h) -> nth_error (msgs up true 0 l) k = Some (f, z, true, true).
Proof. intros N. pose proof (msgs_end _ _ true 0 _ _ _ _ _ N) as Q. now rewrite Nat.add_0_r in Q. Qed.
Lemma cuts_app l r : forall a, cuts a (l ++ r) = cuts a l ++ cuts (a + len (octets l)) r.
Proof. induction l as [|[txt u] l IH]; intros a; cbn; [now rewrite Nat.add_0_r|]. rewrite IH, length_app, Nat.add_assoc. reflexivity. Qed.
Lemma cuts_low l : forall a m, In m (cuts a l) -> a <= fst m <= snd m.
Proof. induction l as [|[txt u] l IH]; intros a m; [intros []|]. cbn. intros [<-|I]; [cbn; lia|]. apply IH in I. lia. Qed.
Lemma cuts_one l : forall a m m', In m (cuts a l) -> In m' (cuts a l) -> Nat.max (fst m) (fst m') < Nat.min (snd m) (snd m') -> m = m'.
Proof.
  induction l as [|[txt u] l IH]; intros a m m'; [intros []|]. cbn. intros [<-|I] [<-|I'] M; [reflexivity|apply cuts_low in I'; cbn in M; lia|apply cuts_low in I; cbn in M; lia|eauto].
Qed.

(** ** The facts *)
Definition line3 : Type := (nat * bool)%type.     (* one half of a stream *)
Definition is_req (i : nat) : Prop := i mod 4 = 0.
Definition wr (up : bool) : side := if up then AtClient else AtServer.
Definition rdr (up : bool) : side := opposite (wr up).
Local Abbreviation rd up := (opposite (wr up)).
Definition written (w : side) (i : nat) (t : list xev) (j : nat) : option (list field) := match nth_error (sayings w i t) j with Some (_, _, o) => o | None => None end.
(** Of the sections that [who] has read on stream [i], what it has decoded
    some of them to be: any of them, and any time. *)
Definition Decodes (who : side) (i : nat) (t : list xev) (d : nat -> option (list field)) : Prop := forall j fs, d j = Some fs -> exists s f, In (XDec who (Deliver s fs f) j) t /\ stream s = i.
Definition wrote3 (up : bool) (i : nat) (t t' : list cev) : list piece := place 0 0 (written (wr up) i (xs t)) (said (wr up) i (xs t')).
Definition full3 (t : list cev) (up : bool) (i : nat) := wrote3 up i t t.
Definition of_message (u : unit3) : bool := match u with UFrame (FHeaders _) | UFrame (FData _) => true | _ => false end.
(** The server began the response at octet [f] when [t1] had happened. *)
Definition Starts_at (t : list cev) (i f : nat) (t1 : list cev) : Prop := exists txt u fs t2, t = t1 ++ CX (XSay AtServer i txt u fs) :: t2 /\ of_message u = true /\ len (octets (said AtServer i (xs t1))) = f.
(** What it had of the request by then: nothing, a part, or all. *)
Definition Asked_by (i : nat) (t1 : list cev) : Prop := exists x, In x (heard AtServer i (xs t1)) /\ of_message (snd x) = true.
Definition Asked_whole (i : nat) (t1 : list cev) : Prop := Asked_by i t1 /\ In (CDone AtServer i) t1.
(** It had nothing when it began this one.  Of the other responses on the
    stream that says nothing. *)
Definition Unasked_at (t : list cev) (i f : nat) : Prop := exists t1, Starts_at t i f t1 /\ ~ Asked_by i t1.
Definition In_turn (t : list cev) : Prop := forall i f, is_req i -> ~ Unasked_at t i f.
(** Who names the exchange: not the server, for it cannot tell. *)
Definition who3 (up reader : bool) (i : nat) : option nat := if Bool.eqb up reader then None else Some i.
Definition claim3 (reader : bool) (i : nat) (up : bool) (m : span3) : @claim nat line3 := let '(f, z, l, h) := m in Claim (who3 up reader i) (i, up) f z (if h then Whole else Part) l.
Inductive Conn3 (t : list cev) : @fact nat line3 -> Prop :=
| N_said up i t1 t2 m : is_req i -> t = t1 ++ t2 -> In m (msgs up false 0 (wrote3 up i t t1)) -> Conn3 t (Says (claim3 false i up m))
| N_fin up i t1 t2 m : is_req i -> t = t1 ++ CX (XFin (wr up) i) :: t2 -> In m (msgs up true 0 (wrote3 up i t t1)) -> Conn3 t (Says (claim3 false i up m))
| N_reset up i t1 t2 f z : is_req i -> t = t1 ++ CX (XReset (wr up) i) :: t2 -> ~ In (XFin (wr up) i) (xs t1) -> In (f, z, true, false) (msgs up false 0 (wrote3 up i t t1)) -> Conn3 t (Says (Claim (who3 up false i) (i, up) f z Broken true))
| N_read up i t1 t2 d m : is_req i -> t = t1 ++ t2 -> Decodes (rd up) i (xs t) d -> In m (msgs up false 0 (place 0 0 d (heard (rd up) i (xs t1)))) -> Conn3 t (Says (claim3 true i up m))
| N_done up i t1 t2 d m : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Decodes (rd up) i (xs t) d -> In m (msgs up true 0 (place 0 0 d (heard (rd up) i (xs t1)))) -> Conn3 t (Says (claim3 true i up m))
| N_for i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> ~ Unasked_at t i f -> Conn3 t (Answers ((i, false), f) ((i, true), 0))
| N_none i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> Unasked_at t i f -> Conn3 t (Stray ((i, false), f)).
(** Where each end cuts frames. *)
Definition cut3 (reader : bool) (i : nat) (up : bool) (m : nat * nat) : @claim nat line3 := Claim (who3 up reader i) (i, up) (fst m) (snd m) Whole false.
Inductive Cuts3 (t : list cev) : @fact nat line3 -> Prop :=
| N_wcut up i m : In m (cuts 0 (said (wr up) i (xs t))) -> Cuts3 t (Says (cut3 false i up m))
| N_rcut up i m : In m (cuts 0 (heard (rd up) i (xs t))) -> Cuts3 t (Says (cut3 true i up m)).
Lemma who3_is up b i x : who3 up b i = Some x -> x = i.
Proof. unfold who3. destruct (Bool.eqb up b); congruence. Qed.
Lemma conn3_answers t m q : Conn3 t (Answers m q) -> exists i f z l h, is_req i /\ In (f, z, l, h) (spans3 false 0 (wrote3 false i t t)) /\ m = ((i, false), f) /\ q = ((i, true), 0) /\ ~ Unasked_at t i f.
Proof. intros H. inversion H; subst. eauto 12. Qed.
Lemma conn3_stray t m : Conn3 t (Stray m) -> exists i f z l h, is_req i /\ In (f, z, l, h) (spans3 false 0 (wrote3 false i t t)) /\ m = ((i, false), f) /\ Unasked_at t i f.
Proof. intros H. inversion H; subst. eauto 12. Qed.
Lemma conn3_plain t m r : ~ Conn3 t (Relays m r).
Proof. intros H. inversion H. Qed.
Lemma conn3_spot t c i up n : Conn3 t (Says c) -> c_at c = ((i, up), n) -> forall x, c_who c = Some x -> x = i.
Proof. intros H E x W. inversion H; subst c; try destruct m as [[[f0 z0] l0] h0]; cbn in E, W; injection E as -> -> _; exact (who3_is _ _ _ _ W). Qed.
(** ** Each response by itself *)
Theorem unasked_stays t t' i f : Unasked_at t i f -> Unasked_at (t ++ t') i f.
Proof. intros (t1 & (txt & u & fs & t2 & -> & M & L) & N). exists t1. split; [|exact N]. exists txt, u, fs, (t2 ++ t'). split; [now rewrite <- app_assoc|auto]. Qed.
Lemma place_at d l : forall a n f z p, In (f, z, p) (place a n d l) -> exists l1 txt u l2, l = l1 ++ (txt, u) :: l2 /\ of_message u = true /\ f = a + len (octets l1).
Proof.
  induction l as [|[txt u] l IH]; intros a n f z p; [intros []|]. cbn [place]. assert (K : In (f, z, p) (place (a + len txt) (S n) d l) -> exists l1 txt0 u0 l2, (txt, u) :: l = l1 ++ (txt0, u0) :: l2 /\ of_message u0 = true /\ f = a + len (octets l1)).
  { intros I. destruct (IH _ _ _ _ _ I) as (l1 & x & v & l2 & -> & M & ->). exists ((txt, u) :: l1), x, v, l2. split; [reflexivity|]. split; [exact M|]. change (octets ((txt, u) :: l1)) with (txt ++ octets l1). rewrite length_app. lia. }
  destruct u as [ty|[]|c|g]; try exact K; (intros [E|I]; [injection E as <- _ _; exists [], txt; eexists _, l; split; [reflexivity|]; split; [reflexivity|cbn; lia]|exact (K I)]).
Qed.
Lemma spans_at e x l f z la h : In (f, z, la, h) (spans3 e x l) -> exists z' p, In (f, z', p) l.
Proof.
  induction l as [|[[a z0] p] l IH]; [intros []|]. destruct p as [[fs|]|b]; cbn [spans3]; [destruct (HFXH2Front.interim_fields fs)| |]; try (now intros []).
  - intros [E|I]; [injection E as <- _ _ _; eexists _, _; now left|]. destruct (IH I) as (z' & p & J). exists z', p. now right.
  - intros [E|[]]. injection E as <- _ _ _. eexists _, _. now left.
  - intros [E|[]]. injection E as <- _ _ _. eexists _, _. now left.
Qed.
Lemma said_at who i : forall l l1 txt u l2, said who i l = l1 ++ (txt, u) :: l2 -> exists a fs b, l = a ++ XSay who i txt u fs :: b /\ said who i a = l1.
Proof.
  induction l as [|e l IH]; intros l1 txt u l2 E; [destruct l1; discriminate E|]. rewrite (said_app who i [e] l : said who i (e :: l) = _) in E.
  assert (K : forall k, said who i [e] = k -> forall l1', l1 = k ++ l1' -> said who i l = l1' ++ (txt, u) :: l2 -> exists a fs b, e :: l = a ++ XSay who i txt u fs :: b /\ said who i a = l1).
  { intros k Ek l1' -> E'. destruct (IH _ _ _ _ E') as (a & fs & b & -> & Ea). exists (e :: a), fs, b. split; [reflexivity|]. rewrite (said_app who i [e] a : said who i (e :: a) = _). now rewrite Ek, Ea. }
  destruct e as [w j x v fs| | | | | | | |]; try (exact (K [] eq_refl l1 eq_refl E)). destruct (same_side w who && (j =? i)) eqn:Q.
  - assert (S1 : said who i [XSay w j x v fs] = [(x, v)]) by (cbn; now rewrite Q). rewrite S1 in E. destruct l1 as [|y l1].
    + injection E as -> -> _. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. exists [], fs, l. auto.
    + injection E as <- E. exact (K _ S1 l1 eq_refl E).
  - assert (S0 : said who i [XSay w j x v fs] = []) by (cbn; now rewrite Q). rewrite S0 in E. exact (K _ S0 l1 eq_refl E).
Qed.
Lemma xs_at t0 : forall a x b, xs t0 = a ++ x :: b -> exists t1 t2, t0 = t1 ++ CX x :: t2 /\ xs t1 = a.
Proof.
  induction t0 as [|e t0 IH]; intros a x b E; [destruct a; discriminate E|]. destruct e as [y|w i|w i].
  - change (xs (CX y :: t0)) with (y :: xs t0) in E. destruct a as [|y' a]; injection E as -> E; [exists [], t0; auto|]. destruct (IH _ _ _ E) as (t1 & t2 & -> & <-). exists (CX y' :: t1), t2. auto.
  - destruct (IH _ _ _ E) as (t1 & t2 & -> & <-). exists (CEnd w i :: t1), t2. auto.
  - destruct (IH _ _ _ E) as (t1 & t2 & -> & <-). exists (CDone w i :: t1), t2. auto.
Qed.
(** Every response has a moment at which it was begun, *)
Theorem response_starts t i f z l h : In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> exists t1, Starts_at t i f t1.
Proof.
  intros I. apply spans_at in I as (z' & p & I). apply place_at in I as (l1 & txt & u & l2 & E & M & ->). apply said_at in E as (a & fs & b & E & <-). apply xs_at in E as (t1 & t2 & -> & <-). exists t1, txt, u, fs, t2. auto.
Qed.
Lemma asked_dec i t1 : Asked_by i t1 \/ ~ Asked_by i t1.
Proof.
  destruct (existsb (fun x => of_message (snd x)) (heard AtServer i (xs t1))) eqn:Q; [left; apply existsb_exists in Q as (x & I & M); exists x; auto|right]. intros (x & I & M). apply (Bool.diff_true_false). rewrite <- Q. symmetry. apply existsb_exists. eauto.
Qed.
(** and where it was made for the request something of that had been read. *)
Theorem made_asked t i f z l h : In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> ~ Unasked_at t i f -> exists t1, Starts_at t i f t1 /\ Asked_by i t1.
Proof. intros I N. destruct (response_starts _ _ _ _ _ _ I) as (t1 & S). destruct (asked_dec i t1) as [A|A]; [eauto|]. destruct N. exists t1. auto. Qed.
(** One moment only, if no frame is empty.  So an answer that was begun when
    a part of the request had been read is made for it. *)
Theorem one_start t i f t1 t2 : (forall x, In x (said AtServer i (xs t)) -> fst x <> []) -> Starts_at t i f t1 -> Starts_at t i f t2 -> t1 = t2.
Proof.
  intros Ne (x & u & fs & r & E & _ & L) (x' & u' & fs' & r' & E' & _ & L').
  assert (W : forall t1 t2 x u fs r y, t = t1 ++ CX (XSay AtServer i x u fs) :: r -> t2 = t1 ++ CX (XSay AtServer i x u fs) :: y -> len (octets (said AtServer i (xs t1))) < len (octets (said AtServer i (xs t2)))).
  { clear - Ne. intros t1 t2 x u fs r y E ->. assert (Nx : x <> []) by (apply (Ne (x, u)); rewrite E, xs_app, said_app; apply in_or_app; right; cbn; rewrite Nat.eqb_refl; now left).
    rewrite xs_app, said_app, octets_app, length_app. cbn. rewrite Nat.eqb_refl. cbn. rewrite length_app. destruct x; [now destruct Nx|cbn; lia]. }
  destruct (Nat.lt_trichotomy (len t1) (len t2)) as [Q|[Q|Q]].
  - exfalso. assert (X : exists y, t2 = t1 ++ CX (XSay AtServer i x u fs) :: y). { pose proof (f_equal (firstn (len t2)) (eq_trans (eq_sym E') E)) as F. rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r, firstn_app, (firstn_all2 t1) in F by lia. destruct (len t2 - len t1) as [|m] eqn:D; [lia|]. cbn [firstn] in F. eauto. }
    destruct X as (y & X). pose proof (W _ _ _ _ _ _ _ E X). lia.
  - pose proof (f_equal (firstn (len t1)) (eq_trans (eq_sym E) E')) as F. rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r, Q, firstn_app, Nat.sub_diag, firstn_all, app_nil_r in F. exact F.
  - exfalso. assert (X : exists y, t1 = t2 ++ CX (XSay AtServer i x' u' fs') :: y). { pose proof (f_equal (firstn (len t1)) (eq_trans (eq_sym E) E')) as F. rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r, firstn_app, (firstn_all2 t2) in F by lia. destruct (len t1 - len t2) as [|m] eqn:D; [lia|]. cbn [firstn] in F. eauto. }
    destruct X as (y & X). pose proof (W _ _ _ _ _ _ _ E' X). lia.
Qed.
Theorem early_asked t i f t1 : (forall x, In x (said AtServer i (xs t)) -> fst x <> []) -> Starts_at t i f t1 -> Asked_by i t1 -> ~ Unasked_at t i f.
Proof. intros Ne S A (t2 & S' & N). now rewrite (one_start _ _ _ _ _ Ne S S') in A. Qed.
(** No response is before its request: by going through the events. *)
Fixpoint turnb (seen : list nat) (l : list cev) : bool := match l with [] => true
  | CX (XRead AtServer i _ u) :: r => turnb (if of_message u then i :: seen else seen) r
  | CX (XSay AtServer i _ u _) :: r => (negb (of_message u) || negb (i mod 4 =? 0) || existsb (Nat.eqb i) seen) && turnb seen r
  | _ :: r => turnb seen r end.
Lemma turnb_right : forall l t0 seen, (forall i, In i seen -> Asked_by i t0) -> turnb seen l = true -> forall i t1 txt u fs t2, is_req i -> l = t1 ++ CX (XSay AtServer i txt u fs) :: t2 -> of_message u = true -> Asked_by i (t0 ++ t1).
Proof.
  assert (More : forall i a b, Asked_by i a -> Asked_by i (a ++ b)) by (intros i a b (x & I & M); exists x; rewrite xs_app, heard_app; split; [apply in_or_app; now left|exact M]).
  induction l as [|e l IH]; intros t0 seen H T i t1 txt u fs t2 Rq E M; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as E1 E.
  - subst e. cbn [turnb] in T. rewrite M in T. unfold is_req in Rq. rewrite Rq in T. cbn in T. apply andb_true_iff in T as [T _]. apply existsb_exists in T as (j & I & Q). apply Nat.eqb_eq in Q as <-. rewrite app_nil_r. exact (H _ I).
  - subst e1. replace (t0 ++ e :: t1) with ((t0 ++ [e]) ++ t1) by (rewrite <- app_assoc; reflexivity).
    assert (Old : forall j, In j seen -> Asked_by j (t0 ++ [e])) by (intros j I; exact (More _ _ _ (H _ I))).
    assert (G : exists seen', turnb seen' l = true /\ forall j, In j seen' -> Asked_by j (t0 ++ [e])).
    { destruct e as [x| |]; try (exists seen; auto; fail). destruct x as [w j tx v g| |w j tx v| | | | | |]; try (exists seen; auto; fail); destruct w; try (exists seen; auto; fail); cbn [turnb] in T.
      - exists seen. split; [exact (proj2 (proj1 (andb_true_iff _ _) T))|exact Old].
      - destruct (of_message v) eqn:V; [|exists seen; auto]. exists (j :: seen). split; [exact T|]. intros j' [<-|I]; [|exact (Old _ I)]. exists (tx, v). split; [|exact V]. rewrite xs_app, heard_app. apply in_or_app. right. cbn. rewrite Nat.eqb_refl. now left. }
    destruct G as (seen' & T' & H'). exact (IH _ _ H' T' _ _ _ _ _ _ Rq E M).
Qed.
Lemma in_turn t : turnb [] t = true -> In_turn t.
Proof. intros T i f Rq (t1 & (txt & u & fs & t2 & E & M & _) & N). apply N. exact (turnb_right t [] [] (fun _ (F : False) => match F with end) T _ _ _ _ _ _ Rq E M). Qed.
Lemma in_turn_at t i f : turnb [] t = true -> is_req i -> ~ Unasked_at t i f.
Proof. intros T. exact (in_turn t T i f). Qed.
(** Where the server says no more, nothing changes. *)
Lemma turn_more t l : In_turn t -> (forall i, said AtServer i (xs l) = []) -> In_turn (t ++ l).
Proof.
  intros T Q i f Rq (t1 & (txt & u & fs & t2 & E & M & L) & N). apply app_eq_app in E as (x & [[A B]|[A B]]).
  - destruct x as [|e x].
    + cbn in B. subst l. specialize (Q i). cbn in Q. rewrite Nat.eqb_refl in Q. discriminate Q.
    + injection B as <- B. apply (T i f Rq). exists t1. split; [|exact N]. exists txt, u, fs, x. auto.
  - subst l. specialize (Q i). rewrite xs_app, said_app in Q. apply app_eq_nil in Q as [_ Q]. cbn in Q. rewrite Nat.eqb_refl in Q. discriminate Q.
Qed.
(** Whatever the events, a claim about a request is one about the only
    message of its half, and one that begins it. *)
Lemma asks_whole t c i : Conn3 t (Says c) -> c_line c = (i, true) -> c_from c = 0 /\ c_last c = true.
Proof.
  assert (Q : forall e x l m, In m (msgs true e x l) -> fst (fst (fst m)) = 0 /\ snd (fst m) = true) by (intros e x [|[[a z] p] l] m; [intros []|]; intros [<-|[]]; auto).
  intros H. inversion H as [up j t1 t2 m Rq E I|up j t1 t2 m Rq E I|up j t1 t2 f z Rq E No I|up j t1 t2 d m Rq E D I|up j t1 t2 d m Rq E D I| |]; subst c; try (destruct m as [[[f z] l] h]); intros [= -> ->]; exact (Q _ _ _ _ I).
Qed.

(** ** When the two ends read alike *)
Lemma fin_flag w i t1 s0 : XRun t1 s0 -> x_fin s0 w i = true -> In (XFin w i) t1.
Proof.
  intros X. induction X as [|t1 s0 e s' X IH S]; [discriminate|]. intros F. apply in_or_app. inversion S; subst; cbn [x_fin] in F; auto. unfold at_lane in F. destruct (same_side w who && (i =? sid)) eqn:Q; [|auto]. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. right. now left.
Qed.
Definition Sound3 (w : side) (t : list xev) : Prop := Consistent3 w t /\ forall i x, In x (said w i t) -> fst x <> [].
Section Alike.
Variables (t : list cev) (s : ist).
Hypothesis R : CRun t s.
Hypothesis Sd : forall w, Sound3 w (xs t).
Local Abbreviation full up i := (wrote3 up i t t).
Lemma said_part up i t1 t2 : t = t1 ++ t2 -> Below (wrote3 up i t t1) (full up i).
Proof. intros E. unfold wrote3. replace (said (wr up) i (xs t)) with (said (wr up) i (xs t1) ++ said (wr up) i (xs t2)) by (rewrite <- said_app, <- xs_app, <- E; reflexivity). apply place_below. auto. Qed.
Lemma read_part up i t1 t2 : t = t1 ++ t2 -> exists r, said (wr up) i (xs t) = heard (rd up) i (xs t1) ++ r.
Proof.
  intros E. destruct (Sd (wr up)) as [[C _] _]. specialize (C i). exists (heard (rd up) i (xs t2) ++ skipn (len (heard (rd up) i (xs t))) (said (wr up) i (xs t))). rewrite app_assoc, <- heard_app, <- xs_app, <- E. rewrite C at 1. symmetry. rewrite C at 1. rewrite length_firstn.
  pose proof (f_equal (@List.length _) C) as L. rewrite length_firstn in L. rewrite <- L. apply firstn_skipn.
Qed.
Lemma decode_right up i d j fs : Decodes (rd up) i (xs t) d -> d j = Some fs -> written (wr up) i (xs t) j = Some fs.
Proof.
  intros D E. destruct (D _ _ E) as (sc & f & I & <-). apply in_split in I as (a & b & I). destruct (Sd (wr up)) as [[_ C] _]. destruct (C _ _ _ _ _ _ I) as (txt & blk & N). unfold written. now rewrite N.
Qed.
Lemma read_below up i t1 t2 d : t = t1 ++ t2 -> Decodes (rd up) i (xs t) d -> Below (place 0 0 d (heard (rd up) i (xs t1))) (full up i).
Proof. intros E D. destruct (read_part up i _ _ E) as (r & Er). unfold wrote3. rewrite Er. apply place_below. intros j fs _. exact (decode_right _ _ _ _ _ D). Qed.
Lemma fin_all w i t1 t2 : t = t1 ++ CX (XFin w i) :: t2 -> said w i (xs t) = said w i (xs t1).
Proof. intros E. pose proof (crun_x _ _ R) as X. rewrite E, xs_app in *. cbn [xs flat_map app] in *. exact (closed_after_fin _ _ _ _ _ X). Qed.
Lemma took_all up i t1 t2 : t = t1 ++ CEnd (rd up) i :: t2 -> said (wr up) i (xs t) = heard (rd up) i (xs t1) /\ In (XFin (wr up) i) (xs t).
Proof.
  intros E. pose proof R as R0. rewrite E in R0. destruct (crun_at _ _ _ _ R0) as (s1 & s2 & R1 & S). pose proof (crun_x _ _ R1) as X. destruct (end_inv _ _ _ _ S) as [Fi To]. rewrite opposite_twice in Fi, To. pose proof (fin_flag (wr up) i _ _ X Fi) as If.
  destruct (read_part up i _ _ E) as (r & Er). destruct (carried _ _ X (wr up) i) as [T K _ _].
  assert (Ec : said (wr up) i (xs t) = said (wr up) i (xs t1)).
  { apply in_split in If as (a & b & If). pose proof (crun_x _ _ R) as Y. pose proof X as X1. rewrite If in X1. rewrite E, xs_app, If, <- app_assoc in Y |- *. cbn [app] in Y |- *. rewrite (closed_after_fin _ _ _ _ _ Y), (closed_after_fin _ _ _ _ _ X1). reflexivity. }
  split; [|rewrite E, xs_app; apply in_or_app; now left]. rewrite Er. destruct r as [|x r]; [apply app_nil_r|]. exfalso. rewrite K, T, <- Ec, Er, octets_app, length_app in To. pose proof (proj2 (Sd (wr up)) i x) as Ne. rewrite Er in Ne. specialize (Ne ltac:(apply in_or_app; right; now left)). destruct x as [txt u]. cbn in Ne, To. destruct txt; [now apply Ne|cbn in To; lia].
Qed.
Section Heard.
Hypothesis Pr : Prompted t.
Lemma over_all up i t1 t2 : t = t1 ++ CDone (rd up) i :: t2 -> said (wr up) i (xs t) = heard (rd up) i (xs t1) /\ In (XFin (wr up) i) (xs t).
Proof.
  intros E. pose proof (Pr _ _ _ _ E) as I. apply in_split in I as (a & b & I). assert (E' : t = a ++ CEnd (rd up) i :: (b ++ CDone (rd up) i :: t2)) by (rewrite E, I, <- app_assoc; reflexivity).
  destruct (took_all _ _ _ _ E') as [Ea If]. split; [|exact If]. destruct (read_part up i _ _ E) as (r & Er). assert (Eh : heard (rd up) i (xs t1) = heard (rd up) i (xs a) ++ heard (rd up) i (xs b)) by (rewrite I, xs_app, heard_app; reflexivity).
  rewrite Eh in *. pose proof (f_equal (@List.length _) Er) as L. rewrite Ea, !length_app in L. destruct (heard (rd up) i (xs b)) as [|y q]; [rewrite app_nil_r; exact Ea|cbn in L; lia].
Qed.
(** Each claim is of a message that was written, and no more is claimed. *)
Definition Of3 (c : @claim nat line3) : Prop := exists up i k z' h', is_req i /\ nth_error (msgs up false 0 (full up i)) k = Some (c_from c, z', c_last c, h') /\ (forall x, c_who c = Some x -> x = i) /\ c_line c = (i, up) /\ c_to c <= z' /\ (c_ext c = Whole -> c_to c = z' /\ (c_last c = true -> In (XFin (wr up) i) (xs t))) /\ (c_ext c = Broken -> c_last c = true /\ ~ In (XFin (wr up) i) (xs t)).
Lemma of_up b up i e v m : is_req i -> Below v (full up i) -> (e = true -> (0 = 0 /\ len v = len (full up i)) /\ In (XFin (wr up) i) (xs t)) -> In m (msgs up e 0 v) -> Of3 (claim3 b i up m).
Proof.
  intros Rq B He I. destruct m as [[[f z] l] h]. apply In_nth_error in I as (k & N). destruct (msgs_up _ _ false _ 0 _ _ 0 _ _ _ _ _ (le_n 0) B (place_sorted _ _ _ _) (fun Q => proj1 (He Q)) N) as (z' & h' & N' & Le & Wh & Lt & Lf). exists up, i, k, z', h'. cbn. split; [exact Rq|]. split; [exact N'|]. split; [intros x; apply who3_is|]. repeat split; auto.
  - destruct h; [auto|discriminate].
  - intros ->. apply He. destruct h; [symmetry; auto|discriminate].
  - destruct h; discriminate.
  - destruct h; discriminate.
Qed.
Lemma conn3_of c : Conn3 t (Says c) -> Of3 c.
Proof.
  intros H. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E No I|up i t1 t2 d m Rq E D I|up i t1 t2 d m Rq E D I| |]; subst c.
  - refine (of_up _ _ _ _ _ _ Rq (said_part _ _ _ _ E) _ I). discriminate.
  - refine (of_up _ _ _ _ _ _ Rq (said_part _ _ _ _ E) _ I). intros _. split; [split; [reflexivity|unfold wrote3; now rewrite (fin_all _ _ _ _ E)]|]. rewrite E, xs_app. apply in_or_app. right. now left.
  - pose proof (crun_x _ _ R) as X. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (said_part _ _ _ _ E) (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & N' & Le & _). exists up, i, k, z', h'. cbn. split; [exact Rq|]. split; [exact N'|]. split; [intros x; apply who3_is|]. repeat split; auto; try discriminate.
    intros J. rewrite E, xs_app in J. apply in_app_or in J as [J|J]; [exact (No J)|]. change (In (XFin (wr up) i) (XReset (wr up) i :: xs t2)) in J. destruct J as [J|J]; [discriminate J|]. apply in_split in J as (a & b & J). rewrite E, xs_app in X. cbn [xs flat_map app] in X. fold (xs t2) in X. rewrite J in X.
    replace (xs t1 ++ XReset (wr up) i :: a ++ XFin (wr up) i :: b) with (((xs t1 ++ XReset (wr up) i :: a) ++ [XFin (wr up) i]) ++ b) in X by (rewrite <- !app_assoc; reflexivity). destruct (xrun_prefix _ _ _ X) as (s1 & X1). destruct (xrun_last _ _ _ X1) as (s2 & X2 & S).
    pose proof (proj2 (flags_run _ _ X2 (wr up) i) ltac:(apply in_or_app; right; now left)) as F. inversion S; subst. congruence.
  - refine (of_up _ _ _ _ _ _ Rq (read_below _ _ _ _ _ E D) _ I). discriminate.
  - destruct (over_all _ _ _ _ E) as (Ea & If). refine (of_up _ _ _ _ _ _ Rq (read_below _ _ _ _ _ E D) _ I). intros _. split; [|exact If]. split; [reflexivity|]. unfold wrote3. rewrite Ea. apply place_length.
Qed.
Hypothesis Tu : In_turn t.
Theorem conn3_core : Core (Conn3 t).
Proof.
  constructor.
  - intros c d Hc Hd [ML M]. apply conn3_of in Hc as (up & i & k & z & h & _ & N & W & L & Le & Wh & Br). apply conn3_of in Hd as (up' & i' & k' & z' & h' & _ & N' & W' & L' & Le' & Wh' & Br').
    rewrite L, L' in ML. injection ML as <- <-. destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') as [K _]. specialize (K ltac:(lia)). subst k'. rewrite N in N'. injection N' as Ef <- El <-. unfold Agree, Within. split; [intros x y X Y; rewrite (W _ X), (W' _ Y); reflexivity|]. split; [exact Ef|]. split; [exact El|]. split; intros Q.
    + destruct (Wh Q) as [-> F]. split; [exact Le'|]. intros B. destruct (Br' B) as [B1 B2]. apply B2, F. congruence.
    + destruct (Wh' Q) as [-> F]. split; [exact Le|]. intros B. destruct (Br B) as [B1 B2]. apply B2, F. congruence.
  - intros m q c d x y A Hc Hd Ec Ed _ _ Wc Wd. apply conn3_answers in A as (i & f & z & l & h & _ & _ & -> & -> & _). rewrite (conn3_spot _ _ _ _ _ Hc Ec _ Wc), (conn3_spot _ _ _ _ _ Hd Ed _ Wd). reflexivity.
  - intros m q r _ H. destruct (conn3_plain _ _ _ H).
  - intros m c H. apply conn3_stray in H as (i & f & z & l & h & Rq & _ & _ & U). destruct (Tu _ _ Rq U).
  - intros c d x Hc Hd Wc Wd El _ _ La. apply conn3_of in Hc as (up & i & k & z & h & _ & N & W & L & _). apply conn3_of in Hd as (up' & i' & k' & z' & h' & _ & N' & W' & L' & _).
    rewrite L, L' in El. injection El as <- <-. exact (proj2 (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') La).
  - intros m b b' H. inversion H.
Qed.
End Heard.
(** What a reader holds to be the [k]-th message of a half begins the
    [k]-th that was written there; and has all the octets of it, if the
    reader has learnt that the half is over. *)
Theorem read3_said up i e t1 t2 d k f z l h : t = t1 ++ t2 -> (e = true -> In (CEnd (rd up) i) t1) -> Decodes (rd up) i (xs t) d ->
  nth_error (msgs up e 0 (place 0 0 d (heard (rd up) i (xs t1)))) k = Some (f, z, l, h) -> exists z' h', nth_error (msgs up false 0 (full up i)) k = Some (f, z', l, h') /\ z <= z' /\ (h = true -> z = z').
Proof.
  intros E He D N. assert (L : e = true -> 0 = 0 /\ len (place 0 0 d (heard (rd up) i (xs t1))) = len (full up i)).
  { intros Q. split; [reflexivity|]. pose proof (He Q) as I. apply in_split in I as (a & b & I). assert (E' : t = a ++ CEnd (rd up) i :: (b ++ t2)) by (rewrite E, I, <- app_assoc; reflexivity). destruct (took_all _ _ _ _ E') as [Ea _]. destruct (read_part up i _ _ E) as (r & Er).
    assert (Eh : heard (rd up) i (xs t1) = heard (rd up) i (xs a) ++ heard (rd up) i (xs b)) by (rewrite I, xs_app, heard_app; reflexivity). pose proof (f_equal (@List.length _) Er) as Ln. rewrite Eh, Ea, !length_app in Ln. unfold wrote3. rewrite Eh, Ea.
    destruct (heard (rd up) i (xs b)) as [|y q]; [rewrite app_nil_r; apply place_length|cbn in Ln; lia]. }
  destruct (msgs_up up e false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_below up i _ _ _ E D) (place_sorted _ _ _ _) L N) as (z' & h' & A & B & C & _). eauto 6.
Qed.
(** Whole for the reader, and given up by its sender. *)
Theorem early3_out up i t1 t2 d f z : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Decodes (rd up) i (xs t) d -> In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs t1)))) -> f < z ->
  In (XReset (wr up) i) (xs t) -> ~ In (XFin (wr up) i) (xs t) -> ~ Core (Conn3 t).
Proof.
  intros Rq E D I Fz J Nf C. pose proof (N_done t up i t1 t2 d _ Rq E D I) as S1. pose proof (crun_x _ _ R) as X. apply In_nth_error in I as (k & N).
  pose proof (msgs_end _ _ false 0 _ _ _ _ _ N) as N0. rewrite Nat.add_0_r in N0. destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_below up i _ _ _ E D) (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N0) as (z' & h' & A & B & _). clear N0.
  unfold xs in J. apply in_flat_map in J as ([y| |] & J & Q2); [destruct Q2 as [->|[]]|destruct Q2|destruct Q2]. apply in_split in J as (a & b & J). assert (Na : ~ In (XFin (wr up) i) (xs a)) by (intros Q; apply Nf; rewrite J, xs_app; apply in_or_app; now left).
  assert (Ra : said (wr up) i (xs t) = said (wr up) i (xs a)) by (rewrite J, xs_app in *; exact (closed_after_reset _ _ _ _ _ X)). pose proof (msgs_end _ _ false 0 _ _ _ _ _ A) as A1. rewrite Nat.add_0_r in A1. unfold wrote3 in A1. rewrite Ra in A1.
  pose proof (N_reset t up i a b _ _ Rq J Na (nth_error_In _ _ A1)) as S2. destruct (k_line _ C _ _ S1 S2) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. exact (proj2 (W eq_refl) eq_refl).
Qed.
End Alike.

(** ** Seen in any list of events *)
Theorem cuts_out t up i a z a' z' : In (a, z) (cuts 0 (said (wr up) i (xs t))) -> In (a', z') (cuts 0 (heard (rd up) i (xs t))) -> Nat.max a a' < Nat.min z z' -> (a, z) <> (a', z') -> ~ Core (Cuts3 t).
Proof.
  intros I J M N C. destruct (k_line _ C _ _ (N_wcut _ _ _ _ I) (N_rcut _ _ _ _ J)) as (_ & E & _ & W & W'); [split; [reflexivity|exact M]|]. cbn in E. destruct (W eq_refl) as [X _], (W' eq_refl) as [Y _]. cbn in X, Y. apply N. f_equal; [exact E|lia].
Qed.
(** The client uses a response that was made for no request. *)
Theorem ahead3_out t i d f z l h z' l' h' : is_req i -> Unasked_at t i f -> In (f, z, l, h) (spans3 false 0 (wrote3 false i t t)) ->
  Decodes AtClient i (xs t) d -> In (f, z', l', h') (spans3 false 0 (place 0 0 d (heard AtClient i (xs t)))) -> f < z' -> ~ Core (Conn3 t).
Proof.
  intros Rq U I D J L C. pose proof (k_stray _ C _ _ (N_none t i f _ _ _ Rq I U) (N_read t false i t [] d _ Rq (eq_sym (app_nil_r _)) D J) eq_refl L) as W. discriminate W.
Qed.
Theorem short3_out t up i t1 t2 d f z l f' z' l' h' : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Decodes (rd up) i (xs t) d -> In (f, z, l, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs t1)))) ->
  In (f', z', l', h') (msgs up false 0 (wrote3 up i t t)) -> Nat.max f f' < z -> z < z' -> ~ Core (Conn3 t).
Proof.
  intros Rq E D I J M L C. destruct (k_line _ C _ _ (N_done _ _ _ _ _ _ _ Rq E D I) (N_said t up i t [] _ Rq (eq_sym (app_nil_r _)) J)) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. destruct (W eq_refl) as [Y _]. cbn in Y. lia.
Qed.
Theorem kind3_out t i d f z l h f' z' l' h' : is_req i -> Decodes AtClient i (xs t) d -> In (f, z, l, h) (spans3 false 0 (place 0 0 d (heard AtClient i (xs t)))) -> In (f', z', l', h') (spans3 false 0 (wrote3 false i t t)) ->
  Nat.max f f' < Nat.min z z' -> l <> l' -> ~ Core (Conn3 t).
Proof.
  intros Rq D I J M N C. destruct (k_line _ C _ _ (N_read t false i t [] d _ Rq (eq_sym (app_nil_r _)) D I) (N_said t false i t [] _ Rq (eq_sym (app_nil_r _)) J)) as (_ & _ & X & _); [split; [reflexivity|exact M]|]. exact (N X).
Qed.
