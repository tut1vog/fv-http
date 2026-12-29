(** * SD-2.0-VIII: one HTTP/3 connection, by what each end says and reads

    The executions are HF-X's ([HFXH3Free.XRun], the domain of [HSH3Dom]):
    octets on QUIC streams, and at each end what that end holds them to
    be.  Here is what such an execution gives the common core
    ([TRCommon]).  Nothing of the transport, of frames or of QPACK is
    defined anew; two acts are added.

    - [CEnd]: an end learns from the transport that the other's half of a
      stream is over.  [XRun] has the act of ending ([XFin]) and none of
      the reader's learning of it.  The transport's contract is asked of
      it: the half was ended, and all its octets have been read.
    - [CDone]: an end holds the message it is reading to be all there.
      That is its own act as a party of HTTP, and nothing is asked of it,
      so one that does so too soon has executions here too.  [Prompted]: no
      end does so before it has learnt that the half is over.
    - [crun_x], [xrun_c], [end_anywhere], [done_anywhere]: without the two
      acts an execution is one of [XRun], every one of those is an
      execution as it is, and the acts can be put wherever their conditions
      hold, with nothing else changed.
    - [place], [msgs]: the messages on one half of a stream, where each
      begins and ends in octets of that stream.  A response is cut by what
      its field section says (interim or not), so a reader that has not
      decoded the section yet has made no claim about the message; it has
      read a frame, and that is on record by itself.  The end of a half
      takes a place of its own, after the last octet: a message is whole
      with its end, and who holds one to be whole without having learnt of
      the end claims one that is shorter.
    - [Conn3]: the facts of a connection.  Every reading is by the end that
      made it, at the time that it had made it.  A half that was ended
      before it was reset is not broken off.
    - [conn3_core]: the facts agree if each end reads what the other wrote
      ([HFXH3Life.Consistent3]) and no unit is empty ([Sound3]), and is
      [Prompted].  That is where frames and QPACK come in, and all there is
      of them.
    - [early3_out]: one that holds a message to be whole before it has
      learnt so is out of step as soon as the sender ends or resets that
      half, whether or not any more octets came.
    - [cut3_out], [short3_out], [kind3_out]: in any list of events, two
      ends that cut frames differently, one that takes a message to be over
      where the other goes on, and one that takes an interim response for a
      final one, are seen.

    Which stream octets are on is the transport's own contract: a reader
    reads the octets of the stream that it names, or there is no step.  So
    the case [TRVia2Many.unseen] of HTTP/2 cannot be put here.  Nor is it
    shown to be impossible for an implementation of QUIC. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon.
From FvHttp Require HFXH2Front.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation interim := HFXH2Front.interim_fields.

(** ** The connection *)
Inductive cev := CX (e : xev) | CEnd (who : side) (i : nat) | CDone (who : side) (i : nat).
Definition xs (t : list cev) : list xev := flat_map (fun e => match e with CX x => [x] | _ => [] end) t.
Inductive CStep (s : ist) : cev -> ist -> Prop :=
| CS_x e s' : XStep s e s' -> CStep s (CX e) s'
| CS_end who i : x_live s who = true -> x_stop s (opposite who) i = false -> x_fin s (opposite who) i = true -> x_took s (opposite who) i = len (x_txt s (opposite who) i) -> CStep s (CEnd who i) s
| CS_done who i : x_live s who = true -> CStep s (CDone who i) s.
Inductive CRun : list cev -> ist -> Prop :=
| CR_here : CRun [] ist0
| CR_step t s e s' : CRun t s -> CStep s e s' -> CRun (t ++ [e]) s'.
Lemma xs_app a b : xs (a ++ b) = xs a ++ xs b.
Proof. apply flat_map_app. Qed.
Theorem crun_x t s : CRun t s -> XRun (xs t) s.
Proof. induction 1 as [|t s e s' R IH S]; [constructor|]. rewrite xs_app. destruct S as [e s' S| |]; cbn; [exact (XR_step _ _ _ _ IH S)|now rewrite app_nil_r|now rewrite app_nil_r]. Qed.
Lemma crun_split t2 : forall t1 s, CRun (t1 ++ t2) s -> exists s1, CRun t1 s1.
Proof.
  induction t2 as [|e t2 IH] using rev_ind; intros t1 s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|t s0 e0 s' R0 S E]; [destruct (t1 ++ t2); discriminate E|]. apply app_inj_tail in E as [-> _]. eauto.
Qed.
Lemma crun_at t1 e t2 s : CRun (t1 ++ e :: t2) s -> exists s1 s2, CRun t1 s1 /\ CStep s1 e s2.
Proof.
  intros R. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (crun_split _ _ _ R) as (s2 & R2). inversion R2 as [E|t s0 e0 s' R0 S E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto.
Qed.

Theorem xrun_c t s : XRun t s -> CRun (map CX t) s /\ xs (map CX t) = t.
Proof.
  induction 1 as [|t s e s' R [IH E] S]; [split; [constructor|reflexivity]|]. rewrite map_app, xs_app, E. split; [exact (CR_step _ _ _ _ IH (CS_x _ _ _ S))|reflexivity].
Qed.
Lemma put_in e t2 : forall t1 s1 s, CRun t1 s1 -> CStep s1 e s1 -> CRun (t1 ++ t2) s -> CRun (t1 ++ e :: t2) s.
Proof.
  assert (Det : forall t a b, CRun t a -> CRun t b -> a = b) by (intros t a b A B; exact (xrun_det _ _ _ (crun_x _ _ A) (crun_x _ _ B))).
  induction t2 as [|x t2 IH] using rev_ind; intros t1 s1 s R1 S R; [rewrite app_nil_r in R; rewrite (Det _ _ _ R R1); exact (CR_step _ _ _ _ R1 S)|]. rewrite app_assoc in R. inversion R as [E|t s0 e0 s' R0 S0 E]; [destruct (t1 ++ t2); discriminate E|]. apply app_inj_tail in E as [-> ->].
  change (t1 ++ e :: t2 ++ [x]) with (t1 ++ (e :: t2) ++ [x]). rewrite app_assoc. exact (CR_step _ _ _ _ (IH _ _ _ R1 S R0) S0).
Qed.
Theorem end_anywhere t1 t2 s1 s who i : CRun t1 s1 -> CRun (t1 ++ t2) s -> x_live s1 who = true -> x_stop s1 (opposite who) i = false -> x_fin s1 (opposite who) i = true -> x_took s1 (opposite who) i = len (x_txt s1 (opposite who) i) ->
  CRun (t1 ++ CEnd who i :: t2) s /\ xs (t1 ++ CEnd who i :: t2) = xs (t1 ++ t2).
Proof. intros R1 R L St Fi To. split; [exact (put_in _ _ _ _ _ R1 (CS_end _ _ _ L St Fi To) R)|]. rewrite !xs_app. reflexivity. Qed.
Theorem done_anywhere t1 t2 s1 s who i : CRun t1 s1 -> CRun (t1 ++ t2) s -> x_live s1 who = true -> CRun (t1 ++ CDone who i :: t2) s /\ xs (t1 ++ CDone who i :: t2) = xs (t1 ++ t2).
Proof. intros R1 R L. split; [exact (put_in _ _ _ _ _ R1 (CS_done _ _ _ L) R)|]. rewrite !xs_app. reflexivity. Qed.
Lemma end_inv s who i s' : CStep s (CEnd who i) s' -> x_fin s (opposite who) i = true /\ x_took s (opposite who) i = len (x_txt s (opposite who) i).
Proof. intros S. inversion S; subst. auto. Qed.

(** ** Messages on one half of a stream *)
Inductive part3 := PHead (o : option (list field)) | PData (b : bytes).
Definition piece := (nat * nat * part3)%type.
(** [x] is 1 if the end of the half counts too.  The frames of messages, each where it is, from octet [a] and unit [n]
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
(** A request is one message, and begins with its stream. *)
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
Lemma cuts_app l r : forall a, cuts a (l ++ r) = cuts a l ++ cuts (a + len (octets l)) r.
Proof. induction l as [|[txt u] l IH]; intros a; cbn; [now rewrite Nat.add_0_r|]. rewrite IH, length_app, Nat.add_assoc. reflexivity. Qed.
Lemma cuts_low l : forall a m, In m (cuts a l) -> a <= fst m <= snd m.
Proof. induction l as [|[txt u] l IH]; intros a m; [intros []|]. cbn. intros [<-|I]; [cbn; lia|]. apply IH in I. lia. Qed.
Lemma cuts_one l : forall a m m', In m (cuts a l) -> In m' (cuts a l) -> Nat.max (fst m) (fst m') < Nat.min (snd m) (snd m') -> m = m'.
Proof.
  induction l as [|[txt u] l IH]; intros a m m'; [intros []|]. cbn. intros [<-|I] [<-|I'] M; [reflexivity|apply cuts_low in I'; cbn in M; lia|apply cuts_low in I; cbn in M; lia|eauto].
Qed.

(** ** The facts *)
Definition line3 : Type := (nat * bool) + (nat * bool).     (* one half of a stream, by its messages; the same, by its frames *)
Definition is_req (i : nat) : Prop := i mod 4 = 0.
Definition wr (up : bool) : side := if up then AtClient else AtServer.
Local Abbreviation rd up := (opposite (wr up)).
Definition written (w : side) (i : nat) (t : list xev) (j : nat) : option (list field) := match nth_error (sayings w i t) j with Some (_, _, o) => o | None => None end.
(** Of the sections that [who] has read on stream [i], what it has decoded
    some of them to be: any of them, and any time. *)
Definition Decodes (who : side) (i : nat) (t : list xev) (d : nat -> option (list field)) : Prop := forall j fs, d j = Some fs -> exists s f, In (XDec who (Deliver s fs f) j) t /\ stream s = i.
Definition wrote3 (up : bool) (i : nat) (t t' : list cev) : list piece := place 0 0 (written (wr up) i (xs t)) (said (wr up) i (xs t')).
Definition claim3 (i : nat) (up : bool) (m : span3) : @claim nat line3 := let '(f, z, l, h) := m in Claim (Some i) (inl (i, up)) f z (if h then Whole else Part) l.
Definition cut3 (i : nat) (up : bool) (m : nat * nat) : @claim nat line3 := Claim (Some i) (inr (i, up)) (fst m) (snd m) Whole false.
(** Whether [who] has learnt of the end of the half that it reads. *)
Definition Told (who : side) (i : nat) (t : list cev) (x : nat) : Prop := x = 1 /\ In (CEnd who i) t \/ x = 0 /\ ~ In (CEnd who i) t.
Inductive Conn3 (t : list cev) : @fact nat line3 -> Prop :=
| N_said up i t1 t2 m : is_req i -> t = t1 ++ t2 -> In m (msgs up false 0 (wrote3 up i t t1)) -> Conn3 t (Says (claim3 i up m))
| N_fin up i t1 t2 m : is_req i -> t = t1 ++ CX (XFin (wr up) i) :: t2 -> In m (msgs up true 1 (wrote3 up i t t1)) -> Conn3 t (Says (claim3 i up m))
| N_reset up i t1 t2 f z : is_req i -> t = t1 ++ CX (XReset (wr up) i) :: t2 -> ~ In (XFin (wr up) i) (xs t1) -> In (f, z, true, false) (msgs up false 0 (wrote3 up i t t1)) -> Conn3 t (Says (Claim (Some i) (inl (i, up)) f z Broken true))
| N_read up i t1 t2 d m : is_req i -> t = t1 ++ t2 -> Decodes (rd up) i (xs t) d -> In m (msgs up false 0 (place 0 0 d (heard (rd up) i (xs t1)))) -> Conn3 t (Says (claim3 i up m))
| N_done up i t1 t2 d x m : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Decodes (rd up) i (xs t) d -> Told (rd up) i t1 x -> In m (msgs up true x (place 0 0 d (heard (rd up) i (xs t1)))) -> Conn3 t (Says (claim3 i up m))
| N_for i f z l h : is_req i -> In (f, z, l, h) (spans3 false 0 (wrote3 false i t t)) -> Conn3 t (Answers (inl (i, false), f) (inl (i, true), 0))
| N_wcut up i m : In m (cuts 0 (said (wr up) i (xs t))) -> Conn3 t (Says (cut3 i up m))
| N_rcut up i m : In m (cuts 0 (heard (rd up) i (xs t))) -> Conn3 t (Says (cut3 i up m)).
Lemma conn3_answers t m q : Conn3 t (Answers m q) -> exists i f z l h, is_req i /\ In (f, z, l, h) (spans3 false 0 (wrote3 false i t t)) /\ m = (inl (i, false), f) /\ q = (inl (i, true), 0).
Proof. intros H. inversion H; subst. eauto 9. Qed.
Lemma conn3_plain t m r : ~ Conn3 t (Relays m r).
Proof. intros H. inversion H. Qed.
(** Whatever the events, a claim about a request is one about the only
    message of its half, and one that begins it. *)
Lemma asks_whole t c i : Conn3 t (Says c) -> c_line c = inl (i, true) -> c_from c = 0 /\ c_last c = true.
Proof.
  assert (Q : forall e x l m, In m (msgs true e x l) -> fst (fst (fst m)) = 0 /\ snd (fst m) = true) by (intros e x [|[[a z] p] l] m; [intros []|]; intros [<-|[]]; auto).
  intros H. inversion H as [up j t1 t2 m Rq E I|up j t1 t2 m Rq E I|up j t1 t2 f z Rq E No I|up j t1 t2 d m Rq E D I|up j t1 t2 d x m Rq E D X I| |up j m I|up j m I]; subst c; try discriminate; try (destruct m as [[[f z] l] h]); intros [= -> ->]; exact (Q _ _ _ _ I).
Qed.

(** ** When the two ends read alike *)
Lemma fin_flag w i t1 s0 : XRun t1 s0 -> x_fin s0 w i = true -> In (XFin w i) t1.
Proof.
  intros X. induction X as [|t1 s0 e s' X IH S]; [discriminate|]. intros F. apply in_or_app. inversion S; subst; cbn [x_fin] in F; auto. unfold at_lane in F. destruct (same_side w who && (i =? sid)) eqn:Q; [|auto]. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. right. now left.
Qed.
Definition Sound3 (w : side) (t : list xev) : Prop := Consistent3 w t /\ forall i x, In x (said w i t) -> fst x <> [].
Definition Prompted (t : list cev) : Prop := forall who i t1 t2, t = t1 ++ CDone who i :: t2 -> In (CEnd who i) t1.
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
Lemma over_all up i t1 t2 x : t = t1 ++ CDone (rd up) i :: t2 -> Told (rd up) i t1 x -> x = 1 /\ said (wr up) i (xs t) = heard (rd up) i (xs t1) /\ In (XFin (wr up) i) (xs t).
Proof.
  intros E X. pose proof (Pr _ _ _ _ E) as I. destruct X as [[-> _]|[_ N]]; [|destruct (N I)]. split; [reflexivity|]. apply in_split in I as (a & b & I). assert (E' : t = a ++ CEnd (rd up) i :: (b ++ CDone (rd up) i :: t2)) by (rewrite E, I, <- app_assoc; reflexivity).
  destruct (took_all _ _ _ _ E') as [Ea If]. split; [|exact If]. destruct (read_part up i _ _ E) as (r & Er). assert (Eh : heard (rd up) i (xs t1) = heard (rd up) i (xs a) ++ heard (rd up) i (xs b)) by (rewrite I, xs_app, heard_app; reflexivity).
  rewrite Eh in *. pose proof (f_equal (@List.length _) Er) as L. rewrite Ea, !length_app in L. destruct (heard (rd up) i (xs b)) as [|y q]; [rewrite app_nil_r; exact Ea|cbn in L; lia].
Qed.
(** Each claim is of a message that was written, and no more is claimed. *)
Definition Of3 (c : @claim nat line3) : Prop := (exists up i k z' h', is_req i /\ nth_error (msgs up false 1 (full up i)) k = Some (c_from c, z', c_last c, h') /\ c_who c = Some i /\ c_line c = inl (i, up) /\ c_to c <= z' /\ (c_ext c = Whole -> c_to c = z' /\ (c_last c = true -> In (XFin (wr up) i) (xs t))) /\ (c_ext c = Broken -> c_last c = true /\ ~ In (XFin (wr up) i) (xs t))) \/
  exists up i m, In m (cuts 0 (said (wr up) i (xs t))) /\ c = cut3 i up m.
Lemma of_up up i e x v m : x <= 1 -> is_req i -> Below v (full up i) -> (e = true -> (x = 1 /\ len v = len (full up i)) /\ In (XFin (wr up) i) (xs t)) -> In m (msgs up e x v) -> Of3 (claim3 i up m).
Proof.
  intros Lx Rq B He I. destruct m as [[[f z] l] h]. apply In_nth_error in I as (k & N). destruct (msgs_up _ _ false _ 1 _ _ 0 _ _ _ _ _ Lx B (place_sorted _ _ _ _) (fun Q => proj1 (He Q)) N) as (z' & h' & N' & Le & Wh & Lt & Lf). left. exists up, i, k, z', h'. cbn. split; [exact Rq|]. split; [exact N'|]. repeat split; auto.
  - destruct h; [auto|discriminate].
  - intros ->. apply He. destruct h; [symmetry; auto|discriminate].
  - destruct h; discriminate.
  - destruct h; discriminate.
Qed.
Lemma conn3_of c : Conn3 t (Says c) -> Of3 c.
Proof.
  intros H. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E No I|up i t1 t2 d m Rq E D I|up i t1 t2 d x m Rq E D X I| |up i m I|up i m I]; subst c.
  - refine (of_up _ _ _ _ _ _ (Nat.le_0_l 1) Rq (said_part _ _ _ _ E) _ I). discriminate.
  - refine (of_up _ _ _ _ _ _ (le_n 1) Rq (said_part _ _ _ _ E) _ I). intros _. split; [split; [reflexivity|unfold wrote3; now rewrite (fin_all _ _ _ _ E)]|]. rewrite E, xs_app. apply in_or_app. right. now left.
  - pose proof (crun_x _ _ R) as X. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 1 _ _ 0 _ _ _ _ _ (Nat.le_0_l 1) (said_part _ _ _ _ E) (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & N' & Le & _). left. exists up, i, k, z', h'. cbn. split; [exact Rq|]. split; [exact N'|]. repeat split; auto; try discriminate.
    intros J. rewrite E, xs_app in J. apply in_app_or in J as [J|J]; [exact (No J)|]. change (In (XFin (wr up) i) (XReset (wr up) i :: xs t2)) in J. destruct J as [J|J]; [discriminate J|]. apply in_split in J as (a & b & J). rewrite E, xs_app in X. cbn [xs flat_map app] in X. fold (xs t2) in X. rewrite J in X.
    replace (xs t1 ++ XReset (wr up) i :: a ++ XFin (wr up) i :: b) with (((xs t1 ++ XReset (wr up) i :: a) ++ [XFin (wr up) i]) ++ b) in X by (rewrite <- !app_assoc; reflexivity). destruct (xrun_prefix _ _ _ X) as (s1 & X1). destruct (xrun_last _ _ _ X1) as (s2 & X2 & S).
    pose proof (proj2 (flags_run _ _ X2 (wr up) i) ltac:(apply in_or_app; right; now left)) as F. inversion S; subst. congruence.
  - refine (of_up _ _ _ _ _ _ (Nat.le_0_l 1) Rq (read_below _ _ _ _ _ E D) _ I). discriminate.
  - destruct (over_all _ _ _ _ _ E X) as (-> & Ea & If). refine (of_up _ _ _ _ _ _ (le_n 1) Rq (read_below _ _ _ _ _ E D) _ I). intros _. split; [|exact If]. split; [reflexivity|]. unfold wrote3. rewrite Ea. apply place_length.
  - right. eauto.
  - right. exists up, i, m. split; [|reflexivity]. destruct (read_part up i t [] ltac:(now rewrite app_nil_r)) as (r & Er). rewrite Er, cuts_app. apply in_or_app. now left.
Qed.
Theorem conn3_core : Core (Conn3 t).
Proof.
  constructor.
  - intros c d Hc Hd [ML M]. apply conn3_of in Hc as [(up & i & k & z & h & _ & N & W & L & Le & Wh & Br)|(up & i & m & I & ->)]; apply conn3_of in Hd as [(up' & i' & k' & z' & h' & _ & N' & W' & L' & Le' & Wh' & Br')|(up' & i' & m' & I' & ->)]; try (rewrite ?L, ?L' in ML; discriminate ML).
    + rewrite L, L' in ML. injection ML as <- <-. destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') as [K _]. specialize (K ltac:(lia)). subst k'. rewrite N in N'. injection N' as Ef <- El <-. unfold Agree, Within. rewrite W, W'. split; [congruence|]. split; [exact Ef|]. split; [exact El|]. split; intros Q.
      * destruct (Wh Q) as [-> F]. split; [exact Le'|]. intros B. destruct (Br' B) as [B1 B2]. apply B2, F. congruence.
      * destruct (Wh' Q) as [-> F]. split; [exact Le|]. intros B. destruct (Br B) as [B1 B2]. apply B2, F. congruence.
    + cbn in ML, M. injection ML as <- <-. rewrite (cuts_one _ _ _ _ I I' M). split; [intros; congruence|]. repeat split; cbn; auto; discriminate.
  - intros m q c d x y A Hc Hd Ec Ed _ _ Wc Wd. apply conn3_answers in A as (i & f & z & l & h & _ & _ & -> & ->). assert (Q : forall c0 j up n x0, Conn3 t (Says c0) -> c_at c0 = (inl (j, up), n) -> c_who c0 = Some x0 -> x0 = j).
    { intros c0 j up n x0 H E W. apply conn3_of in H as [(up' & i' & _ & _ & _ & _ & _ & W' & L' & _)|(up' & i' & m' & _ & ->)]; [|discriminate E]. unfold c_at in E. rewrite L' in E. congruence. }
    rewrite (Q _ _ _ _ _ Hc Ec Wc), (Q _ _ _ _ _ Hd Ed Wd). reflexivity.
  - intros m q r q' _ H. destruct (conn3_plain _ _ _ H).
  - intros m c H. inversion H.
  - intros m r c d H. destruct (conn3_plain _ _ _ H).
  - intros c d x Hc Hd Wc Wd El _ _ La. apply conn3_of in Hc as [(up & i & k & z & h & _ & N & W & L & _)|(up & i & m & I & ->)]; [|discriminate La]. apply conn3_of in Hd as [(up' & i' & k' & z' & h' & _ & N' & W' & L' & _)|(up' & i' & m' & I' & ->)]; [|rewrite L in El; discriminate El].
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
(** Too soon. *)
Theorem early3_out up i t1 t2 d f z : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> ~ In (CEnd (rd up) i) t1 -> Decodes (rd up) i (xs t) d -> In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs t1)))) -> f < z ->
  In (CX (XFin (wr up) i)) t \/ In (CX (XReset (wr up) i)) t -> ~ Core (Conn3 t).
Proof.
  intros Rq E Nt D I Fz Af C. pose proof (N_done t up i t1 t2 d 0 _ Rq E D (or_intror (conj eq_refl Nt)) I) as S1. pose proof (crun_x _ _ R) as X. apply In_nth_error in I as (k & N).
  pose proof (msgs_end _ _ false 0 _ _ _ _ _ N) as N0. rewrite Nat.add_0_r in N0. destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_below up i _ _ _ E D) (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N0) as (z' & h' & A & B & _). clear N0.
  assert (Fi : In (CX (XFin (wr up) i)) t -> False).
  { intros J. apply in_split in J as (a & b & J). pose proof (msgs_end _ _ true 1 _ _ _ _ _ A) as A1. unfold wrote3 in A1. rewrite (fin_all _ _ _ _ J) in A1. pose proof (N_fin t up i a b _ Rq J (nth_error_In _ _ A1)) as S2.
    destruct (k_line _ C _ _ S1 S2) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. destruct (W eq_refl) as [W0 _]. cbn in W0. lia. }
  destruct Af as [J|J]; [exact (Fi J)|]. apply in_split in J as (a & b & J). assert (Nf : ~ In (XFin (wr up) i) (xs a)).
  { intros Q. apply Fi. rewrite J. apply in_or_app. left. unfold xs in Q. apply in_flat_map in Q as ([y| |] & Q1 & Q2); [destruct Q2 as [->|[]]; exact Q1|destruct Q2|destruct Q2]. }
  assert (Ra : said (wr up) i (xs t) = said (wr up) i (xs a)) by (rewrite J, xs_app in *; exact (closed_after_reset _ _ _ _ _ X)). pose proof (msgs_end _ _ false 0 _ _ _ _ _ A) as A1. rewrite Nat.add_0_r in A1. unfold wrote3 in A1. rewrite Ra in A1.
  pose proof (N_reset t up i a b _ _ Rq J Nf (nth_error_In _ _ A1)) as S2. destruct (k_line _ C _ _ S1 S2) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. exact (proj2 (W eq_refl) eq_refl).
Qed.
End Alike.

(** ** Seen in any list of events *)
Theorem cut3_out t up i a z a' z' : In (a, z) (cuts 0 (said (wr up) i (xs t))) -> In (a', z') (cuts 0 (heard (rd up) i (xs t))) -> Nat.max a a' < Nat.min z z' -> (a, z) <> (a', z') -> ~ Core (Conn3 t).
Proof.
  intros I J M N C. destruct (k_line _ C _ _ (N_wcut _ _ _ _ I) (N_rcut _ _ _ _ J)) as (_ & E & _ & W & W'); [split; [reflexivity|exact M]|]. cbn in E. destruct (W eq_refl) as [X _], (W' eq_refl) as [Y _]. cbn in X, Y. apply N. f_equal; [exact E|lia].
Qed.
Theorem short3_out t up i t1 t2 d x f z l f' z' l' h' : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Decodes (rd up) i (xs t) d -> Told (rd up) i t1 x -> In (f, z, l, true) (msgs up true x (place 0 0 d (heard (rd up) i (xs t1)))) ->
  In (f', z', l', h') (msgs up false 0 (wrote3 up i t t)) -> Nat.max f f' < z -> z < z' -> ~ Core (Conn3 t).
Proof.
  intros Rq E D X I J M L C. destruct (k_line _ C _ _ (N_done _ _ _ _ _ _ _ _ Rq E D X I) (N_said t up i t [] _ Rq (eq_sym (app_nil_r _)) J)) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. destruct (W eq_refl) as [Y _]. cbn in Y. lia.
Qed.
Theorem kind3_out t i d f z l h f' z' l' h' : is_req i -> Decodes AtClient i (xs t) d -> In (f, z, l, h) (spans3 false 0 (place 0 0 d (heard AtClient i (xs t)))) -> In (f', z', l', h') (spans3 false 0 (wrote3 false i t t)) ->
  Nat.max f f' < Nat.min z z' -> l <> l' -> ~ Core (Conn3 t).
Proof.
  intros Rq D I J M N C. destruct (k_line _ C _ _ (N_read t false i t [] d _ Rq (eq_sym (app_nil_r _)) D I) (N_said t false i t [] _ Rq (eq_sym (app_nil_r _)) J)) as (_ & _ & X & _); [split; [reflexivity|exact M]|]. exact (N X).
Qed.
