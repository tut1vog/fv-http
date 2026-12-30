(** * HFX135 to HFX138 (file HXMade3): for which request a server makes a
      response, on one HTTP/3 connection

    On an execution of [HFXH3End.CRun] a server writes frames on a request
    stream, and nothing says what made it do so.  That a response is on the
    stream of a request, and that something of the request had been read by
    then, are facts of the octets and of their times; for which request the
    response was made is another.  Here that is an act of the server, put
    next to the events of the connection.  Nothing of HF or HF-X is
    changed.

    - [MMake src]: the server makes a response, for the request on stream
      [j] ([Some j]) or for none ([None]).  It says for which, and nothing
      asks that it be right, that this request was read, or that there is
      one.  Responses are numbered in the order in which they are made;
    - [MPut n e]: [e] writes a HEADERS or DATA frame on a request stream,
      and the frame is of response [n], made before.  Nothing asks that
      the stream be that of the request;
    - [MConn e]: any other event of the connection.  A frame of a message
      that a server writes on a request stream is never of this kind
      ([every_source]): none is written without its source.

    - [under_run]: without the acts, an execution is one of [CRun];
    - [any_labels]: every one of [CRun] is had so, whatever frames are held
      to be of one response and whatever each response was made for;
      [resourced]: and with the frames held to be of the same responses,
      the sources can be any;
    - [wire_blind], [no_wire_source]: so no property of the events of the
      connection tells for which request a response was made.  What is asked
      of the ends in HF-X ([HFXH3Plays], [HFXConform], [HFXBudget]) is a
      property of these events;
    - [one_source], [source_stays], [made_before]: a frame has one source,
      which stays as it is, and was settled before the frame was written.

    Three things that are not the same, each with a definition of its own:
    [Heard_of], the server has read a frame of a message on the stream;
    [Source_of], for which request the response was made; and
    [Own_stream], every response is on the stream of its request.
    [Grounded]: a response is made for a request only when something of it
    has been read.

    - [own_heard]: if responses are on their own streams and grounded, none
      is written before its request is read;
    - [unread_not_own]: a response that is grounded and is written on a
      stream of which nothing was read is for another request or for none.
      Which of the two it is, is not told by that.

    The converse of [own_heard] fails ([HXMade3Ex]).  [Own_stream] and
    [Grounded] are not asked of any execution, and no condition here speaks
    of safety or of what the RFC allows.

    A source is what the act names, and no more: what the response holds,
    and what the server decided it by, are not in it.  And since any source
    can be named, [no_wire_source] is of these executions; that two which go
    by the whole of the RFC can differ in their sources alone is not
    proved. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFXH3Free HFXBackH3.
From FvHttp Require Export HFXH3End.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The execution (HFX135) *)
Inductive mev := MMake (src : option nat) | MPut (n : nat) (e : cev) | MConn (e : cev).
Definition under (t : list mev) : list cev := flat_map (fun e => match e with MMake _ => [] | MPut _ e | MConn e => [e] end) t.
Definition makes (t : list mev) : list (option nat) := flat_map (fun e => match e with MMake src => [src] | _ => [] end) t.
(** The server writes a frame of a message on a request stream. *)
Definition carries (e : cev) : bool := match e with CX (XSay AtServer i _ u _) => on_request i && message_frame u | _ => false end.
Definition Named (src : option nat) : Prop := forall j, src = Some j -> on_request j = true.

Inductive MRun : list mev -> ist -> Prop :=
| MR_here : MRun [] ist0
| MR_make t s src : MRun t s -> x_live s AtServer = true -> Named src -> MRun (t ++ [MMake src]) s
| MR_put t s n e s' : MRun t s -> CStep s e s' -> carries e = true -> n < len (makes t) -> MRun (t ++ [MPut n e]) s'
| MR_conn t s e s' : MRun t s -> CStep s e s' -> carries e = false -> MRun (t ++ [MConn e]) s'.

Lemma under_app a b : under (a ++ b) = under a ++ under b.
Proof. apply flat_map_app. Qed.
Lemma makes_app a b : makes (a ++ b) = makes a ++ makes b.
Proof. apply flat_map_app. Qed.
Lemma under_conns c : under (map MConn c) = c.
Proof. induction c as [|e c IH]; [reflexivity|exact (f_equal (cons e) IH)]. Qed.
Lemma makes_conns c : makes (map MConn c) = [].
Proof. induction c as [|e c IH]; [reflexivity|exact IH]. Qed.
Lemma under_makes l : under (map MMake l) = [].
Proof. induction l as [|e l IH]; [reflexivity|exact IH]. Qed.
Lemma makes_makes l : makes (map MMake l) = l.
Proof. induction l as [|e l IH]; [reflexivity|exact (f_equal (cons e) IH)]. Qed.
Theorem under_run t s : MRun t s -> CRun (under t) s.
Proof.
  induction 1 as [|t s src R IH _ _|t s n e s' R IH S _ _|t s e s' R IH S _]; [constructor| | |]; rewrite under_app; cbn [under flat_map app].
  - rewrite app_nil_r. exact IH.
  - exact (CR_step _ _ _ _ IH S).
  - exact (CR_step _ _ _ _ IH S).
Qed.
Lemma mrun_split t2 : forall t1 s, MRun (t1 ++ t2) s -> exists s1, MRun t1 s1.
Proof.
  induction t2 as [|e t2 IH] using rev_ind; intros t1 s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  inversion R as [E|t s0 src R0 _ _ E|t s0 n x s' R0 _ _ _ E|t s0 x s' R0 _ _ E]; [destruct (t1 ++ t2); discriminate E| | |]; apply app_inj_tail in E as [-> _]; eauto.
Qed.
Lemma put_in_run t1 n e t2 s : MRun (t1 ++ MPut n e :: t2) s -> carries e = true /\ n < len (makes t1).
Proof.
  change (MPut n e :: t2) with ([MPut n e] ++ t2). rewrite app_assoc. intros R. destruct (mrun_split _ _ _ R) as (s1 & R1).
  inversion R1 as [E|t s0 src _ _ _ E|t s0 m x s' _ _ C L E|t s0 x s' _ _ _ E]; [destruct t1; discriminate E| | |]; apply app_inj_tail in E as [-> E]; try discriminate E. injection E as -> ->. auto.
Qed.
Lemma conn_in_run t1 e t2 s : MRun (t1 ++ MConn e :: t2) s -> carries e = false.
Proof.
  change (MConn e :: t2) with ([MConn e] ++ t2). rewrite app_assoc. intros R. destruct (mrun_split _ _ _ R) as (s1 & R1).
  inversion R1 as [E|t s0 src _ _ _ E|t s0 m x s' _ _ C L E|t s0 x s' _ _ C E]; [destruct t1; discriminate E| | |]; apply app_inj_tail in E as [-> E]; try discriminate E. injection E as ->. exact C.
Qed.

(** ** Of which response a frame is, and for which request that was made
       (HFX136) *)
(** Where the server is on stream [i]: the octet at which its next frame
    there begins. *)
Definition at_octet (i : nat) (c : list cev) : nat := len (octets (said AtServer i (xs c))).
(** The frame that begins at octet [a] of what the server writes on stream
    [i], of response [n]; when it was written, [t1] had happened. *)
Definition Put_after (t : list mev) (i a n : nat) (t1 : list mev) : Prop :=
  exists txt u fs t2, t = t1 ++ MPut n (CX (XSay AtServer i txt u fs)) :: t2 /\ at_octet i (under t1) = a.
Definition Frame_of (t : list mev) (i a n : nat) : Prop := exists t1, Put_after t i a n t1.
Definition Source_of (t : list mev) (i a : nat) (src : option nat) : Prop := exists n, Frame_of t i a n /\ nth_error (makes t) n = Some src.

Lemma nth_kept {A} (l l' : list A) n x : nth_error l n = Some x -> nth_error (l ++ l') n = Some x.
Proof. intros H. rewrite nth_error_app1; [exact H|]. apply nth_error_Some. congruence. Qed.
Lemma frame_stays t t' i a n : Frame_of t i a n -> Frame_of (t ++ t') i a n.
Proof. intros (t1 & txt & u & fs & t2 & -> & E). exists t1, txt, u, fs, (t2 ++ t'). rewrite <- app_assoc. auto. Qed.
Theorem source_stays t t' i a src : Source_of t i a src -> Source_of (t ++ t') i a src.
Proof. intros (n & F & N). exists n. split; [exact (frame_stays _ _ _ _ _ F)|]. rewrite makes_app. exact (nth_kept _ _ _ _ N). Qed.

(** The response was made, and for what it was, before the frame was
    written. *)
Theorem made_before t s i a n t1 : MRun t s -> Put_after t i a n t1 -> exists src, nth_error (makes t1) n = Some src /\ nth_error (makes t) n = Some src.
Proof.
  intros R (txt & u & fs & t2 & -> & _). destruct (put_in_run _ _ _ _ _ R) as [_ L].
  destruct (nth_error (makes t1) n) as [src|] eqn:N; [|apply nth_error_None in N; lia]. exists src. split; [reflexivity|]. rewrite makes_app. exact (nth_kept _ _ _ _ N).
Qed.
Lemma source_before t s i a src : MRun t s -> Source_of t i a src -> exists n t1, Put_after t i a n t1 /\ nth_error (makes t1) n = Some src.
Proof. intros R (n & (t1 & P) & N). exists n, t1. split; [exact P|]. destruct (made_before _ _ _ _ _ _ R P) as (src' & N1 & N2). congruence. Qed.

(** Every frame of a message that the server writes on a request stream has
    a source. *)
Lemma under_split t : forall c1 e c2, under t = c1 ++ e :: c2 -> exists t1 x t2, t = t1 ++ x :: t2 /\ under t1 = c1 /\ (x = MConn e \/ exists n, x = MPut n e).
Proof.
  induction t as [|x t IH]; intros c1 e c2 E; [destruct c1; discriminate E|]. destruct x as [src|n y|y]; cbn [under flat_map app] in E.
  - destruct (IH _ _ _ E) as (t1 & x & t2 & -> & U & X). exists (MMake src :: t1), x, t2. auto.
  - destruct c1 as [|y' c1]; injection E as -> E; [exists [], (MPut n e), t; eauto|]. destruct (IH _ _ _ E) as (t1 & x & t2 & -> & U & X). exists (MPut n y' :: t1), x, t2. split; [reflexivity|]. split; [cbn; f_equal; exact U|exact X].
  - destruct c1 as [|y' c1]; injection E as -> E; [exists [], (MConn e), t; eauto|]. destruct (IH _ _ _ E) as (t1 & x & t2 & -> & U & X). exists (MConn y' :: t1), x, t2. split; [reflexivity|]. split; [cbn; f_equal; exact U|exact X].
Qed.
Theorem every_source t s i txt u fs c1 c2 : MRun t s -> under t = c1 ++ CX (XSay AtServer i txt u fs) :: c2 -> on_request i = true -> message_frame u = true ->
  exists src, Source_of t i (at_octet i c1) src.
Proof.
  intros R E Rq M. destruct (under_split _ _ _ _ E) as (t1 & x & t2 & -> & U & [->|[n ->]]).
  - pose proof (conn_in_run _ _ _ _ R) as C. change (on_request i && message_frame u = false) in C. rewrite Rq, M in C. discriminate C.
  - assert (P : Put_after (t1 ++ MPut n (CX (XSay AtServer i txt u fs)) :: t2) i (at_octet i c1) n t1) by (exists txt, u, fs, t2; now rewrite U).
    destruct (made_before _ _ _ _ _ _ R P) as (src & _ & N). exists src, n. split; [exists t1; exact P|exact N].
Qed.

(** A frame has one source, if none is empty. *)
Lemma octets_say i txt u fs : octets (said AtServer i (xs [CX (XSay AtServer i txt u fs)])) = txt.
Proof. cbn. rewrite Nat.eqb_refl. cbn. now rewrite app_nil_r. Qed.
Lemma at_octet_app i a b : at_octet i (a ++ b) = at_octet i a + at_octet i b.
Proof. unfold at_octet. now rewrite xs_app, said_app, octets_app, length_app. Qed.
Lemma put_apart t i a n t1 n' t1' : (forall x, In x (said AtServer i (xs (under t))) -> fst x <> []) -> Put_after t i a n t1 -> Put_after t i a n' t1' -> len t1 < len t1' -> False.
Proof.
  intros Ne (txt & u & fs & t2 & E & A) (txt' & u' & fs' & t2' & E' & A') L.
  assert (X : exists m, t1' = t1 ++ MPut n (CX (XSay AtServer i txt u fs)) :: m).
  { rewrite E in E'. clear - E' L. revert t1' E' L. induction t1 as [|y t1 IH]; intros [|y' t1'] E L; cbn in L; try lia.
    - injection E as <- _. now exists t1'.
    - injection E as <- E. destruct (IH _ E ltac:(lia)) as [m ->]. now exists m. }
  destruct X as [m ->]. rewrite under_app, at_octet_app in A'. change (under (MPut n (CX (XSay AtServer i txt u fs)) :: m)) with ([CX (XSay AtServer i txt u fs)] ++ under m) in A'. rewrite at_octet_app in A'.
  unfold at_octet at 2 in A'. rewrite octets_say in A'. assert (Z : txt = []) by (destruct txt; [reflexivity|cbn in A'; lia]).
  apply (Ne (txt, u)); [|exact Z]. rewrite E, under_app, xs_app, said_app. apply in_or_app. right. cbn. rewrite Nat.eqb_refl. now left.
Qed.
Lemma same_cut {A} (x y : A) r r' : forall l l', l ++ x :: r = l' ++ y :: r' -> len l = len l' -> l = l' /\ x = y.
Proof. induction l as [|z l IH]; intros [|z' l'] E L; try discriminate L; injection E as E1 E2; [auto|]. injection L as L. destruct (IH _ E2 L) as [-> ->]. now rewrite E1. Qed.
Lemma one_frame t i a n t1 n' t1' : (forall x, In x (said AtServer i (xs (under t))) -> fst x <> []) -> Put_after t i a n t1 -> Put_after t i a n' t1' -> n = n' /\ t1 = t1'.
Proof.
  intros Ne P P'. destruct (lt_eq_lt_dec (len t1) (len t1')) as [[L|L]|L]; [destruct (put_apart _ _ _ _ _ _ _ Ne P P' L)| |destruct (put_apart _ _ _ _ _ _ _ Ne P' P L)].
  destruct P as (txt & u & fs & t2 & E & _), P' as (txt' & u' & fs' & t2' & E' & _). rewrite E in E'. destruct (same_cut _ _ _ _ _ _ E' L) as [-> X]. injection X as -> _ _ _. auto.
Qed.
Theorem one_source t i a src src' : (forall x, In x (said AtServer i (xs (under t))) -> fst x <> []) -> Source_of t i a src -> Source_of t i a src' -> src = src'.
Proof. intros Ne (n & (t1 & P) & N) (n' & (t1' & P') & N'). destruct (one_frame _ _ _ _ _ _ _ Ne P P') as [-> _]. congruence. Qed.

(** ** The connection does not tell (HFX137) *)
(** Whatever frames are of one response ([g]: the number, by stream and
    octet), and whatever each was made for ([h]). *)
Theorem any_labels c s N g h : CRun c s -> (forall i a, g i a < N) -> (forall n, Named (h n)) ->
  exists t, MRun t s /\ under t = c /\ makes t = map h (seq 0 N) /\ forall i a n, Frame_of t i a n -> n = g i a.
Proof.
  intros R G H. induction R as [|c s e s' R (t & M & U & K & F) S].
  - exists (map MMake (map h (seq 0 N))).
    split; [|split; [apply under_makes|split; [apply makes_makes|]]].
    + induction (seq 0 N) as [|n l IH] using rev_ind; [constructor|]. rewrite !map_app. cbn [map]. constructor; [exact IH|reflexivity|apply H].
    + intros i a n (t1 & txt & u & fs & t2 & E & _). exfalso. assert (I : In (MPut n (CX (XSay AtServer i txt u fs))) (map MMake (map h (seq 0 N)))) by (rewrite E; apply in_or_app; right; now left). apply in_map_iff in I as (x & X & _). discriminate X.
  - destruct (carries e) eqn:C.
    + destruct e as [e| |]; try discriminate C. destruct e as [w i txt u fs| | | | | | | |]; try discriminate C. destruct w; try discriminate C.
      exists (t ++ [MPut (g i (at_octet i c)) (CX (XSay AtServer i txt u fs))]). split; [apply (MR_put _ _ _ _ _ M S C); rewrite K, length_map, length_seq; apply G|]. split; [rewrite under_app, U; reflexivity|]. split; [rewrite makes_app, K; apply app_nil_r|].
      intros i' a n (t1 & txt' & u' & fs' & t2 & E & A). destruct t2 as [|y t2 _] using rev_ind.
      * apply app_inj_tail in E as [<- E]. injection E as <- <- _ _ _. rewrite <- A, U. reflexivity.
      * rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. apply F. exists t1, txt', u', fs', t2. auto.
    + exists (t ++ [MConn e]). split; [exact (MR_conn _ _ _ _ M S C)|]. split; [rewrite under_app, U; reflexivity|]. split; [rewrite makes_app, K; apply app_nil_r|].
      intros i' a n (t1 & txt' & u' & fs' & t2 & E & A). destruct t2 as [|y t2 _] using rev_ind.
      * apply app_inj_tail in E as [_ E]. discriminate E.
      * rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. apply F. exists t1, txt', u', fs', t2. auto.
Qed.

(** The same execution, with response [n] made for [h n]. *)
Fixpoint resource (h : nat -> option nat) (k : nat) (t : list mev) : list mev :=
  match t with [] => [] | MMake _ :: r => MMake (h k) :: resource h (S k) r | e :: r => e :: resource h k r end.
Lemma resource_app h t' : forall t k, resource h k (t ++ t') = resource h k t ++ resource h (k + len (makes t)) t'.
Proof.
  induction t as [|[src|n e|e] t IH]; intros k; cbn [app resource makes flat_map List.length]; [now rewrite Nat.add_0_r| | |]; rewrite IH; try reflexivity. cbn [app List.length]. now rewrite <- Nat.add_succ_comm.
Qed.
Lemma resource_under h t : forall k, under (resource h k t) = under t.
Proof. induction t as [|[src|n e|e] t IH]; intros k; cbn; [reflexivity|apply IH| |]; f_equal; apply IH. Qed.
Lemma resource_makes h t : forall k, makes (resource h k t) = map h (seq k (len (makes t))).
Proof. induction t as [|[src|n e|e] t IH]; intros k; cbn; [reflexivity| | |]; [f_equal; apply IH|apply IH|apply IH]. Qed.
Lemma resource_frame h t i a n : Frame_of t i a n -> Frame_of (resource h 0 t) i a n.
Proof. intros (t1 & txt & u & fs & t2 & -> & A). rewrite resource_app. cbn [resource]. exists (resource h 0 t1), txt, u, fs, (resource h (0 + len (makes t1)) t2). split; [reflexivity|]. now rewrite resource_under. Qed.
Theorem resourced h t s : (forall n, Named (h n)) -> MRun t s ->
  MRun (resource h 0 t) s /\ under (resource h 0 t) = under t /\ (forall i a n, Frame_of t i a n -> Source_of (resource h 0 t) i a (h n)).
Proof.
  intros H R. assert (Rr : MRun (resource h 0 t) s).
  { induction R as [|t s src R IH L _|t s n e s' R IH S C L|t s e s' R IH S C]; [constructor| | |]; rewrite resource_app; cbn [resource]; econstructor; eauto. now rewrite resource_makes, length_map, length_seq. }
  split; [exact Rr|]. split; [apply resource_under|]. intros i a n F. exists n. split; [exact (resource_frame _ _ _ _ _ F)|].
  destruct F as (t1 & P). destruct (made_before _ _ _ _ _ _ R P) as (src & _ & N). assert (L : n < len (makes t)) by (apply nth_error_Some; congruence).
  rewrite resource_makes, nth_error_map, (nth_error_nth' _ 0) by (now rewrite length_seq). cbn. now rewrite seq_nth.
Qed.

(** Of any frame that a server has written, on the same connection, event
    for event: any source at all. *)
Theorem wire_blind c s i txt u fs c1 c2 src : CRun c s -> c = c1 ++ CX (XSay AtServer i txt u fs) :: c2 -> on_request i = true -> message_frame u = true -> Named src ->
  exists t, MRun t s /\ under t = c /\ Source_of t i (at_octet i c1) src.
Proof.
  intros R E Rq M H. destruct (any_labels c s 1 (fun _ _ => 0) (fun _ => src) R ltac:(auto) ltac:(auto)) as (t & Rt & U & K & _). exists t. split; [exact Rt|]. split; [exact U|].
  destruct (every_source t s i txt u fs c1 c2 Rt ltac:(now rewrite U) Rq M) as (src' & S). destruct S as (n & F & N). exists n. split; [exact F|].
  rewrite K in *. cbn in *. destruct n as [|[|n]]; [reflexivity|discriminate N|discriminate N].
Qed.
Corollary no_wire_source c s i txt u fs c1 c2 : CRun c s -> c = c1 ++ CX (XSay AtServer i txt u fs) :: c2 -> (forall x, In x (said AtServer i (xs c)) -> fst x <> []) -> on_request i = true -> message_frame u = true ->
  forall P : list cev -> nat -> nat -> Prop, ~ (forall t s i a, MRun t s -> (P (under t) i a <-> Source_of t i a (Some i))).
Proof.
  intros R E Ne Rq M P H. destruct (wire_blind c s i txt u fs c1 c2 (Some i) R E Rq M) as (t & Rt & U & S); [intros j [= <-]; exact Rq|]. destruct (wire_blind c s i txt u fs c1 c2 None R E Rq M) as (t' & Rt' & U' & S'); [discriminate|].
  apply (H _ _ _ _ Rt) in S. rewrite U, <- U' in S. apply (H _ _ _ _ Rt') in S. rewrite <- U' in Ne. discriminate (one_source _ _ _ _ _ Ne S S').
Qed.

(** ** What was read, and what it was made for (HFX138) *)
Definition Heard_of (i : nat) (c : list cev) : Prop := exists x, In x (heard AtServer i (xs c)) /\ message_frame (snd x) = true.
Definition Own_stream (t : list mev) : Prop := forall i a src, Source_of t i a src -> src = Some i.
Definition Grounded (t : list mev) : Prop := forall t1 j t2, t = t1 ++ MMake (Some j) :: t2 -> Heard_of j (under t1).
Lemma heard_of_stays i c c' : Heard_of i c -> Heard_of i (c ++ c').
Proof. intros (x & I & M). exists x. split; [|exact M]. rewrite xs_app, heard_app. apply in_or_app. now left. Qed.
Lemma made_at t n src : nth_error (makes t) n = Some src -> exists t1 t2, t = t1 ++ MMake src :: t2 /\ len (makes t1) = n.
Proof.
  revert n. induction t as [|[x|m e|e] t IH]; intros n N; [destruct n; discriminate N| | |].
  - destruct n as [|n]; [injection N as ->; now exists [], t|]. destruct (IH _ N) as (t1 & t2 & -> & L). exists (MMake x :: t1), t2. split; [reflexivity|exact (f_equal S L)].
  - destruct (IH _ N) as (t1 & t2 & -> & L). now exists (MPut m e :: t1), t2.
  - destruct (IH _ N) as (t1 & t2 & -> & L). now exists (MConn e :: t1), t2.
Qed.
Theorem grounded_heard t s i a n t1 j : MRun t s -> Grounded t -> Put_after t i a n t1 -> nth_error (makes t) n = Some (Some j) -> Heard_of j (under t1).
Proof.
  intros R G P N. destruct (made_before _ _ _ _ _ _ R P) as (src & N1 & N2). assert (src = Some j) as -> by congruence. destruct P as (txt & u & fs & t2 & -> & _). destruct (made_at _ _ _ N1) as (t0 & t3 & -> & _).
  specialize (G t0 j (t3 ++ MPut n (CX (XSay AtServer i txt u fs)) :: t2) ltac:(now rewrite <- app_assoc)). rewrite under_app. exact (heard_of_stays _ _ _ G).
Qed.
Theorem own_heard t s i a n t1 : MRun t s -> Grounded t -> Own_stream t -> Put_after t i a n t1 -> Heard_of i (under t1).
Proof.
  intros R G O P. destruct (made_before _ _ _ _ _ _ R P) as (src & _ & N). assert (S : Source_of t i a src) by (exists n; split; [exists t1; exact P|exact N]). rewrite (O _ _ _ S) in N. exact (grounded_heard _ _ _ _ _ _ _ R G P N).
Qed.
Theorem unread_not_own t s i a n t1 src : MRun t s -> Grounded t -> Put_after t i a n t1 -> ~ Heard_of i (under t1) -> nth_error (makes t) n = Some src -> src <> Some i.
Proof. intros R G P U N ->. exact (U (grounded_heard _ _ _ _ _ _ _ R G P N)). Qed.
