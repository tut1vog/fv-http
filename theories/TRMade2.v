(** * SD-2.1-B (file TRMade2): what a response was made for and what it
      was used for, on one HTTP/2 connection

    SD 2.0 reads both off the frames.  [TRFreeRun.Made2]: a response is for
    the request that the server had read on the stream when it began it;
    [TRFreeTwo.G_used]: what the client files under a stream it uses for
    the request there.  The facts and the deeds take the first from the
    same place.  Here the two are acts of the execution, as [TRMade3] has
    it of HTTP/3, by way of [TRSpots].

    - [RRun]: an execution of [HFXH2Free.IRun] with three things put next
      to it.  [RMake src]: the server makes a response, for the request on
      a stream or for none; [RSay k e]: the frame that [e] says is of
      response [k]; [RTake p n]: the client uses octet [p] of what the
      server sent for its request [n].  Nothing asks that the source be
      right, that the frame be on the stream of the request, or that [n]
      be the stream that the octet was filed under;
    - [rrun_i], [lift_run]: without these it is an execution of [IRun],
      and every execution of [IRun] is had so, with any source;
    - [Right], [Astray]: as in [TRMade3], of the acts alone;
    - [plus_exact], [desync_is]: the frozen core of [Facts2] holds exactly
      where there is no desync ([Desync_u], as frozen).  Nothing is asked
      of the execution.  The desync is one that the frames show, or
      [Astray].  [sound_verdict]: with two ends that have the same frames
      it is [Astray] and nothing else;
    - [either_way]: on any connection, whichever octet of a response was
      read, and whichever request had been begun: with the one source it is
      astray and with the other not.  So nothing that is said of the
      frames can tell;
    - [Crossed]: used for the request that it was made for, on the stream
      of another.  [uncrossed]: this takes a client that does not go by the
      stream and a server that does not.  [strict_exact]: if the stream is
      taken for a claim of its own, the same core has it for a desync;
    - [same_rule]: where the rule of SD 2.0 is right about the source and
      the use, both extractions say the same. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRGate TRDesync TRBreach TRFreeTwo TRFreeRun TRUnits TRUnits2 TRSpots.
From FvHttp Require HFH2Frames.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The execution *)
(** A frame of a response, said by the server. *)
Definition carries2 (e : iev) : bool := match e with ISay Server _ x => match kind_of x with Some (_, KMsg _ _) => true | _ => false end | _ => false end.
Inductive rev2 := RMake (src : option nat) | RSay (k : nat) (e : iev) | ROf (e : iev) | RTake (p n : nat).
Definition wire1 (e : rev2) : list iev := match e with RSay _ e | ROf e => [e] | _ => [] end.
Definition conn (t : list rev2) : list iev := flat_map wire1 t.
Definition makes1 (e : rev2) : list (option nat) := match e with RMake src => [src] | _ => [] end.
Definition makes (t : list rev2) : list (option nat) := flat_map makes1 t.
(** The client has begun a request on stream [j]. *)
Definition asked2 (c : list iev) (j : nat) : list mess := mess_of true (own j (wrote2 c true)).
Definition Begun2 (j : nat) (c : list iev) : Prop := exists m, In m (asked2 c j).
Definition live2 (s : ist) : Prop := i_says s Client = true \/ i_hears s Client = true.
Inductive RRun : list rev2 -> ist -> Prop :=
| RR_here : RRun [] ist0
| RR_make t s src : RRun t s -> i_says s Server = true -> RRun (t ++ [RMake src]) s
| RR_say t s k e s' : RRun t s -> IStep s e s' -> carries2 e = true -> k < len (makes t) -> RRun (t ++ [RSay k e]) s'
| RR_of t s e s' : RRun t s -> IStep s e s' -> carries2 e = false -> RRun (t ++ [ROf e]) s'
| RR_take t s p n : RRun t s -> live2 s -> (exists j, Held (took2 (conn t) false) false j p) -> Begun2 n (conn t) -> RRun (t ++ [RTake p n]) s.
Lemma conn_app a b : conn (a ++ b) = conn a ++ conn b. Proof. apply flat_map_app. Qed.
Lemma makes_app a b : makes (a ++ b) = makes a ++ makes b. Proof. apply flat_map_app. Qed.
Theorem rrun_i t s : RRun t s -> IRun (conn t) s.
Proof. induction 1 as [|t s src R IH|t s k e s' R IH S|t s e s' R IH S|t s p n R IH]; [constructor| | | |]; rewrite conn_app; cbn [conn flat_map wire1 app]; rewrite ?app_nil_r; auto; econstructor; eauto. Qed.

(** *** Every connection, with any source *)
Fixpoint lifts (src : option nat) (k : nat) (c : list iev) : list rev2 := match c with [] => []
  | e :: c => if carries2 e then RMake src :: RSay k e :: lifts src (S k) c else ROf e :: lifts src k c end.
Definition lift (src : option nat) (c : list iev) : list rev2 := lifts src 0 c.
Definition carried (c : list iev) : nat := len (filter carries2 c).
Lemma lifts_app src c c' : forall k, lifts src k (c ++ c') = lifts src k c ++ lifts src (k + carried c) c'.
Proof.
  unfold carried. induction c as [|e c IH]; intros k; [cbn; now rewrite Nat.add_0_r|]. cbn [app lifts filter]. destruct (carries2 e); cbn [app]; rewrite IH; [|reflexivity]. cbn [List.length]. now rewrite Nat.add_succ_r.
Qed.
Lemma lifts_makes src c : forall k, makes (lifts src k c) = repeat src (carried c).
Proof. unfold carried. induction c as [|e c IH]; intros k; [reflexivity|]. cbn [lifts filter]. destruct (carries2 e); [|exact (IH k)]. change (src :: makes (lifts src (S k) c) = repeat src (len (e :: filter carries2 c))). now rewrite IH. Qed.
Lemma lift_conn src c : forall k, conn (lifts src k c) = c.
Proof. induction c as [|e c IH]; intros k; [reflexivity|]. cbn [lifts]. destruct (carries2 e); [change (e :: conn (lifts src (S k) c) = e :: c)|change (e :: conn (lifts src k c) = e :: c)]; now rewrite IH. Qed.
Theorem lift_run src c s : IRun c s -> RRun (lift src c) s /\ conn (lift src c) = c.
Proof.
  intros R. split; [|apply lift_conn]. induction R as [|c s e s' R IH S]; [constructor|]. unfold lift. rewrite lifts_app. cbn [lifts Nat.add]. destruct (carries2 e) eqn:C.
  - change [RMake src; RSay (carried c) e] with ([RMake src] ++ [RSay (carried c) e]). rewrite app_assoc. econstructor; [|exact S|exact C|].
    + constructor; [exact IH|]. destruct S; try discriminate C. destruct who; [discriminate C|assumption].
    + rewrite makes_app, length_app. unfold lift. rewrite lifts_makes, repeat_length. cbn. lia.
  - econstructor; [exact IH|exact S|exact C].
Qed.

(** ** Of which response an octet is, on which stream, and when it was made *)
Definition at2 (c : list iev) : nat := len (octets (isaid Server c)).
Definition Spoken (t : list rev2) (p k i : nat) : Prop := exists t1 txt x t2 kd, t = t1 ++ RSay k (ISay Server txt x) :: t2 /\ kind_of x = Some (i, kd) /\ at2 (conn t1) <= p < at2 (conn t1) + len txt.
Definition Octet (t : list rev2) (p k : nat) : Prop := exists i, Spoken t p k i.
Definition Made (t : list rev2) (k : nat) (src : option nat) (t0 : list rev2) : Prop := exists t3, t = t0 ++ RMake src :: t3 /\ len (makes t0) = k.
Definition Right (t : list rev2) (k n : nat) : Prop := exists t0, Made t k (Some n) t0 /\ Begun2 n (conn t0).
Definition Takes (t : list rev2) (p n : nat) : Prop := In (RTake p n) t.
Definition Astray (t : list rev2) : Prop := exists p n k, Takes t p n /\ Octet t p k /\ ~ Right t k n.

Lemma begun_dec j c : Begun2 j c \/ ~ Begun2 j c.
Proof. unfold Begun2. destruct (asked2 c j) as [|m l]; [right; intros (m & [])|left; exists m; now left]. Qed.
Lemma wrote_app c c' up : wrote2 (c ++ c') up = wrote2 c up ++ frames_of (len (octets (isaid (from_ up) c))) (isaid (from_ up) c').
Proof. unfold wrote2. now rewrite isaid_app, frames_app. Qed.
Lemma asked_stays j c c' m : In m (asked2 c j) -> exists m', In m' (asked2 (c ++ c') j) /\ Grown m m'.
Proof.
  intros I. apply In_nth_error in I as (k & N). unfold asked2 in *. rewrite wrote_app, own_app. pose proof (rows_own j _ _ (frames_rows (isaid (from_ true) (c ++ c')) 0 0 (le_n 0))) as R. change (frames_of 0 (isaid (from_ true) (c ++ c'))) with (wrote2 (c ++ c') true) in R. rewrite wrote_app, own_app in R.
  destruct (mess_more true _ _ _ _ _ R N) as (m' & N' & G). exists m'. split; [exact (nth_error_In _ _ N')|exact G].
Qed.
Lemma begun_stays j c c' : Begun2 j c -> Begun2 j (c ++ c').
Proof. intros (m & I). destruct (asked_stays _ _ c' _ I) as (m' & I' & _). now exists m'. Qed.
Lemma made_one t k src t0 src' t0' : Made t k src t0 -> Made t k src' t0' -> src = src' /\ t0 = t0'.
Proof.
  intros (a & E & L) (b & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]); (destruct x as [|e x]; cbn in B; [rewrite app_nil_r in A; injection B as -> _; auto|injection B as <- _]; exfalso; subst; rewrite makes_app, length_app in *; cbn in *; lia).
Qed.
Lemma at2_app a b : at2 (a ++ b) = at2 a + at2 b.
Proof. unfold at2. now rewrite isaid_app, octets_app, length_app. Qed.
Lemma spoken_one t p k i k' i' : Spoken t p k i -> Spoken t p k' i' -> k = k' /\ i = i'.
Proof.
  assert (X : forall a k txt x b, at2 (conn (a ++ RSay k (ISay Server txt x) :: b)) >= at2 (conn a) + len txt).
  { intros a n txt x b. rewrite conn_app, at2_app. change (conn (RSay n (ISay Server txt x) :: b)) with ([ISay Server txt x] ++ conn b). rewrite at2_app. unfold at2 at 2. cbn. rewrite app_nil_r. lia. }
  intros (a & txt & x & b & kd & E & K & L) (a' & txt' & x' & b' & kd' & E' & K' & L'). rewrite E in E'. apply app_eq_app in E' as (y & [[A B]|[A B]]); (destruct y as [|e y]; cbn in B; [injection B as -> _ -> _; split; congruence|injection B as <- _]); exfalso; subst.
  - pose proof (X a' k' txt' x' y). lia.
  - pose proof (X a k txt x y). lia.
Qed.
Lemma octet_one t p k k' : Octet t p k -> Octet t p k' -> k = k'.
Proof. intros (i & A) (i' & B). exact (proj1 (spoken_one _ _ _ _ _ _ A B)). Qed.
Lemma spoken_stays t t' p k i : Spoken t p k i -> Spoken (t ++ t') p k i.
Proof. intros (a & txt & x & b & kd & -> & H). exists a, txt, x, (b ++ t'), kd. split; [now rewrite <- app_assoc|exact H]. Qed.
Lemma made_there t k src : nth_error (makes t) k = Some src -> exists t0, Made t k src t0.
Proof.
  revert k. induction t as [|e t IH] using rev_ind; intros k N; [destruct k; discriminate N|]. rewrite makes_app in N. destruct (Nat.lt_ge_cases k (len (makes t))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. destruct (IH _ N) as (t0 & t3 & -> & Lk). exists t0, (t3 ++ [e]). split; [now rewrite <- app_assoc|exact Lk].
  - rewrite nth_error_app2 in N by exact L. destruct e as [src'|k' e|e|p n]; try (destruct (k - len (makes t)); discriminate N). destruct (k - len (makes t)) as [|d] eqn:D; [|destruct d; discriminate N]. injection N as ->. exists t, []. split; [reflexivity|lia].
Qed.
Lemma made_stays t t' k src t0 : Made t k src t0 -> Made (t ++ t') k src t0.
Proof. intros (t3 & -> & L). exists (t3 ++ t'). split; [now rewrite <- app_assoc|exact L]. Qed.
Lemma said_in_run t s k e : RRun t s -> In (RSay k e) t -> carries2 e = true /\ exists src t0, Made t k src t0.
Proof.
  intros R. induction R as [|t s src R IH|t s k' e' s' R IH S C L|t s e' s' R IH S C|t s p n R IH]; intros I; [destruct I| | | |]; apply in_app_or in I as [I|[I|[]]]; try discriminate I; try (destruct (IH I) as (A & src0 & t0 & M); split; [exact A|]; exists src0, t0; now apply made_stays).
  injection I as -> ->. split; [exact C|]. destruct (nth_error (makes t) k) as [src|] eqn:N; [|apply nth_error_None in N; lia]. destruct (made_there _ _ _ N) as (t0 & M). exists src, t0. now apply made_stays.
Qed.
Lemma octet_made t s p k : RRun t s -> Octet t p k -> exists src t0, Made t k src t0.
Proof. intros R (i & a & txt & x & b & kd & -> & _). refine (proj2 (said_in_run _ _ k (ISay Server txt x) R _)). apply in_or_app. right. now left. Qed.
Lemma right_dec t s p k n : RRun t s -> Octet t p k -> Right t k n \/ ~ Right t k n.
Proof.
  intros R O. destruct (octet_made _ _ _ _ R O) as (src & t0 & M). assert (Q : forall t1, Made t k (Some n) t1 -> src = Some n /\ t0 = t1) by (intros t1 M1; exact (made_one _ _ _ _ _ _ M M1)).
  destruct (begun_dec n (conn t0)) as [B|B]; [|right; intros (t1 & M1 & B1); now destruct (Q _ M1) as [_ <-]].
  destruct src as [j|]; [destruct (Nat.eq_dec j n) as [->|N]; [left; now exists t0|]|]; right; intros (t1 & M1 & _); destruct (Q _ M1) as [E _]; [injection E as E; auto|discriminate E].
Qed.

(** *** The frames and the octets *)
Lemma frame_there l : forall a b z i k, In (b, z, i, k) (frames_of a l) -> exists l1 txt x l2, l = l1 ++ (txt, x) :: l2 /\ kind_of x = Some (i, k) /\ b = a + len (octets l1) /\ z = b + len txt.
Proof.
  induction l as [|[txt x] l IH]; intros a b z i k I; [destruct I|]. cbn [frames_of] in I.
  assert (Up : In (b, z, i, k) (frames_of (a + len txt) l) -> exists l1 txt0 x0 l2, (txt, x) :: l = l1 ++ (txt0, x0) :: l2 /\ kind_of x0 = Some (i, k) /\ b = a + len (octets l1) /\ z = b + len txt0).
  { intros J. destruct (IH _ _ _ _ _ J) as (l1 & txt0 & x0 & l2 & -> & K & -> & ->). exists ((txt, x) :: l1), txt0, x0, l2. split; [reflexivity|]. split; [exact K|]. change (octets ((txt, x) :: l1)) with (txt ++ octets l1). rewrite length_app. lia. }
  destruct txt as [|c txt]; [exact (Up I)|]. destruct (kind_of x) as [[j k0]|] eqn:K; [|exact (Up I)]. destruct I as [I|I]; [|exact (Up I)]. injection I as <- <- -> ->. exists [], (c :: txt), x, l. cbn. rewrite Nat.add_0_r. auto.
Qed.
Lemma frame_here l1 txt x l2 a i k : kind_of x = Some (i, k) -> txt <> [] -> In (a + len (octets l1), a + len (octets l1) + len txt, i, k) (frames_of a (l1 ++ (txt, x) :: l2)).
Proof. intros K N. rewrite frames_app. apply in_or_app. right. cbn [frames_of]. destruct txt as [|c txt]; [now destruct N|]. rewrite K. now left. Qed.
Lemma said_at who c : forall l1 txt x l2, isaid who c = l1 ++ (txt, x) :: l2 -> exists c1 c2, c = c1 ++ ISay who txt x :: c2 /\ isaid who c1 = l1.
Proof.
  induction c as [|e c IH]; intros l1 txt x l2 E; [destruct l1; discriminate E|]. change (e :: c) with ([e] ++ c) in E. rewrite isaid_app in E.
  assert (Skip : isaid who [e] = [] -> exists c1 c2, e :: c = c1 ++ ISay who txt x :: c2 /\ isaid who c1 = l1).
  { intros Z. rewrite Z in E. destruct (IH _ _ _ _ E) as (c1 & c2 & -> & <-). exists (e :: c1), c2. split; [reflexivity|]. change (e :: c1) with ([e] ++ c1). now rewrite isaid_app, Z. }
  destruct e as [w tx y|w m|w m|w tx y b|w y|w|w b|w]; try (now apply Skip). destruct (is_end w who) eqn:W; [|apply Skip; cbn; now rewrite W]. pose proof W as W'. apply is_end_eq in W' as ->.
  assert (Z : isaid who [ISay who tx y] = [(tx, y)]) by (cbn; now rewrite is_end_same). rewrite Z in E. destruct l1 as [|p l1]; [injection E as -> -> _; exists [], c; auto|]. injection E as <- E. destruct (IH _ _ _ _ E) as (c1 & c2 & -> & <-). exists (ISay who tx y :: c1), c2. split; [reflexivity|].
  change (ISay who tx y :: c1) with ([ISay who tx y] ++ c1). now rewrite isaid_app, Z.
Qed.
Lemma conn_split t : forall c1 e c2, conn t = c1 ++ e :: c2 -> exists t1 x t2, t = t1 ++ x :: t2 /\ conn t1 = c1 /\ (x = ROf e \/ exists k, x = RSay k e).
Proof.
  induction t as [|x t IH]; intros c1 e c2 E; [destruct c1; discriminate E|]. change (conn (x :: t)) with (wire1 x ++ conn t) in E.
  assert (Up : forall c0 c1', wire1 x = c0 -> c1 = c0 ++ c1' -> conn t = c1' ++ e :: c2 -> exists t1 y t2, x :: t = t1 ++ y :: t2 /\ conn t1 = c1 /\ (y = ROf e \/ exists k, y = RSay k e)).
  { intros c0 c1' Z -> E'. destruct (IH _ _ _ E') as (t1 & y & t2 & -> & <- & H). exists (x :: t1), y, t2. split; [reflexivity|]. split; [change (conn (x :: t1)) with (wire1 x ++ conn t1); now rewrite Z|exact H]. }
  destruct x as [src|k e'|e'|p n]; cbn [wire1 app] in E; try exact (Up [] c1 eq_refl eq_refl E); (destruct c1 as [|e1 c1]; injection E as -> E; [exists []; eexists; exists t; split; [reflexivity|]; split; [reflexivity|eauto]|exact (Up [e1] c1 eq_refl eq_refl E)]).
Qed.
(** An octet of a response has one, and is on the stream of its frame. *)
Lemma frame_spoken t s a z i im f p : RRun t s -> In (a, z, i, KMsg im f) (wrote2 (conn t) false) -> a <= p < z -> exists k, Spoken t p k i.
Proof.
  intros R I L. apply frame_there in I as (l1 & txt & x & l2 & E & K & -> & ->). change (from_ false) with Server in E. apply said_at in E as (c1 & c2 & E & <-). apply conn_split in E as (t1 & y & t2 & -> & <- & H).
  destruct H as [->|(k & ->)]; [exfalso|exists k, t1, txt, x, t2, (KMsg im f); auto].
  assert (C : forall t s, RRun t s -> forall e, In (ROf e) t -> carries2 e = false).
  { clear. induction 1 as [|t s src R IH|t s k' e' s' R IH S C|t s e' s' R IH S C|t s p n R IH]; intros e I; [destruct I| | | |]; apply in_app_or in I as [I|[I|[]]]; try discriminate I; auto. now injection I as ->. }
  specialize (C _ _ R (ISay Server txt x) ltac:(apply in_or_app; right; now left)). cbn in C. now rewrite K in C.
Qed.
Lemma spoken_frame t p k i : Spoken t p k i -> exists a z kd, In (a, z, i, kd) (wrote2 (conn t) false) /\ a <= p < z.
Proof.
  intros (t1 & txt & x & t2 & kd & -> & K & L). exists (at2 (conn t1)), (at2 (conn t1) + len txt), kd. split; [|exact L]. rewrite conn_app. unfold wrote2. change (from_ false) with Server. rewrite isaid_app. change (isaid Server (conn (RSay k (ISay Server txt x) :: t2))) with ((txt, x) :: isaid Server (conn t2)).
  refine (frame_here (isaid Server (conn t1)) _ _ _ 0 _ _ K _). intros ->. cbn in L. lia.
Qed.
Lemma mess_kind up r : forall m, In m (mess_of up r) -> forall a b, In (a, b) (m_fr m) -> exists im f, In (a, b, KMsg im f) r.
Proof.
  assert (Cl : forall r z y e fr, close r z = (y, e, fr) -> forall a b, In (a, b) fr -> exists im f, In (a, b, KMsg im f) r).
  { clear r. induction r as [|[[a0 z0] k] r IH]; intros z y e fr E a b I; cbn in E; [injection E as <- <- <-; destruct I|]. destruct k as [im f|]; [|injection E as <- <- <-; destruct I]. destruct f; [injection E as <- <- <-; destruct I as [[= <- <-]|[]]; eexists _, _; now left|].
    destruct (close r z0) as [[x e'] fr'] eqn:C. injection E as <- <- <-. destruct I as [[= <- <-]|I]; [eexists _, _; now left|]. destruct (IH _ _ _ _ C _ _ I) as (im' & f & J). exists im', f. now right. }
  induction r as [|[[a0 z] k] r IH]; intros m I a b J; [destruct I|]. destruct k as [im f|]; [|destruct I]. cbn [mess_of] in I. destruct (negb up && im).
  - destruct I as [<-|I]; [destruct J as [[= <- <-]|[]]; eexists _, _; now left|]. destruct (IH _ I _ _ J) as (im' & f' & K). exists im', f'. now right.
  - destruct (if f then (z, Over, []) else close r z) as [[y e] fr] eqn:C. destruct I as [<-|[]]. destruct J as [[= <- <-]|J]; [eexists _, _; now left|]. destruct f; [injection C as <- <- <-; destruct J|]. destruct (Cl _ _ _ _ _ C _ _ J) as (im' & f' & K). exists im', f'. now right.
Qed.
Lemma held_spoken t s i p : RRun t s -> Held (wrote2 (conn t) false) false i p -> exists k, Spoken t p k i.
Proof. intros R (m & a & z & I & J & L). destruct (mess_kind _ _ _ I _ _ J) as (im & f & K). apply own_in in K. exact (frame_spoken _ _ _ _ _ _ _ _ R K L). Qed.
Lemma octet_dec t p : (exists k, Octet t p k) \/ ~ exists k, Octet t p k.
Proof.
  induction t as [|e t IH] using rev_ind; [right; intros (k & i & [|? ?] & ? & ? & ? & ? & E & _); discriminate E|]. destruct IH as [(k & i & O)|N]; [left; exists k, i; now apply spoken_stays|].
  assert (Old : forall k i, Spoken (t ++ [e]) p k i -> Spoken t p k i \/ exists txt x kd, e = RSay k (ISay Server txt x) /\ kind_of x = Some (i, kd) /\ at2 (conn t) <= p < at2 (conn t) + len txt).
  { intros k i (t1 & txt & x & t2 & kd & E & K & L). destruct t2 as [|y t2] using rev_ind; [apply app_inj_tail in E as [-> ->]; right; eauto 7|]. left. change (t1 ++ RSay k (ISay Server txt x) :: t2 ++ [y]) with (t1 ++ (RSay k (ISay Server txt x) :: t2) ++ [y]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [-> _]. exists t1, txt, x, t2, kd. auto. }
  assert (No : (forall k i txt x kd, e = RSay k (ISay Server txt x) -> kind_of x = Some (i, kd) -> ~ at2 (conn t) <= p < at2 (conn t) + len txt) -> ~ exists k, Octet (t ++ [e]) p k).
  { intros H (k & i & O). destruct (Old _ _ O) as [O'|(txt & x & kd & E & K & L)]; [apply N; now exists k, i|exact (H _ _ _ _ _ E K L)]. }
  destruct e as [src|k e|e|q n]; try (right; apply No; discriminate). destruct e as [[] txt x|w m|w m|w tx y b|w y|w|w b|w]; try (right; apply No; discriminate). destruct (kind_of x) as [[i kd]|] eqn:K; [|right; apply No; intros ? ? ? ? ? [= <- <- <-]; congruence].
  destruct (le_dec (at2 (conn t)) p) as [L1|L1]; [|right; apply No; intros ? ? ? ? ? [= <- <- <-] _; lia]. destruct (lt_dec p (at2 (conn t) + len txt)) as [L2|L2]; [|right; apply No; intros ? ? ? ? ? [= <- <- <-] _; lia].
  left. exists k, i, t, txt, x, [], kd. auto.
Qed.
Lemma take_there t s p n : RRun t s -> Takes t p n -> exists j, Held (took2 (conn t) false) false j p.
Proof.
  assert (Up : forall c c' j, Held (took2 c false) false j p -> Held (took2 (c ++ c') false) false j p) by (intros c c' j H; exact (proj2 (took2_stays c c' (j, false) p j (conj eq_refl H)))).
  induction 1 as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p' n' R IH Lv H B]; intros T; [destruct T| | | |]; apply in_app_or in T as [T|[T|[]]]; try discriminate T; try (destruct (IH T) as (j & Q); exists j; rewrite conn_app; now apply Up).
  injection T as -> ->. destruct H as (j & H). exists j. rewrite conn_app. now apply Up.
Qed.
Lemma taken_put t s p n : RRun t s -> ~ D_unsourced (Took2 (conn t)) (Unsent2 (conn t)) -> Takes t p n -> exists k, Octet t p k.
Proof.
  intros R Nu T. destruct (octet_dec t p) as [O|N]; [exact O|]. destruct Nu. destruct (take_there _ _ _ _ R T) as (j & H). assert (Tk : Took2 (conn t) (j, false) p j) by (split; [reflexivity|exact H]). exists (j, false), p, j. split; [exact Tk|]. split; [exact (took_written2 _ _ _ _ _ (rrun_i _ _ R) Tk)|].
  intros i Q. destruct (held_spoken _ _ _ _ R Q) as (k & O). apply N. now exists k, i.
Qed.

(** ** The facts and the deeds *)
Definition no_made (_ _ : nat * nat) : Prop := False.
Definition no_unmade (_ : nat * nat) : Prop := False.
(** What the frames say by themselves: the frozen facts and deeds, less
    what they have of the source. *)
Definition wire_facts (c : list iev) := Free2 (wrote2 c) (took2 c) no_made no_unmade.
Definition wire_deeds (c : list iev) := deeds2 (wrote2 c) (took2 c) no_made no_unmade.
Lemma sent_is c j : sent (wrote2 c) true j = asked2 c j.
Proof. unfold sent, by_, asked2. now rewrite firstn_all. Qed.
Definition Made_for (t : list rev2) (_ : unit) (p : nat) (q : line2f * nat) : Prop := exists j k t0 m, Octet t p k /\ Made t k (Some j) t0 /\ Begun2 j (conn t0) /\ In m (asked2 (conn t) j) /\ q = ((j, true), m_a m).
Definition Made_none (t : list rev2) (_ : unit) (p : nat) : Prop := exists k src t0, Octet t p k /\ Made t k src t0 /\ forall j, src = Some j -> ~ Begun2 j (conn t0).
Section Extract.
Variables (t : list rev2) (s : ist).
Hypothesis R : RRun t s.
(** What is held against the source: the uses, or more ([Strict]). *)
Variable Tk : nat -> nat -> Prop.
Local Abbreviation c := (conn t).
Definition Facts_ := Spot_facts (wire_facts c) (fun _ => Tk) (Made_for t) (Made_none t) (Took2 c) (Unsent2 c).
Definition Desync_t := Spot_desync (wire_deeds c) (fun _ => Tk) (Made_for t) (Made_none t) (Took2 c) (Unsent2 c).
Definition Off : Prop := exists p n k, Tk p n /\ Octet t p k /\ ~ Right t k n.
Lemma wire_in f : wire_facts c f -> match f with Says _ | Exits _ _ => True | _ => False end.
Proof. intros H. inversion H; subst; try exact I; match goal with Q : no_made _ _ |- _ => destruct Q | Q : no_unmade _ |- _ => destruct Q end. Qed.
Lemma wire_plain d : wire_deeds c d -> plain d.
Proof. intros H. inversion H; subst; try exact I; match goal with Q : no_made _ _ |- _ => destruct Q | Q : no_unmade _ |- _ => destruct Q end. Qed.
Lemma wire_core : Core (wire_facts c) <-> ~ Desync (wire_deeds c).
Proof. apply two_core; intros up; apply frames_rows; lia. Qed.
Lemma fits_asked j m : In m (asked2 c j) -> Fits m.
Proof. intros I. rewrite <- sent_is in I. exact (sent_fits (wrote2 c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ I). Qed.
Lemma request_there x p q : Made_for t x p q -> exists j, wire_deeds c (Asked q j) /\ (forall n, wire_deeds c (Asked q n) -> n = j) /\
  (exists d, wire_facts c (Says d) /\ c_at d = q /\ Some_unit d /\ c_who d = Some j) /\ forall d n, wire_facts c (Says d) -> c_at d = q -> c_who d = Some n -> n = j.
Proof.
  intros (j & k & t0 & m & _ & _ & _ & I & ->). rewrite <- sent_is in I. exists j. split; [exact (G_asked _ _ _ _ j m I)|]. split; [intros n H; now inversion H|]. split.
  - exists (Claim (Some j) (j, true) (m_a m) (m_z m) (ext_w (m_ext m)) (m_last m)). split; [exact (F_said _ _ _ _ true j _ m I)|]. split; [reflexivity|]. split; [|reflexivity]. unfold Some_unit. cbn. exact (proj1 (sent_fits (wrote2 c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ I)).
  - intros d n H Q W. inversion H as [up i n0 m0 J|up i' i n0 m0 m' J J' T| |]; subst; cbn in Q, W; injection Q as -> -> _; [now injection W|discriminate W].
Qed.
Lemma octet_cause p k : Octet t p k -> (exists j q, Made_for t tt p q /\ wire_deeds c (Asked q j) /\ Right t k j) \/ Made_none t tt p.
Proof.
  intros O. destruct (octet_made _ _ _ _ R O) as (src & t0 & M). destruct src as [j|]; [|right; exists k, None, t0; repeat split; auto; discriminate].
  destruct (begun_dec j (conn t0)) as [B|B]; [left|right; exists k, (Some j), t0; repeat split; auto; now intros j' [= <-]]. assert (B' : Begun2 j c) by (destruct M as (t3 & -> & _); rewrite conn_app; now apply begun_stays). destruct B' as (m & I).
  exists j, ((j, true), m_a m). split; [exists j, k, t0, m; auto|]. split; [apply (G_asked _ _ _ _ j m); now rewrite sent_is|now exists t0].
Qed.
Theorem off_is : Strays (wire_deeds c) (fun _ => Tk) (Made_for t) (Made_none t) <-> Off.
Proof.
  split.
  - intros (x & p & n & T & [(k & src & t0 & O & M & Z)|(q & j & (j0 & k & t0 & m & O & M & B & I & ->) & A & N)]); exists p, n, k; (split; [exact T|]; split; [exact O|]); intros (t1 & M1 & B1); destruct (made_one _ _ _ _ _ _ M M1) as [E <-].
    + exact (Z _ E B1).
    + injection E as ->. inversion A; subst. now apply N.
  - intros (p & n & k & T & O & N). exists tt, p, n. split; [exact T|]. destruct (octet_cause _ _ O) as [(j & q & F & A & Rj)|F]; [right; exists q, j; repeat split; auto; now intros ->|now left].
Qed.
(** An octet that counts for two requests is off for one of them. *)
Lemma two_off p k n n' : Octet t p k -> Tk p n -> Tk p n' -> n <> n' -> Off.
Proof.
  intros O T T' N. destruct (right_dec _ _ _ _ n R O) as [Y|Y]; [exists p, n', k|exists p, n, k]; repeat split; auto. intros (t1 & M1 & _). destruct Y as (t0 & M & _). destruct (made_one _ _ _ _ _ _ M M1) as [E _]. now injection E.
Qed.
Theorem tk_exact : (forall p n, Tk p n -> exists n', Takes t p n') -> (Core Facts_ <-> ~ Desync_t).
Proof.
  intros Tu.   apply spots_core; [exact wire_in|exact wire_plain|exact wire_core|exact request_there|exact (took2_one c)|].
  intros Nu x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. apply off_is. destruct (Tu _ _ T) as (n0 & T0). destruct (taken_put _ _ _ _ R Nu T0) as (k & O). exact (two_off _ _ _ _ O T T' N).
Qed.
Theorem tk_desync : Desync_t <-> Desync_u (wire_deeds c) (Took2 c) (Unsent2 c) \/ Off.
Proof. unfold Desync_t. rewrite (spots_desync _ _ _ _ wire_plain), off_is. reflexivity. Qed.
Theorem tk_facts : Off <-> exists p n, Facts_ (Says (re_claim inl (Claim (Some n) (inr tt) p (S p) Part false))) /\
  (Facts_ (Stray (inl (inr tt), p)) \/ exists d j, Facts_ (Answers (inl (inr tt), p) (c_at d)) /\ Facts_ (Says d) /\ Some_unit d /\ c_who d = Some j /\ j <> n).
Proof.
  rewrite <- off_is, (strays_facts _ _ _ _ _ wire_in request_there (Took2 c) (Unsent2 c)). split; [intros ([] & p & n & H); now exists p, n|intros (p & n & H); now exists tt, p, n].
Qed.
End Extract.

Definition Facts2 (t : list rev2) := Facts_ t (Takes t).
Definition Desync_plus (t : list rev2) : Prop := Desync_t t (Takes t).
Section Verdict.
Variables (t : list rev2) (s : ist).
Hypothesis R : RRun t s.
Local Abbreviation c := (conn t).
(** Of every execution there is, whatever the two ends do. *)
Theorem plus_exact : Core (Facts2 t) <-> ~ Desync_plus t.
Proof. apply (tk_exact _ _ R). eauto. Qed.
Theorem desync_is : Desync_plus t <-> Desync_u (wire_deeds c) (Took2 c) (Unsent2 c) \/ Astray t.
Proof. exact (tk_desync _ _ R _). Qed.
Lemma same_quiet : (forall who, Consistent who c) -> ~ Desync_u (wire_deeds c) (Took2 c) (Unsent2 c).
Proof.
  intros C. rewrite desync_u_is. intros [D|D]; [|exact (same_sourced _ C D)]. refine (proj1 (wire_core t) _ D). apply two_same; [intros up; apply frames_rows; lia| |intros ? ? ? ? []|intros ? ? []].
  intros up. unfold took2, wrote2. pose proof (C (other (from_ up))) as E. unfold Consistent in E. replace (other (other (from_ up))) with (from_ up) in E by (now destruct up). rewrite E. apply firstn_frames.
Qed.
Theorem sound_desync : (forall who, Consistent who c) -> (Desync_plus t <-> Astray t).
Proof. intros C. rewrite desync_is. pose proof (same_quiet C). tauto. Qed.
Theorem sound_verdict : (forall who, Consistent who c) -> (Core (Facts2 t) <-> ~ Astray t).
Proof. intros C. rewrite plus_exact, (sound_desync C). reflexivity. Qed.
Theorem double_out p k n n' : Octet t p k -> Takes t p n -> Takes t p n' -> n <> n' -> Astray t.
Proof. exact (two_off _ _ R _ p k n n'). Qed.
End Verdict.
(** The same facts, the same answer. *)
Theorem facts_keep t s t' s' : RRun t s -> RRun t' s' -> (forall f, Facts2 t f <-> Facts2 t' f) -> (Astray t <-> Astray t').
Proof.
  intros R R' E. change (Off t (Takes t) <-> Off t' (Takes t')). rewrite (tk_facts _ _ R), (tk_facts _ _ R'). change (Facts_ t (Takes t)) with (Facts2 t). change (Facts_ t' (Takes t')) with (Facts2 t').
  split; intros (p & n & A & B); exists p, n; (split; [now apply E|]); (destruct B as [B|(d & j & B1 & B2 & B3)]; [left; now apply E|right; exists d, j; split; [now apply E|split; [now apply E|exact B3]]]).
Qed.

(** ** The frames do not tell *)
Theorem either_way c s c1 txt x c2 p i j : IRun c s -> live2 s -> c = c1 ++ ISay Server txt x :: c2 -> carries2 (ISay Server txt x) = true -> at2 c1 <= p < at2 c1 + len txt -> Held (took2 c false) false i p -> Begun2 j c1 ->
  forall src, exists t, RRun t s /\ conn t = c /\ Takes t p j /\ (Astray t <-> src <> Some j) /\ forall k, k < carried c -> nth_error (makes t) k = Some src.
Proof.
  intros R Lv E C L H B src. destruct (lift_run src c s R) as [Rt Et]. exists (lift src c ++ [RTake p j]).
  assert (R' : RRun (lift src c ++ [RTake p j]) s) by (constructor; [exact Rt|exact Lv|rewrite Et; now exists i|rewrite Et, E; now apply begun_stays]).
  split; [exact R'|]. split; [rewrite conn_app, Et; apply app_nil_r|]. split; [apply in_or_app; right; now left|].
  assert (Ts : forall q n, Takes (lift src c ++ [RTake p j]) q n -> q = p /\ n = j).
  { intros q n T. apply in_app_or in T as [T|[T|[]]]; [exfalso|injection T; auto]. revert T. clear. unfold lift. generalize 0. induction c as [|e c IH]; intros k T; [destruct T|]. cbn [lifts] in T. destruct (carries2 e); cbn in T; [destruct T as [T|[T|T]]|destruct T as [T|T]]; try discriminate T; eauto. }
  cbn in C. destruct (kind_of x) as [[i0 kd]|] eqn:K; [|discriminate C].
  assert (F : lift src c ++ [RTake p j] = (lift src c1 ++ [RMake src]) ++ RSay (carried c1) (ISay Server txt x) :: lifts src (S (carried c1)) c2 ++ [RTake p j]).
  { rewrite E. unfold lift. rewrite lifts_app. cbn [lifts Nat.add]. cbn [carries2]. rewrite K. destruct kd; [|discriminate C]. rewrite <- !app_assoc. reflexivity. }
  assert (O : Octet (lift src c ++ [RTake p j]) p (carried c1)). { exists i0. exists (lift src c1 ++ [RMake src]), txt, x. eexists _, kd. split; [exact F|]. split; [exact K|]. rewrite conn_app. unfold lift at 1 2. rewrite lift_conn. cbn. rewrite app_nil_r. exact L. }
  assert (M : Made (lift src c ++ [RTake p j]) (carried c1) src (lift src c1)). { eexists. split; [rewrite F, <- app_assoc; reflexivity|]. unfold lift. now rewrite lifts_makes, repeat_length. }
  split.
  - split.
    + intros (q & n & k & T & O' & N) ->. destruct (Ts _ _ T) as [-> ->]. rewrite (octet_one _ _ _ _ O' O) in N. apply N. exists (lift (Some j) c1). split; [exact M|]. unfold lift. now rewrite lift_conn.
    + intros N. exists p, j, (carried c1). split; [apply in_or_app; right; now left|]. split; [exact O|]. intros (t0 & M' & _). destruct (made_one _ _ _ _ _ _ M M') as [Q _]. now apply N.
  - intros k Lk. rewrite makes_app. unfold lift. rewrite lifts_makes, nth_error_app1 by (now rewrite repeat_length). now apply nth_error_repeat.
Qed.

(** ** The stream as a claim *)
(** An octet that is used is on the stream of a request.  RFC 9113 §8.1
    has the server answer on the stream of the request, so where the frame
    goes says for whom it is.  [Crossed]: the source and the use agree, and
    the stream is of another. *)
Definition Crossed (t : list rev2) : Prop := exists p n k i, Takes t p n /\ Spoken t p k i /\ Right t k n /\ i <> n.
Definition By_filing (t : list rev2) : Prop := forall p n, Takes t p n -> Held (took2 (conn t) false) false n p.
Definition Own_stream (t : list rev2) : Prop := forall p k i n, Spoken t p k i -> Right t k n -> n = i.
Lemma filed_same t s p k i j : RRun t s -> Consistent Client (conn t) -> Spoken t p k i -> Held (took2 (conn t) false) false j p -> j = i.
Proof.
  intros R C S (m & a & z & I & J & L). destruct (mess_frames _ _ _ I _ _ J) as (kd & K). apply own_in in K. destruct (spoken_frame _ _ _ _ S) as (a' & z' & kd' & K' & L').
  assert (Al : exists n, took2 (conn t) false = firstn n (wrote2 (conn t) false)). { unfold took2, wrote2. unfold Consistent in C. change (other (from_ false)) with Client. rewrite C. apply firstn_frames. }
  destruct Al as (n & Al). rewrite Al in K. apply firstn_in in K. exact (proj1 (rows_one _ _ _ _ _ _ _ _ _ _ _ (frames_rows _ 0 0 (le_n 0)) K K' L L')).
Qed.
(** One end that goes by the stream is enough. *)
Theorem uncrossed t s : RRun t s -> Consistent Client (conn t) -> By_filing t \/ Own_stream t -> ~ Crossed t.
Proof.
  intros R C [F|F] (p & n & k & i & T & S & Y & N); [exact (N (eq_sym (filed_same _ _ _ _ _ _ R C S (F _ _ T))))|exact (N (eq_sym (F _ _ _ _ S Y)))].
Qed.
(** And then what is used for one request is on one stream, and of its
    final responses there is one. *)
Theorem one_final t s n p p' m m' : RRun t s -> Consistent Client (conn t) -> By_filing t -> Takes t p n -> Takes t p' n ->
  In m (sent (wrote2 (conn t)) false n) -> In m' (sent (wrote2 (conn t)) false n) -> m_last m = true -> m_last m' = true -> (forall k i, Spoken t p k i -> i = n) /\ (forall k i, Spoken t p' k i -> i = n) /\ m = m'.
Proof.
  intros R C F T T' I I' L L'. split; [intros k i S; exact (eq_sym (filed_same _ _ _ _ _ _ R C S (F _ _ T)))|]. split; [intros k i S; exact (eq_sym (filed_same _ _ _ _ _ _ R C S (F _ _ T')))|].
  apply In_nth_error in I as (a & I), I' as (b & I'). pose proof (by_row (wrote2 (conn t) false) 0 (frames_rows _ 0 0 (le_n 0)) (len (wrote2 (conn t) false)) n) as Q. destruct (Nat.lt_trichotomy a b) as [A|[->|A]]; [| congruence|].
  - pose proof (proj2 (mess_order _ _ _ _ _ _ _ Q I I' A)). congruence.
  - pose proof (proj2 (mess_order _ _ _ _ _ _ _ Q I' I A)). congruence.
Qed.
(** The strict reading: every octet that is used has also been given out
    for the request on its stream.  No clause is added. *)
Definition Strict_takes (t : list rev2) (p n : nat) : Prop := Takes t p n \/ exists n' k, Takes t p n' /\ Spoken t p k n.
Definition Strict (t : list rev2) : Prop := Astray t \/ Crossed t.
Theorem strict_is t s : RRun t s -> (Off t (Strict_takes t) <-> Strict t).
Proof.
  intros R. split.
  - intros (p & n & k & [T|(n' & k' & T & S)] & O & N); [left; now exists p, n, k|]. pose proof (octet_one _ _ _ _ O (ex_intro _ n S)) as <-. destruct (right_dec _ _ _ _ n' R O) as [Y|Y]; [right; exists p, n', k, n; repeat split; auto; now intros ->|left; now exists p, n', k].
  - intros [(p & n & k & T & O & N)|(p & n & k & i & T & S & (t0 & M & B) & N)]; [exists p, n, k; split; [now left|auto]|]. exists p, i, k. split; [right; now exists n, k|]. split; [now exists i|]. intros (t1 & M1 & _). destruct (made_one _ _ _ _ _ _ M M1) as [E _]. injection E as E. auto.
Qed.
Theorem strict_exact t s : RRun t s -> (Core (Facts_ t (Strict_takes t)) <-> ~ Desync_t t (Strict_takes t)) /\ (Desync_t t (Strict_takes t) <-> Desync_plus t \/ Crossed t).
Proof.
  intros R. split.
  - apply (tk_exact _ _ R). intros p n [T|(n' & k & T & _)]; eauto.
  - rewrite (tk_desync _ _ R), (strict_is _ _ R), (desync_is _ _ R). unfold Strict. tauto.
Qed.

(** ** The frozen extraction and this one *)
Lemma deeds_plain c d : plain d -> (free_deeds c d <-> wire_deeds c d).
Proof. intros Pl. split; intros H; inversion H; subst; try destruct Pl; econstructor; eauto. Qed.
Lemma message_less {L} (E E' : deed L -> Prop) : (forall d, plain d -> E d -> E' d) -> D_message E -> D_message E'.
Proof.
  intros H D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; pose proof (H (Put _ _ _ _) I O) as O'; pose proof (H (Got _ _ _ _) I G) as G'.
  - exact (DM_inside _ _ _ _ _ _ _ _ O' G' M).
  - exact (DM_across _ _ _ _ _ _ _ _ O' G' M1 M2).
  - exact (DM_short _ _ _ _ _ _ O' G' M).
  - exact (DM_long _ _ _ _ _ _ O' G' M).
  - exact (DM_cut _ _ _ _ _ O' G' M).
Qed.
Lemma state_less {L} (E E' : deed L -> Prop) : (forall d, plain d -> E d -> E' d) -> D_state E -> D_state E'.
Proof. intros H (m & x & y & A & B & N). exists m, x, y. split; [exact (H (Then_ _ _ _) I A)|]. split; [exact (H (Then_ _ _ _) I B)|exact N]. Qed.
Definition Old_out (c : list iev) : Prop := D_consumption (free_deeds c) \/ D_attribution (free_deeds c).
Lemma old_is c : Desync2 c <-> Desync_u (wire_deeds c) (Took2 c) (Unsent2 c) \/ Old_out c.
Proof.
  assert (Ms : D_message (free_deeds c) <-> D_message (wire_deeds c)) by (split; apply message_less; intros d Pl; apply deeds_plain; exact Pl).
  assert (St : D_state (free_deeds c) <-> D_state (wire_deeds c)) by (split; apply state_less; intros d Pl; apply deeds_plain; exact Pl).
  unfold Desync2, Old_out. rewrite !desync_u_is, (wire_only (wire_deeds c)); [|intros d H; inversion H; subst; try exact I; match goal with Q : no_made _ _ |- _ => destruct Q | Q : no_unmade _ |- _ => destruct Q end]. unfold Desync. rewrite Ms, St. tauto.
Qed.
(** By the rule of SD 2.0 the response that begins at [a] on stream [i] is
    not for request [n]. *)
Definition Old_wrong (c : list iev) (i a n : nat) : Prop := Unmade2 c (i, a) \/ exists q j, Made2 c (i, a) q /\ free_deeds c (Asked ((fst q, true), snd q) j) /\ j <> n.
Definition Uses_read (t : list rev2) : Prop := forall p n, Takes t p n <-> exists i, free_deeds (conn t) (Used ((i, false), p) n).
Definition Read_rule (t : list rev2) : Prop := forall p n k i m, Takes t p n -> Spoken t p k i -> In m (sent (wrote2 (conn t)) false i) -> m_a m <= p < m_z m -> (Old_wrong (conn t) i (m_a m) n <-> ~ Right t k n).
Section Same.
Variables (t : list rev2) (s : ist).
Hypothesis R : RRun t s.
Local Abbreviation c := (conn t).
Lemma used_there i p n : free_deeds c (Used ((i, false), p) n) -> exists m k, In m (sent (wrote2 c) false i) /\ m_a m <= p < m_z m /\ Spoken t p k i.
Proof.
  intros H. inversion H as [| | | | | | |j i' n0 m m' p' I J S]; subst. pose proof (sent_fits (wrote2 c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ J) as F. pose proof (read_fits (took2 c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ _ I) as F'. destruct (shares_in _ _ _ F' F S) as [_ L].
  destruct S as (a & b & a' & b' & _ & K & _ & L'). destruct (mess_kind _ _ _ J _ _ K) as (im & f & Q). apply own_in, firstn_in in Q. destruct (frame_spoken _ _ _ _ _ _ _ _ R Q L') as (k & O). now exists m', k.
Qed.
Theorem same_rule : Uses_read t -> Read_rule t -> (Astray t <-> Old_out c).
Proof.
  intros Us Ru. split.
  - intros (p & n & k & T & (i0 & O) & N). destruct (proj1 (Us _ _) T) as (i & U). destruct (used_there _ _ _ U) as (m & k' & J & L & O'). destruct (spoken_one _ _ _ _ _ _ O O') as [<- ->].
    pose proof (G_put (wrote2 c) (took2 c) (Made2 c) (Unmade2 c) false i m J) as Pm. destruct (proj2 (Ru _ _ _ _ _ T O J L) N) as [Un|([j b] & j' & Md & A & Ne)].
    + right. exact (DA_none _ _ _ _ _ p n Pm L (G_unmade _ _ _ _ i m J Un) U).
    + left. exists (i, false), (m_a m), (m_z m), (m_ext m), p, ((j, true), b), j', n. repeat split; try exact (proj1 L); try exact (proj2 L); auto. exact (G_made _ _ _ _ i m j b J Md).
  - assert (Go : forall i m p n, In m (sent (wrote2 c) false i) -> m_a m <= p < m_z m -> free_deeds c (Used ((i, false), p) n) -> Old_wrong c i (m_a m) n -> Astray t).
    { intros i m p n J L U W. destruct (used_there _ _ _ U) as (_ & k & _ & _ & O). pose proof (proj2 (Us _ _) (ex_intro _ i U)) as T. exists p, n, k. split; [exact T|]. split; [now exists i|exact (proj1 (Ru _ _ _ _ _ T O J L) W)]. }
    intros [(l & a & z & e & p & q & n & n' & P & L & M & A & U & N)|D].
    + inversion M as [| | |i m0 j b J0 Md| | | |]; subst. inversion P as [up i' m J| | | | | | |]; subst. match goal with Q : m_a m = m_a m0 |- _ => rewrite <- Q in * end. refine (Go _ _ _ _ J L U _). right. exists (j, b), n. auto.
    + destruct D as [m q n n' M A U N|l a z e p n P L M U|m r q q' q0 P|m r q q' P|m r q P]; try (inversion P; fail).
      * inversion M as [| | |i m0 j b J0 Md| | | |]; subst. refine (Go _ m0 _ _ J0 _ U _); [|right; exists (j, b), n; auto]. pose proof (sent_fits (wrote2 c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ J0) as (F & _). lia.
      * inversion M as [| | | |i m0 J0 Un| | |]; subst. inversion P as [up i' m J| | | | | | |]; subst. match goal with Q : m_a m = m_a m0 |- _ => rewrite <- Q in * end. refine (Go _ _ _ _ J L U _). left. exact Un.
Qed.
Theorem same_desync : (Astray t <-> Old_out c) -> (Desync_plus t <-> Desync2 c) /\ (Core (Facts2 t) <-> Core (Src2 c)).
Proof.
  intros H. assert (Q : Desync_plus t <-> Desync2 c) by (rewrite (desync_is _ _ R), old_is, H; reflexivity). split; [exact Q|]. rewrite (plus_exact _ _ R), src2_core, Q. reflexivity.
Qed.
(** Where the ends have the same frames, no response is begun before its
    request is read, and nothing is astray, both have the core. *)
Theorem same_fine : (forall who, Consistent who c) -> In_turn2 c -> ~ Astray t -> Core (Facts2 t) /\ Core (Src2 c) /\ ~ Desync_plus t /\ ~ Desync2 c.
Proof.
  intros C Tu N. assert (A : Core (Facts2 t)) by (apply (sound_verdict _ _ R C); exact N). assert (B : Core (Src2 c)) by (apply src2_core; intros D; apply desync_u_is in D as [D|D]; [exact (proj1 (free_core c) (free_same _ C Tu) D)|exact (same_sourced _ C D)]).
  split; [exact A|]. split; [exact B|]. split; [exact (proj1 (plus_exact _ _ R) A)|exact (proj1 (src2_core c) B)].
Qed.
End Same.

(** ** What was read had been asked *)
Lemma silent_frames l : forall a, octets l = [] -> frames_of a l = [].
Proof.
  induction l as [|[txt x] l IH]; intros a E; [reflexivity|]. change (octets ((txt, x) :: l)) with (txt ++ octets l) in E. apply app_eq_nil in E as [-> E]. cbn [frames_of]. exact (IH _ E).
Qed.
Lemma read_part a b s up : IRun (a ++ b) s -> Consistent (other (from_ up)) (a ++ b) -> exists n, took2 a up = firstn n (wrote2 a up).
Proof.
  intros R C. destruct (irun_split _ _ _ R) as (s0 & R0). destruct (read_octets _ _ (other (from_ up)) R0) as (w & Ew). unfold Consistent in C. replace (other (other (from_ up))) with (from_ up) in * by (now destruct up).
  assert (E : iread (other (from_ up)) a = firstn (len (iread (other (from_ up)) a)) (isaid (from_ up) a ++ isaid (from_ up) b)).
  { rewrite iread_app, isaid_app, length_app in C. apply (f_equal (firstn (len (iread (other (from_ up)) a)))) in C. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn, Nat.min_l in C by lia. exact C. }
  unfold took2, wrote2. destruct (Nat.le_gt_cases (len (iread (other (from_ up)) a)) (len (isaid (from_ up) a))) as [L|L].
  - rewrite firstn_app in E. replace (_ - _) with 0 in E by lia. rewrite firstn_O, app_nil_r in E. rewrite E. apply firstn_frames.
  - rewrite firstn_app, (firstn_all2 (isaid (from_ up) a)) in E by lia. exists (len (frames_of 0 (isaid (from_ up) a))). rewrite firstn_all. rewrite E in Ew |- *. rewrite frames_app. rewrite octets_app, <- app_assoc in Ew. rewrite <- (app_nil_r (octets (isaid (from_ up) a))) in Ew at 1. apply app_inv_head in Ew. symmetry in Ew. apply app_eq_nil in Ew as [Ew _]. rewrite (silent_frames _ _ Ew). apply app_nil_r.
Qed.
Theorem had_begun a b s j : IRun (a ++ b) s -> Consistent Server (a ++ b) -> had2 a j <> [] -> Begun2 j a.
Proof.
  intros R C H. destruct (read_part a b s true R C) as (n & E). unfold had2 in H. rewrite E in H. destruct (mess_of true (own j (firstn n (wrote2 a true)))) as [|m l] eqn:Q; [now destruct H|].
  pose proof (rows_own j _ _ (frames_rows (isaid (from_ true) a) 0 0 (le_n 0))) as Rw. change (frames_of 0 (isaid (from_ true) a)) with (wrote2 a true) in Rw. rewrite (own_firstn j n) in Rw.
  destruct (mess_more true (own j (firstn n (wrote2 a true))) (own j (skipn n (wrote2 a true))) 0 0 m Rw ltac:(now rewrite Q)) as (m' & N & _). exists m'. unfold asked2. rewrite (own_firstn j n). exact (nth_error_In _ _ N).
Qed.
(** Each response is for the request on its stream, of which the server had
    something when it made it, and is used by the stream. *)
Definition Grounded2 (t : list rev2) : Prop := forall t0 j t3, t = t0 ++ RMake (Some j) :: t3 -> had2 (conn t0) j <> [].
Definition Own_source (t : list rev2) : Prop := forall p k i src t0, Spoken t p k i -> Made t k src t0 -> src = Some i.
Theorem own_fine t s : RRun t s -> (forall who, Consistent who (conn t)) -> Grounded2 t -> Own_source t -> By_filing t -> ~ Astray t.
Proof.
  intros R C G O F (p & n & k & T & (i & S) & N). pose proof (filed_same _ _ _ _ _ _ R (C Client) S (F _ _ T)) as ->. destruct (octet_made _ _ _ _ R (ex_intro _ i S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->. apply N. exists t0. split; [exact M|]. destruct M as (t3 & E & _).
  assert (Ec : conn t = conn t0 ++ conn t3) by (rewrite E, conn_app; reflexivity). refine (had_begun _ (conn t3) s _ _ _ (G _ _ _ E)); rewrite <- Ec; [exact (rrun_i _ _ R)|exact (C Server)].
Qed.
