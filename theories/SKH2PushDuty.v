(** * SK-Q7-T54, T55, T57 to T59: of which request a pushed response is,
      and when a connection with pushes has no desync

    RFC 9113 §8.4: a pushed response is the response to a request too,
    "however, in this case, that request is also sent by the server, as a
    PUSH_PROMISE frame".  So on a connection with pushes there are two
    kinds of request that a response may be for: one that the client has
    begun on a stream ([TRMade2.Begun2]), and one that a PUSH_PROMISE gives
    ([promise_at]).  SD 2.2 takes its facts of HTTP/2 from
    [TRMade2], which has the first alone.

    - [PRun]: [TRMade2.RRun], where the client may also use an octet for a
      promised request that it has read ([SKH2Push.Told]);
    - [Stands b t p j t0]: request [j] is there for a response made at the
      end of [t0], of which octet [p] is.  A promised request is there by
      its frame.  [b = true]: said before the response is made;
      [b = false]: said before the octet is.  RFC 9113 asks for the second
      (§8.4.2), and has no event "the response is made";
    - [PFacts], [PDesync]: the facts and the deeds of [TRMade2], with the
      promised requests next to them: each on a line of its own, at the
      octets of its PUSH_PROMISE.  The core and the desync are the frozen
      ones, [TRCommon.Core] and [TRUnits.Desync_u];
    - [push_exact], [push_desync]: of every [PRun], whatever the two ends
      do: the frozen core holds exactly where there is no frozen desync,
      and the desync is one of the frames or [PAstray].

    What is as it was (T56, T60): [old_exact]: of an execution in which
    nothing is promised the verdict is that of SD 2.2, and there is no
    other use ([prun_old]).  [old_kept]: also on a connection with pushes,
    as long as the client uses what it reads for its own requests.

    Where the frozen extraction ends (T53, T55): [no_old_take]: in
    [RRun] no octet can be used for a promised request;
    [no_old_ground]: and no response made for one is [Grounded2];
    [old_wrong]: so each use that [RRun] can have of a pushed response,
    made for the promised request, is a desync.

    The guarantee (T57, T59), of a connection that conforms in the sense
    of [SKH2Push.PConf]:
    - [Founded]: a response is made for a request of which the server has
      read something, or whose promise it has said.  [push_safe]: with
      [By_filing], [Own_source] and [Founded] every prefix is without
      desync, in both readings.  [Grounded2] is not asked for;
    - [push_exactly], [late_exactly]: with [By_filing] and [Own_source], a
      desync is exactly a used response that was made too early; and in
      the later reading it is of a request of the client.  [pushed_right]:
      there a pushed response is right by the promise and the state of the
      stream, with no condition on when it was made ([late_safe]);
    - [prompt_push]: in the later reading [SKH2Duty.Prompt] does for
      [Founded].

    The client (T58): [idle_safe]: what is not used is no desync;
    [held_told]: what it has of a pushed response it has after the
    promise; [push_cross]: what came on a stream and is used for another
    request is a desync, whatever allows the use: RFC 9111 may, and SD has
    no word for it (E3).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRGate TRDesync TRFreeTwo TRFreeRun TRUnits TRUnits2 TRSpots TRMade2 FSH2Local FSH2Conf SKH2Push.
From FvHttp Require TRSides FSJoinState FSH2Use HFHpack HFH2Frames SKH2Duty.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).

(** ** Where the promises are *)
(** The octets from [a] to [z] of what the server sends are a promise of
    stream [q], on stream [i]. *)
Definition row := (nat * nat * nat * nat)%type.
Fixpoint prows (a : nat) (l : list (bytes * meaning)) : list row := match l with [] => []
  | (txt, x) :: l => match txt, x with _ :: _, Some (i, Promise_ q _) => (a, a + len txt, i, q) :: prows (a + len txt) l | _, _ => prows (a + len txt) l end end.
Definition promise_at (c : list iev) (a z i q : nat) : Prop := In (a, z, i, q) (prows 0 (isaid Server c)).
Lemma prows_in l : forall a b z i q, In (b, z, i, q) (prows a l) <-> exists l1 txt fs l2, l = l1 ++ (txt, Some (i, Promise_ q fs)) :: l2 /\ txt <> [] /\ b = a + len (octets l1) /\ z = b + len txt.
Proof.
  induction l as [|[txt x] l IH]; intros a b z i q; [split; [intros []|intros ([|? ?] & ? & ? & ? & E & _); discriminate E]|].
  assert (St : In (b, z, i, q) (prows a ((txt, x) :: l)) <-> (txt <> [] /\ b = a /\ z = a + len txt /\ exists fs, x = Some (i, Promise_ q fs)) \/ In (b, z, i, q) (prows (a + len txt) l)).
  { cbn [prows]. destruct txt as [|y txt]; [tauto|]. destruct x as [[i' [[[f|q'] fs|f d w|]| |g]]|]; try (split; [tauto|intros [(_ & _ & _ & fs' & E)|H]; [discriminate E|exact H]]).
    cbn [In]. split; (intros [H|H]; [left|now right]).
    - injection H as -> <- -> ->. repeat split; [discriminate|eauto].
    - destruct H as (_ & -> & -> & fs' & E). now injection E as -> -> _. }
  rewrite St, IH. split.
  - intros [(N & -> & -> & fs & ->)|(l1 & t1 & fs & l2 & -> & N & -> & ->)]; [exists [], txt, fs, l; cbn; rewrite Nat.add_0_r; auto|]. exists ((txt, x) :: l1), t1, fs, l2. split; [reflexivity|]. split; [exact N|]. change (octets ((txt, x) :: l1)) with (txt ++ octets l1). rewrite length_app. lia.
  - intros ([|[t0 x0] l1] & t1 & fs & l2 & E & N & -> & ->); injection E as -> -> E; [left; cbn; rewrite Nat.add_0_r; repeat split; eauto|]. right. exists l1, t1, fs, l2. split; [exact E|]. split; [exact N|]. change (octets ((t0, x0) :: l1)) with (t0 ++ octets l1). rewrite length_app. lia.
Qed.
Lemma prows_past l a b z i q : In (b, z, i, q) (prows a l) -> a <= b < z /\ z <= a + len (octets l).
Proof. intros I. apply prows_in in I as (l1 & txt & fs & l2 & -> & N & -> & ->). destruct txt as [|y txt]; [now destruct N|]. rewrite octets_app, length_app. change (octets ((y :: txt, Some (i, Promise_ q fs)) :: l2)) with ((y :: txt) ++ octets l2). rewrite length_app. cbn [List.length]. lia. Qed.
Lemma prows_one l : forall a b z i q b' z' i' q', In (b, z, i, q) (prows a l) -> In (b', z', i', q') (prows a l) -> Nat.max b b' < Nat.min z z' -> b = b' /\ z = z' /\ i = i' /\ q = q'.
Proof.
  induction l as [|[txt x] l IH]; intros a b z i q b' z' i' q' I J M; [destruct I|]. cbn [prows] in I, J.
  destruct txt as [|y txt]; [exact (IH _ _ _ _ _ _ _ _ _ I J M)|]. destruct x as [[j [[[f|r] fs|f d w|]| |g]]|]; try exact (IH _ _ _ _ _ _ _ _ _ I J M).
  destruct I as [I|I], J as [J|J]; [injection I as <- <- <- <-; injection J as <- <- <- <-; auto|injection I as <- <- <- <-; apply prows_past in J; exfalso; cbn [List.length] in *; lia|injection J as <- <- <- <-; apply prows_past in I; exfalso; cbn [List.length] in *; lia|exact (IH _ _ _ _ _ _ _ _ _ I J M)].
Qed.
Lemma prows_app l l' : forall a, prows a (l ++ l') = prows a l ++ prows (a + len (octets l)) l'.
Proof.
  induction l as [|[txt x] l IH]; intros a; [cbn; now rewrite Nat.add_0_r|]. cbn [app prows]. change (octets ((txt, x) :: l)) with (txt ++ octets l). rewrite length_app, Nat.add_assoc, IH.
  destruct txt; [reflexivity|]. destruct x as [[j [[[f|r] fs|f d w|]| |g]]|]; reflexivity.
Qed.
Lemma promise_stays c c' a z i q : promise_at c a z i q -> promise_at (c ++ c') a z i q.
Proof. unfold promise_at. rewrite isaid_app, prows_app. intros I. apply in_or_app. now left. Qed.
Lemma promise_new_at c c' a z i q : promise_at (c ++ c') a z i q -> promise_at c a z i q \/ at2 c <= a < z.
Proof. unfold promise_at. rewrite isaid_app, prows_app. intros I. apply in_app_or in I as [I|I]; [now left|]. apply prows_past in I. right. unfold at2. lia. Qed.
Lemma promise_past c a z i q : promise_at c a z i q -> a < z <= at2 c.
Proof. intros I. apply prows_past in I. unfold at2. lia. Qed.
Lemma promise_is c a z i q : promise_at c a z i q -> Promised_on i q c.
Proof. intros I. apply prows_in in I as (l1 & txt & fs & l2 & E & _). apply said_at in E as (c1 & c2 & -> & _). exists txt, fs. apply in_or_app. right. now left. Qed.
Definition Soon_enough (c : list iev) (p j : nat) : Prop := exists i a z, promise_at c a z i j /\ z <= p.
Lemma soon_dec c p j : Soon_enough c p j \/ ~ Soon_enough c p j.
Proof.
  unfold Soon_enough, promise_at. destruct (existsb (fun r : row => let '(_, z, _, q) := r in (z <=? p) && (q =? j)) (prows 0 (isaid Server c))) eqn:E.
  - left. apply existsb_exists in E as ([[[a z] i] q] & I & H). apply andb_true_iff in H as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2 as ->. eauto 6.
  - right. intros (i & a & z & I & L). rewrite (proj2 (existsb_exists _ _)) in E; [discriminate E|]. exists (a, z, i, j). split; [exact I|]. rewrite Nat.eqb_refl, andb_true_r. now apply Nat.leb_le.
Qed.

(** ** The execution *)
Inductive PRun : list rev2 -> ist -> Prop :=
| PR_here : PRun [] ist0
| PR_make t s src : PRun t s -> i_says s Server = true -> PRun (t ++ [RMake src]) s
| PR_say t s k e s' : PRun t s -> IStep s e s' -> carries2 e = true -> k < len (makes t) -> PRun (t ++ [RSay k e]) s'
| PR_of t s e s' : PRun t s -> IStep s e s' -> carries2 e = false -> PRun (t ++ [ROf e]) s'
| PR_take t s p n : PRun t s -> live2 s -> (exists j, Held (took2 (conn t) false) false j p) -> Begun2 n (conn t) \/ Told n (conn t) -> PRun (t ++ [RTake p n]) s.
Theorem prun_wide t s : RRun t s -> PRun t s.
Proof. induction 1; econstructor; eauto. Qed.
Theorem prun_old t s : (forall n, ~ Told n (conn t)) -> PRun t s -> RRun t s.
Proof.
  assert (Up : forall n a b, Told n a -> Told n (a ++ b)) by (intros n a b (i & txt & fs & kp & I); exists i, txt, fs, kp; apply in_or_app; now left).
  intros N R. revert N. induction R as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH Lv H B]; intros N; try rewrite conn_app in N; [constructor|..]; (assert (N' : forall n, ~ Told n (conn t)) by (intros m T; exact (N m (Up _ _ _ T)))); econstructor; eauto.
  destruct B as [B|B]; [exact B|now destruct (N' n)].
Qed.
(** Less the uses it is an [RRun], so what is known of an [RRun] and is
    not of uses holds. *)
Definition kept (e : rev2) : bool := match e with RTake _ _ => false | _ => true end.
Definition strip (t : list rev2) : list rev2 := filter kept t.
Lemma strip_conn t : conn (strip t) = conn t.
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [strip filter kept conn flat_map wire1 app]; try exact IH; now f_equal. Qed.
Lemma strip_makes t : makes (strip t) = makes t.
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [strip filter kept makes flat_map makes1 app]; try exact IH; now f_equal. Qed.
Theorem strip_run t s : PRun t s -> RRun (strip t) s.
Proof. unfold strip. induction 1 as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH]; [constructor|..]; rewrite filter_app; cbn [filter kept]; try (econstructor; eauto; fold (strip t); now rewrite strip_makes). now rewrite app_nil_r. Qed.
Lemma prun_i t s : PRun t s -> IRun (conn t) s.
Proof. intros R. rewrite <- strip_conn. exact (rrun_i _ _ (strip_run _ _ R)). Qed.
Lemma filter_split {A} (f : A -> bool) l : forall a x b, filter f l = a ++ x :: b -> exists a' b', l = a' ++ x :: b' /\ filter f a' = a /\ filter f b' = b.
Proof.
  induction l as [|y l IH]; intros a x b E; [destruct a; discriminate E|]. cbn [filter] in E. destruct (f y) eqn:F.
  - destruct a as [|y' a]; injection E as -> E; [exists [], l; auto|]. destruct (IH _ _ _ E) as (a' & b' & -> & <- & <-). exists (y' :: a'), b'. cbn. now rewrite F.
  - destruct (IH _ _ _ E) as (a' & b' & -> & <- & <-). exists (y :: a'), b'. cbn. now rewrite F.
Qed.
Lemma strip_spoken t p k i : Spoken (strip t) p k i <-> Spoken t p k i.
Proof.
  split; intros (a & txt & x & b & kd & E & K & L).
  - apply filter_split in E as (a' & b' & -> & <- & _). exists a', txt, x, b', kd. fold (strip a') in L. rewrite strip_conn in L. auto.
  - subst t. exists (strip a), txt, x, (strip b), kd. split; [unfold strip; now rewrite filter_app|]. rewrite strip_conn. auto.
Qed.
Lemma p_made t s p k : PRun t s -> Octet t p k -> exists src t0, Made t k src t0.
Proof.
  intros R (i & O). apply strip_spoken in O. destruct (octet_made _ _ _ _ (strip_run _ _ R) (ex_intro _ i O)) as (src & t0 & M). apply FSH2Use.made_nth in M. rewrite strip_makes in M.
  destruct (made_there _ _ _ M) as (t1 & M1). now exists src, t1.
Qed.
Lemma p_held t s i p : PRun t s -> Held (wrote2 (conn t) false) false i p -> exists k, Spoken t p k i.
Proof. intros R H. rewrite <- strip_conn in H. destruct (held_spoken _ _ _ _ (strip_run _ _ R) H) as (k & O). exists k. now apply strip_spoken. Qed.
Lemma p_there t s p n : PRun t s -> Takes t p n -> exists j, Held (took2 (conn t) false) false j p.
Proof.
  assert (Up : forall c c' j, Held (took2 c false) false j p -> Held (took2 (c ++ c') false) false j p) by (intros c c' j H; exact (proj2 (took2_stays c c' (j, false) p j (conj eq_refl H)))).
  induction 1 as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p' n' R IH Lv H B]; intros T; [destruct T|..]; apply in_app_or in T as [T|[T|[]]]; try discriminate T; try (destruct (IH T) as (j & Q); exists j; rewrite conn_app; now apply Up).
  injection T as -> ->. destruct H as (j & H). exists j. rewrite conn_app. now apply Up.
Qed.
Lemma p_put t s p n : PRun t s -> ~ D_unsourced (Took2 (conn t)) (Unsent2 (conn t)) -> Takes t p n -> exists k, Octet t p k.
Proof.
  intros R Nu T. destruct (octet_dec t p) as [O|N]; [exact O|]. destruct Nu. destruct (p_there _ _ _ _ R T) as (j & H). assert (Tk : Took2 (conn t) (j, false) p j) by (split; [reflexivity|exact H]).
  exists (j, false), p, j. split; [exact Tk|]. split; [exact (took_written2 _ _ _ _ _ (prun_i _ _ R) Tk)|]. intros i Q. destruct (p_held _ _ _ _ R Q) as (k & O). apply N. now exists k, i.
Qed.
Lemma p_filed t s p k i j : PRun t s -> Consistent Client (conn t) -> Spoken t p k i -> Held (took2 (conn t) false) false j p -> j = i.
Proof. intros R C S H. rewrite <- strip_conn in C, H. apply strip_spoken in S. exact (filed_same _ _ _ _ _ _ (strip_run _ _ R) C S H). Qed.
Lemma prun_front a b s : PRun (a ++ b) s -> exists s0, PRun a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  remember ((a ++ b) ++ [e]) as l eqn:El. destruct R as [|t s' src R _|t s' k e' s'' R _ _ _|t s' e' s'' R _ _|t s' p n R _ _ _];
    [destruct (a ++ b); discriminate El|idtac..]; apply app_inj_tail in El as [El _]; subst t; exact (IH _ R).
Qed.
Lemma spoken_past t p k i : Spoken t p k i -> p < at2 (conn t).
Proof. intros (a & txt & x & b & kd & -> & _ & L). rewrite conn_app, at2_app. change (conn (RSay k (ISay Server txt x) :: b)) with ([ISay Server txt x] ++ conn b). rewrite at2_app. unfold at2 at 2. cbn. rewrite app_nil_r. lia. Qed.
(** A response is made before any octet of it is said. *)
Lemma made_before t s p k src t0 : PRun t s -> Octet t p k -> Made t k src t0 -> at2 (conn t0) <= p.
Proof.
  intros R (i & a & txt & x & b & kd & E & _ & L) (t3 & E' & Lk). assert (Lm : k < len (makes a)).
  { rewrite <- strip_makes. pose proof (strip_run _ _ R) as Rs. rewrite E in Rs. unfold strip in Rs. rewrite filter_app in Rs. cbn [filter kept] in Rs. exact (SKH2Duty.say_made _ _ _ _ _ Rs). }
  rewrite E in E'. apply app_eq_app in E' as (y & [[A B]|[A B]]).
  - subst a. rewrite conn_app, at2_app in L. lia.
  - subst t0. rewrite makes_app, length_app in Lk. lia.
Qed.

(** ** The request that a response is for *)
Definition Stands (b : bool) (t : list rev2) (p j : nat) (t0 : list rev2) : Prop := Begun2 j (conn t0) \/ Soon_enough (if b then conn t0 else conn t) p j.
Definition PRight (b : bool) (t : list rev2) p k n : Prop := exists t0, Made t k (Some n) t0 /\ Stands b t p n t0.
Definition PAstray (b : bool) (t : list rev2) : Prop := exists p n k, Takes t p n /\ Octet t p k /\ ~ PRight b t p k n.
Lemma stands_dec (b : bool) t p j t0 : Stands b t p j t0 \/ ~ Stands b t p j t0.
Proof. unfold Stands. destruct (begun_dec j (conn t0)); [tauto|]. destruct (soon_dec (if b then conn t0 else conn t) p j); tauto. Qed.
Lemma pright_dec (b : bool) t s p k n : PRun t s -> Octet t p k -> PRight b t p k n \/ ~ PRight b t p k n.
Proof.
  intros R O. destruct (p_made _ _ _ _ R O) as (src & t0 & M). assert (Q : forall t1, Made t k (Some n) t1 -> src = Some n /\ t0 = t1) by (intros t1 M1; exact (made_one _ _ _ _ _ _ M M1)).
  destruct (stands_dec b t p n t0) as [B|B]; [|right; intros (t1 & M1 & B1); now destruct (Q _ M1) as [_ <-]].
  destruct src as [j|]; [destruct (Nat.eq_dec j n) as [->|N]; [left; now exists t0|]|]; right; intros (t1 & M1 & _); destruct (Q _ M1) as [E _]; [injection E as E; auto|discriminate E].
Qed.
(** The earlier reading asks for more. *)
Theorem strict_late t p k n : PRight true t p k n -> PRight false t p k n.
Proof. intros (t0 & M & [B|(i & a & z & P & L)]); exists t0; (split; [exact M|]); [now left|right]. exists i, a, z. split; [|exact L]. destruct M as (t3 & -> & _). rewrite conn_app. now apply promise_stays. Qed.
Corollary astray_late t : PAstray false t -> PAstray true t.
Proof. intros (p & n & k & T & O & N). exists p, n, k. split; [exact T|]. split; [exact O|]. intros H. exact (N (strict_late _ _ _ _ H)). Qed.

(** ** The facts and the deeds *)
Local Abbreviation lineP := (line2f + unit)%type.
(** A promised request is one message: no content and no trailers
    (§8.4.1). *)
Inductive PWire (c : list iev) : @fact nat lineP -> Prop :=
| W_old f : Re inl (wire_facts c) f -> PWire c f
| W_promise a z i q : promise_at c a z i q -> PWire c (Says (Claim (Some q) (inr tt) a z Whole true)).
Inductive PDeed (c : list iev) : deed lineP -> Prop :=
| D_old d : wire_deeds c d -> PDeed c (up_deed (X := unit) d)
| D_put a z i q : promise_at c a z i q -> PDeed c (Put (inr tt) a z Over)
| D_ask a z i q : promise_at c a z i q -> PDeed c (Asked (inr tt, a) q).
Lemma wire_in_ c f : wire_facts c f -> match f with Says _ | Exits _ _ => True | _ => False end.
Proof. intros H. inversion H; subst; try exact I; match goal with Q : no_made _ _ |- _ => destruct Q | Q : no_unmade _ |- _ => destruct Q end. Qed.
Lemma wire_plain_ c d : wire_deeds c d -> plain d.
Proof. intros H. inversion H; subst; try exact I; match goal with Q : no_made _ _ |- _ => destruct Q | Q : no_unmade _ |- _ => destruct Q end. Qed.
Lemma pwire_in c f : PWire c f -> match f with Says _ | Exits _ _ => True | _ => False end.
Proof. intros [g H|a z i q _]; [|exact I]. destruct H as [d H|m q H|m r H|m H|m H|m b H]; exact I || exact (wire_in_ _ _ H). Qed.
Lemma pdeed_plain c d : PDeed c d -> plain d.
Proof. intros [e H| |]; try exact I. pose proof (wire_plain_ _ _ H) as Q. destruct e; exact Q. Qed.
Lemma pdeed_got c l a z v : PDeed c (Got l a z v) -> exists l0, l = inl l0 /\ wire_deeds c (Got l0 a z v).
Proof. intros H. inversion H as [d D Q| |]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. eauto. Qed.
Lemma pdeed_put c l a z e : PDeed c (Put (inl l) a z e) -> wire_deeds c (Put l a z e).
Proof. intros H. inversion H as [d D Q| |]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. exact D. Qed.
Lemma pdeed_then c r m x : PDeed c (Then_ r m x) -> exists m0, m = (inl (fst m0), snd m0) /\ wire_deeds c (Then_ r m0 x).
Proof. intros H. inversion H as [d D Q| |]; subst. destruct d; try discriminate Q. injection Q as <- <- <-. eauto. Qed.
Theorem pdeed_message c : D_message (PDeed c) <-> D_message (wire_deeds c).
Proof.
  split.
  - intros D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply pdeed_got in G as (l0 & -> & G); apply pdeed_put in O.
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + exact (DM_long _ _ _ _ _ _ O G M).
    + exact (DM_cut _ _ _ _ _ O G M).
  - intros D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply D_old in O, G; cbn in O, G.
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + exact (DM_long _ _ _ _ _ _ O G M).
    + exact (DM_cut _ _ _ _ _ O G M).
Qed.
Theorem pdeed_desync c : Desync (PDeed c) <-> Desync (wire_deeds c).
Proof.
  rewrite (wire_only _ (pdeed_plain c)), (wire_only _ (wire_plain_ c)), pdeed_message. enough (Q : D_state (PDeed c) <-> D_state (wire_deeds c)) by tauto. split.
  - intros (m & x & y & A & B & N). apply pdeed_then in A as ([l a] & -> & A). apply pdeed_then in B as ([l' a'] & Q & B). cbn in Q. injection Q as <- <-. now exists (l, a), x, y.
  - intros (m & x & y & A & B & N). exists (inl (fst m), snd m), x, y. split; [exact (D_old _ _ A)|]. split; [exact (D_old _ _ B)|exact N].
Qed.
Lemma lefts (a b : line2f) : @inl line2f unit a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Theorem pwire_core t : Core (PWire (conn t)) <-> ~ Desync (PDeed (conn t)).
Proof.
  rewrite pdeed_desync. rewrite <- (wire_core t), <- (re_core (@inl line2f unit) lefts). split; [exact (core_less _ _ (W_old _))|]. intros C. constructor.
  - intros c d A B M. inversion A as [f FA Ef|a z i q PA Ec]; subst; inversion B as [f' FB Ef'|a' z' i' q' PB Ed]; subst.
    + exact (k_line _ C _ _ FA FB M).
    + apply re_says_ in FA as (c0 & -> & _). destruct M as [M _]. discriminate M.
    + apply re_says_ in FB as (c0 & -> & _). destruct M as [M _]. discriminate M.
    + destruct M as [_ M]. cbn in M. destruct (prows_one _ _ _ _ _ _ _ _ _ _ PA PB M) as (-> & -> & -> & ->). split; [cbn; congruence|]. repeat split; cbn; auto; discriminate.
  - intros m q c d x y A. destruct (pwire_in _ _ A).
  - intros m q r A. destruct (pwire_in _ _ A).
  - intros m c A. destruct (pwire_in _ _ A).
  - assert (X : forall m b, PWire (conn t) (Exits m b) -> Re inl (wire_facts (conn t)) (Exits m b)) by (intros m0 b0 J; now inversion J). intros m b b' A B. exact (k_out _ C _ _ _ (X _ _ A) (X _ _ B)).
Qed.

(** Octet [p] is of a response made for the request that is at [q]. *)
Definition PMade_for (b : bool) (t : list rev2) (_ : unit) (p : nat) (q : lineP * nat) : Prop := exists j k t0, Octet t p k /\ Made t k (Some j) t0 /\
  (Begun2 j (conn t0) /\ (exists m, In m (asked2 (conn t) j) /\ q = (inl (j, true), m_a m)) \/ exists i a z, promise_at (if b then conn t0 else conn t) a z i j /\ z <= p /\ q = (inr tt, a)).
Definition PMade_none (b : bool) (t : list rev2) (_ : unit) (p : nat) : Prop := exists k src t0, Octet t p k /\ Made t k src t0 /\ forall j, src = Some j -> ~ Stands b t p j t0.
Definition PTook (c : list iev) := Took_up (X := unit) (Took2 c).
Definition PUnsent (c : list iev) := Unsent_up (X := unit) (Unsent2 c).
Definition PFacts (b : bool) (t : list rev2) := Spot_facts (PWire (conn t)) (fun _ : unit => Takes t) (PMade_for b t) (PMade_none b t) (PTook (conn t)) (PUnsent (conn t)).
Definition PDesync (b : bool) (t : list rev2) : Prop := Spot_desync (PDeed (conn t)) (fun _ : unit => Takes t) (PMade_for b t) (PMade_none b t) (PTook (conn t)) (PUnsent (conn t)).
Lemma promise_in (b : bool) t k j t0 a z i q : Made t k (Some j) t0 -> promise_at (if b then conn t0 else conn t) a z i q -> promise_at (conn t) a z i q.
Proof. intros (t3 & -> & _) P. destruct b; [rewrite conn_app; now apply promise_stays|exact P]. Qed.
Lemma prequest (b : bool) t x p q : PMade_for b t x p q -> exists j, PDeed (conn t) (Asked q j) /\ (forall n, PDeed (conn t) (Asked q n) -> n = j) /\
  (exists d, PWire (conn t) (Says d) /\ c_at d = q /\ Some_unit d /\ c_who d = Some j) /\ forall d n, PWire (conn t) (Says d) -> c_at d = q -> c_who d = Some n -> n = j.
Proof.
  intros (j & k & t0 & O & M & [(B & m & I & ->)|(i & a & z & P & _ & ->)]); exists j.
  - destruct (request_there t tt p ((j, true), m_a m)) as (j' & A & One & (d & D & At & Su & Wh) & Al); [now exists j, k, t0, m|]. assert (j' = j) as -> by (inversion A; reflexivity).
    split; [exact (D_old _ _ A)|]. split; [|split].
    + intros n H. inversion H as [e E Q| |]; subst. destruct e; try discriminate Q. destruct m0 as [l b0] || destruct q as [l b0]. cbn in Q. injection Q as -> -> ->. exact (One _ E).
    + exists (re_claim inl d). split; [exact (W_old _ _ (R_says inl _ _ D))|]. split; [rewrite re_spot, At; reflexivity|]. split; [exact Su|exact Wh].
    + intros e n H Q W. inversion H as [f F E|a z i q P E]; subst; [|discriminate Q]. apply re_says_ in F as (d0 & -> & F). rewrite re_spot in Q. refine (Al _ _ F _ W). destruct (c_at d0). cbn in Q. now injection Q as -> ->.
  - pose proof (promise_in _ _ _ _ _ _ _ _ _ M P) as P'. pose proof (promise_past _ _ _ _ _ P') as L. assert (One : forall z' i' n, promise_at (conn t) a z' i' n -> n = j).
    { intros z' i' n P1. pose proof (promise_past _ _ _ _ _ P1). destruct (prows_one _ _ _ _ _ _ _ _ _ _ P1 P') as (_ & _ & _ & E); [lia|exact E]. }
    split; [exact (D_ask _ _ _ _ _ P')|]. split; [|split].
    + intros n H. inversion H as [e E Q| |a' z' i' q' P1]; subst; [destruct e; discriminate Q|exact (One _ _ _ P1)].
    + exists (Claim (Some j) (inr tt) a z Whole true). split; [exact (W_promise _ _ _ _ _ P')|]. split; [reflexivity|]. split; [unfold Some_unit; cbn; lia|reflexivity].
    + intros e n H Q W. inversion H as [f F E|a' z' i' q' P1 E]; subst; [apply re_says_ in F as (d0 & -> & _); discriminate Q|]. cbn in Q, W. injection Q as ->. injection W as ->. exact (One _ _ _ P1).
Qed.

Section Verdict.
Variables (b : bool) (t : list rev2) (s : ist).
Hypothesis R : PRun t s.
Local Abbreviation c := (conn t).
Lemma pcause p k : Octet t p k -> (exists j q, PMade_for b t tt p q /\ PDeed c (Asked q j) /\ PRight b t p k j) \/ PMade_none b t tt p.
Proof.
  intros O. destruct (p_made _ _ _ _ R O) as (src & t0 & M). destruct src as [j|]; [|right; exists k, None, t0; split; [exact O|]; split; [exact M|discriminate]].
  destruct (stands_dec b t p j t0) as [B|B]; [left|right; exists k, (Some j), t0; split; [exact O|]; split; [exact M|]; now intros j' [= <-]]. exists j. pose proof B as B0. destruct B as [B|(i & a & z & P & L)].
  - assert (B' : Begun2 j c) by (destruct M as (t3 & -> & _); rewrite conn_app; now apply begun_stays). destruct B' as (m & I). exists (inl (j, true), m_a m). split; [exists j, k, t0; split; [exact O|]; split; [exact M|]; left; eauto|].
    split; [|now exists t0]. refine (D_old _ (Asked ((j, true), m_a m) j) _). apply (G_asked _ _ _ _ j m). now rewrite sent_is.
  - exists (inr tt, a). split; [exists j, k, t0; split; [exact O|]; split; [exact M|]; right; eauto 7|]. split; [exact (D_ask _ _ _ _ _ (promise_in _ _ _ _ _ _ _ _ _ M P))|now exists t0].
Qed.
Theorem pstrays_is : Strays (PDeed c) (fun _ : unit => Takes t) (PMade_for b t) (PMade_none b t) <-> PAstray b t.
Proof.
  split.
  - intros (x & p & n & T & [(k & src & t0 & O & M & Z)|(q & j & F & A & N)]).
    + exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & B1). destruct (made_one _ _ _ _ _ _ M M1) as [E <-]. exact (Z _ E B1).
    + destruct (prequest _ _ _ _ _ F) as (j1 & A1 & One & _). pose proof (One _ A) as Ej. destruct F as (j0 & k & t0 & O & M & H). exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & B1). destruct (made_one _ _ _ _ _ _ M M1) as [E <-]. injection E as ->.
      apply N. rewrite Ej. symmetry. apply One. destruct H as [(_ & m & I & ->)|(i & a & z & P & _ & ->)]; [|exact (D_ask _ _ _ _ _ (promise_in _ _ _ _ _ _ _ _ _ M P))].
      refine (D_old _ (Asked ((n, true), m_a m) n) _). apply (G_asked _ _ _ _ n m). now rewrite sent_is.
  - intros (p & n & k & T & O & N). exists tt, p, n. split; [exact T|]. destruct (pcause _ _ O) as [(j & q & F & A & Rj)|F]; [right; exists q, j; repeat split; auto; now intros ->|now left].
Qed.
Lemma ptwo_off p k n n' : Octet t p k -> Takes t p n -> Takes t p n' -> n <> n' -> PAstray b t.
Proof.
  intros O T T' N. destruct (pright_dec b _ _ _ _ n R O) as [Y|Y]; [exists p, n', k|exists p, n, k]; (split; [assumption|]; split; [exact O|]); [|exact Y]. intros (t1 & M1 & _). destruct Y as (t0 & M & _). destruct (made_one _ _ _ _ _ _ M M1) as [E _]. now injection E.
Qed.
Lemma ptook_one l p n n' : PTook c l p n -> PTook c l p n' -> n = n'.
Proof. apply took_up_one. exact (took2_one c). Qed.
(** Of every execution there is, whatever the two ends do. *)
Theorem push_exact : Core (PFacts b t) <-> ~ PDesync b t.
Proof.
  apply spots_core; [exact (pwire_in c)|exact (pdeed_plain c)|exact (pwire_core t)|exact (prequest b t)|exact ptook_one|].
  intros Nu x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. apply pstrays_is.
  assert (Nu' : ~ D_unsourced (Took2 c) (Unsent2 c)) by (intros (l & p0 & n0 & A & B); apply Nu; now exists (inl l), p0, n0). destruct (p_put _ _ _ _ R Nu' T) as (k & O). exact (ptwo_off _ _ _ _ O T T' N).
Qed.
Theorem push_desync : PDesync b t <-> Desync_u (wire_deeds c) (Took2 c) (Unsent2 c) \/ PAstray b t.
Proof.
  unfold PDesync. rewrite (spots_desync _ _ _ _ (pdeed_plain c)), pstrays_is, !desync_u_is, pdeed_desync. enough (Q : D_unsourced (PTook c) (PUnsent c) <-> D_unsourced (Took2 c) (Unsent2 c)) by tauto.
  split; [intros ([l|l] & p & n & A & B); [now exists l, p, n|destruct A]|intros (l & p & n & A & B); now exists (inl l), p, n].
Qed.
Theorem push_sound : (forall who, Consistent who c) -> (PDesync b t <-> PAstray b t).
Proof. intros C. rewrite push_desync. pose proof (same_quiet t C). tauto. Qed.
End Verdict.

(** ** What is as it was *)
(** Nothing is promised: the verdict of SD 2.2, in both readings. *)
Theorem old_exact (b : bool) t s : RRun t s -> (forall q, ~ Promised q (conn t)) -> (PDesync b t <-> Desync_plus t).
Proof.
  intros R N. rewrite (push_desync b _ _ (prun_wide _ _ R)), (desync_is _ _ R). enough (Q : PAstray b t <-> Astray t) by tauto.
  assert (Rq : forall p k n, PRight b t p k n <-> Right t k n); [|unfold PAstray, Astray; split; intros (p & n & k & T & O & X); exists p, n, k; (split; [exact T|]; split; [exact O|]); intros Y; exact (X (proj2 (Rq p _ _) Y)) || exact (X (proj1 (Rq p _ _) Y))].
  intros p k n. split; intros (t0 & M & B); exists t0; (split; [exact M|]); [|now left]. destruct B as [B|(i & a & z & P & _)]; [exact B|]. destruct (N n). apply (promise_in _ _ _ _ _ _ _ _ _ M) in P. apply promise_is in P. now exists i.
Qed.

Definition PConf21 v r pol limit (rt : list rev2) : Prop := (exists s, PRun rt s) /\ PConf v r pol limit (conn rt).
Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PC := (PConf21 v r pol limit).
Lemma pc_co rt : PC rt -> forall who, Consistent who (conn rt).
Proof. intros (_ & C). exact (pconf_consistent _ _ _ _ _ C). Qed.
Theorem push_verdict (b : bool) rt : PC rt -> (PDesync b rt <-> PAstray b rt).
Proof. intros C. pose proof (pc_co _ C) as Co. destruct C as ((s & R) & _). exact (push_sound b _ _ R Co). Qed.
Lemma promised_at i q c : PConf v r pol limit c -> Promised_on i q c -> exists a z, promise_at c a z i q.
Proof.
  intros C (txt & fs & I). destruct (pconf_behaves _ _ _ _ _ C Server) as (l & B). apply in_split in I as (c1 & c2 & ->). pose proof B as B'. apply pbehaves_at in B' as (l0 & l1 & _ & D). cbn [PDid] in D. rewrite is_end_same in D. destruct D as (k & p & _ & _ & N).
  exists (0 + len (octets (isaid Server c1))). eexists. apply prows_in. exists (isaid Server c1), txt, fs, (isaid Server c2). split; [|split; [exact N|split; reflexivity]].
  change (ISay Server txt (Some (i, Promise_ q fs)) :: c2) with ([ISay Server txt (Some (i, Promise_ q fs))] ++ c2). rewrite !isaid_app. cbn. rewrite ?app_nil_r. reflexivity.
Qed.
Lemma pconf_conn a b : PConf v r pol limit (conn (a ++ b)) -> PConf v r pol limit (conn a).
Proof. rewrite conn_app. apply pconf_front. Qed.
Lemma pc_front a b : PC (a ++ b) -> PC a.
Proof. intros ((s & R) & C). split; [exact (prun_front _ _ _ R)|exact (pconf_conn _ _ C)]. Qed.

(** An execution of the old kind, on a connection with pushes. *)
Theorem old_kept (b : bool) rt s : RRun rt s -> PConf v r pol limit (conn rt) -> (PDesync b rt <-> Desync_plus rt).
Proof.
  intros R C. rewrite (push_desync b _ _ (prun_wide _ _ R)), (desync_is _ _ R). enough (Q : PAstray b rt <-> Astray rt) by tauto.
  assert (Ta : forall t s, RRun t s -> forall p n, Takes t p n -> Begun2 n (conn t)).
  { clear. induction 1 as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p' n' R IH Lv H B]; intros p n T; [destruct T|..]; apply in_app_or in T as [T|[T|[]]]; try discriminate T; rewrite conn_app; apply begun_stays; eauto. injection T as -> ->. exact B. }
  split; intros (p & n & k & T & O & N); exists p, n, k; (split; [exact T|]; split; [exact O|]); intros (t0 & M & B); apply N; exists t0; (split; [exact M|]); [now left|].
  destruct B as [B|(i & a & z & P & _)]; [exact B|]. apply (promise_in _ _ _ _ _ _ _ _ _ M) in P. apply promise_is in P. destruct (proj1 (promise_apart _ _ _ _ _ n C (ex_intro _ i P)) (Ta _ _ R _ _ T)).
Qed.

(** *** Where the frozen extraction ends *)
Theorem no_old_take rt s p q : RRun rt s -> PConf v r pol limit (conn rt) -> Promised q (conn rt) -> ~ Takes rt p q.
Proof.
  intros R C P. pose proof (proj1 (promise_apart _ _ _ _ _ _ C P)) as N. clear C P. revert N. induction R as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p' n' R IH Lv H B]; intros N T; [destruct T|..]; rewrite conn_app in N;
    (assert (N' : ~ Begun2 q (conn t)) by (intros B0; apply N; now apply begun_stays)); apply in_app_or in T as [T|[T|[]]]; try discriminate T; try exact (IH N' T). injection T as -> ->. exact (N' B).
Qed.
Theorem no_old_ground t0 t3 q : PConf v r pol limit (conn (t0 ++ RMake (Some q) :: t3)) -> Promised q (conn (t0 ++ RMake (Some q) :: t3)) -> ~ Grounded2 (t0 ++ RMake (Some q) :: t3).
Proof.
  intros C P G. apply (G t0 q t3 eq_refl). pose proof (proj2 (promise_apart _ _ _ _ _ _ C P)) as Z. rewrite conn_app in Z. destruct (had2 (conn t0) q) as [|m l] eqn:E; [reflexivity|]. exfalso.
  refine (proj1 (promise_apart _ _ _ _ _ _ C P) _). rewrite conn_app. apply begun_stays. pose proof (pconf_consistent _ _ _ _ _ C Server) as Co. destruct C as ((s & R) & _). rewrite conn_app in R, Co. refine (had_begun _ _ s q R Co _). now rewrite E.
Qed.
(** A response on the promised stream [q], made for [q]: whatever request
    of its own the client uses it for, SD 2.2 has a desync. *)
Theorem old_wrong rt s p n k q : RRun rt s -> PConf v r pol limit (conn rt) -> Promised q (conn rt) -> Own_source rt -> Takes rt p n -> Spoken rt p k q -> Desync_plus rt.
Proof.
  intros R C P O T S. apply (desync_is _ _ R). right. exists p, n, k. split; [exact T|]. split; [now exists q|]. intros (t0 & M & _). pose proof (O _ _ _ _ _ S M) as E. injection E as <-. exact (no_old_take _ _ _ _ R C P T).
Qed.

(** ** The guarantee *)
(** At the time a response is made for [j], the server has read something
    of the client's request [j], or has promised [j]. *)
Definition Founded (t : list rev2) : Prop := forall t0 j t3, t = t0 ++ RMake (Some j) :: t3 -> had2 (conn t0) j <> [] \/ Promised j (conn t0).
Lemma grounded_founded t : Grounded2 t -> Founded t.
Proof. intros G t0 j t3 E. left. exact (G _ _ _ E). Qed.
Lemma founded_stands rt k j t0 p : PC rt -> Made rt k (Some j) t0 -> Octet rt p k -> had2 (conn t0) j <> [] \/ Promised j (conn t0) -> Stands true rt p j t0.
Proof.
  intros C M O H. pose proof (pc_co _ C Server) as Co. destruct C as ((s & R) & C). pose proof (made_before _ _ _ _ _ _ R O M) as L. destruct M as (t3 & E & _). destruct H as [H|(i & H)].
  - left. rewrite E, conn_app in Co. pose proof (prun_i _ _ R) as Ri. rewrite E, conn_app in Ri. exact (had_begun _ _ _ _ Ri Co H).
  - right. rewrite E in C. destruct (promised_at _ _ _ (pconf_conn _ _ C) H) as (a & z & P). exists i, a, z. split; [exact P|]. pose proof (promise_past _ _ _ _ _ P). lia.
Qed.
Theorem push_right rt : PC rt -> By_filing rt -> Own_source rt -> Founded rt -> ~ PAstray true rt.
Proof.
  intros C F O G (p & n & k & T & (i & S) & N). pose proof (pc_co _ C Client) as Co. pose proof C as ((s & R) & _). pose proof (p_filed _ _ _ _ _ _ R Co S (F _ _ T)) as ->.
  destruct (p_made _ _ _ _ R (ex_intro _ i S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->. apply N. exists t0. split; [exact M|]. refine (founded_stands _ _ _ _ _ C M (ex_intro _ i S) _). destruct M as (t3 & E & _). exact (G _ _ _ E).
Qed.

(** *** Beginnings *)
Definition PSafe (b : bool) (t : list rev2) : Prop := ~ PDesync b t /\ ~ FSJoinState.Open_end (TRSides.side2 t).
Lemma pastray_front (b : bool) x y s : PRun (x ++ y) s -> PAstray b x -> PAstray b (x ++ y).
Proof.
  intros R (p & n & k & T & O & N). destruct (prun_front _ _ _ R) as (s0 & R0). exists p, n, k. split; [apply in_or_app; now left|]. split; [destruct O as (i & S); exists i; now apply spoken_stays|]. intros (t0 & M & B). apply N.
  destruct (p_made _ _ _ _ R0 O) as (src & t0' & M0). destruct (made_one _ _ _ _ _ _ M (made_stays _ y _ _ _ M0)) as [E1 E2]. subst t0'. exists t0. split; [rewrite E1; exact M0|]. destruct B as [B|(i & a & z & P & L)]; [now left|right].
  exists i, a, z. split; [|exact L]. destruct b; [exact P|]. rewrite conn_app in P. apply promise_new_at in P as [P|P]; [exact P|]. destruct O as (i' & S). apply spoken_past in S. lia.
Qed.
Theorem pviol_stays (b : bool) x y : PC (x ++ y) -> PDesync b x -> PDesync b (x ++ y).
Proof. intros C X. apply (push_verdict b _ C). apply (push_verdict b _ (pc_front _ _ C)) in X. destruct C as ((s & R) & _). exact (pastray_front _ _ _ _ R X). Qed.
Theorem pprefix_safe (b : bool) rt : PC rt -> ~ PAstray b rt -> forall x y, rt = x ++ y -> PSafe b x.
Proof.
  intros C N x y ->. pose proof (pc_front _ _ C) as Cx. split; [|exact (FSJoinState.same_closed2 _ (pc_co _ Cx))]. intros D. apply (push_verdict b _ Cx) in D. destruct C as ((s & R) & _). exact (N (pastray_front _ _ _ _ R D)).
Qed.
Theorem push_safe rt : PC rt -> By_filing rt -> Own_source rt -> Founded rt -> forall b x y, rt = x ++ y -> PSafe b x.
Proof. intros C F O G b. apply (pprefix_safe b _ C). intros A. apply (push_right _ C F O G). destruct b; [exact A|exact (astray_late _ A)]. Qed.

(** *** Where the desync is *)
(** A used octet of a response that was made for its request before that
    request was there. *)
Definition PEarly (b : bool) (t : list rev2) : Prop := exists p n k t0, Takes t p n /\ Octet t p k /\ Made t k (Some n) t0 /\ ~ Stands b t p n t0.
Theorem push_exactly (b : bool) rt : PC rt -> By_filing rt -> Own_source rt -> (PDesync b rt <-> PEarly b rt).
Proof.
  intros C F O. rewrite (push_verdict b _ C). pose proof (pc_co _ C Client) as Co. destruct C as ((s & R) & _). split.
  - intros (p & n & k & T & (i & S) & N). pose proof (p_filed _ _ _ _ _ _ R Co S (F _ _ T)) as ->. destruct (p_made _ _ _ _ R (ex_intro _ i S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->.
    exists p, i, k, t0. split; [exact T|]. split; [now exists i|]. split; [exact M|]. intros B. apply N. now exists t0.
  - intros (p & n & k & t0 & T & Ok & M & B). exists p, n, k. split; [exact T|]. split; [exact Ok|]. intros (t1 & M1 & B1). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (B B1).
Qed.
(** An octet of a response on a promised stream comes after the promise:
    of the protocol alone. *)
Theorem pushed_stands rt p k q t0 : PC rt -> Promised q (conn rt) -> Spoken rt p k q -> Stands false rt p q t0.
Proof.
  intros (_ & C) P (a & txt & x & b & kd & E & K & L). right. rewrite E, conn_app in C. change (conn (RSay k (ISay Server txt x) :: b)) with (ISay Server txt x :: conn b) in C.
  destruct (said_standing _ _ _ _ _ _ _ _ _ _ C K) as [H|(i & H)].
  - exfalso. rewrite E, conn_app in P. change (conn (RSay k (ISay Server txt x) :: b)) with (ISay Server txt x :: conn b) in P. apply (proj1 (promise_apart _ _ _ _ _ _ C P)). apply begun_stays.
    pose proof (pconf_consistent _ _ _ _ _ C Server) as Co. destruct C as ((s & R) & _). exact (had_begun _ _ _ _ R Co H).
  - destruct (promised_at _ _ _ (pconf_front _ _ _ _ _ _ C) H) as (a0 & z & P0). exists i, a0, z. rewrite E, conn_app. split; [now apply promise_stays|]. pose proof (promise_past _ _ _ _ _ P0). lia.
Qed.
(** So in the later reading it is right, whenever it was made. *)
Theorem pushed_right rt p k q : PC rt -> Own_source rt -> Promised q (conn rt) -> Spoken rt p k q -> PRight false rt p k q.
Proof.
  intros C O P S. pose proof C as ((s & R) & _). destruct (p_made _ _ _ _ R (ex_intro _ q S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->. exists t0. split; [exact M|exact (pushed_stands _ _ _ _ _ C P S)].
Qed.
Theorem late_exactly rt : PC rt -> By_filing rt -> Own_source rt -> (PDesync false rt <-> exists p n k t0, Takes rt p n /\ Octet rt p k /\ Made rt k (Some n) t0 /\ ~ Promised n (conn rt) /\ ~ Begun2 n (conn t0)).
Proof.
  intros C F O. rewrite (push_exactly false _ C F O). split; intros (p & n & k & t0 & T & Ok & M & H); exists p, n, k, t0; (split; [exact T|]; split; [exact Ok|]; split; [exact M|]).
  - split; [|intros B; apply H; now left]. intros P. apply H. destruct Ok as (i & S). pose proof (O _ _ _ _ _ S M) as E. injection E as <-. exact (pushed_stands _ _ _ _ _ C P S).
  - destruct H as [H1 H2]. intros [B|(i & a & z & P & _)]; [exact (H2 B)|]. apply H1. apply promise_is in P. now exists i.
Qed.
(** In the later reading, then, the time matters for the client's own
    requests alone. *)
Definition Founded_late (t : list rev2) : Prop := forall t0 j t3, t = t0 ++ RMake (Some j) :: t3 -> had2 (conn t0) j <> [] \/ Promised j (conn t).
Theorem late_right rt : PC rt -> By_filing rt -> Own_source rt -> Founded_late rt -> ~ PAstray false rt.
Proof.
  intros C F O G A. apply (push_verdict false _ C) in A. apply (late_exactly _ C F O) in A as (p & n & k & t0 & _ & _ & (t3 & E & _) & Np & Nb). destruct (G _ _ _ E) as [H|H]; [|exact (Np H)]. apply Nb.
  pose proof (pc_co _ C Server) as Cs. destruct C as ((s & R) & _). pose proof (prun_i _ _ R) as Ri. rewrite E, conn_app in Ri, Cs. exact (had_begun _ _ _ _ Ri Cs H).
Qed.
Theorem late_safe rt : PC rt -> By_filing rt -> Own_source rt -> Founded_late rt -> forall x y, rt = x ++ y -> PSafe false x.
Proof. intros C F O G. exact (pprefix_safe false _ C (late_right _ C F O G)). Qed.
(** The first frame of a response follows its making with nothing read in
    between: for the later reading that is enough. *)
Theorem prompt_push rt : PC rt -> By_filing rt -> Own_source rt -> SKH2Duty.Prompt rt -> ~ PAstray false rt.
Proof.
  intros C F O P A. apply (push_verdict false _ C) in A. apply (late_exactly _ C F O) in A as (p & n & k & t0 & T & (i & S) & M & Np & Nb). pose proof (O _ _ _ _ _ S M) as Q. injection Q as <-.
  pose proof (pc_co _ C) as Co. pose proof C as ((s & R) & C'). pose proof M as (t3 & E & L). destruct S as (a & txt & x & b & kd & Ea & K & La).
  assert (Is : In (RSay k (ISay Server txt x)) t3).
  { pose proof (strip_run _ _ R) as Rs. assert (Es : strip rt = strip t0 ++ RMake (Some n) :: strip t3) by (rewrite E; unfold strip; now rewrite filter_app). assert (I : In (RSay k (ISay Server txt x)) (strip t3)).
    { refine (SKH2Duty.said_late _ _ _ _ _ _ _ Rs Es _ _); [now rewrite strip_makes|]. rewrite Ea. unfold strip. apply filter_In. split; [apply in_or_app; right; now left|reflexivity]. } apply filter_In in I. exact (proj1 I). }
  pose proof (P _ _ _ E) as Sn. rewrite L in Sn. destruct (SKH2Duty.soon_ok _ _ _ Sn Is) as (t1 & txt' & x' & t2 & E3 & Nt & Z).
  assert (E' : rt = (t0 ++ RMake (Some n) :: t1) ++ RSay k (ISay Server txt' x') :: t2) by (rewrite E, E3, <- app_assoc; reflexivity).
  assert (Cr : carries2 (ISay Server txt' x') = true). { refine (proj1 (said_in_run (strip rt) _ k _ (strip_run _ _ R) _)). unfold strip. apply filter_In. split; [rewrite E'; apply in_or_app; right; now left|reflexivity]. }
  cbn in Cr. destruct (kind_of x') as [[i' kd']|] eqn:K'; [|discriminate Cr].
  assert (Sp : Spoken rt (at2 (conn (t0 ++ RMake (Some n) :: t1))) k i').
  { exists (t0 ++ RMake (Some n) :: t1), txt', x', t2, kd'. split; [exact E'|]. split; [exact K'|]. destruct txt'; [now destruct Nt|]. cbn [List.length]. lia. }
  pose proof (O _ _ _ _ _ Sp M) as Q. injection Q as <-. rewrite E', conn_app in C'. change (conn (RSay k (ISay Server txt' x') :: t2)) with (ISay Server txt' x' :: conn t2) in C'.
  destruct (said_standing _ _ _ _ _ _ _ _ _ _ C' K') as [H|H]; [|apply Np; rewrite E', conn_app; now apply promised_more].
  rewrite conn_app in H. change (conn (RMake (Some n) :: t1)) with (conn t1) in H. rewrite (SKH2Duty.had_same _ _ _ Z) in H. apply Nb.
  pose proof (prun_i _ _ R) as Ri. pose proof (Co Server) as Cs. rewrite E, conn_app in Ri, Cs. exact (had_begun _ _ _ _ Ri Cs H).
Qed.

(** ** The client *)
(** What is not used, refused or not, is no desync. *)
Theorem idle_safe rt : PC rt -> (forall p n, ~ Takes rt p n) -> forall b x y, rt = x ++ y -> PSafe b x.
Proof. intros C N b. apply (pprefix_safe b _ C). intros (p & n & _ & T & _). exact (N _ _ T). Qed.
(** What the client has of a pushed response it has after the promise, so
    [PRun] leaves no use of it out. *)
Theorem held_told c q p : PConf v r pol limit c -> Promised q c -> Held (took2 c false) false q p -> Told q c.
Proof.
  intros C P (m & a & z & I & J & _). destruct (mess_kind _ _ _ I _ _ J) as (im & f & K). apply own_in in K. change (took2 c false) with (frames_of 0 (iread Client c)) in K. apply frame_there in K as (l1 & txt & x & l2 & E & K & _ & _).
  pose proof (pconf_consistent _ _ _ _ _ C Client) as Co. unfold Consistent in Co. assert (Es : isaid Server c = l1 ++ (txt, x) :: l2 ++ skipn (len (iread Client c)) (isaid Server c)).
  { rewrite <- (firstn_skipn (len (iread Client c)) (isaid Server c)) at 1. change (other Client) with Server in Co. rewrite <- Co, E at 1. now rewrite <- app_assoc. }
  apply said_at in Es as (c1 & c2 & Ec & E1). assert (Pc : Promised q c1).
  { rewrite Ec in C. destruct (said_standing _ _ _ _ _ _ _ _ _ _ C K) as [H|H]; [|exact H]. exfalso. rewrite Ec in P. apply (proj1 (promise_apart _ _ _ _ _ _ C P)). apply begun_stays. pose proof (pconf_consistent _ _ _ _ _ C Server) as Cs. destruct C as ((s & R) & _). exact (had_begun _ _ _ _ R Cs H). }
  destruct Pc as (i & tx & fs & H). assert (H1 : In (tx, Some (i, Promise_ q fs)) (iread Client c)).
  { rewrite E. apply in_or_app. left. rewrite <- E1. apply in_flat_map. exists (ISay Server tx (Some (i, Promise_ q fs))). split; [exact H|]. rewrite is_end_same. now left. }
  apply in_flat_map in H1 as (e & H1 & H2). destruct e as [w ty y|w m0|w m0|w ty y kp|w y|w|w b|w]; try destruct H2. destruct (is_end w Client) eqn:W; [|destruct H2]. destruct H2 as [H2|[]]. injection H2 as -> ->. apply is_end_eq in W as ->. now exists i, tx, fs, kp.
Qed.
(** Used for a request other than that of its stream. *)
Theorem push_cross (b : bool) rt p n k i : PC rt -> Own_source rt -> Takes rt p n -> Spoken rt p k i -> i <> n -> PDesync b rt.
Proof. intros C O T S N. apply (push_verdict b _ C). exists p, n, k. split; [exact T|]. split; [now exists i|]. intros (t0 & M & _). pose proof (O _ _ _ _ _ S M) as Q. injection Q as ->. now apply N. Qed.
End Conform.
