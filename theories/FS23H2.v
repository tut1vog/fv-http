(** * FS-VI-C, FS119 and FS121 (file FS23H2): HTTP/2 in the formal candidate
      of SD 2.3

    The candidate of FS-VI-A ([FSPush23]) names a request by a stream number
    alone, goes by the time when an octet is sent, and asks that no stream
    has both a request of the client and a promise ([FSPush23.Distinct]).
    The one of HTTP/3 ([FSH3Push]) has two kinds of request and goes by the
    time of the use.  Here HTTP/2 is as HTTP/3 is:

    - [HRun]: an execution.  The connection is [HFXH2Free.IRun] as it was.
      A response is made for a [FSH3Push.tx], [TReq i] or [TPush q], and an
      octet is used for one.  Here [TPush q] is the request that a
      PUSH_PROMISE of stream [q] gives;
    - [Ready2]: a request of the client is there, for a response to be of
      it, when it was begun before the response was made, as in SD 2.2.  A
      promised one is there when it was promised before the octet was used;
    - [side2p], [engine2p]: the facts and the deeds.  Request [i] of the
      client has the number [2i], the promised request of stream [q] has
      [2q+1].  So they are two requests, whatever streams the ends use;
    - [fair2p], [exact2p], [lawful2p]: of every execution, with no premise
      on the identities ([g_good] is [True]).  Two promises of one stream, a
      request on a promised stream: all of it is in the domain;
    - [desync2p]: a desync is one that the frames show, or [Astray2]: an
      octet used for a request that its response was not made for, or for
      one that was not there;
    - [stays2p]: it stays.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRGate TRDesync TRUnits TRUnits2 TRFreeTwo TRFreeRun TRSpots TRMade2 TRRelay TRLink TRLinks TRSides FSJoin FSFinal FSH2Local SKH2Push SKH2PushDuty FSPush23.
From FvHttp Require FSJoinState FSH2Use HFHpack HFH2Frames SKH2Duty FSH3Side FSH3Push.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation tx := FSH3Push.tx.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.
Local Abbreviation tx_dec := FSH3Push.tx_dec.

(** ** The execution *)
Inductive hev := HMake (src : option tx) | HSay (k : nat) (e : iev) | HOf (e : iev) | HTake (p : nat) (n : tx).
Definition code2 (x : tx) : nat := match x with FSH3Push.TReq i => 2 * i | FSH3Push.TPush q => 2 * q + 1 end.
Lemma code2_inj x y : code2 x = code2 y -> x = y.
Proof. destruct x, y; cbn [code2]; intros E; f_equal; lia. Qed.
Definition hconn (t : list hev) : list iev := flat_map (fun e => match e with HSay _ e | HOf e => [e] | _ => [] end) t.
Definition hmakes (t : list hev) : list (option tx) := flat_map (fun e => match e with HMake src => [src] | _ => [] end) t.
(** What the client can name: a request it has begun, or a stream of the
    server's.  That it uses an octet for a promise it has not read, or that
    was not made, has to be sayable. *)
Definition Names (c : list iev) (n : tx) : Prop := match n with FSH3Push.TReq i => Begun2 i c | FSH3Push.TPush _ => True end.
Inductive HRun : list hev -> ist -> Prop :=
| HR_here : HRun [] ist0
| HR_make t s src : HRun t s -> i_says s Server = true -> HRun (t ++ [HMake src]) s
| HR_say t s k e s' : HRun t s -> IStep s e s' -> carries2 e = true -> k < len (hmakes t) -> HRun (t ++ [HSay k e]) s'
| HR_of t s e s' : HRun t s -> IStep s e s' -> carries2 e = false -> HRun (t ++ [HOf e]) s'
| HR_take t s p n : HRun t s -> live2 s -> (exists j, Held (took2 (hconn t) false) false j p) -> Names (hconn t) n -> HRun (t ++ [HTake p n]) s.
Lemma hconn_app a b : hconn (a ++ b) = hconn a ++ hconn b. Proof. apply flat_map_app. Qed.
Lemma hmakes_app a b : hmakes (a ++ b) = hmakes a ++ hmakes b. Proof. apply flat_map_app. Qed.
(** Less the uses it is an execution of [TRMade2]. *)
Definition flat1 (e : hev) : list rev2 := match e with HMake src => [RMake (option_map code2 src)] | HSay k e => [RSay k e] | HOf e => [ROf e] | HTake _ _ => [] end.
Definition flat (t : list hev) : list rev2 := flat_map flat1 t.
Lemma flat_app a b : flat (a ++ b) = flat a ++ flat b. Proof. apply flat_map_app. Qed.
Lemma flat_conn t : conn (flat t) = hconn t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite flat_app, conn_app, IH, hconn_app. destruct e; reflexivity. Qed.
Lemma flat_makes t : makes (flat t) = map (option_map code2) (hmakes t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite flat_app, makes_app, IH, hmakes_app, map_app. destruct e; reflexivity. Qed.
Theorem flat_run t s : HRun t s -> RRun (flat t) s.
Proof.
  induction 1 as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH]; [constructor|..]; rewrite flat_app; cbn [flat flat_map flat1 app]; rewrite ?app_nil_r.
  - now constructor.
  - refine (RR_say _ _ _ _ _ IH S C _). now rewrite flat_makes, length_map.
  - exact (RR_of _ _ _ _ IH S C).
  - exact IH.
Qed.
Lemma hrun_i t s : HRun t s -> IRun (hconn t) s.
Proof. intros R. rewrite <- flat_conn. exact (rrun_i _ _ (flat_run _ _ R)). Qed.
Lemma hrun_front a b s : HRun (a ++ b) s -> exists s0, HRun a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  remember ((a ++ b) ++ [e]) as l eqn:El. destruct R as [|t s' src R _|t s' k e' s'' R _ _ _|t s' e' s'' R _ _|t s' p n R _ _ _];
    [destruct (a ++ b); discriminate El|idtac..]; apply app_inj_tail in El as [El _]; subst t; exact (IH _ R).
Qed.

(** ** Octets, responses, uses *)
Definition Octet2 (t : list hev) (p k : nat) : Prop := Octet (flat t) p k.
Definition Made2 (t : list hev) (k : nat) (src : option tx) (t0 : list hev) : Prop := exists b, t = t0 ++ HMake src :: b /\ len (hmakes t0) = k.
Definition Takes2 (t : list hev) (p : nat) (n : tx) : Prop := In (HTake p n) t.
Definition Late2 (t : list hev) (p q : nat) : Prop := exists a e b, t = a ++ e :: b /\ (exists n, e = HTake p n) /\ ~ Given (hconn a) q.
Definition Ready2 (t : list hev) (p : nat) (x : tx) (t0 : list hev) : Prop := match x with
  | FSH3Push.TReq j => Begun2 j (hconn t0) | FSH3Push.TPush q => Given (hconn t) q /\ ~ Late2 t p q end.
Definition Missing2 (t : list hev) (p : nat) (x : tx) (t0 : list hev) : Prop := match x with
  | FSH3Push.TReq j => ~ Begun2 j (hconn t0) | FSH3Push.TPush q => Late2 t p q end.
Definition Right2 (t : list hev) (p k : nat) (n : tx) : Prop := exists t0, Made2 t k (Some n) t0 /\ Ready2 t p n t0.
Definition Astray2 (t : list hev) : Prop := exists p n k, Takes2 t p n /\ Octet2 t p k /\ ~ Right2 t p k n.

Lemma late2_dec t p q : Late2 t p q \/ ~ Late2 t p q.
Proof.
  apply (FSH3Push.split_dec (fun a e => (exists n, e = HTake p n) /\ ~ Given (hconn a) q)). intros a e.
  assert (D : (exists n, e = HTake p n) \/ ~ exists n, e = HTake p n) by (destruct e as [| | |p' n]; try (right; intros (? & E); discriminate E); destruct (Nat.eq_dec p' p) as [->|]; [left; now exists n|right; intros (? & E); injection E; congruence]).
  destruct D, (given_dec (hconn a) q); tauto.
Qed.
Lemma ready2_dec t p x t0 : Ready2 t p x t0 \/ ~ Ready2 t p x t0.
Proof. destruct x as [j|q]; cbn; [apply begun_dec|]. destruct (given_dec (hconn t) q), (late2_dec t p q); tauto. Qed.
Lemma missing2_dec t p x t0 : Missing2 t p x t0 \/ ~ Missing2 t p x t0.
Proof. destruct x as [j|q]; cbn; [destruct (begun_dec j (hconn t0)); tauto|apply late2_dec]. Qed.
Lemma ready2_missing t p x t0 : Ready2 t p x t0 -> ~ Missing2 t p x t0.
Proof. destruct x; cbn; tauto. Qed.
Lemma made2_one t k src t0 src' t0' : Made2 t k src t0 -> Made2 t k src' t0' -> src = src' /\ t0 = t0'.
Proof.
  intros (a & E & L) (b & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]); (destruct x as [|e x]; cbn in B; [rewrite app_nil_r in A; injection B as -> _; auto|injection B as <- _]; exfalso; subst; rewrite hmakes_app, length_app in *; cbn in *; lia).
Qed.
Lemma made2_flat t k src t0 : Made2 t k src t0 -> Made (flat t) k (option_map code2 src) (flat t0).
Proof. intros (b & -> & L). exists (flat b). change (HMake src :: b) with ([HMake src] ++ b). rewrite !flat_app, flat_makes, length_map. auto. Qed.
Lemma flat_split t : forall m1 x m2, flat t = m1 ++ x :: m2 -> exists a e b, t = a ++ e :: b /\ flat a = m1 /\ flat1 e = [x].
Proof.
  induction t as [|e t IH]; intros m1 x m2 E; [destruct m1; discriminate E|]. assert (D : flat1 e = [] \/ exists y, flat1 e = [y]) by (destruct e; cbn; eauto).
  change (flat (e :: t)) with (flat1 e ++ flat t) in E. destruct D as [D|(y & D)]; rewrite D in E; cbn [app] in E.
  - destruct (IH _ _ _ E) as (a & e' & b & -> & L & X). exists (e :: a), e', b. split; [reflexivity|]. split; [|exact X]. change (flat (e :: a)) with (flat1 e ++ flat a). now rewrite D, L.
  - destruct m1 as [|y' m1]; injection E as -> E; [exists [], e, t; auto|]. destruct (IH _ _ _ E) as (a & e' & b & -> & L & X). exists (e :: a), e', b. split; [reflexivity|]. split; [|exact X]. change (flat (e :: a)) with (flat1 e ++ flat a). now rewrite D, L.
Qed.
Lemma made2_back t k r m0 : Made (flat t) k r m0 -> exists src t0, r = option_map code2 src /\ m0 = flat t0 /\ Made2 t k src t0.
Proof.
  intros (m3 & E & L). apply flat_split in E as (a & e & b & -> & <- & X). destruct e as [src|k' e|e|p n]; cbn in X; try discriminate X. injection X as <-. exists src, a. split; [reflexivity|]. split; [reflexivity|]. exists b. split; [reflexivity|]. now rewrite flat_makes, length_map in L.
Qed.
Lemma octet2_one t p k k' : Octet2 t p k -> Octet2 t p k' -> k = k'. Proof. apply octet_one. Qed.
Lemma octet2_made t s p k : HRun t s -> Octet2 t p k -> exists src t0, Made2 t k src t0.
Proof. intros R O. destruct (octet_made _ _ _ _ (flat_run _ _ R) O) as (r & m0 & M). apply made2_back in M as (src & t0 & _ & _ & M). eauto. Qed.
Lemma octet2_more t t' p k : Octet2 t p k -> Octet2 (t ++ t') p k.
Proof. intros (i & O). exists i. rewrite flat_app. now apply spoken_stays. Qed.
Lemma octet2_past t p k : Octet2 t p k -> p < at2 (hconn t).
Proof. intros (i & O). rewrite <- flat_conn. exact (spoken_past _ _ _ _ O). Qed.
Lemma made2_more t t' k src t0 : Made2 t k src t0 -> Made2 (t ++ t') k src t0.
Proof. intros (b & -> & L). exists (b ++ t'). now rewrite <- app_assoc. Qed.
Lemma takes2_at t s p n : HRun t s -> Takes2 t p n -> exists a b, t = a ++ HTake p n :: b /\ (exists j, Held (took2 (hconn a) false) false j p) /\ Names (hconn a) n.
Proof.
  intros R T. apply in_split in T as (a & b & ->). exists a, b. split; [reflexivity|]. change (HTake p n :: b) with ([HTake p n] ++ b) in R. rewrite app_assoc in R. destruct (hrun_front _ _ _ R) as (s0 & R0).
  remember (a ++ [HTake p n]) as l eqn:El. destruct R0; [destruct a; discriminate El|idtac..]; apply app_inj_tail in El as [-> El]; try discriminate El. injection El as -> ->. auto.
Qed.
Lemma held_more c c' j p : Held (took2 c false) false j p -> Held (took2 (c ++ c') false) false j p.
Proof. intros H. exact (proj2 (took2_stays c c' (j, false) p j (conj eq_refl H))). Qed.
Lemma put2 t s p : HRun t s -> ~ D_unsourced (Took2 (hconn t)) (Unsent2 (hconn t)) -> (exists j, Held (took2 (hconn t) false) false j p) -> exists k, Octet2 t p k.
Proof.
  intros R Nu (j & H). destruct (octet_dec (flat t) p) as [O|N]; [exact O|]. destruct Nu. assert (Tk : Took2 (hconn t) (j, false) p j) by (split; [reflexivity|exact H]).
  exists (j, false), p, j. split; [exact Tk|]. split; [exact (took_written2 _ _ _ _ _ (hrun_i _ _ R) Tk)|]. intros i Q. cbn [snd] in Q. rewrite <- flat_conn in Q. destruct (held_spoken _ _ _ _ (flat_run _ _ R) Q) as (k & O). apply N. now exists k, i.
Qed.
Lemma takes2_put t s p n : HRun t s -> ~ D_unsourced (Took2 (hconn t)) (Unsent2 (hconn t)) -> Takes2 t p n -> exists k, Octet2 t p k.
Proof. intros R Nu T. destruct (takes2_at _ _ _ _ R T) as (a & b & E & (j & H) & _). apply (put2 _ _ _ R Nu). exists j. rewrite E, hconn_app. now apply held_more. Qed.

(** ** The facts and the deeds *)
Local Abbreviation lineT := (line2f + nat)%type.
Definition reid (c : @claim nat line2f) : @claim nat lineT := Claim (option_map (fun i => 2 * i) (c_who c)) (inl (c_line c)) (c_from c) (c_to c) (c_ext c) (c_last c).
Definition redo (d : deed line2f) : deed lineT := match d with Asked q n => Asked (inl (fst q), snd q) (2 * n) | Used p n => Used (inl (fst p), snd p) (2 * n) | d => up_deed (X := nat) d end.
Definition promise_claim (q : nat) : @claim nat lineT := Claim (Some (code2 (TPush q))) (inr q) 0 1 TRCommon.Whole true.
Inductive T2 (c : list iev) : @fact nat lineT -> Prop :=
| T2_old d : wire_facts c (Says d) -> T2 c (Says (reid d))
| T2_promise q : Given c q -> T2 c (Says (promise_claim q)).
Inductive A2 (c : list iev) : deed lineT -> Prop :=
| A2_old d : wire_deeds c d -> A2 c (redo d)
| A2_ask q : Given c q -> A2 c (Asked (inr q, 0) (code2 (TPush q))).
Definition Spot2 (c : list iev) (x : tx) (l : lineT * nat) : Prop := match x with
  | FSH3Push.TReq j => exists m, In m (asked2 c j) /\ l = (inl (j, true), m_a m) | FSH3Push.TPush q => l = (inr q, 0) end.
Definition For2 (t : list hev) (_ : unit) (p : nat) (l : lineT * nat) : Prop := exists x k t0, Octet2 t p k /\ Made2 t k (Some x) t0 /\ Ready2 t p x t0 /\ Spot2 (hconn t) x l.
Definition None2 (t : list hev) (_ : unit) (p : nat) : Prop := exists k src t0, Octet2 t p k /\ Made2 t k src t0 /\ forall x, src = Some x -> Missing2 t p x t0.
Definition side2p (t : list hev) : side lineT unit :=
  Side _ _ (T2 (hconn t)) (A2 (hconn t)) (fun _ p n => exists x, Takes2 t p x /\ n = code2 x) (For2 t) (None2 t) (Took_up (X := nat) (Took2 (hconn t))) (Unsent_up (X := nat) (Unsent2 (hconn t))).

Lemma a2_is c l n : A2 c (Asked l n) <-> (exists j m, In m (asked2 c j) /\ l = (inl (j, true), m_a m) /\ n = code2 (TReq j)) \/ exists q, l = (inr q, 0) /\ n = code2 (TPush q) /\ Given c q.
Proof.
  split.
  - intros H. inversion H as [d D E|q G]; subst; [left|right; now exists q]. destruct d as [| | |q m| | | | | |]; try discriminate E. injection E as <- <-. apply asked2_is in D as (m0 & I & ->). now exists m, m0.
  - intros [(j & m & I & -> & ->)|(q & -> & -> & G)]; [|now constructor]. refine (A2_old _ (Asked ((j, true), m_a m) j) _). apply asked2_is. now exists m.
Qed.
Lemma a2_plain c d : A2 c d -> plain d.
Proof. intros [e H|q _]; [|exact I]. pose proof (wire_plain_ _ _ H) as Q. destruct e; exact Q. Qed.
Lemma a2_got c l a z v : A2 c (Got l a z v) -> exists l0, l = inl l0 /\ wire_deeds c (Got l0 a z v).
Proof. intros H. inversion H as [d D Q|]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. eauto. Qed.
Lemma a2_put c l a z e : A2 c (Put l a z e) -> exists l0, l = inl l0 /\ wire_deeds c (Put l0 a z e).
Proof. intros H. inversion H as [d D Q|]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. eauto. Qed.
Lemma a2_then c b m x : A2 c (Then_ b m x) -> exists m0, m = (inl (fst m0), snd m0) /\ wire_deeds c (Then_ b m0 x).
Proof. intros H. inversion H as [d D Q|]; subst. destruct d; try discriminate Q. injection Q as <- <- <-. eauto. Qed.
Theorem a2_desync c : Desync (A2 c) <-> Desync (wire_deeds c).
Proof.
  rewrite (wire_only _ (a2_plain c)), (wire_only _ (wire_plain_ c)). split; intros [D|(m & x & y & A & B & N)]; [left|right|left|right].
  - destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply a2_got in G as (l0 & -> & G); apply a2_put in O as (l1 & E & O); injection E as <-;
      [exact (DM_inside _ _ _ _ _ _ _ _ O G M)|exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2)|exact (DM_short _ _ _ _ _ _ O G M)|exact (DM_long _ _ _ _ _ _ O G M)|exact (DM_cut _ _ _ _ _ O G M)].
  - apply a2_then in A as ([l a] & -> & A). apply a2_then in B as ([l' a'] & Q & B). cbn in Q. injection Q as <- <-. now exists (l, a), x, y.
  - destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply A2_old in O, G; cbn in O, G;
      [exact (DM_inside _ _ _ _ _ _ _ _ O G M)|exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2)|exact (DM_short _ _ _ _ _ _ O G M)|exact (DM_long _ _ _ _ _ _ O G M)|exact (DM_cut _ _ _ _ _ O G M)].
  - exists (inl (fst m), snd m), x, y. split; [exact (A2_old _ _ A)|]. split; [exact (A2_old _ _ B)|exact N].
Qed.
Lemma wire_says c f : wire_facts c f -> exists d, f = Says d.
Proof. intros H. inversion H; subst; eauto; match goal with X : no_made _ _ |- _ => destruct X | X : no_unmade _ |- _ => destruct X end. Qed.
Theorem t2_core c : Core (T2 c) <-> Core (wire_facts c).
Proof.
  assert (Ok : forall d d', Agree (reid d) (reid d') <-> Agree d d').
  { intros [w l a z e b] [w' l' a' z' e' b']. unfold Agree, Within, reid. cbn. split; intros (W & H); (split; [|exact H]).
    - intros x y -> ->. specialize (W _ _ eq_refl eq_refl). lia.
    - intros x y E E'. destruct w as [i|], w' as [j|]; try discriminate. injection E as <-. injection E' as <-. now rewrite (W _ _ eq_refl eq_refl). }
  assert (Me : forall d d', Meet (reid d) (reid d') <-> Meet d d') by (intros d d'; unfold Meet, reid; cbn; split; intros [E M]; (split; [|exact M]); congruence).
  split; intros C; constructor.
  - intros d d' A B M. apply Ok. apply (k_line _ C); [now constructor|now constructor|now apply Me].
  - intros m q d d' x y A. apply wire_says in A as (? & [=]).
  - intros m q r A. apply wire_says in A as (? & [=]).
  - intros m d A. apply wire_says in A as (? & [=]).
  - intros m b b' A. apply wire_says in A as (? & [=]).
  - intros d d' A B M. inversion A as [d0 A0 E|q G E]; subst; inversion B as [d1 B0 E|q' G' E]; subst.
    + apply Ok. apply (k_line _ C _ _ A0 B0). now apply Me.
    + destruct M as [M _]. discriminate M.
    + destruct M as [M _]. discriminate M.
    + destruct M as [M _]. cbn in M. injection M as <-. repeat split; cbn; auto; intros; try congruence; discriminate.
  - intros m q d d' x y A. inversion A.
  - intros m q r A. inversion A.
  - intros m d A. inversion A.
  - intros m b b' A. inversion A.
Qed.

Section One.
Variables (t : list hev) (s : ist).
Hypothesis R : HRun t s.
Local Abbreviation c := (hconn t).
(** Once used, an octet is of a request that is there or of none. *)
Lemma used2_ready p n x t0 : Takes2 t p n -> ~ Missing2 t p x t0 -> Ready2 t p x t0.
Proof.
  intros T N. destruct x as [j|q]; cbn in *; [destruct (begun_dec j (hconn t0)); tauto|]. split; [|exact N]. destruct (takes2_at _ _ _ _ R T) as (a & b & E & _).
  destruct (given_dec (hconn a) q) as [G|G]; [rewrite E, hconn_app; now apply given_more|]. destruct N. exists a, (HTake p n), b. eauto.
Qed.
Lemma spot2_there p x t0 k : Made2 t k (Some x) t0 -> Ready2 t p x t0 -> exists l, Spot2 c x l.
Proof.
  intros (b & E & _) Rd. destruct x as [j|q]; cbn in *; [|eauto]. apply (begun_stays _ _ (hconn (HMake (Some (TReq j)) :: b))) in Rd. rewrite <- hconn_app, <- E in Rd. destruct Rd as (m & I). eauto.
Qed.
Lemma spot2_one x l l' : Spot2 c x l -> Spot2 c x l' -> l = l'.
Proof. destruct x as [j|q]; cbn; [intros (m & I & ->) (m' & I' & ->); now rewrite (proj2 (up_single _ _ I) _ I')|congruence]. Qed.
Lemma spot2_inj x y l : Spot2 c x l -> Spot2 c y l -> x = y.
Proof. destruct x as [j|q], y as [j'|q']; cbn; [intros (m & I & ->) (m' & I' & E); now injection E as -> _|intros (m & I & ->) E; discriminate E|intros -> (m & I & E); discriminate E|intros -> E; now injection E as ->]. Qed.
Lemma spot2_asked p x t0 l : Ready2 t p x t0 -> Spot2 c x l -> A2 c (Asked l (code2 x)).
Proof. intros Rd S. apply a2_is. destruct x as [j|q]; cbn [Spot2] in S; [left; destruct S as (m & I & ->); now exists j, m|right]. exists q. split; [exact S|]. split; [reflexivity|exact (proj1 Rd)]. Qed.
Lemma asked2_spot x l : A2 c (Asked l (code2 x)) -> Spot2 c x l.
Proof. intros H. apply a2_is in H as [(j & m & I & -> & E)|(q & -> & E & G)]; apply code2_inj in E as ->; cbn; eauto. Qed.
Lemma asked2_code l n : A2 c (Asked l n) -> exists x, n = code2 x /\ Spot2 c x l.
Proof. intros H. apply a2_is in H as [(j & m & I & -> & ->)|(q & -> & -> & G)]; [exists (TReq j)|exists (TPush q)]; cbn; eauto. Qed.
Lemma cause2 p n k : Takes2 t p n -> Octet2 t p k -> (exists x l, For2 t tt p l /\ Spot2 c x l /\ Right2 t p k x) \/ None2 t tt p.
Proof.
  intros T O. destruct (octet2_made _ _ _ _ R O) as ([x|] & t0 & M); [|right; exists k, None, t0; split; [exact O|]; split; [exact M|discriminate]].
  destruct (missing2_dec t p x t0) as [Z|Z]; [right; exists k, (Some x), t0; split; [exact O|]; split; [exact M|]; now intros y [= <-]|left].
  pose proof (used2_ready _ _ _ _ T Z) as Rd. destruct (spot2_there _ _ _ _ M Rd) as (l & S). exists x, l. split; [exists x, k, t0; auto|]. split; [exact S|exists t0; auto].
Qed.
Theorem astray2p : Stray_on (side2p t) <-> Astray2 t.
Proof.
  split.
  - intros ([] & p & n & (x & T & ->) & [(k & src & t0 & O & M & Z)|(l & j & (y & k & t0 & O & M & Rd & S) & A & N)]); exists p, x, k; (split; [exact T|]; split; [exact O|]); intros (t1 & M' & Rx); destruct (made2_one _ _ _ _ _ _ M M') as [E <-].
    + exact (ready2_missing _ _ _ _ Rx (Z _ E)).
    + injection E as ->. apply N. cbn [side2p s_deeds] in A. destruct (asked2_code _ _ A) as (x' & -> & S'). now rewrite (spot2_inj _ _ _ S S').
  - intros (p & n & k & T & O & N). exists tt, p, (code2 n). split; [now exists n|]. destruct (cause2 _ _ _ T O) as [(x & l & F & S & Rx)|F]; [right|now left].
    exists l, (code2 x). split; [exact F|]. split; [destruct Rx as (t0 & _ & Rd); exact (spot2_asked _ _ _ _ Rd S)|]. intros E. apply code2_inj in E as ->. exact (N Rx).
Qed.
Lemma twice2 p k n n' : Octet2 t p k -> Takes2 t p n -> Takes2 t p n' -> n <> n' -> Astray2 t.
Proof.
  intros O T T' N. destruct (octet2_made _ _ _ _ R O) as (src & t0 & M). assert (D : src = Some n \/ src <> Some n) by (destruct src as [x|]; [destruct (tx_dec x n); [left; congruence|right; congruence]|right; discriminate]).
  destruct D as [->|D]; [exists p, n', k|exists p, n, k]; (split; [assumption|]; split; [exact O|]); intros (t1 & M1 & _); destruct (made2_one _ _ _ _ _ _ M M1) as [E _]; congruence.
Qed.
Lemma old_for p j k t0 l : Octet2 t p k -> Made2 t k (Some (TReq j)) t0 -> Begun2 j (hconn t0) -> Spot2 c (TReq j) l -> exists j0, wire_deeds c (Asked (match l with (inl q, a) => (q, a) | (inr q, a) => ((q, true), a) end) j0) /\ j0 = j.
Proof. intros _ _ _ (m & I & ->). exists j. split; [|reflexivity]. apply asked2_is. now exists m. Qed.
Theorem fair2p : Fair (side2p t).
Proof.
  pose proof (fair2 _ _ (flat_run _ _ R)) as F0.
  assert (Nu0 : ~ Loose_on (side2p t) -> ~ D_unsourced (Took2 c) (Unsent2 c)) by (intros N (l & p & n & A & B); apply N; now exists (inl l), p, n).
  constructor; cbn [side2p s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [d H|q _]; exact I.
  - apply a2_plain.
  - rewrite t2_core, a2_desync, <- flat_conn. apply wire_core.
  - intros [] p l (x & k & t0 & O & M & Rd & S). exists (code2 x). pose proof (spot2_asked _ _ _ _ Rd S) as A. split; [exact A|]. split; [|split].
    + intros n H. destruct (asked2_code _ _ H) as (y & -> & S'). now rewrite (spot2_inj _ _ _ S S').
    + destruct x as [j|q]; cbn [Spot2] in S.
      * destruct S as (m & I & ->). assert (I' : In m (sent (wrote2 c) true j)) by (rewrite <- flat_conn, sent_is, flat_conn; exact I). exists (reid (Claim (Some j) (j, true) (m_a m) (m_z m) (ext_w (m_ext m)) (m_last m))).
        split; [constructor; exact (F_said _ _ _ _ true j _ m I')|]. split; [reflexivity|]. split; [|reflexivity]. unfold Some_unit. cbn. rewrite <- flat_conn in I. exact (proj1 (fits_asked (flat t) _ _ I)).
      * subst l. exists (promise_claim q). split; [constructor; exact (proj1 Rd)|]. repeat split; unfold Some_unit; cbn; lia.
    + intros d n H E W. inversion H as [d0 H0 Ed|q G Ed]; subst d.
      * destruct x as [j|q]; cbn [Spot2] in S; [|subst l; destruct d0; discriminate E]. destruct S as (m & I & ->). destruct d0 as [w l a z e b]. cbn in E, W. injection E as -> ->. destruct w as [i|]; [|discriminate W]. injection W as <-.
        clear - H0. inversion H0; subst; unfold who2 in *; cbn [Bool.eqb] in *; try discriminate; repeat match goal with Q : Some _ = Some _ |- _ => injection Q as -> end; reflexivity.
      * destruct x as [j|q']; cbn [Spot2] in S; [destruct S as (m & I & ->); discriminate E|]. subst l. cbn in E, W. injection E as ->. now injection W.
  - intros l p n n'. destruct l as [l|l]; cbn; [apply took2_one|intros []].
  - intros Nu [] p n n' (x & T & ->) (x' & T' & ->). destruct (tx_dec x x') as [->|N]; [now left|right; right]. destruct (takes2_put _ _ _ _ R (Nu0 Nu) T) as (k & O). apply astray2p. exact (twice2 _ _ _ _ O T T' N).
  - intros Nu [] p n (x & T & ->). destruct (takes2_put _ _ _ _ R (Nu0 Nu) T) as (k & O). destruct (cause2 _ _ _ T O) as [(y & l & F & _)|F]; [left; now exists l|now right].
  - intros [] p l l' (x & k & t0 & O & M & _ & S) (x' & k' & t0' & O' & M' & _ & S'). rewrite <- (octet2_one _ _ _ _ O O') in M'. destruct (made2_one _ _ _ _ _ _ M M') as [E _]. injection E as <-. exact (spot2_one _ _ _ S S').
  - intros [] p l (x & k & t0 & O & M & Rd & _) (k' & src & t0' & O' & M' & Z). rewrite <- (octet2_one _ _ _ _ O O') in M'. destruct (made2_one _ _ _ _ _ _ M M') as [E <-]. exact (ready2_missing _ _ _ _ Rd (Z _ (eq_sym E))).
  - intros l l' j H H'. destruct (asked2_code _ _ H) as (x & -> & S). exact (spot2_one _ _ _ S (asked2_spot _ _ H')).
  - intros l i j H H'. destruct (asked2_code _ _ H) as (x & -> & S), (asked2_code _ _ H') as (y & -> & S'). now rewrite (spot2_inj _ _ _ S S').
  - intros l j d H Hd E Su. inversion Hd as [d0 H0 Ed|q G Ed]; subst d; [|reflexivity]. apply a2_is in H as [(i & m & I & -> & ->)|(q & -> & -> & G)]; [|destruct d0; discriminate E].
    destruct d0 as [w l a z e b]. cbn in E. injection E as -> ->. refine (f_last _ F0 ((i, true), m_a m) i (Claim w (i, true) (m_a m) z e b) _ _ eq_refl Su); cbn [side2 s_deeds s_facts]; rewrite flat_conn; [|exact H0]. apply asked2_is. now exists m.
Qed.
Theorem exact2p : Core (Spot_facts (s_facts (side2p t)) (s_takes (side2p t)) (s_for (side2p t)) (s_none (side2p t)) (s_took (side2p t)) (s_unsent (side2p t))) <-> ~ Desync_on (side2p t).
Proof. exact (FSH3Side.fair_core _ fair2p). Qed.
Theorem desync2p : Desync_on (side2p t) <-> Desync (wire_deeds c) \/ D_unsourced (Took2 c) (Unsent2 c) \/ Astray2 t.
Proof.
  rewrite (side_desync _ fair2p). unfold Acts_of. rewrite (acts_desync _ _ _ _ (a2_plain c)). change (Strays (s_deeds (side2p t)) (s_takes (side2p t)) (s_for (side2p t)) (s_none (side2p t))) with (Stray_on (side2p t)). rewrite astray2p.
  change (s_deeds (side2p t)) with (A2 c). rewrite a2_desync. assert (E : Loose_on (side2p t) <-> D_unsourced (Took2 c) (Unsent2 c)); [|tauto].
  split; [intros ([l|l] & p & n & A & B); [now exists l, p, n|destruct A]|intros (l & p & n & A & B); now exists (inl l), p, n].
Qed.
End One.

(** ** What is there stays *)
Lemma takes2_past a b p n s : HRun (a ++ HTake p n :: b) s -> p < at2 (hconn a).
Proof.
  intros R. destruct (hrun_front _ _ _ R) as (s0 & R0). change (HTake p n :: b) with ([HTake p n] ++ b) in R. rewrite app_assoc in R. destruct (hrun_front _ _ _ R) as (s1 & R1).
  remember (a ++ [HTake p n]) as l eqn:El. destruct R1; [destruct a; discriminate El|idtac..]; apply app_inj_tail in El as [-> El]; try discriminate El. injection El as -> ->. match goal with Q : exists j, Held _ _ j _ |- _ => destruct Q as (j & Q); exact (took_written2 _ _ (j, false) _ _ (hrun_i _ _ R0) (conj eq_refl Q)) end.
Qed.
Lemma ready2_more t t' p x t0 : Ready2 t p x t0 -> Ready2 (t ++ t') p x t0.
Proof.
  destruct x as [j|q]; cbn; [auto|]. intros [K N]. split; [rewrite hconn_app; now apply given_more|]. intros (a & e & b & E & H & Z). apply FSH3Push.cut_more in E as [(b' & E)|(a' & ->)]; [apply N; now exists a, e, b'|]. apply Z. rewrite hconn_app. now apply given_more.
Qed.
Lemma missing2_more t t' p x t0 : Missing2 t p x t0 -> Missing2 (t ++ t') p x t0.
Proof. destruct x as [j|q]; cbn; [auto|]. intros (a & e & b & -> & H). exists a, e, (b ++ t'). split; [now rewrite <- app_assoc|exact H]. Qed.
Lemma spot2_more c c' x l : Spot2 c x l -> Spot2 (c ++ c') x l.
Proof. destruct x as [j|q]; cbn; [|auto]. intros (m & I & ->). destruct (asked_stays _ _ c' _ I) as (m' & I' & G). exists m'. split; [exact I'|]. now rewrite (proj1 G). Qed.
Theorem grows2p t t' : Grows (side2p t) (side2p (t ++ t')).
Proof.
  constructor; cbn [side2p s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [d H|q G]; rewrite hconn_app; constructor; [now apply wire2_more|now apply given_more].
  - intros l j H. rewrite hconn_app. apply a2_is in H. apply a2_is. destruct H as [(i & m & I & -> & ->)|(q & -> & -> & G)]; [left|right; exists q; auto using given_more]. destruct (asked_stays _ _ (hconn t') _ I) as (m' & I' & G). exists i, m'. split; [exact I'|]. now rewrite (proj1 G).
  - intros _ p n (x & T & E). exists x. split; [apply in_or_app; now left|exact E].
  - intros x p l (y & k & t0 & O & M & Rd & S). exists y, k, t0. split; [now apply octet2_more|]. split; [now apply made2_more|]. split; [now apply ready2_more|]. rewrite hconn_app. now apply spot2_more.
  - intros x p (k & src & t0 & O & M & Z). exists k, src, t0. split; [now apply octet2_more|]. split; [now apply made2_more|]. intros y E. apply missing2_more. auto.
  - intros [l|l] p n H; [|destruct H]. cbn in *. rewrite hconn_app. now apply took2_stays.
  - intros [l|l] p H; [|destruct H]. cbn in *. rewrite hconn_app. now apply unsent2_stays.
Qed.

(** ** As [TRLink] asks *)
(** An intermediary may hand on what has come to it.  But an octet of a
    pushed response whose promise is not there yet has no source to go by,
    and that it is handed on then is not in the executions of a relay. *)
Definition Came2 (t : list hev) (x : unit) (p : nat) : Prop := (exists j, Held (took2 (hconn t) false) false j p) /\ ((exists k, Octet2 t p k) -> Is_made (side2p t) x p).
Lemma held_past t s p : HRun t s -> (exists j, Held (took2 (hconn t) false) false j p) -> p < at2 (hconn t).
Proof. intros R (j & H). exact (took_written2 _ _ (j, false) _ _ (hrun_i _ _ R) (conj eq_refl H)). Qed.
Lemma octet2_old t t' p k : p < at2 (hconn t) -> Octet2 (t ++ t') p k -> exists k0, Octet2 t p k0.
Proof.
  intros L (i & a & txt & x & b & kd & E & K & Lp). rewrite flat_app in E. symmetry in E. apply app_eq_app in E as (z & [[A B]|[A B]]).
  - subst a. rewrite conn_app, flat_conn, at2_app in Lp. lia.
  - destruct z as [|e z].
    + rewrite app_nil_r in A. subst a. rewrite flat_conn in Lp. lia.
    + injection B as <- _. exists k, i, a, txt, x, z, kd. auto.
Qed.
Definition engine2p : engine := Engine hev lineT unit (fun t => exists s, HRun t s) (fun _ => True) side2p Came2 iev hconn (fun c => exists s, IRun c s).
Lemma is_made2p t s x p : HRun t s -> Is_made (side2p t) x p \/ ~ Is_made (side2p t) x p.
Proof.
  intros R. destruct (octet_dec (flat t) p) as [(k & O)|N]; [|right; intros [(l & y & k & t0 & O & _)|(k & src & t0 & O & _)]; apply N; now exists k].
  destruct (octet2_made _ _ _ _ R O) as ([y|] & t0 & M); [|left; right; exists k, None, t0; split; [exact O|]; split; [exact M|discriminate]].
  destruct (missing2_dec t p y t0) as [Z|Z]; [left; right; exists k, (Some y), t0; split; [exact O|]; split; [exact M|]; now intros z [= <-]|].
  destruct (ready2_dec t p y t0) as [Y|Y]; [left; left; destruct (spot2_there _ _ _ _ _ M Y) as (l & S); exists l, y, k, t0; auto|right].
  intros [(l & y' & k' & t0' & O' & M' & Rd & _)|(k' & src & t0' & O' & M' & Z')]; rewrite <- (octet2_one _ _ _ _ O O') in M'; destruct (made2_one _ _ _ _ _ _ M M') as [E <-]; [injection E as <-; exact (Y Rd)|exact (Z (Z' _ (eq_sym E)))].
Qed.
Theorem lawful2p : Lawful engine2p.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine2p].
  - exists ist0. constructor.
  - intros j (l & H). apply a2_is in H as [(i & m & [] & _)|(q & _ & _ & (i & a & z & []))].
  - intros x p [(l & y & k & t0 & (i & a & ? & ? & ? & ? & E & _) & _)|(k & src & t0 & (i & a & ? & ? & ? & ? & E & _) & _)]; destruct a; discriminate E.
  - intros t t' (s & R). exact (hrun_front _ _ _ R).
  - auto.
  - intros t (s & R) _. exact (fair2p _ _ R).
  - intros t t' _. apply grows2p.
  - intros t n _. cbn [side2p s_deeds]. destruct (Nat.even n) eqn:Ev.
    + apply Nat.even_spec in Ev as (j & ->). destruct (begun_dec j (hconn t)) as [(m & I)|N]; [left; eexists; apply a2_is; left; eauto|right]. intros (l & H). apply a2_is in H as [(i & m & I & _ & E)|(q & _ & E & _)]; cbn [code2] in E; [|lia]. replace j with i in N by lia. apply N. now exists m.
    + assert (Od : Nat.odd n = true) by (unfold Nat.odd; now rewrite Ev). apply Nat.odd_spec in Od as (q & ->). destruct (given_dec (hconn t) q) as [G|N]; [left; eexists; apply a2_is; right; now exists q|right]. intros (l & H). apply a2_is in H as [(i & m & I & _ & E)|(q' & _ & E & G)]; cbn [code2] in E; [lia|]. replace q with q' in N by lia. exact (N G).
  - intros t x p (s & R). exact (is_made2p _ _ _ _ R).
  - intros t x p (s & R) _ Nu (H & K). apply K. apply (put2 _ _ _ R); [|exact H]. intros (l & q & n & A & B). apply Nu. now exists (inl l), q, n.
  - intros t t' x p (s & R) (H & K). destruct (hrun_front _ _ _ R) as (s0 & R0). pose proof (held_past _ _ _ R0 H) as L. destruct H as (j & H). split; [exists j; rewrite hconn_app; now apply held_more|]. intros (k & O). pose proof (K (octet2_old _ _ _ _ L O)) as M. pose proof (grows2p t t') as G. destruct M as [(l & F)|F]; [left; exists l; exact (gr_for _ _ G _ _ _ F)|right; exact (gr_none _ _ G _ _ F)].
  - intros t t' _ _ H. apply a2_desync. apply a2_desync in H. rewrite hconn_app. now apply wire2_stays.
  - intros t (s & R). exists s. exact (hrun_i _ _ R).
  - reflexivity.
  - intros t e (s & R) (s' & Rb). apply irun_last in Rb as (s0 & R0 & S). rewrite (irun_det _ _ _ R0 (hrun_i _ _ R)) in S. destruct (carries2 e) eqn:C; [|exists [HOf e]; split; [exists s'; exact (HR_of _ _ _ _ R S C)|rewrite hconn_app; reflexivity]].
    exists [HMake None; HSay (len (hmakes t)) e]. split; [|now rewrite hconn_app]. exists s'. change [HMake None; HSay (len (hmakes t)) e] with ([HMake None] ++ [HSay (len (hmakes t)) e]). rewrite app_assoc. apply (HR_say _ s); [constructor; [exact R|]|exact S|exact C|rewrite hmakes_app, length_app; cbn; lia].
    destruct S; try discriminate C. destruct who; [discriminate C|assumption].
Qed.
Theorem stays2p t t' s : HRun (t ++ t') s -> Desync_on (side2p t) -> Desync_on (side2p (t ++ t')).
Proof.
  intros R D. destruct (hrun_front _ _ _ R) as (s0 & R0). exact (side_stays _ _ (grows2p t t') (fair2p _ _ R0) (fair2p _ _ R) (g_desync_stays _ lawful2p t t' (ex_intro _ s R) I) D).
Qed.
Lemma few2p t : g_run engine2p t -> exists l, forall x p, Is_made (side2p t) x p -> In (x, p) l.
Proof. intros _. exists (map (pair tt) (seq 0 (at2 (hconn t)))). intros [] p M. assert (O : exists k, Octet2 t p k) by (destruct M as [(l & x & k & t0 & O & _)|(k & src & t0 & O & _)]; now exists k). destruct O as (k & O). apply octet2_past in O. apply in_map, in_seq. lia. Qed.
