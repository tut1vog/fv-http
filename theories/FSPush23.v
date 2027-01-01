(** * FS-VI-A, FS102 to FS105: the candidate for SD 2.3, server push of
      HTTP/2

    The five properties ([TRCommon.Core]) and the desync
    ([TRUnits.Desync_u]) are the frozen ones, and so is SD 2.2.  What is
    new is which requests there are on a connection, and from when.

    FS102, whose request:
    - [identity]: a request that the client has begun on a stream, or one
      that a PUSH_PROMISE gives; [There c x]: it is there on connection [c];
    - [Distinct c]: no stream has both, and none is promised twice.
      [conf_distinct]: so it is where both ends conform; [one_identity];
      [promise_own]: a promised request is none of the client's, and the one
      whose stream the promise is on is there, and is another;
      [pushed_answers]: the response on the promised stream is for the
      promised request, and not for that one.

    FS103, from when:
    - [at_sending]: what is right in the later reading was, when the octet
      was sent: the response had been made for that request, and the request
      was there.  [fixed_at_sending]: nothing that comes later changes it;
    - [two_readings]: of every execution, the earlier reading has a desync
      exactly where the later has, or a used response was made ahead of its
      promise ([Premature]);
    - [stays23]: a desync stays, in both readings.

    FS104, the candidate: [Viol23], [Pending23], [Safe23], [Facts23], the
    later reading.  [exact23]: the core holds exactly where there is no
    desync, of every execution.  [engine23], [lawful23]: where [Distinct]
    holds, such a connection is as [TRLink] and [FSFinal] ask of any, so
    what they prove of an intermediary is had with no change of them
    ([relay23_exact], [relay23_stays]: push on the client's side).

    FS105, next to SD 2.2: [new_less]: of an execution of SD 2.2 the
    candidate has no desync that SD 2.2 has not.  [old_split]: what it has
    not is a response used for a request of the client, made before the
    request and after, or with, a promise of the same stream.
    [distinct_same]: under [Distinct] there is none, and the three verdicts
    are the same.  [erased]: with the uses of promised requests left out, an
    execution of the candidate is one of SD 2.2.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRGate TRDesync TRUnits TRUnits2 TRFreeTwo TRFreeRun TRSpots TRMade2 TRRelay TRLink TRLinks TRSides FSJoin FSFinal FSH2Local FSH2Conf SKH2Push SKH2PushDuty.
From FvHttp Require FSJoinState FSH2Use HFHpack HFH2Frames SKH2Duty.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).

(** ** FS102: the requests of a connection *)
Inductive identity := Begun_by_client (i : nat) | By_promise (q : nat).
Definition stream_of (x : identity) : nat := match x with Begun_by_client i | By_promise i => i end.
Definition Given (c : list iev) (q : nat) : Prop := exists i a z, promise_at c a z i q.
Definition There (c : list iev) (x : identity) : Prop := match x with Begun_by_client i => Begun2 i c | By_promise q => Given c q end.
Definition Distinct (c : list iev) : Prop := (forall q, Given c q -> ~ Begun2 q c) /\ forall a z i a' z' i' q, promise_at c a z i q -> promise_at c a' z' i' q -> a = a'.
Lemma given_more a b q : Given a q -> Given (a ++ b) q.
Proof. intros (i & x & z & P). exists i, x, z. now apply promise_stays. Qed.
Lemma there_more a b x : There a x -> There (a ++ b) x.
Proof. destruct x; [apply begun_stays|apply given_more]. Qed.
Lemma distinct_front a b : Distinct (a ++ b) -> Distinct a.
Proof. intros [D1 D2]. split; [intros q G B; exact (D1 q (given_more _ b _ G) (begun_stays _ _ b B))|]. intros x z i x' z' i' q P P'. exact (D2 _ _ _ _ _ _ _ (promise_stays _ b _ _ _ _ P) (promise_stays _ b _ _ _ _ P')). Qed.
Theorem one_identity c x y : Distinct c -> There c x -> There c y -> stream_of x = stream_of y -> x = y.
Proof. intros [D _]. destruct x as [i|i], y as [j|j]; cbn; intros A B ->; try reflexivity; exfalso; [exact (D _ B A)|exact (D _ A B)]. Qed.
Lemma given_dec c q : Given c q \/ ~ Given c q.
Proof.
  destruct (soon_dec c (at2 c) q) as [(i & a & z & P & _)|N]; [left; now exists i, a, z|right]. intros (i & a & z & P). apply N. exists i, a, z. split; [exact P|]. apply promise_past in P. lia.
Qed.
Lemma given_promised c q : Given c q -> Promised q c.
Proof. intros (i & a & z & P). exists i. exact (promise_is _ _ _ _ _ P). Qed.
(** A promise that ends within the octets up to [p] is before the frame that [p] is in. *)
Lemma soon_before c txt x c' p q : Soon_enough (c ++ ISay Server txt x :: c') p q -> p < at2 c + len txt -> Given c q.
Proof.
  intros (i & a & z & P & L) Lt. unfold promise_at in P. change (ISay Server txt x :: c') with ([ISay Server txt x] ++ c') in P. rewrite !isaid_app, prows_app in P. apply in_app_or in P as [P|P]; [now exists i, a, z|exfalso].
  cbn [isaid flat_map is_end app] in P. apply prows_in in P as (l1 & txt1 & fs & l2 & E & N & -> & ->). unfold at2 in Lt. destruct l1 as [|[t1 x1] l1]; injection E as -> -> E; cbn in L; [lia|]. change (octets ((t1, x1) :: l1)) with (t1 ++ octets l1) in L. rewrite length_app in L. lia.
Qed.

Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PC := (PConf21 v r pol limit).
Theorem conf_distinct c : PConf v r pol limit c -> Distinct c.
Proof.
  intros C. split; [intros q G; exact (proj1 (promise_apart _ _ _ _ _ _ C (given_promised _ _ G)))|].
  assert (Lt : forall a z i a' z' i' q, promise_at c a z i q -> promise_at c a' z' i' q -> ~ a < a').
  { intros a z i a' z' i' q P P' L. apply prows_in in P' as (l1 & txt & fs & l2 & E & N & -> & _). pose proof E as E0. apply said_at in E as (c1 & c2 & Ec & E1). subst c. apply (promise_once _ _ _ _ _ _ _ _ _ _ C).
    apply given_promised. exists i, a, z. unfold promise_at in P |- *. rewrite E0, prows_app in P. rewrite E1. apply in_app_or in P as [P|P]; [exact P|]. apply prows_past in P. cbn in *. lia. }
  intros a z i a' z' i' q P P'. pose proof (Lt _ _ _ _ _ _ _ P P'). pose proof (Lt _ _ _ _ _ _ _ P' P). lia.
Qed.
Theorem promise_own c i q : PConf v r pol limit c -> Promised_on i q c -> There c (By_promise q) /\ There c (Begun_by_client i) /\ i <> q /\ ~ There c (Begun_by_client q).
Proof.
  intros C P. pose proof (promised_at _ _ _ _ _ _ _ C P) as (a & z & Pa). split; [now exists i, a, z|]. destruct P as (txt & fs & I). apply in_split in I as (c1 & c2 & ->). destruct (promise_parent _ _ _ _ _ _ _ _ _ _ C) as (_ & H & N).
  split; [|split; [exact N|]].
  - apply begun_stays. pose proof (pconf_consistent _ _ _ _ _ C Server) as Co. destruct C as ((s & R) & _). exact (had_begun _ _ _ _ R Co H).
  - apply (proj1 (promise_apart _ _ _ _ _ q C ltac:(exists i, txt, fs; apply in_or_app; right; now left))).
Qed.
(** The response on a promised stream: for the promised request, and for no
    other, be it the one that the promise came with. *)
Theorem pushed_answers rt p k i q : PC rt -> Own_source rt -> Promised_on i q (conn rt) -> Spoken rt p k q -> PRight false rt p k q /\ ~ PRight false rt p k i.
Proof.
  intros C O P S. pose proof (pushed_right _ _ _ _ rt p k q C O (ex_intro _ i P) S) as Rq. split; [exact Rq|]. intros (t1 & M1 & _). destruct Rq as (t0 & M & _). destruct (made_one _ _ _ _ _ _ M M1) as [E _]. injection E as E. exact (proj1 (proj2 (proj2 (promise_own _ _ _ (proj2 C) P))) (eq_sym E)).
Qed.
End Conform.

(** ** FS103: the two readings *)
(** When the octet was sent, the response had been made for the request, and
    the request was there. *)
Definition At_sending (t : list rev2) (p k n : nat) : Prop := exists t1 txt x t2, t = t1 ++ RSay k (ISay Server txt x) :: t2 /\ at2 (conn t1) <= p < at2 (conn t1) + len txt /\
  (exists t0, Made t1 k (Some n) t0 /\ (Begun2 n (conn t0) \/ Given (conn t1) n)).
Lemma made_in t s k src t0 t1 txt x t2 kd : PRun t s -> t = t1 ++ RSay k (ISay Server txt x) :: t2 -> kind_of x = Some kd -> Made t k src t0 -> Made t1 k src t0.
Proof.
  intros R E _ (t3 & E' & Lk). assert (Lm : k < len (makes t1)).
  { rewrite <- strip_makes. pose proof (strip_run _ _ R) as Rs. rewrite E in Rs. unfold strip in Rs. rewrite filter_app in Rs. cbn [filter kept] in Rs. exact (SKH2Duty.say_made _ _ _ _ _ Rs). }
  rewrite E in E'. apply app_eq_app in E' as (y & [[A B]|[A B]]).
  - destruct y as [|e y]; [rewrite app_nil_r in A; subst; lia|]. cbn in B. injection B as <- _. exists y. split; [exact A|exact Lk].
  - subst t0. rewrite makes_app, length_app in Lk. lia.
Qed.
Theorem at_sending t s p k n : PRun t s -> Octet t p k -> (PRight false t p k n <-> At_sending t p k n).
Proof.
  intros R (i & t1 & txt & x & t2 & kd & E & K & L). split.
  - intros (t0 & M & St). exists t1, txt, x, t2. split; [exact E|]. split; [exact L|]. exists t0. split; [exact (made_in _ _ _ _ _ _ _ _ _ _ R E K M)|]. destruct St as [B|S]; [now left|right]. cbn in S.
    rewrite E, conn_app in S. change (conn (RSay k (ISay Server txt x) :: t2)) with (ISay Server txt x :: conn t2) in S. exact (soon_before _ _ _ _ _ _ S (proj2 L)).
  - intros (t1' & txt' & x' & t2' & E' & L' & t0 & M & H). exists t0. split; [rewrite E'; now apply made_stays|]. destruct H as [B|(j & a & z & P)]; [now left|right]. cbn. exists j, a, z. rewrite E', conn_app. split; [now apply promise_stays|]. apply promise_past in P. lia.
Qed.
Theorem fixed_at_sending (b : bool) x y s p k n : PRun (x ++ y) s -> Octet x p k -> (PRight b (x ++ y) p k n <-> PRight b x p k n).
Proof.
  intros R O. destruct (prun_front _ _ _ R) as (s0 & R0). destruct (p_made _ _ _ _ R0 O) as (src & t0 & M0). split; intros (t1 & M & St).
  - destruct (made_one _ _ _ _ _ _ M (made_stays _ y _ _ _ M0)) as [E1 E2]. subst src t0. exists t1. split; [exact M0|]. destruct St as [B|(i & a & z & P & L)]; [now left|right]. exists i, a, z. split; [|exact L]. destruct b; [exact P|].
    rewrite conn_app in P. apply promise_new_at in P as [P|P]; [exact P|]. destruct O as (i' & S). apply spoken_past in S. lia.
  - exists t1. split; [now apply made_stays|]. destruct St as [B|(i & a & z & P & L)]; [now left|right]. exists i, a, z. split; [|exact L]. destruct b; [exact P|]. rewrite conn_app. now apply promise_stays.
Qed.
(** Used for the promised request it was made for, and made before the
    promise was said. *)
Definition Premature (t : list rev2) : Prop := exists p n k t0, Takes t p n /\ Octet t p k /\ Made t k (Some n) t0 /\ ~ There (conn t0) (Begun_by_client n) /\ ~ There (conn t0) (By_promise n) /\ At_sending t p k n.
Theorem two_readings t s : PRun t s -> (PDesync true t <-> PDesync false t \/ Premature t).
Proof.
  intros R. rewrite !(push_desync _ _ _ R). assert (Q : PAstray true t <-> PAstray false t \/ Premature t); [|tauto]. split.
  - intros (p & n & k & T & O & N). destruct (pright_dec false _ _ _ _ n R O) as [Y|Y]; [right|left; now exists p, n, k]. pose proof Y as (t0 & M & _). exists p, n, k, t0. split; [exact T|]. split; [exact O|]. split; [exact M|].
    assert (Nb : ~ Begun2 n (conn t0)) by (intros B; apply N; exists t0; split; [exact M|now left]). split; [exact Nb|]. split; [|exact (proj1 (at_sending _ _ _ _ _ R O) Y)]. intros (i & a & z & P). apply N. exists t0. split; [exact M|]. right. exists i, a, z. split; [exact P|].
    pose proof (made_before _ _ _ _ _ _ R O M). apply promise_past in P. lia.
  - intros [A|(p & n & k & t0 & T & O & M & Nb & Ng & _)]; [exact (astray_late _ A)|]. exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & St). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. destruct St as [B|(i & a & z & P & _)]; [exact (Nb B)|apply Ng; now exists i, a, z].
Qed.
Theorem stays23 (b : bool) x y s : PRun (x ++ y) s -> PDesync b x -> PDesync b (x ++ y).
Proof.
  intros R D. destruct (prun_front _ _ _ R) as (s0 & R0). apply (push_desync b _ _ R0) in D. apply (push_desync b _ _ R). destruct D as [D|A]; [left|right; exact (pastray_front b _ _ _ R A)]. rewrite conn_app. rewrite desync_u_is in *. destruct D as [D|D]; [left; now apply wire2_stays|right].
  exact (proj1 (unsourced2_stays _ (conn y) D)).
Qed.

(** ** FS104: the candidate *)
Definition Viol23 : list rev2 -> Prop := PDesync false.
Definition Facts23 := PFacts false.
Definition Pending23 (t : list rev2) : Prop := ~ Viol23 t /\ FSJoinState.Open_end (side2 t).
Definition Safe23 : list rev2 -> Prop := PSafe false.
Theorem exact23 t s : PRun t s -> (Core (Facts23 t) <-> ~ Viol23 t).
Proof. exact (push_exact false t s). Qed.
Theorem apart23 t : ~ (Viol23 t /\ Pending23 t) /\ ~ (Viol23 t /\ Safe23 t) /\ ~ (Pending23 t /\ Safe23 t).
Proof. unfold Pending23, Safe23, PSafe, Viol23. tauto. Qed.
Definition side23 (t : list rev2) : side (line2f + unit) unit :=
  Side _ _ (PWire (conn t)) (PDeed (conn t)) (fun _ => Takes t) (PMade_for false t) (PMade_none false t) (PTook (conn t)) (PUnsent (conn t)).
Theorem viol_side t : Desync_on (side23 t) <-> Viol23 t. Proof. reflexivity. Qed.
Definition engine23 : engine := Engine rev2 (line2f + unit) unit (fun t => exists s, PRun t s) (fun t => Distinct (conn t)) side23 (fun t _ p => exists j, Held (took2 (conn t) false) false j p) iev conn (fun c => exists s, IRun c s).

Lemma asked23 c q j : PDeed c (Asked q j) <-> (exists m, In m (asked2 c j) /\ q = (inl (j, true), m_a m)) \/ exists i a z, promise_at c a z i j /\ q = (inr tt, a).
Proof.
  split.
  - intros H. inversion H as [d D Q| |a z i q' P]; subst; [left|right; eauto 6]. destruct d; try discriminate Q. cbn in Q. injection Q as <- <-. apply asked2_is in D as (m' & I & ->). now exists m'.
  - intros [(m & I & ->)|(i & a & z & P & ->)]; [|exact (D_ask _ _ _ _ _ P)]. refine (D_old _ (Asked ((j, true), m_a m) j) _). apply asked2_is. now exists m.
Qed.
Lemma made23 t s x p : PRun t s -> (Is_made (side23 t) x p <-> exists k, Octet t p k).
Proof.
  intros R. destruct x. split; [intros [(q & j & k & t0 & O & _)|(k & src & t0 & O & _)]; now exists k|]. intros (k & O). destruct (pcause false _ _ R _ _ O) as [(j & q & F & _)|F]; [left; now exists q|now right].
Qed.
Lemma one_for t x p q q' : Distinct (conn t) -> PMade_for false t x p q -> PMade_for false t x p q' -> q = q'.
Proof.
  intros [D1 D2] (j & k & t0 & O & M & H) (j' & k' & t0' & O' & M' & H'). rewrite <- (octet_one _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [E <-]. injection E as <-.
  assert (Up : Begun2 j (conn t0) -> Begun2 j (conn t)) by (intros B; destruct M as (t3 & -> & _); rewrite conn_app; now apply begun_stays).
  destruct H as [(B & m & I & ->)|(i & a & z & P & _ & ->)], H' as [(B' & m' & I' & ->)|(i' & a' & z' & P' & _ & ->)].
  - now rewrite (proj2 (up_single _ _ I) _ I').
  - destruct (D1 j); [now exists i', a', z'|auto].
  - destruct (D1 j); [now exists i, a, z|auto].
  - now rewrite (D2 _ _ _ _ _ _ _ P P').
Qed.
Theorem fair23 t s : PRun t s -> Distinct (conn t) -> Fair (side23 t).
Proof.
  intros R D. pose proof D as [D1 D2].
  assert (Nu0 : ~ Loose_on (side23 t) -> ~ D_unsourced (Took2 (conn t)) (Unsent2 (conn t))) by (intros N (l & p & n & A & B); apply N; now exists (inl l), p, n).
  constructor; cbn [side23 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - apply pwire_in.
  - apply pdeed_plain.
  - exact (pwire_core t).
  - exact (prequest false t).
  - exact (ptook_one t).
  - intros Nu x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (p_put _ _ _ _ R (Nu0 Nu) T) as (k & O). apply (pstrays_is false _ _ R). exact (ptwo_off false _ _ R _ _ _ _ O T T' N).
  - intros Nu x p n T. destruct (p_put _ _ _ _ R (Nu0 Nu) T) as (k & O). destruct x. destruct (pcause false _ _ R _ _ O) as [(j & q & F & _)|F]; eauto.
  - intros x p q q'. now apply one_for.
  - intros x p q (j & k & t0 & O & M & H) (k' & src & t0' & O' & M' & Z). rewrite <- (octet_one _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [E <-]. apply (Z _ (eq_sym E)). destruct H as [(B & _)|(i & a & z & P & L & _)]; [now left|right; now exists i, a, z].
  - intros q q' j [(m & I & ->)|(i & a & z & P & ->)]%asked23 [(m' & I' & ->)|(i' & a' & z' & P' & ->)]%asked23.
    + now rewrite (proj2 (up_single _ _ I) _ I').
    + destruct (D1 j); [now exists i', a', z'|now exists m].
    + destruct (D1 j); [now exists i, a, z|now exists m'].
    + now rewrite (D2 _ _ _ _ _ _ _ P P').
  - intros q i j [(m & I & ->)|(i0 & a & z & P & ->)]%asked23 [(m' & I' & E)|(i' & a' & z' & P' & E)]%asked23; try discriminate E; [now injection E|]. injection E as <-. pose proof (promise_past _ _ _ _ _ P). pose proof (promise_past _ _ _ _ _ P').
    destruct (prows_one _ _ _ _ _ _ _ _ _ _ P P') as (_ & _ & _ & E); [lia|exact E].
  - intros q j c A Hc E Su. inversion Hc as [f F Ef|a z i q' P Ec]; subst; [|reflexivity]. apply re_says_ in F as (d & -> & F). rewrite re_spot in A. destruct (c_at d) as [l b] eqn:Ed. apply asked23 in A as [(m & _ & E)|(i & a & z & _ & E)]; [|discriminate E]. cbn [re_claim c_last]. cbn in E. injection E as -> ->. inversion F as [up i n0 m0 J|up i' i n0 m0 m1 J J' T| |]; subst; cbn in Ed; injection Ed as -> -> _; exact (proj1 (up_single _ _ J)).
Qed.
Lemma re_more {L L' : Type} (g : L -> L') (P P' : @fact nat L -> Prop) f : (forall d, P d -> P' d) -> Re g P f -> Re g P' f.
Proof. intros H [d D|m q D|m r D|m D|m D|m b D]; constructor; auto. Qed.
Theorem grows23 t t' : Grows (side23 t) (side23 (t ++ t')).
Proof.
  constructor; cbn [side23 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [g H|a z i q P]; rewrite conn_app; [apply W_old; exact (re_more _ _ _ _ (wire2_more _ (conn t')) H)|apply (W_promise _ a z i q); now apply promise_stays].
  - intros q j H. apply asked23 in H. apply asked23. rewrite conn_app. destruct H as [(m & I & ->)|(i & a & z & P & ->)]; [left|right; exists i, a, z; split; [now apply promise_stays|reflexivity]]. destruct (asked_stays _ _ (conn t') _ I) as (m' & I' & G). exists m'. split; [exact I'|]. now rewrite (proj1 G).
  - intros _ p n T. apply in_or_app. now left.
  - intros x p q (j & k & t0 & (i0 & O) & M & H). exists j, k, t0. split; [exists i0; now apply spoken_stays|]. split; [now apply made_stays|]. destruct H as [(B & m & I & ->)|(i & a & z & P & L & ->)]; [left|right].
    + split; [exact B|]. rewrite conn_app. destruct (asked_stays _ _ (conn t') _ I) as (m' & I' & G). exists m'. split; [exact I'|]. now rewrite (proj1 G).
    + exists i, a, z. split; [cbn; rewrite conn_app; now apply promise_stays|auto].
  - intros x p (k & src & t0 & (i0 & O) & M & Z). exists k, src, t0. split; [exists i0; now apply spoken_stays|]. split; [now apply made_stays|]. intros j E [B|(i & a & z & P & L)]; apply (Z j E); [now left|right]. exists i, a, z. split; [|exact L]. cbn in *.
    rewrite conn_app in P. apply promise_new_at in P as [P|P]; [exact P|]. apply spoken_past in O. lia.
  - intros [l|l] p n H; [|destruct H]. cbn in *. rewrite conn_app. now apply took2_stays.
  - intros [l|l] p H; [|destruct H]. cbn in *. rewrite conn_app. now apply unsent2_stays.
Qed.
Theorem lawful23 : Lawful engine23.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine23].
  - exists ist0. constructor.
  - intros j (q & H). apply asked23 in H as [(m & [] & _)|(i & a & z & [] & _)].
  - intros x p [(q & j & k & t0 & (i & a & ? & ? & ? & ? & E & _) & _)|(k & src & t0 & (i & a & ? & ? & ? & ? & E & _) & _)]; destruct a; discriminate E.
  - intros t t' (s & R). exact (prun_front _ _ _ R).
  - intros t t'. rewrite conn_app. apply distinct_front.
  - intros t (s & R). exact (fair23 _ _ R).
  - intros t t' _. apply grows23.
  - intros t j _. destruct (begun_dec j (conn t)) as [(m & I)|N]; [left; eexists; apply asked23; left; eauto|]. destruct (given_dec (conn t) j) as [(i & a & z & P)|G]; [left; eexists; apply asked23; right; eauto 6|right]. intros (q & H). apply asked23 in H as [(m & I & _)|(i & a & z & P & _)]; [apply N; now exists m|apply G; now exists i, a, z].
  - intros t x p (s & R). rewrite (made23 _ _ _ _ R). exact (octet_dec t p).
  - intros t x p (s & R) _ Nu (j & H). apply (made23 _ _ _ _ R). destruct (octet_dec t p) as [O|N]; [exact O|]. destruct Nu. assert (Tk : Took2 (conn t) (j, false) p j) by (split; [reflexivity|exact H]). exists (inl (j, false)), p, j. split; [exact Tk|]. split; [exact (took_written2 _ _ _ _ _ (prun_i _ _ R) Tk)|].
    intros i Q. destruct (p_held _ _ _ _ R Q) as (k & O). apply N. now exists k, i.
  - intros t t' _ p _ (j & H). exists j. rewrite conn_app. exact (proj2 (took2_stays (conn t) (conn t') (j, false) p j (conj eq_refl H))).
  - intros t t' _ _ H. apply pdeed_desync. apply pdeed_desync in H. rewrite conn_app. now apply wire2_stays.
  - intros t (s & R). exists s. exact (prun_i _ _ R).
  - reflexivity.
  - intros t e (s & R) (s' & Rb). apply irun_last in Rb as (s0 & R0 & S). rewrite (irun_det _ _ _ R0 (prun_i _ _ R)) in S. destruct (carries2 e) eqn:C; [|exists [ROf e]; split; [exists s'; exact (PR_of _ _ _ _ R S C)|rewrite conn_app; reflexivity]].
    exists [RMake None; RSay (len (makes t)) e]. split; [|now rewrite conn_app]. exists s'. change [RMake None; RSay (len (makes t)) e] with ([RMake None] ++ [RSay (len (makes t)) e]). rewrite app_assoc. apply (PR_say _ s); [constructor; [exact R|]|exact S|exact C|rewrite makes_app, length_app; cbn; lia].
    destruct S; try discriminate C. destruct who; [discriminate C|assumption].
Qed.
Theorem wider23 : Wider engine23 side23.
Proof.
  constructor; cbn [engine23 g_side g_run g_ev g_L g_X]; try (intros; assumption); [tauto|]. intros t (s & R). exists (map (pair tt) (seq 0 (at2 (conn t)))). intros [] p M. apply (made23 _ _ _ _ R) in M as (k & i & S). apply spoken_past in S. apply in_map, in_seq. lia.
Qed.
(** Push between the client and an intermediary, with connections of any
    kind upstream. *)
Section Relay.
Variables (up : engine) (sup : list (g_ev up) -> side (g_L up) (g_X up)).
Hypothesis Lu : Lawful up.
Hypothesis Lu' : Lawful (with_side up sup).
Theorem relay23_exact t : JRun engine23 up t -> Goods engine23 up t -> (Core (FL_facts engine23 up side23 sup t) <-> ~ FL_desync engine23 up side23 sup t).
Proof. exact (finalg_exact _ _ _ _ lawful23 Lu lawful23 Lu' wider23 t). Qed.
Theorem relay23_stays t t' : JRun engine23 up (t ++ t') -> Goods engine23 up (t ++ t') -> FL_desync engine23 up side23 sup t -> FL_desync engine23 up side23 sup (t ++ t').
Proof. exact (finalg_stays _ _ _ _ lawful23 Lu lawful23 Lu' wider23 t t'). Qed.
End Relay.

(** ** FS105: next to SD 2.2 *)
Definition Viol22 (t : list rev2) : Prop := Desync_on (side2 t).
Definition Safe22 (t : list rev2) : Prop := ~ Viol22 t /\ ~ FSJoinState.Open_end (side2 t).
Definition Pending22 (t : list rev2) : Prop := ~ Viol22 t /\ FSJoinState.Open_end (side2 t).
(** Made for a request of the client before it was begun, used for it, and
    sent after a promise of the same stream. *)
Definition Clash (t : list rev2) : Prop := exists p n k t0, Takes t p n /\ Octet t p k /\ Made t k (Some n) t0 /\ ~ Begun2 n (conn t0) /\ Begun2 n (conn t) /\ Given (conn t) n /\ At_sending t p k n.
Lemma takes_begun t s p n : RRun t s -> Takes t p n -> Begun2 n (conn t).
Proof.
  intros R. induction R as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p' n' R IH Lv H B]; intros T; [destruct T|..]; apply in_app_or in T as [T|[T|[]]]; try discriminate T; rewrite conn_app; apply begun_stays; auto. injection T as -> ->. exact B.
Qed.
Theorem old_split t s : RRun t s -> (Viol22 t <-> Viol23 t \/ Clash t).
Proof.
  intros R. pose proof (prun_wide _ _ R) as Rp. change (Viol22 t) with (Desync_plus t). unfold Viol23. rewrite (desync_is _ _ R), (push_desync false _ _ Rp). assert (Q : Astray t <-> PAstray false t \/ Clash t); [|tauto]. split.
  - intros (p & n & k & T & O & N). destruct (pright_dec false _ _ _ _ n Rp O) as [Y|Y]; [right|left; now exists p, n, k]. pose proof Y as (t0 & M & St). assert (Nb : ~ Begun2 n (conn t0)) by (intros B; apply N; now exists t0).
    exists p, n, k, t0. repeat (split; [assumption|]). split; [exact (takes_begun _ _ _ _ R T)|]. split; [|exact (proj1 (at_sending _ _ _ _ _ Rp O) Y)]. destruct St as [B|(i & a & z & P & _)]; [now destruct Nb|now exists i, a, z].
  - intros [(p & n & k & T & O & N)|(p & n & k & t0 & T & O & M & Nb & _)]; exists p, n, k; (split; [exact T|]; split; [exact O|]).
    + intros (t0 & M & B). apply N. exists t0. split; [exact M|now left].
    + intros (t1 & M1 & B). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (Nb B).
Qed.
Corollary new_less t s : RRun t s -> Viol23 t -> Viol22 t.
Proof. intros R D. apply (old_split _ _ R). now left. Qed.
Theorem distinct_same t s : RRun t s -> Distinct (conn t) -> (Viol23 t <-> Viol22 t) /\ (Safe23 t <-> Safe22 t) /\ (Pending23 t <-> Pending22 t).
Proof.
  intros R [D _]. assert (V : Viol23 t <-> Viol22 t). { rewrite (old_split _ _ R). split; [auto|]. intros [V|(p & n & k & t0 & _ & _ & _ & _ & B & G & _)]; [exact V|destruct (D _ G B)]. }
  split; [exact V|]. unfold Safe23, PSafe, Safe22, Pending23, Pending22. fold (Viol23 t). tauto.
Qed.
(** Nothing promised, nothing changed: of any execution, conforming or not. *)
Corollary unpromised_same t s : RRun t s -> (forall q, ~ Promised q (conn t)) -> (Viol23 t <-> Viol22 t) /\ (Safe23 t <-> Safe22 t) /\ (Pending23 t <-> Pending22 t).
Proof. intros R N. apply (distinct_same _ _ R). split; [intros q G; destruct (N _ (given_promised _ _ G))|]. intros a z i a' z' i' q P. destruct (N q). exists i. exact (promise_is _ _ _ _ _ P). Qed.

(** What SD 2.2 can hold of an execution of the candidate: the uses for
    promised requests are left out. *)
Definition own_use (c : list iev) (e : rev2) : bool := match e with RTake _ n => negb (existsb (fun r : row => let '(_, _, _, q) := r in q =? n) (prows 0 (isaid Server c))) | _ => true end.
Definition erase (t : list rev2) : list rev2 := filter (own_use (conn t)) t.
Lemma own_given c p n : own_use c (RTake p n) = true <-> ~ Given c n.
Proof.
  cbn. rewrite negb_true_iff. split.
  - intros E (i & a & z & P). rewrite (proj2 (existsb_exists _ _)) in E; [discriminate E|]. exists (a, z, i, n). split; [exact P|apply Nat.eqb_refl].
  - intros N. destruct (existsb _ _) eqn:E; [|reflexivity]. destruct N. apply existsb_exists in E as ([[[a z] i] q] & I & H). apply Nat.eqb_eq in H as ->. now exists i, a, z.
Qed.
Lemma filter_conn c t : conn (filter (own_use c) t) = conn t /\ makes (filter (own_use c) t) = makes t.
Proof.
  induction t as [|e t [IH1 IH2]]; [split; reflexivity|]. cbn [filter]. unfold conn, makes in *. destruct e as [src|k e|e|p n]; [cbn [own_use]..|]; [| | |destruct (own_use c (RTake p n))]; cbn [flat_map]; rewrite ?IH1, ?IH2; split; reflexivity.
Qed.
Theorem erased t s : PRun t s -> (forall q, Told q (conn t) -> Given (conn t) q) -> RRun (erase t) s /\ conn (erase t) = conn t /\ makes (erase t) = makes t /\ forall p n, Takes (erase t) p n <-> Takes t p n /\ ~ Given (conn t) n.
Proof.
  intros R H. unfold erase. destruct (filter_conn (conn t) t) as [E1 E2]. split; [|split; [exact E1|split; [exact E2|]]].
  - revert H. generalize (conn t) at 2 3. intros c H. assert (H' : forall q, Told q (conn t) -> Given c q) by exact H. clear H E1 E2. induction R as [|t s src R IH|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH Lv Hd B]; [constructor|..]; rewrite filter_app; cbn [filter];
      (assert (U : forall q, Told q (conn t) -> Given c q) by (intros q (i & txt & fs & kp & I); apply H'; exists i, txt, fs, kp; rewrite conn_app; apply in_or_app; now left)); specialize (IH U); destruct (filter_conn c t) as [E1 E2].
    + cbn [own_use]. now constructor.
    + cbn [own_use]. econstructor; eauto. now rewrite E2.
    + cbn [own_use]. econstructor; eauto.
    + destruct (own_use c (RTake p n)) eqn:O; [|now rewrite app_nil_r]. apply own_given in O. constructor; [exact IH|exact Lv|rewrite E1; exact Hd|]. rewrite E1. destruct B as [B|B]; [exact B|destruct (O (U _ B))].
  - intros p n. unfold Takes. rewrite filter_In, own_given. reflexivity.
Qed.
