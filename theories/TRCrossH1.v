(** * SD-2.0-IX: [TRGate] is one case

    HF-X's intermediary ([HFXProxy.PRun]) has HTTP/1.1 upstream and any
    version before it.  Its records are what [TRCross] asks for
    ([pr_down], [pr_up], [pr_held]), and the facts are the same
    ([all_whole]).  So what was proved for it stands as it was
    ([step_same], [clash_same]) and is an instance of what now holds
    whatever is spoken upstream.

    - [pr_exact], [pr_is]: here [TRGate.gate_exact] and [gate_is] lose a
      premise, that no response is read before the one ahead of it is
      whole ([Straight_]).  It was needed to find the first octet of the
      response in hand, and [For_] takes that from the facts.
    - [side11], [step11]: HTTP/1.1 on both sides is one more instance, and
      its own interface ([TRActual.InStep]) says the same as the general
      one.
    - [caused_for]: whose request it is said to answer is the same. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TRAcross TROrigin TROnePlace TRActual TRFound TRLinked TRGate TRCross TRTalk.
Import ListNotations.
Set Default Goal Selector "!".

Lemma joined_ext {E L} (A A' : option nat -> @fact E L -> Prop) (M M' : @fact (option nat * E) (option nat * L) -> Prop) : (forall h f, A h f -> A' h f) -> (forall f, M f -> M' f) -> forall f, Joined A M f -> Joined A' M' f.
Proof. intros H N f J. destruct J; (constructor; auto; fail) || eauto using @J_says, @J_answers, @J_relays, @J_own, @J_stray, @J_exits. Qed.
Lemma core_iff {E L} (P Q : @fact E L -> Prop) : (forall f, P f <-> Q f) -> Core P -> Core Q.
Proof.
  intros H C. constructor.
  - intros c d A B. apply H in A, B. exact (k_line _ C _ _ A B).
  - intros m q c d x y A B D. apply H in A, B, D. exact (k_answer _ C _ _ _ _ _ _ A B D).
  - intros m q r q' A B D. apply H in A, B, D. destruct (k_cross _ C _ _ _ _ A B D) as [X Y]. split; [intros O; apply H in O; exact (X O)|]. intros q0 O. apply H in O. exact (Y _ O).
  - intros m c A B. apply H in A, B. exact (k_stray _ C _ _ A B).
  - intros m r c d A B D. apply H in A, B, D. exact (k_kind _ C _ _ _ _ A B D).
  - intros c d x A B. apply H in A, B. exact (k_life _ C _ _ _ A B).
  - intros m b b' A B. apply H in A, B. exact (k_out _ C _ _ _ A B).
Qed.
Lemma known_iff {E L} (P Q : @fact E L -> Prop) : (forall f, P f <-> Q f) -> Known P -> Known Q.
Proof.
  intros H K m r Re (q & A). apply H in Re, A. destruct (K _ _ Re (ex_intro _ _ A)) as (q' & X & Y). exists q'. split; [now apply H|]. destruct Y as [Y|(z & Y)]; [left; now apply H|right; exists z; now apply H].
Qed.

Section Same.
Variables (F : front) (G : program F) (cu : ccfg) (su : scfg) (d0 : f_st F).
Local Abbreviation Run := (PRun (F := F) G cu su d0).
Context {Ld : Type}.
Variable Dn : list (pev F) -> @fact nat Ld -> Prop.
Variable Stood : list (pev F) -> f_rs F -> @spot Ld -> Prop.
Variable Asked : list (pev F) -> nat -> @spot Ld -> Prop.
Hypothesis Fr : Front_ok F G cu su d0 Dn Stood Asked.

Definition Ups (t : list (pev F)) (c : nat) : @fact nat bool -> Prop := Wire (up_ev c t).
Definition Sent1 (t : list (pev F)) (c : nat) (q : @spot bool) (o : Origin nat) : Prop := exists y, In y (sends t) /\ sd_conn y = c /\ q = (true, qi_at (sd_inst y)) /\ origin_ F t (sd_src y) = Some o.
Definition Given1 (t : list (pev F)) (m : @spot Ld) (i : nat) (src : option (nat * @spot bool)) : Prop :=
  exists x s, In (x, s) (gives t) /\ Stood t x m /\ i = fst (f_at F x) /\ src = option_map (fun h => (h_conn h, (false, h_at h))) (in_hand F t s).

Theorem pr_down t s : Run t s -> Down_side (Dn t) (Asked t) (Sent1 t) (Given1 t).
Proof.
  intros R. constructor; [exact (fr_plain _ _ _ _ _ _ _ _ Fr t)| |exact (fun i a b => fr_place _ _ _ _ _ _ _ _ Fr _ _ i a b R)|exact (fun _ _ i j a _ => fr_owner _ _ _ _ _ _ _ _ Fr _ _ i j a R)|exact (fun i a c => fr_request _ _ _ _ _ _ _ _ Fr _ _ i a c R)].
  intros m i src q _ (x & s0 & I & S & -> & _) A. exact (fr_answer _ _ _ _ _ _ _ _ Fr _ _ _ _ _ _ R I S A).
Qed.
Theorem sent_there t s c p q : Run t s -> Core (Ups t c) -> Ups t c (Answers p q) -> exists o, Sent1 t c q o.
Proof.
  intros R C A. apply (up_core _ _ _ _ _ _ _ c R) in C. apply wire_answers in A as (g & l & w & b & nb & _ & Lb & -> & ->). destruct (rests_on _ _ _ _ _ _ _ _ _ _ _ R (proj1 C) Lb) as (j & z & _ & _ & Iz & Cz & Ez & _).
    destruct (origin_there _ _ _ _ _ _ _ _ R Iz) as (o & Oz). exists o, z. rewrite Ez. auto.
Qed.
Theorem pr_up t s : Run t s -> Log_up (Sent1 t) req1.
Proof.
  intros R. constructor.
  - intros c q o (y & _ & _ & -> & _). reflexivity.
  - intros c q o o' (y & Iy & Cy & -> & Oy) (z & Iz & Cz & E & Oz). injection E as E. destruct (up_run _ _ _ _ _ _ _ c R) as (bu & Ru). pose proof (on_begun _ _ _ _ _ _ _ c R) as Br.
    assert (P : forall w, In w (sends t) -> sd_conn w = c -> exists j, nth_error (on_ F t c) j = Some w /\ Of_req (up_ev c t) (qi_at (sd_inst w)) j).
    { intros w Iw Cw. assert (J : In w (on_ F t c)) by (apply filter_In; split; [exact Iw|now apply Nat.eqb_eq]). apply In_nth_error in J as (j & Nj). exists j. split; [exact Nj|].
      assert (Bj : nth_error (begun (up_ev c t)) j = Some (sd_inst w)) by (rewrite <- Br, nth_error_map, Nj; reflexivity). destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Bj) as (_ & _ & P1). exists (sd_inst w). split; [exact Bj|lia]. }
    destruct (P _ Iy Cy) as (j & Nj & Oj). destruct (P _ Iz Cz) as (j' & Nj' & Oj'). rewrite <- E in Oj'. rewrite (of_one _ _ _ _ _ _ _ _ Ru Oj Oj') in Nj. congruence.
Qed.
Theorem pr_side t s : Run t s -> Up_side (Ups t) (Sent1 t).
Proof. intros R. exact (up_side _ _ _ (fun c => talk1 (up_ev c t)) (pr_up _ _ R)). Qed.
Lemma sent_held t c q i : Sent1 t c q (ClientRequest i) -> exists y k v, In y (sends t) /\ sd_conn y = c /\ q = (true, qi_at (sd_inst y)) /\ sd_src y = Some k /\ nth_error (holds t) k = Some (i, v).
Proof. intros (y & I & C & E & O). destruct (sd_src y) as [k|] eqn:S; [|discriminate O]. cbn in O. destruct (nth_error (holds t) k) as [[i' v]|] eqn:N; [|discriminate O]. injection O as ->. exists y, k, v. auto. Qed.
Theorem pr_held t s : Run t s -> Held (Asked t) (Sent1 t).
Proof. intros R c q i S. apply sent_held in S as (y & k & v & _ & _ & _ & _ & N). exact (fr_held _ _ _ _ _ _ _ _ Fr _ _ _ _ R (nth_error_In _ _ N)). Qed.

(** ** The same facts *)
Local Abbreviation Whole t := (Whole_run (Dn t) (Ups t) (Asked t) (Sent1 t) (Given1 t)).
Local Abbreviation Old t := (TRGate.All F Dn Stood Asked t).
Theorem all_whole t f : Old t f <-> Whole t f.
Proof.
  assert (H : forall f, Made_of F Stood Asked t f <-> Made3 (Asked t) (Sent1 t) (Given1 t) f).
  { intros g. split.
    - intros [x src h m I S H|y k i v a I S N A|y I S].
      + refine (M_rsp _ _ _ m (fst (f_at F x)) (h_conn h) (false, h_at h) _). exists x, src. rewrite H. auto.
      + refine (M_req _ _ _ (sd_conn y) (true, qi_at (sd_inst y)) i a _ A). exists y. rewrite S. cbn. rewrite N. auto.
      + refine (M_own _ _ _ (sd_conn y) (true, qi_at (sd_inst y)) _). exists y. rewrite S. auto.
    - intros [m i c p (x & s & I & S & _ & E)|c q i a S A|c q (y & I & <- & -> & O)].
      + destruct (in_hand F t s) as [h|] eqn:H; [|discriminate E]. injection E as -> ->. exact (V_rsp _ _ _ _ _ _ _ _ I S H).
      + apply sent_held in S as (y & k & v & I & <- & -> & S & N). exact (V_req _ _ _ _ _ _ _ _ _ I S N A).
      + destruct (sd_src y) as [k|] eqn:S; [cbn in O; destruct (nth_error (holds t) k) as [[? ?]|]; discriminate O|]. exact (V_own _ _ _ _ _ I S). }
  unfold TRGate.All, Whole_run. split; apply joined_ext; try (intros [c|] g X; exact X); intros g; apply H.
Qed.
Theorem clash_same t : Core (Old t) <-> Core (Whole t).
Proof. split; apply core_iff; intros f; [apply all_whole|symmetry; apply all_whole]. Qed.
Theorem pr_exact t s : Run t s -> (Core (Old t) <-> No_clash_ (Dn t) (Ups t) (Sent1 t) (Given1 t)).
Proof. intros R. rewrite clash_same. exact (cross_exact _ _ _ _ _ (pr_down _ _ R) (pr_side _ _ R) (pr_held _ _ R)). Qed.
Theorem pr_is t s : Run t s -> (Core (Old t) /\ Known (Old t) <-> In_step (Dn t) (Ups t) (Sent1 t) (Given1 t)).
Proof.
  intros R. rewrite (cross_is _ _ _ _ _ (pr_down _ _ R) (pr_side _ _ R) (pr_held _ _ R)), clash_same.
  split; intros [A B]; (split; [exact A|]); revert B; apply known_iff; intros f; [apply all_whole|symmetry; apply all_whole].
Qed.
Theorem step_same t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (Step_ok F Dn Stood t <-> In_step (Dn t) (Ups t) (Sent1 t) (Given1 t)).
Proof. intros R St. rewrite (gate_is _ _ _ _ _ _ _ _ Fr _ _ R St). exact (pr_is _ _ R). Qed.
(** ** Whose request it answers *)
Theorem caused_for t s src h o : Run t s -> (forall c, Straight_ (up_ev c t)) -> (forall c, Core (Ups t c)) -> in_hand F t src = Some h -> (CausedBy F t h o <-> For_ (Ups t) (Sent1 t) (h_conn h) (false, h_at h) o).
Proof.
  intros R St C H. pose proof (proj1 (up_core _ _ _ _ _ _ _ (h_conn h) R) (C (h_conn h))) as (Bo & _ & En & _). split.
  - intros (j & z & (b & nb & Lb & Al) & Nz & Oz). destruct (in_hand_start _ _ _ _ _ _ _ _ _ R (St _) En H) as (g & l & w & Ig & Eg & _). destruct (rests_on _ _ _ _ _ _ _ _ _ _ _ R Bo Lb) as (j1 & z1 & (b1 & n1 & L1 & Al1) & Nz1 & Iz1 & Cz1 & Ez1 & _).
    rewrite Lb in L1. injection L1 as <- <-. destruct (up_run _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). assert (j = j1) as <- by (apply (of_one _ _ _ _ _ b _ _ Ru); [apply Al|apply Al1]; lia). rewrite Nz in Nz1. injection Nz1 as <-.
    exists (true, b). split; [rewrite <- Eg in *; exact (W_for _ _ _ _ _ _ Ig Lb)|]. exists z. rewrite Ez1. auto.
  - intros (q & A & (y & Iy & Cy & -> & Oy)). apply wire_answers in A as (g & l & w & b & nb & Ig & Lb & Eg & Eb). injection Eg as Eg. injection Eb as Eb. rewrite <- Eg in Lb. destruct (rests_on _ _ _ _ _ _ _ _ _ _ _ R Bo Lb) as (j & z & Rj & Nz & _ & _ & _ & One).
    rewrite (One _ Iy Cy Eb) in Oy. exists j, z. auto.
Qed.
End Same.

(** ** HTTP/1.1 on both sides

    Here a request stands where the server has read it, and whose response
    one is comes by counting; that the two go together is a matter of the
    client's connection being in step. *)
Section Eleven.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation Run := (PRun (F := F) G cu su jfresh).
Definition Asked11 (t : list (pev F)) (i : nat) (a : @spot bool) : Prop := exists b p, QARead.Run (std sd) cd sd (down_ev (F := F) t) b /\ Stand (down_ev (F := F) t) b i p /\ a = (true, p).
Definition Given11 (t : list (pev F)) (m : @spot bool) (i : nat) (src : option (nat * @spot bool)) : Prop :=
  exists x s h, Began cd sd t x s /\ hand_of cd sd t s = Some h /\ m = (false, ri_at x) /\ i = ri_group x /\ src = Some (h_conn h, (false, h_at h)).
Local Abbreviation Down t := (Wire (down_ev (F := F) t)).
Local Abbreviation Sent t := (Sent1 F t).
Local Abbreviation Sod := (solid_std sd).
Local Abbreviation Std := (stops_std sd).
Lemma hold_stands t s k i v : Run t s -> nth_error (holds (F := F) t) k = Some (i, v) ->
  exists b p t1 t2, QARead.Run (std sd) cd sd (down_ev (F := F) t) b /\ Stand (down_ev (F := F) t) b i p /\ t = t1 ++ PHold (F := F) i v :: t2 /\ k = List.length (holds (F := F) t1) /\ Stands_at (book_of (down_ev (F := F) t1)) i p /\ forall j, Stand (down_ev (F := F) t) b j p -> j = i.
Proof.
  intros R0 Nh. pose proof (proj2 (qa_pair_std _ _ _ _ _ _ _) R0) as R. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. destruct (held_before _ _ _ _ _ _ _ _ _ _ _ _ R Nh) as (t1 & t2 & s1 & Et & K & R1 & Sh). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1.
  destruct (shown_stand (std sd) cd sd Sod _ _ _ _ Rd1 Sh) as [(a & At) Q1]. specialize (Q1 _ At). exists (p_dn s), a, t1, t2. split; [exact Rd|].
  assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) i v :: t2)) by (rewrite Et; apply flat_map_app). rewrite Ed in *. pose proof (stand_stays (std sd) cd sd Sod Std _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det (std sd) cd sd _ _ _ Rb Rd1)) as Qi.
  split; [exact Qi|]. split; [exact Et|]. split; [exact K|]. split; [exact At|]. intros j Qj. exact (held_one (std sd) cd sd Sod (moves_std sd) Std _ _ _ _ _ _ _ _ Rd1 Sh Rd Qi Qj).
Qed.
Lemma asked_one t i a a' : Asked11 t i a -> Asked11 t i a' -> a = a'.
Proof. intros (b & p & R & S & ->) (b' & p' & R' & S' & ->). rewrite (run_det (std sd) cd sd _ _ _ R' R) in S'. now rewrite (stand_one _ _ _ _ _ S S'). Qed.
Theorem log11 t s : Run t s -> Log_down (Down t) (Asked11 t) (Sent t) (Given11 t) req1.
Proof.
  intros R0. pose proof (proj2 (qa_pair_std _ _ _ _ _ _ _) R0) as R. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. constructor.
  - intros i a (b & p & _ & _ & ->). reflexivity.
  - exact (asked_one t).
  - intros c q i j a S A A'. apply sent_held in S as (y & k & v & _ & _ & _ & _ & N). destruct (hold_stands _ _ _ _ _ R0 N) as (b & p & _ & _ & Rb & Q & _ & _ & _ & One). pose proof (asked_one _ _ _ _ A' (ex_intro _ b (ex_intro _ p (conj Rb (conj Q eq_refl))))) as ->.
    destruct A as (b' & p' & Rb' & Q' & E). injection E as <-. rewrite (run_det (std sd) cd sd _ _ _ Rb' Rb) in Q'. exact (One _ Q').
  - intros m i src q _ (x & s0 & h & B & _ & -> & -> & _) A. apply wire_answers in A as (g & l & w & a & n & I & L & E & ->). injection E as E. destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (lx & wx & Mx).
    exists (p_dn s), a. split; [exact Rd|]. split; [|reflexivity]. rewrite <- E in L. exact (stand_label (std sd) cd sd Sod Std _ _ _ _ _ Rd (gives_in _ _ _ _ Mx) L).
Qed.
Theorem up11 t s : Run t s -> Log_up (Sent t) req1.
Proof. intros R. exact (pr_up F G cu su jfresh t s R). Qed.
Theorem held11 t s : Run t s -> Held (Asked11 t) (Sent t).
Proof. intros R c q i S. apply sent_held in S as (y & k & v & _ & _ & _ & _ & N). destruct (hold_stands _ _ _ _ _ R N) as (b & p & _ & _ & Rb & Q & _). exists (true, p), b, p. auto. Qed.
Theorem side11 t s : Run t s -> Down_side (Down t) (Asked11 t) (Sent t) (Given11 t) /\ Up_side (Ups F t) (Sent t) /\ Held (Asked11 t) (Sent t).
Proof. intros R. split; [exact (down_side _ _ _ _ _ (talk1 _) (log11 _ _ R))|]. split; [exact (up_side _ _ _ (fun c => talk1 (up_ev c t)) (up11 _ _ R))|exact (held11 _ _ R)]. Qed.
(** The interface of HTTP/1.1 ([TRPublic]) says the same. *)
Theorem step11 t s : Run t s -> (forall c, Straight_ (up_ev (F := F) c t)) -> (InStep cd sd t <-> In_step (Down t) (Ups F t) (Sent t) (Given11 t)).
Proof.
  intros R0 St. pose proof (proj2 (qa_pair_std _ _ _ _ _ _ _) R0) as R. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd.
  assert (Hops : Fair_hops cd sd t <-> Core (Down t) /\ forall c, Core (Ups F t c)).
  { split.
    - intros H. split; [exact (proj2 (hop_is _ _ _ Sod _ _ Rd) (H None))|]. intros c. exact (proj2 (up_core F G cu su jfresh _ _ c R0) (H (Some c))).
    - intros [A B] [c|]; [exact (proj1 (up_core F G cu su jfresh _ _ c R0) (B c))|exact (proj1 (hop_is _ _ _ Sod _ _ Rd) A)]. }
  assert (Mark : forall x s0, Began cd sd t x s0 -> exists l w, In (x, l, w) (gives_ (down_ev (F := F) t))) by (intros x s0 B; exact (given_mark _ _ _ _ _ _ _ _ _ _ _ R (proj2 (began_put _ _ _ _ _ B)))).
  split.
  - intros (H & D & Fi). apply Hops in H as [A B]. split; [exact A|]. split; [exact B|]. split.
    + intros m i c p q (x & s0 & h & Be & Ha & -> & -> & E) An. injection E as -> ->. apply (caused_for F G cu su jfresh _ _ _ _ _ R0 St B Ha). apply (D _ _ _ Be Ha). apply wire_answers in An as (g & l & w & a & n & I & L & E & _). injection E as ->. exists a, n. exact L.
    + intros m i c p x0 y (x & s0 & h & Be & Ha & -> & -> & E) Hx Hy Ex Ey Sx Sy La. injection E as -> ->. unfold c_at in Ex, Ey. injection Ex as Ex1 Ex2. injection Ey as Ey1 Ey2. destruct (Mark _ _ Be) as (l & w & Mx). pose proof (claim_last _ _ _ Sod _ _ _ _ _ _ Rd A Mx Hx Ex1 Ex2 Sx) as El. rewrite La in El. subst l.
      destruct (up_run F G cu su jfresh _ _ (h_conn h) R0) as (bu & Ru). destruct (claim_give _ _ _ (solid_std su) _ _ _ Ru (B (h_conn h)) Hy Ey1 Sy) as (g & sg & Ig & Eg). rewrite Ey2 in Eg. exact (Fi _ _ _ _ _ _ _ Be Ha Mx Ig Eg).
  - intros (A & B & D & Fi). split; [apply Hops; auto|]. split.
    + intros x s0 h Be Ha (a & n & L). destruct (Mark _ _ Be) as (l & w & Mx). apply (caused_for F G cu su jfresh _ _ _ _ _ R0 St B Ha). refine (D (false, ri_at x) (ri_group x) _ _ (true, a) _ (W_for _ _ _ _ _ _ Mx L)). exists x, s0, h. auto.
    + intros x s0 h w g l s1 Be Ha Mx Ig Eg. destruct (up_run F G cu su jfresh _ _ (h_conn h) R0) as (bu & Ru). pose proof (gen_some _ _ _ _ _ _ Rd (gives_in _ _ _ _ Mx)) as Lx. pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)) as Lg.
      destruct (proj1 (up_core F G cu su jfresh _ _ (h_conn h) R0) (B _)) as (_ & _ & En & _). destruct (in_hand_start F G cu su jfresh _ _ _ _ R0 (St _) En Ha) as (_ & _ & _ & _ & _ & Wg).
      pose proof (began_wrote _ _ _ _ _ Be) as Wx.
      refine (Fi (false, ri_at x) (ri_group x) (h_conn h) (false, h_at h) _ _ _ (sent_claim _ _ _ _ Mx (began_wrote _ _ _ _ _ Be)) (sent_claim _ _ _ _ Ig ltac:(congruence)) eq_refl _ _ _ eq_refl); [exists x, s0, h; auto|unfold c_at; cbn; now rewrite Eg|unfold Some_unit; cbn; lia|unfold Some_unit; cbn; lia].
Qed.
End Eleven.
