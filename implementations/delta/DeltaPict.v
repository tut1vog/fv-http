(** * IV-XI, IV934 and IV938 (file DeltaPict): what both hops show of a list
      of rounds

    - [pict]: the observation of two hops, read off the rounds alone;
    - [shows_two]: it is what [DeltaTwo.twoV] shows of the execution that
      [DeltaSerial.serial] makes;
    - [rounds_safe]: that execution is of a straight intermediary with two
      settled connections, so [DeltaTwo.two_safe] applies, and [pict] is
      [TSafe].

    [Clean] is asked of the rounds: no response is given twice, and every
    final one is given.  No implementation is mentioned. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops.
From FvHttp Require Import HSXObs HSXNormal XOneView XOne XOneH1B XTwo XTwoEx UHfx UHfx2.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

(** ** Lists *)
Lemma at_eq {A : Type} (i : nat) (l m : list A) : l = m -> nth_error l i = nth_error m i.
Proof. intros ->. reflexivity. Qed.
Arguments at_eq {A} i {l m} _.
Lemma flat_none {A B : Type} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof. induction l as [|x l IH]; intros H; [reflexivity|]. cbn [flat_map]. rewrite (H x (or_introl eq_refl)). apply IH. intros y I. apply H. right. exact I. Qed.
Lemma tags_map {A B : Type} (f : A -> B) ll : forall i, tags i (map (map f) ll) = map (fun p => (fst p, f (snd p))) (tags i ll).
Proof. induction ll as [|l ll IH]; intros i; [reflexivity|]. cbn [map tags]. rewrite IH, map_app, !map_map. reflexivity. Qed.
Lemma tags_snd {A : Type} (ll : list (list A)) : forall i, map snd (tags i ll) = concat ll.
Proof. induction ll as [|l ll IH]; intros i; [reflexivity|]. cbn [tags concat]. rewrite map_app, IH, map_map. cbn. rewrite map_id. reflexivity. Qed.
Lemma tags_low {A : Type} (ll : list (list A)) : forall i p, In p (tags i ll) -> i <= fst p < i + length ll.
Proof.
  induction ll as [|l ll IH]; intros i p; [intros []|]. cbn [tags length]. intros [I|I]%in_app_or; [apply in_map_iff in I as (y & <- & _); cbn; lia|]. specialize (IH _ _ I). lia.
Qed.
Lemma tags_app {A : Type} (ll mm : list (list A)) : forall i, tags i (ll ++ mm) = tags i ll ++ tags (i + length ll) mm.
Proof. induction ll as [|l ll IH]; intros i; cbn [app tags length]; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH, app_assoc, <- Nat.add_succ_comm. reflexivity. Qed.
Lemma insts_tag i o a l : map (fun g => (ri_group g, ri_rsp g)) (insts i o a (map fst l) (map (@snd response bytes) l)) = map (fun x => (i, fst x)) l.
Proof. revert o a. induction l as [|[r u] l IH]; intros o a; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma gins_tag ll : forall i a, map (fun g => (ri_group g, ri_rsp g)) (gins i a ll) = tags i (map (map fst) ll).
Proof. induction ll as [|l ll IH]; intros i a; [reflexivity|]. cbn [gins map tags]. unfold gnews. rewrite map_app, IH, insts_tag, map_map. reflexivity. Qed.
Lemma row_nth {A : Type} (l : list A) m x : nth_error l m = Some x -> nth_error (row l) m = Some (m, x).
Proof.
  unfold row. intros N. assert (G : forall k (l : list A) m x, nth_error l m = Some x -> nth_error (combine (seq k (length l)) l) m = Some (k + m, x)).
  { clear. intros k l. revert k. induction l as [|y l IH]; intros k [|m] x N; try discriminate N; cbn [length seq combine nth_error] in *; [injection N as ->; rewrite Nat.add_0_r; reflexivity|]. rewrite (IH _ _ _ N), <- Nat.add_succ_comm. reflexivity. }
  exact (G 0 l m x N).
Qed.

Definition Clean (l : list round) : Prop :=
  NoDup (map dr_at (concat (map x_dn l))) /\
  forall n r, nth_error (map fst (concat (map x_up l))) n = Some r -> 200 <= rsp_status r -> In n (map dr_at (concat (map x_dn l))).

Section Pict.
Variables (cd cu : ccfg) (sd su : scfg) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (P3 : k_lv sd = Must) (P4 : c_persist cu = true) (P5 : k_persist su = true) (P6 : k_lv su = Must).
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin).
Local Notation F := (h1_front cd sd).
Local Notation G := (relay_prog cd sd Send Pass).
Local Notation Run := (PRun G cu su jfresh).
Local Notation Ok := (Valid (k_proxy sd) (k_proxy su) Send Pass).

Definition pict (l : list round) : two hobs hobs :=
  Two (obs vq vr org (map dq l) (map x_dit l)) (obs vq vr org (map uq l) (map x_up l)) (map (fun i => (i, i)) (seq 0 (length l))) true []
      (map (fun p => ((0, fst p), Relayed (0, dr_at (snd p)))) (row (concat (map x_dn l)))) true [] [].

Lemma leg_fit px (f : round -> request * bytes) (g : round -> list item) l : Forall (fun x => exists e, Leg px (fst (f x)) (snd (f x)) (g x) e) l -> Fit (map f l) (map g l).
Proof. induction 1 as [|x l (e & Tr & cl & k & O & Gr & _) _ IH]; constructor; [|exact IH]. split; [exact Tr|]. eauto. Qed.
Lemma valid_all l : Ok l -> Forall (fun x => Leg (k_proxy sd) (x_q x) (x_u x) (x_dit x) (x_de x)) l /\ Forall (fun x => Leg (k_proxy su) (x_a x) (x_v x) (x_up x) (x_ue x)) l.
Proof. induction 1 as [|done x _ [A B] _ [D U _ _]]; [split; constructor|]. split; apply Forall_app; split; auto. Qed.
Lemma valid_fit l : Ok l -> Fit (map dq l) (map x_dit l) /\ Fit (map uq l) (map x_up l).
Proof. intros V. destruct (valid_all _ V) as (A & B). split; [apply (leg_fit (k_proxy sd)); eapply Forall_impl; [|exact A]|apply (leg_fit (k_proxy su)); eapply Forall_impl; [|exact B]]; intros x H; eexists; exact H. Qed.
(** Each response given is one read, for the same exchange. *)
Lemma valid_at l : Ok l -> forall i y, In (i, y) (tags 0 (map x_dn l)) -> nth_error (tags 0 (map (map fst) (map x_up l))) (dr_at y) = Some (i, dr_of y).
Proof.
  induction 1 as [|done x _ IH _ [_ _ _ Pa]]; intros i y I; [destruct I|]. rewrite map_app, tags_app in I. rewrite !map_app, tags_app in *. apply in_app_or in I as [I|I].
  - specialize (IH _ _ I). rewrite nth_error_app1; [exact IH|]. apply nth_error_Some; intros X; discriminate (eq_trans (eq_sym IH) X).
  - cbn [map tags] in I. rewrite app_nil_r in I. apply in_map_iff in I as (y' & E & I). injection E as <- ->. rewrite Forall_forall in Pa. destruct (Pa _ I) as (N & _). rewrite length_map. rewrite !length_map in *. exact N.
Qed.

Section Exec.
Variables (l : list round) (t : list (pev F)) (s : pst F) (bu : cconn * sconn).
Hypotheses (V : Ok l) (Cn : Clean l) (Sh : Shows cd sd l t) (R : Run t s) (B : nth_error (p_up s) 0 = Some bu) (W1 : c_wait (fst (p_dn s)) = []) (W2 : c_wait (fst bu) = []).
Local Notation D := (down_ev t).
Local Notation U := (up_ev 0 t).
Lemma ex_ord : Ordinary D /\ Ordinary U.
Proof. destruct (valid_fit _ V). split; [exact (side_ordinary _ _ _ (sw_dn _ _ _ _ Sh) H)|exact (side_ordinary _ _ _ (sw_up _ _ _ _ Sh) H0)]. Qed.
Lemma ex_set : Settled D (fst (p_dn s)) /\ Settled U (fst bu).
Proof. split; [exact (side_settled _ _ _ (sw_dn _ _ _ _ Sh) _ W1)|exact (side_settled _ _ _ (sw_up _ _ _ _ Sh) _ W2)]. Qed.
Lemma run_up : XRun cu su U (fst bu, snd bu).
Proof. rewrite <- surjective_pairing. exact (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ B). Qed.

Lemma hold_nth i : i < length l -> exists q, nth_error (holds t) i = Some (i, Whole q).
Proof.
  intros L. rewrite (sw_holds _ _ _ _ Sh), nth_error_map. destruct (nth_error (map x_q l) i) as [q|] eqn:N; [|apply nth_error_None in N; rewrite length_map in N; lia]. rewrite (row_nth _ _ _ N). exists q. reflexivity.
Qed.
Lemma sends_num : map (fun x => qi_num (sd_inst x)) (sends t) = seq 0 (length l).
Proof.
  rewrite <- (map_map sd_inst qi_num). replace (map sd_inst (sends t)) with (begun U).
  - rewrite (si_begun _ _ _ (sw_up _ _ _ _ Sh)), qins_nums, length_map. reflexivity.
  - rewrite <- (sends_begun _ _ _ _ _ _ _ 0 R). f_equal. pose proof (sw_conn _ _ _ _ Sh) as C. induction C as [|x m E _ IH]; [reflexivity|]. cbn [filter]. rewrite E. cbn. f_equal. exact IH.
Qed.
Lemma send_nth i x : nth_error (sends t) i = Some x -> i < length l /\ sd_conn x = 0 /\ sd_src x = Some i /\ qi_num (sd_inst x) = i.
Proof.
  intros N. pose proof (at_eq i sends_num) as E. rewrite nth_error_map, N in E. pose proof (at_eq i (sw_sends _ _ _ _ Sh)) as E1. rewrite !nth_error_map, N in E1.
  assert (L : i < length l). { destruct (Nat.lt_ge_cases i (length l)) as [H|H]; [exact H|]. rewrite (proj2 (nth_error_None _ _)) in E by (rewrite length_seq; exact H). discriminate E. }
  rewrite (nth_error_nth' _ 0) in E, E1 by (rewrite length_seq; exact L). rewrite seq_nth in E, E1 by exact L. cbn in E, E1. injection E as E. injection E1 as E1. split; [exact L|]. split; [|auto].
  pose proof (sw_conn _ _ _ _ Sh) as C. rewrite Forall_forall in C. exact (C _ (nth_error_In _ _ N)).
Qed.
Lemma sent_for i : i < length l -> SentFor cd sd t i 0 i.
Proof.
  intros L. destruct (nth_error (sends t) i) as [x|] eqn:N.
  - destruct (send_nth _ _ N) as (_ & C & E & Q). destruct (hold_nth _ L) as (q & H). exists x, i, (Whole q). split; [exact (nth_error_In _ _ N)|auto].
  - exfalso. apply nth_error_None in N. pose proof (f_equal (@length _) sends_num) as E. rewrite length_map, length_seq in E. lia.
Qed.
Lemma ex_pairs : pairsV cd sd t = map (fun i => (i, i)) (seq 0 (length l)).
Proof.
  assert (H : forall S a n, (forall i x, nth_error S i = Some x -> a + i < length l /\ sd_conn x = 0 /\ sd_src x = Some (a + i) /\ qi_num (sd_inst x) = a + i) -> length S = n ->
    flat_map (fun x => match sd_src x with Some k => match nth_error (holds t) k with Some (i, _) => if sd_conn x =? 0 then [(i, qi_num (sd_inst x))] else [] | None => [] end | None => [] end) S = map (fun i => (i, i)) (seq a n)).
  { induction S as [|x S IH]; intros a n H E; subst n; [reflexivity|]. destruct (H 0 x eq_refl) as (L & C & Es & Q). rewrite Nat.add_0_r in *. destruct (hold_nth _ L) as (q & N). cbn [flat_map length seq map]. rewrite Es, N, C, Q. cbn [Nat.eqb app]. f_equal.
    apply (IH (Datatypes.S a)); [|reflexivity]. intros i y Ny. specialize (H (Datatypes.S i) y Ny). rewrite <- Nat.add_succ_comm in H. exact H. }
  unfold pairsV. apply (H _ 0); [exact send_nth|]. pose proof (f_equal (@length _) sends_num) as E. rewrite length_map, length_seq in E. exact E.
Qed.

(** The responses given, one by one. *)
Lemma give_nth m x s0 : nth_error (gives t) m = Some (x, s0) -> exists y h g, nth_error (tags 0 (map x_dn l)) m = Some (ri_group x, y) /\ s0 = OfHand m /\ nth_error (picks t) m = Some h /\ h_conn h = 0 /\ h_for h = ri_group x /\ h_view h = Read (dr_at y) (dr_of y) /\
  nth_error (gens U) (dr_at y) = Some g /\ ri_group g = ri_group x /\ ri_rsp g = dr_of y.
Proof.
  intros N. pose proof (at_eq m (sw_gives _ _ _ _ Sh)) as E. rewrite !nth_error_map, N in E. destruct (nth_error (seq 0 (length (tags 0 (map x_dn l)))) m) as [m'|] eqn:Em; [|discriminate E].
  assert (L : m < length (tags 0 (map x_dn l))) by (rewrite <- (length_seq (length (tags 0 (map x_dn l))) 0); apply nth_error_Some; congruence).
  rewrite (nth_error_nth' _ 0) in Em by (rewrite length_seq; exact L). rewrite seq_nth in Em by exact L. injection Em as <-. cbn [option_map snd plus] in E. injection E as ->.
  assert (Ng : nth_error (gens D) m = Some x) by (rewrite <- (h1_gives _ _ _ _ _ _ _ R), nth_error_map, N; reflexivity).
  destruct (nth_error (tags 0 (map x_dn l)) m) as [[i y]|] eqn:Nt; [|apply nth_error_None in Nt; lia].
  assert (Ei : ri_group x = i).
  { rewrite (si_gens _ _ _ (sw_dn _ _ _ _ Sh)) in Ng. pose proof (at_eq m (gins_tag (map x_dit l) 0 0)) as T. rewrite nth_error_map, Ng in T.
    replace (map (map fst) (map x_dit l)) with (map (map (fun y => fst (dr_it y))) (map x_dn l)) in T by (rewrite !map_map; apply map_ext; intros a; unfold x_dit; rewrite map_map; reflexivity).
    rewrite tags_map, nth_error_map, Nt in T. cbn in T. congruence. }
  subst i. pose proof (at_eq m (sw_picks _ _ _ _ Sh)) as P. rewrite !nth_error_map, Nt in P. destruct (nth_error (picks t) m) as [h|] eqn:Np; [|discriminate P]. cbn in P. injection P as Pc Pf Pv.
  pose proof (valid_at _ V _ _ (nth_error_In _ _ Nt)) as Nu. pose proof (at_eq (dr_at y) (gins_tag (map x_up l) 0 0)) as T. rewrite Nu, nth_error_map in T.
  rewrite <- (si_gens _ _ _ (sw_up _ _ _ _ Sh)) in T. destruct (nth_error (gens U) (dr_at y)) as [g|] eqn:Gu; [|discriminate T]. cbn in T. injection T as Tg Tr. exists y, h, g. repeat split; auto.
Qed.
Lemma ex_straight : Straight cd sd t.
Proof.
  split.
  - intros x I. apply In_nth_error in I as (i & N). destruct (send_nth _ _ N) as (_ & C & E & _). split; [exact C|congruence].
  - intros i v I. rewrite (sw_holds _ _ _ _ Sh) in I. apply in_map_iff in I as ([j q] & E & _). injection E as _ <-. exists q. reflexivity.
  - intros x s0 I. apply In_nth_error in I as (m & N). destruct (give_nth _ _ _ N) as (y & h & g & Nt & -> & Np & C & Ef & Ev & _). exists m, h, (dr_at y), (dr_of y). do 4 (split; [assumption || reflexivity|]). rewrite Ef. apply sent_for.
    pose proof (tags_low _ _ _ (nth_error_In _ _ Nt)) as Lo. rewrite length_map in Lo. cbn in Lo. lia.
  - intros m m' x x' k k' h h' n r r' N N' Np Np' E E'. destruct (give_nth _ _ _ N) as (y & h1 & g & Nt & Eo & Np1 & _ & _ & Ev & _). destruct (give_nth _ _ _ N') as (y' & h1' & g' & Nt' & Eo' & Np1' & _ & _ & Ev' & _).
    injection Eo as ->. injection Eo' as ->. rewrite Np in Np1. injection Np1 as <-. rewrite Np' in Np1'. injection Np1' as <-. rewrite E in Ev. rewrite E' in Ev'. injection Ev as -> _. injection Ev' as Ev' _.
    destruct Cn as (Nd & _). rewrite <- (tags_snd _ 0), map_map in Nd. apply (proj1 (NoDup_nth_error _) Nd); [apply nth_error_Some; rewrite nth_error_map, Nt; discriminate|]. rewrite !nth_error_map, Nt, Nt'. cbn. congruence.
Qed.
Lemma ex_settled : SettledTwo cd sd t s bu.
Proof.
  destruct ex_set as (S1 & S2). split; auto.
  - intros i L. exists i. apply sent_for. destruct S1 as (_ & E & _). rewrite E, (si_begun _ _ _ (sw_dn _ _ _ _ Sh)) in L. pose proof (f_equal (@length _) (qins_nums 0 0 (map dq l))) as Q. rewrite length_map, length_seq, length_map in Q. lia.
  - intros n y N Fy. rewrite (si_reads _ _ _ (sw_up _ _ _ _ Sh)), nth_error_map in N. destruct (nth_error (gens U) n) as [g|] eqn:Ng; [|discriminate N]. injection N as <-. change (fin_g g = true) in Fy. pose proof (proj1 (Nat.leb_le 200 _) Fy) as Fs.
    pose proof (at_eq n (gins_tag (map x_up l) 0 0)) as T. rewrite <- (si_gens _ _ _ (sw_up _ _ _ _ Sh)), nth_error_map, Ng, tags_map, nth_error_map in T. change (response * bytes)%type with item in T.
    destruct (nth_error (tags 0 (map x_up l)) n) as [[i it]|] eqn:Ti; [|discriminate T]. cbn [option_map fst snd] in T. injection T as _ T.
    assert (Tn : nth_error (map fst (concat (map x_up l))) n = Some (ri_rsp g)) by (rewrite <- (tags_snd _ 0), map_map, nth_error_map, Ti; cbn [option_map snd]; f_equal; symmetry; exact T).
    pose proof (proj2 Cn n _ Tn Fs) as I. rewrite <- (tags_snd _ 0), map_map in I. apply In_nth_error in I as (m & Nm). rewrite nth_error_map in Nm. destruct (nth_error (tags 0 (map x_dn l)) m) as [[i' y]|] eqn:Nt; [|discriminate Nm]. cbn [option_map snd] in Nm. injection Nm as Nm.
    pose proof (f_equal (@length _) (sw_gives _ _ _ _ Sh)) as Lg. rewrite !length_map, length_seq in Lg. destruct (nth_error (gives t) m) as [[x s0]|] eqn:Gm; [|apply nth_error_None in Gm; assert (m < length (tags 0 (map x_dn l))) by (apply nth_error_Some; congruence); lia].
    destruct (give_nth _ _ _ Gm) as (y1 & h & g1 & Nt1 & -> & Np & _ & _ & Ev & _). rewrite Nt in Nt1. injection Nt1 as _ <-. exists x, m, h, (dr_of y). split; [exact (nth_error_In _ _ Gm)|]. split; [exact Np|]. rewrite Ev, Nm. reflexivity.
Qed.

(** *** The records of the two hops together *)
Lemma ex_pick m x s0 y : nth_error (gives t) m = Some (x, s0) -> nth_error (tags 0 (map x_dn l)) m = Some (ri_group x, y) -> rel_ofV cd sd vq vr org t s0 = Some (Relayed (0, dr_at y)) /\ s0 = OfHand m.
Proof.
  intros N Nt. destruct (give_nth _ _ _ N) as (y1 & h & g & Nt1 & -> & Np & C & _ & Ev & Ng & _). rewrite Nt in Nt1. injection Nt1 as <-. split; [|reflexivity]. cbn [rel_ofV]. unfold pick_srcV, hand_srcV. rewrite Np, Ev, C. cbn [Nat.eqb].
  assert (Nr : nth_error (reads_in U) (dr_at y) = Some (readof g)) by (rewrite (si_reads _ _ _ (sw_up _ _ _ _ Sh)); exact (map_nth_error _ _ _ Ng)).
  rewrite Nr. destruct ex_ord as (_ & O2). destruct ex_set as (_ & S2). pose proof (normal_r vq vr org _ _ _ _ _ run_up O2 S2) as (_ & _ & _ & E & Nd). 
  assert (Q : srcof (bw (hr (DeltaHopSafe.hopV vq vr org U))) (rd_from (readof g), rd_to (readof g)) = Some (0, dr_at y)); [|rewrite Q; reflexivity].
  apply (src_of_nodup _ (dr_at y) (rrowV vr U (readof g)) Nd). rewrite <- E. cbn [DeltaHopSafe.hopV hr br]. rewrite nth_error_map, Nr. reflexivity.
Qed.
Lemma gives_len : length (gives t) = length (tags 0 (map x_dn l)).
Proof. pose proof (f_equal (@length _) (sw_gives _ _ _ _ Sh)) as E. rewrite !length_map, length_seq in E. exact E. Qed.
Theorem shows_two : twoV cd sd vq vr org t = pict l.
Proof.
  destruct (valid_fit _ V) as (F1 & F2). unfold twoV, pict. rewrite (side_obs vq vr org _ _ _ (sw_dn _ _ _ _ Sh) F1), (side_obs vq vr org _ _ _ (sw_up _ _ _ _ Sh) F2), ex_pairs.
  assert (Gs : forall m x s0, nth_error (gives t) m = Some (x, s0) -> exists y, nth_error (tags 0 (map x_dn l)) m = Some (ri_group x, y) /\ rel_ofV cd sd vq vr org t s0 = Some (Relayed (0, dr_at y)) /\ s0 = OfHand m).
  { intros m x s0 N. destruct (give_nth _ _ _ N) as (y & _ & _ & Nt & _). exists y. split; [exact Nt|exact (ex_pick _ _ _ _ N Nt)]. }
  f_equal.
  - apply forallb_forall. intros x I. apply In_nth_error in I as (i & N). destruct (send_nth _ _ N) as (_ & -> & _). reflexivity.
  - unfold relV, indexed. pose proof gives_len as Lg. rewrite <- (tags_snd (map x_dn l) 0). unfold row. rewrite length_map, <- Lg.
    assert (H : forall (gs : list (HFXRun.rinst * HFXProxy.source)) (ts : list (nat * drow)) a, length gs = length ts -> (forall m x s0, nth_error gs m = Some (x, s0) -> exists y, nth_error ts m = Some (ri_group x, y) /\ rel_ofV cd sd vq vr org t s0 = Some (Relayed (0, dr_at y))) ->
      flat_map (fun p => match rel_ofV cd sd vq vr org t (snd (snd p)) with Some r => [((0, fst p), r)] | None => [] end) (combine (seq a (length gs)) gs) = map (fun p => ((0, fst p), Relayed (0, dr_at (snd p)))) (combine (seq a (length gs)) (map snd ts))).
    { induction gs as [|[x s0] gs IH]; intros [|[i y] ts] a E H; try discriminate E; [reflexivity|]. destruct (H 0 x s0 eq_refl) as (y' & N & Er). cbn in N. injection N as _ <-. cbn [length seq combine flat_map map fst snd]. rewrite Er. cbn [app]. f_equal.
      apply IH; [injection E as E; exact E|]. intros m x' s1 N'. exact (H (S m) x' s1 N'). }
    apply H; [exact Lg|]. intros m x s0 N. destruct (Gs _ _ _ N) as (y & A & C & _). eauto.
  - apply forallb_forall. intros [x s0] I. apply In_nth_error in I as (m & N). destruct (Gs _ _ _ N) as (y & _ & Er & _). cbn [snd]. rewrite Er. reflexivity.
  - unfold dispV. apply flat_none. intros [x s0] I. apply In_nth_error in I as (m & N). destruct (Gs _ _ _ N) as (y & _ & _ & ->). reflexivity.
Qed.
End Exec.

(** ** The verdict *)
Record Full (l : list round) : Prop := {
  fu_req : forall x, In x l -> hfull (vq (length (x_u x) - length (req_body (x_q x))) (x_q x)) /\ hfull (vq (length (x_v x) - length (req_body (x_a x))) (x_a x));
  fu_rsp : forall m r, hfull (vr (Some m) r) /\ hmeth (vr (Some m) r);
  fu_final : forall m r, hfinal (vr m r) = (200 <=? rsp_status r) }.
Lemma full_views X (f : round -> request * bytes) rl l : Side X (map f l) rl -> (forall x, In x l -> hfull (vq (length (snd (f x)) - length (req_body (fst (f x)))) (fst (f x)))) ->
  (forall m r, hfull (vr (Some m) r) /\ hmeth (vr (Some m) r)) -> (forall m r, hfinal (vr m r) = (200 <=? rsp_status r)) -> FullViews vq vr X.
Proof.
  intros Sd Q R0 R1. split.
  - intros x I. rewrite (si_begun _ _ _ Sd) in I. apply qins_in in I as (_ & N). apply nth_error_In, in_map_iff in N as (y & E & I). specialize (Q _ I). rewrite E in Q. exact Q.
  - intros g m _. apply R0.
  - intros g m _. apply R0.
  - intros g m _. apply R1.
Qed.
Theorem rounds_run l : Ok l -> Clean l -> exists t s bu, Run t s /\ Ordinary (down_ev t) /\ Ordinary (up_ev 0 t) /\ Straight cd sd t /\ SettledTwo cd sd t s bu /\ twoV cd sd vq vr org t = pict l /\ Shows cd sd l t.
Proof.
  intros V Cn. destruct (serial cd cu sd su Send Pass P1 P2 P3 P4 P5 P6 l V) as (t & (Sh & s & bu & R & B & W1 & W2) & _). exists t, s, bu.
  destruct (ex_ord _ _ V Sh). split; [exact R|]. split; [assumption|]. split; [assumption|]. split; [eapply ex_straight; eassumption|]. split; [eapply ex_settled; eassumption|]. split; [eapply shows_two; eassumption|exact Sh].
Qed.
Theorem rounds_safe l : Ok l -> Clean l -> Full l -> Faithful cd sd vq vr G -> org <> Mirrored -> TSafe XTwoEx.J11 (pict l).
Proof.
  intros V Cn [Q R0 R1] Fa No. destruct (rounds_run l V Cn) as (t & s & bu & R & O1 & O2 & Sr & Se & <- & Sh).
  refine (two_safe cd cu sd su vq vr org G t s bu R O1 O2 Sr Se Fa _ _ No).
  - refine (full_views _ dq _ l (sw_dn _ _ _ _ Sh) _ R0 R1). intros x I. exact (proj1 (Q x I)).
  - refine (full_views _ uq _ l (sw_up _ _ _ _ Sh) _ R0 R1). intros x I. exact (proj2 (Q x I)).
Qed.
End Pict.
