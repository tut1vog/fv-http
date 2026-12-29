(** * QA-III, QA36 (file QAPace): how far the server is in a message that it
      has not taken yet

    HF-X takes a request in one event, so its state has only one place
    ([HFXRun.spos]): the end of the last request that was taken
    ([QAStage.body_atomic]).  An implementation that is in the middle of a
    message has gone farther.  Here two more kinds of step go between the
    events of [QARead.Run]:
    - [Looked z]: the octets before [z] were examined;
    - [Eaten z]: they were consumed, which is for the content alone, so
      after the header section was read.
    What came in is as before.  Both are bound by the message: nobody goes
    past what came in, nor, for the message at hand, past where the server
    itself puts its end ([fits]); and one who then takes the message takes
    at least what was examined.

    - [pace_erase], [pace_lift]: without these steps the executions are the
      ones there were, for any rule;
    - [pace_order]: taken, consumed, examined, arrived, in this order;
    - [pace_std], [pace_place]: with HF's rule the new steps never keep an
      event from happening; and what was gone over is a front part of the
      one request that lies there, with that request's octets;
    - [pace_look], [pace_eat]: any such place is reached.  So an
      implementation in the middle of a message has its counterpart, and
      the partial take that [UHfx.hx] leaves empty has a value
      ([at_hand], [any_hand]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Facts Spec SpRun Response HFOctets HFServerRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHeadAt QAFrame QARead QAKeep QABound QARefuse.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Inductive mark := Looked (z : nat) | Eaten (z : nat).
Definition gev : Type := (xev + mark)%type.
Definition erase (l : list gev) : list xev := flat_map (fun g => match g with inl e => [e] | inr _ => [] end) l.
Definition open_ (s : sconn) : Prop := s_mode s = Reading \/ exists q, s_mode s = Bodying q.

Lemma spos_up r c d b e b' : Kept b -> Step r c d b e b' -> spos (snd b) <= spos (snd b') /\ len (s_all (snd b)) <= len (s_all (snd b')).
Proof.
  unfold Kept. destruct b as [k s]. intros L (_ & -> & Fa). unfold spos in *. destruct e; cbn [xapply sapply fst snd s_all s_in xfacts] in *; rewrite ?length_app, ?length_skipn; unfold spos in *; lia.
Qed.

Section Pace.
Variables (r : rule) (fits : bytes -> nat -> Prop) (c : ccfg) (d : scfg).
(** [Paced l b x y]: [x] octets were examined and [y] consumed. *)
Inductive Paced : list gev -> cconn * sconn -> nat -> nat -> Prop :=
| P_here : Paced [] jfresh 0 0
| P_event l b x y e b' : Paced l b x y -> Step r c d b e b' -> spos (snd b') = spos (snd b) \/ x <= spos (snd b') ->
    Paced (l ++ [inl e]) b' (Nat.max x (spos (snd b'))) (Nat.max y (spos (snd b')))
| P_look l b x y z : Paced l b x y -> open_ (snd b) -> x <= z <= len (s_all (snd b)) -> (forall n, fits (s_in (snd b)) n -> z <= spos (snd b) + n) ->
    Paced (l ++ [inr (Looked z)]) b z y
| P_eat l b x y z : Paced l b x y -> (exists q, s_mode (snd b) = Bodying q) -> y <= z <= x -> Paced (l ++ [inr (Eaten z)]) b x z.

Theorem pace_erase l b x y : Paced l b x y -> Run r c d (erase l) b.
Proof. induction 1; unfold erase in *; rewrite ?flat_map_app; cbn; rewrite ?app_nil_r; [constructor|econstructor; eauto|auto|auto]. Qed.

Theorem pace_order l b x y : Paced l b x y -> spos (snd b) <= y /\ y <= x /\ x <= len (s_all (snd b)).
Proof.
  induction 1 as [|l b x y e b' P IH S _|l b x y z P IH _ L _|l b x y z P IH _ L]; [cbn; lia| |lia|lia].
  destruct (spos_up _ _ _ _ _ _ (run_kept _ _ _ _ _ (pace_erase _ _ _ _ P)) S). unfold spos in *. lia.
Qed.
Theorem pace_lift t b : Run r c d t b -> Paced (map inl t) b (spos (snd b)) (spos (snd b)).
Proof.
  induction 1 as [|t b e b' R IH S]; [exact P_here|]. destruct (spos_up _ _ _ _ _ _ (run_kept _ _ _ _ _ R) S) as (U & _).
  rewrite map_app. replace (spos (snd b')) with (Nat.max (spos (snd b)) (spos (snd b'))) by lia. exact (P_event _ _ _ _ _ _ IH S (or_intror U)).
Qed.
End Pace.
Lemma erase_lift t : erase (map inl t) = t.
Proof. induction t; [reflexivity|]. cbn in *. now f_equal. Qed.

(** ** With HF's rule *)
(** The end of the message is where the grammar puts it. *)
Definition by_text (x : bytes) (n : nat) : Prop := exists q u v, Text q u /\ x = u ++ v /\ n = len u.
Lemma tile_there l : forall a m, Tiles a l -> In m l -> exists p r, texts l = p ++ mi_text m ++ r /\ len p + a = mi_at m.
Proof.
  induction l as [|m0 l IH]; intros a m T I; [destruct I|]. destruct T as (E & T). destruct I as [->|I]; [exists [], (texts l); split; [reflexivity|cbn; lia]|].
  destruct (IH _ _ T I) as (p & r & Ep & Lp). exists (mi_text m0 ++ p), r. split; [unfold texts in *; cbn; now rewrite Ep, <- app_assoc|]. rewrite length_app. unfold mi_end in *. lia.
Qed.
Lemma reads_end px lm lv m x a m' z w q v cl : Req strict (x ++ w) q v cl -> Reads1 px lm lv m x (Some a) m' z -> z = x \/ z ++ w = v.
Proof.
  intros Rq Rd. inversion Rd as [|q0 r0 c0 m0 z0 R0 _|st a0 m0 z0 r0 _ D| |z0 a0 _| |q0 r0 c0 m0 z0 R0 _|]; subst.
  - right. symmetry. exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ Rq (req_more _ _ _ _ _ w R0))).
  - destruct D as [[D _]|[P _]]; [now left|right]. exact (passed_end strict _ _ _ _ _ eq_refl Rq (passed_more _ _ w (passed_by_passed _ _ _ P))).
  - now left.
  - right. symmetry. exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ Rq (req_more _ _ _ _ _ w R0))).
Qed.
Section Std.
Variables (c : ccfg) (d : scfg).
Lemma begun_text t b y : XRun c d t b -> In y (begun t) -> exists q, Text q (qi_text y).
Proof.
  destruct b as [k s]. intros R I. destruct (begun_sent _ _ _ _ _ R) as (us & Lu & Eb & _ & Fu). rewrite Eb in I. clear -Lu Fu I. revert I. generalize 0 at 1 as i. generalize 0 as a. revert Lu.
  induction Fu as [|q u qs us T _ IH]; intros L a i I; [destruct I|]. destruct I as [<-|I]; [exists q; exact T|]. injection L as L. exact (IH L _ _ I).
Qed.
Lemma place_text t b y : XRun c d t b -> In y (begun t) -> qi_at y = spos (snd b) -> exists w v, s_in (snd b) ++ w = qi_text y ++ v.
Proof.
  intros R I A. destruct (mades_tile ToServer _ _ _ _ R) as (T & X). assert (J : In (IReq y) (mades ToServer t)).
  { clear -I. unfold begun in I. unfold mades. apply in_flat_map in I as (e & Ie & I). apply in_flat_map. exists e. split; [exact Ie|]. destruct e; cbn in *; try destruct I as [<-|[]]; try contradiction; now left. }
  destruct (tile_there _ _ _ T J) as (p & v & Ep & Lp). cbn [mi_text mi_at] in *. destruct (ins_outs ToServer _ _ _ _ R) as (w & Ew). rewrite <- (ins_state ToServer _ _ _ _ R) in Ew. cbn [r_side] in Ew.
  destruct (suffix_of _ _ _ _ R) as (g & Eg). exists (w ++ to_go ToServer b), v. rewrite X, Ew, Eg, <- !app_assoc in Ep.
  assert (Lg : len g = len p) by (unfold spos in A; apply (f_equal (@List.length _)) in Eg; rewrite length_app in Eg; lia).
  apply (f_equal (skipn (len g))) in Ep. rewrite skipn_cut in Ep by reflexivity. rewrite Lg, skipn_cut in Ep by reflexivity. exact Ep.
Qed.
Local Abbreviation qi_end y := (qi_at y + len (qi_text y)).
(** Whoever goes on from the place of a request goes to its end. *)
Lemma move_end t b e b' y : XRun c d t b -> In y (begun t) -> qi_at y = spos (snd b) -> XStep c d b e b' -> spos (snd b') <> spos (snd b) -> spos (snd b') = spos (snd b) + len (qi_text y).
Proof.
  intros R I A S N. destruct (place_text _ _ _ R I A) as (w & v & Es). destruct (begun_text _ _ _ R I) as (q & Tx). destruct (text_reads _ _ v Tx) as (cl & Rq). rewrite <- Es in Rq.
  assert (Pe : forall z, PassedBy (k_proxy d) (s_in (snd b)) z -> z ++ w = v) by (intros z P; exact (passed_end strict _ _ _ _ _ eq_refl Rq (passed_more _ _ w (passed_by_passed _ _ _ P)))).
  pose proof (run_kept _ _ _ _ _ (run_embeds _ _ _ _ R)) as Kp. unfold Kept in Kp.
  assert (Fin : forall z, z ++ w = v -> len (s_in (snd b)) = len (qi_text y) + len z) by (intros z E; subst v; apply (f_equal (@List.length _)) in Es; rewrite !length_app in Es; lia).
  destruct b as [k s]. destruct S as (O & -> & Fa). unfold spos in *. destruct e; cbn [xapply sapply fst snd s_all s_in xfacts Occurs SOccurs server_ev] in *; try (now destruct N); rewrite ?length_app in *; try (exfalso; lia).
  - destruct O as ((_ & Rd & _) & _). destruct Fa as (_ & Ea & Le). unfold spos in Ea. set (z := skipn (e - a) (s_in s)) in *.
    assert (Z : z ++ w = v).
    { destruct (reads_end _ _ _ _ _ _ _ _ _ _ _ _ Rq Rd) as [Z|Z]; [exfalso; apply N; rewrite Z; reflexivity|exact Z]. }
    pose proof (Fin _ Z). lia.
  - destruct Fa as (Ea & Le & _). destruct O as ((_ & [(_ & P & _)|(_ & E & _)]) & _); [|exfalso; apply N; unfold spos in *; subst; rewrite Nat.sub_diag; reflexivity]. pose proof (Fin _ (Pe _ P)). lia.
Qed.

Local Abbreviation run := (Paced (std d) by_text c d).
Lemma pace_run l b x y : run l b x y -> XRun c d (erase l) b.
Proof. intros P. exact (run_returns _ _ _ _ (pace_erase _ _ _ _ _ _ _ _ P)). Qed.
Lemma begun_more t t' y : In y (begun t) -> In y (begun (t ++ t')).
Proof. unfold begun. rewrite flat_map_app. intros I. apply in_or_app. now left. Qed.
Theorem pace_place l b x y : run l b x y -> spos (snd b) < x ->
  exists y0, In y0 (begun (erase l)) /\ qi_at y0 = spos (snd b) /\ x <= qi_end y0.
Proof.
  induction 1 as [|l b x y e b' P IH S _|l b x y z P IH Op L F|l b x y z P IH _ L]; intros Lt.
  - cbn in Lt. lia.
  - pose proof (pace_run _ _ _ _ P) as R. pose proof (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ (run_embeds _ _ _ _ R))) S) as S'.
    destruct (spos_up _ _ _ _ _ _ (run_kept _ _ _ _ _ (run_embeds _ _ _ _ R)) S) as (U & _). destruct (IH ltac:(lia)) as (y0 & I & A & E).
    unfold erase. rewrite flat_map_app. fold (erase l). exists y0. split; [exact (begun_more _ _ _ I)|]. destruct (Nat.eq_dec (spos (snd b')) (spos (snd b))) as [Eq|Ne].
    + rewrite Eq. split; [exact A|]. lia.
    + pose proof (move_end _ _ _ _ _ R I A S' Ne). lia.
  - unfold erase. rewrite flat_map_app. cbn. rewrite app_nil_r. fold (erase l). pose proof (pace_run _ _ _ _ P) as R. destruct b as [k s]. cbn [snd] in *.
    assert (Ne : s_in s <> []) by (intros E; unfold spos in *; rewrite E in *; cbn in *; lia).
    destruct (reading_place _ _ _ _ _ R Op Ne) as (y0 & w & v & q & I & A & Tx & Es). exists y0. split; [exact I|]. rewrite <- (reached_run _ _ _ _ _ (run_embeds _ _ _ _ R)) in A. cbn [snd] in A. split; [exact A|].
    rewrite A. destruct (Nat.le_gt_cases (len (qi_text y0)) (len (s_in s))) as [Lu|Lu].
    + apply F. exists q, (qi_text y0), (skipn (len (qi_text y0)) (s_in s)). split; [exact Tx|]. split; [|reflexivity]. rewrite <- (firstn_skipn (len (qi_text y0)) (s_in s)) at 1. f_equal.
      apply (f_equal (firstn (len (qi_text y0)))) in Es. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) Lu), firstn_O, app_nil_r in Es. rewrite Es, firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r.
    + pose proof (run_kept _ _ _ _ _ (run_embeds _ _ _ _ R)) as Kp. unfold Kept in Kp. unfold spos in *. cbn [snd] in *. lia.
  - unfold erase. rewrite flat_map_app. cbn. rewrite app_nil_r. exact (IH Lt).
Qed.
(** No event is kept from happening. *)
Theorem pace_std l b x y e b' : run l b x y -> XStep c d b e b' -> run (l ++ [inl e]) b' (Nat.max x (spos (snd b'))) (Nat.max y (spos (snd b'))).
Proof.
  intros P S. pose proof (pace_run _ _ _ _ P) as R. pose proof (run_kept _ _ _ _ _ (run_embeds _ _ _ _ R)) as Kp. pose proof (proj2 (step_std _ _ _ _ _ Kp) S) as S'.
  apply (P_event _ _ _ _ _ _ _ _ _ _ P S'). destruct (Nat.eq_dec (spos (snd b')) (spos (snd b))) as [Eq|Ne]; [now left|right]. destruct (spos_up _ _ _ _ _ _ Kp S') as (U & _).
  destruct (Nat.lt_ge_cases (spos (snd b)) x) as [Lt|Le]; [|lia]. destruct (pace_place _ _ _ _ P Lt) as (y0 & I & A & E). rewrite (move_end _ _ _ _ _ R I A S Ne). lia.
Qed.
(** The octets gone over are that request's. *)
Theorem pace_octets l b x y : run l b x y -> spos (snd b) < x ->
  exists y0, In y0 (begun (erase l)) /\ qi_at y0 = spos (snd b) /\ x <= qi_end y0 /\ firstn (x - qi_at y0) (skipn (qi_at y0) (ins ToServer (erase l))) = firstn (x - qi_at y0) (qi_text y0).
Proof.
  intros P Lt. destruct (pace_place _ _ _ _ P Lt) as (y0 & I & A & E). exists y0. split; [exact I|]. split; [exact A|]. split; [exact E|]. pose proof (pace_run _ _ _ _ P) as R.
  destruct (place_text _ _ _ R I A) as (w & v & Es). destruct (suffix_of _ _ _ _ R) as (g & Eg). pose proof (pace_order _ _ _ _ _ _ _ _ P) as (_ & _ & La). rewrite <- (ins_state ToServer _ _ _ _ R). cbn [r_side].
  assert (Lg : spos (snd b) = len g) by (unfold spos; rewrite Eg, length_app; lia). rewrite A in *. rewrite Eg, length_app in La.
  rewrite Eg at 1. rewrite Lg at 2. rewrite skipn_cut by reflexivity. apply (f_equal (firstn (x - spos (snd b)))) in Es. rewrite !firstn_app in Es.
  rewrite (proj2 (Nat.sub_0_le _ (len (s_in (snd b))))) in Es by lia. rewrite (proj2 (Nat.sub_0_le _ (len (qi_text y0)))) in Es by lia. cbn [firstn] in Es. rewrite !app_nil_r in Es. exact Es.
Qed.
(** And every place in it is reached. *)
Theorem pace_look t b y0 z : XRun c d t b -> open_ (snd b) -> In y0 (begun t) -> qi_at y0 = spos (snd b) -> spos (snd b) <= z <= len (ins ToServer t) -> z <= qi_end y0 ->
  run (map inl t ++ [inr (Looked z)]) b z (spos (snd b)).
Proof.
  intros R Op I A L E. apply (P_look _ _ _ _ _ _ (spos (snd b))); [exact (pace_lift _ _ _ _ _ _ (run_embeds _ _ _ _ R))|exact Op|rewrite <- (ins_state ToServer _ _ _ _ R) in L; exact L|].
  intros n (q & u & v & T & Ex & ->). destruct (place_text _ _ _ R I A) as (w & v0 & Es). destruct (begun_text _ _ _ R I) as (q0 & T0).
  destruct (text_reads _ _ v0 T0) as (cl & R0). rewrite <- Es in R0. destruct (text_reads _ _ (v ++ w) T) as (cl1 & R1). rewrite app_assoc, <- Ex in R1.
  pose proof (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 R1)) as Ev. subst v0. rewrite Ex in Es. apply (f_equal (@List.length _)) in Es. rewrite !length_app in Es. lia.
Qed.
Theorem pace_eat t b y0 q z : XRun c d t b -> s_mode (snd b) = Bodying q -> In y0 (begun t) -> qi_at y0 = spos (snd b) -> spos (snd b) <= z <= len (ins ToServer t) -> z <= qi_end y0 ->
  run ((map inl t ++ [inr (Looked z)]) ++ [inr (Eaten z)]) b z z.
Proof. intros R M I A L E. apply (P_eat _ _ _ _ _ _ _ (spos (snd b))); [exact (pace_look _ _ _ _ R (or_intror (ex_intro _ q M)) I A L E)|exists q; exact M|lia]. Qed.
(** The message at hand: while its header section is read, how far that was
    examined; after it, how much was consumed. *)
Definition at_hand (s : sconn) (x y : nat) : option (nat * nat) :=
  let z := (match s_mode s with Bodying _ => y | _ => x end) in if spos s <? z then Some (spos s, z) else None.
Theorem any_hand t b y0 z : XRun c d t b -> open_ (snd b) -> In y0 (begun t) -> qi_at y0 = spos (snd b) -> spos (snd b) < z <= len (ins ToServer t) -> z <= qi_end y0 ->
  exists l x y, run l b x y /\ erase l = t /\ at_hand (snd b) x y = Some (spos (snd b), z).
Proof.
  intros R Op I A L E. assert (Lt : (spos (snd b) <? z) = true) by (apply Nat.ltb_lt; lia). assert (L2 : spos (snd b) <= z <= len (ins ToServer t)) by lia. destruct Op as [M|(q & M)].
  - eexists _, _, _. split; [exact (pace_look _ _ _ _ R (or_introl M) I A L2 E)|]. split; [unfold erase; rewrite flat_map_app; cbn; rewrite app_nil_r; apply erase_lift|]. unfold at_hand. now rewrite M, Lt.
  - eexists _, _, _. split; [exact (pace_eat _ _ _ _ _ R M I A L2 E)|]. split; [unfold erase; rewrite !flat_map_app; cbn; rewrite !app_nil_r; apply erase_lift|]. unfold at_hand. now rewrite M, Lt.
Qed.
Theorem hand_place l b x y a z : run l b x y -> at_hand (snd b) x y = Some (a, z) -> exists y0, In y0 (begun (erase l)) /\ qi_at y0 = a /\ z <= qi_end y0 /\ z <= len (ins ToServer (erase l)).
Proof.
  intros P H. unfold at_hand in H. destruct (Nat.ltb_spec (spos (snd b)) (match s_mode (snd b) with Bodying _ => y | _ => x end)) as [Lt|]; [|discriminate H]. injection H as <- <-.
  pose proof (pace_order _ _ _ _ _ _ _ _ P) as (_ & Lx & Ls). assert (Up : match s_mode (snd b) with Bodying _ => y | _ => x end <= x) by (destruct (s_mode (snd b)); lia). destruct (pace_place _ _ _ _ P ltac:(lia)) as (y0 & I & A & E). rewrite <- (ins_state ToServer _ _ _ _ (pace_run _ _ _ _ P)). cbn [r_side].
  exists y0. split; [exact I|]. split; [exact A|]. split; [exact (Nat.le_trans _ _ _ Up E)|exact (Nat.le_trans _ _ _ Up Ls)].
Qed.
End Std.
