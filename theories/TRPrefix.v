(** * SD-2.0-X: what is on record of an execution stays on record

    The facts are read off a list of events.  If more happens, are those
    that there were still there?  They are, and as they were:

    - [free_more], [conn3_more]: of a connection of HTTP/2 or HTTP/3, any
      list of events ([TRHop.wire_more] and [TRPledge.bound_more] for
      HTTP/1.1).  A claim is of what was so by some time, and that time
      stays; a longer claim for the same message comes beside it;
    - [facts_more], [units_more]: with an intermediary, for two sides that
      keep theirs ([Keeps_down], [Keeps_up]); [nine_more]: the nine pairs
      do, and so does an HTTP/1.1 server that answers in any order, with
      the source by the making ([made_keeps_up]);
    - [good3_less]: what is asked of HTTP/3 holds before if it holds after;
    - [nine_stays]: so a breach stays one, the core once broken is so for
      good, and a desync, by the definition that does not know the core,
      stays one, whatever comes after.  No later event mends any. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HXReply HXOrder TRHistOrder TRMade TRMadeVia.
From FvHttp Require Import HFH2Control HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Unit HFXH2Wire HFXH2Front HFXBack HFXBackH1 HFXBackH3 HFXBackH3Done HFXH3Free HFXH3Units HFXH3Life HFXH2Free QARead QABound TRBook TRCommon TRHop TRPledge TRStand TROnePlace TROrigin TRGate TRConn3 TRVia3 TRCross TRTalk TRBack TRBackKinds TRDesync TRDesyncThree TRExact3 TRDesyncPair TRBreach TRBreachVia TRBreachPair TRBreachCore TRFreeTwo TRFreeRun TRFreeSide TRUnits TRUnits2 TRUnits3 TRUnitsPair TRFreePair.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

Definition More {E L : Type} (P P' : @fact E L -> Prop) : Prop := forall f, P f -> P' f.
Lemma more_nth {A} (l l' : list A) k x : nth_error l k = Some x -> nth_error (l ++ l') k = Some x.
Proof. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.

(** ** HTTP/2 *)
Lemma wrote_free t t' up : exists w, wrote2 (t ++ t') up = wrote2 t up ++ w /\ Rows (len (HFXH2Free.octets (isaid (from_ up) t))) w.
Proof. unfold wrote2. rewrite isaid_app, frames_app. eexists. split; [reflexivity|]. apply frames_rows. cbn. lia. Qed.
Lemma took_free t t' up : exists w, took2 (t ++ t') up = took2 t up ++ w.
Proof. unfold took2. rewrite iread_app, frames_app. eauto. Qed.
Lemma by_front l w up n i m : In m (by_ l up n i) -> exists n', In m (by_ (l ++ w) up n' i).
Proof.
  intros I. exists (Nat.min n (len l)). unfold by_ in *. rewrite firstn_app. replace (Nat.min n (len l) - len l) with 0 by lia. cbn [firstn]. rewrite app_nil_r. rewrite <- firstn_firstn, firstn_all. exact I.
Qed.
Lemma sent_more (W W' : bool -> list frame) up i k m : Rows 0 (W' up) -> (exists w, W' up = W up ++ w) -> nth_error (sent W up i) k = Some m -> exists m', nth_error (sent W' up i) k = Some m' /\ Grown m m'.
Proof.
  intros R (w & E) N. unfold sent, by_ in *. rewrite firstn_all in *. rewrite E in R |- *. pose proof (rows_own i _ _ R) as R'. rewrite own_app in *. exact (mess_more _ _ _ _ _ _ R' N).
Qed.
Lemma sent_in t t' up i m : In m (sent (wrote2 t) up i) -> exists m', In m' (sent (wrote2 (t ++ t')) up i) /\ Grown m m'.
Proof.
  intros I. apply In_nth_error in I as (k & N). destruct (wrote_free t t' up) as (w & E & _). destruct (sent_more _ (wrote2 (t ++ t')) _ _ _ _ (frames_rows _ _ _ (le_n 0)) (ex_intro _ w E) N) as (m' & N' & G). exists m'. split; [exact (nth_error_In _ _ N')|exact G].
Qed.
Lemma begins_more t t' i f t1 : Begins2 t i f t1 -> Begins2 (t ++ t') i f t1.
Proof. intros (txt & x & k & t2 & -> & R). exists txt, x, k, (t2 ++ t'). split; [now rewrite <- app_assoc|exact R]. Qed.
Theorem free_more t t' : More (Free t) (Free (t ++ t')).
Proof.
  intros f H. inversion H as [up i n m I|up j i n m m' I I' T|i m j a I M|i m I M]; subst f; clear H.
  - destruct (wrote_free t t' up) as (w & E & _). destruct (by_front _ w _ _ _ _ I) as (n' & J). rewrite <- E in J. exact (F_said _ _ _ _ _ _ _ _ J).
  - destruct (took_free t t' up) as (w & E). destruct (by_front _ w _ _ _ _ I) as (n' & J). rewrite <- E in J. destruct (sent_in _ t' _ _ _ I') as (m2 & J' & G). refine (F_read _ _ _ _ _ _ _ _ _ _ J J' _).
    destruct T as (p & a & b & a' & b' & I1 & I2 & L). exists p, a, b, a', b'. split; [exact I1|]. split; [|exact L]. destruct G as (_ & _ & _ & Inc & _). exact (Inc _ I2).
  - destruct (sent_in _ t' _ _ _ I) as (m2 & J & Q & _). rewrite <- Q. refine (F_for _ _ _ _ _ _ _ _ J _). rewrite Q. destruct M as (t1 & r & z & k & B & Ir & Ea & W). exists t1, r, z, k. split; [exact (begins_more _ _ _ _ _ B)|]. split; [exact Ir|]. split; [exact Ea|]. destruct (wrote_free t t' true) as (w & -> & _). apply in_or_app. now left.
  - destruct (sent_in _ t' _ _ _ I) as (m2 & J & Q & _). rewrite <- Q. refine (F_none _ _ _ _ _ _ J _). rewrite Q. destruct M as (t1 & B & N). exists t1. split; [exact (begins_more _ _ _ _ _ B)|exact N].
Qed.

(** ** HTTP/3 *)
Lemma written_more w i t t' j fs : written w i t j = Some fs -> written w i (t ++ t') j = Some fs.
Proof. unfold written, sayings. rewrite flat_map_app. destruct (nth_error (flat_map _ t) j) as [x|] eqn:E; [|discriminate]. now rewrite (more_nth _ _ _ _ E). Qed.
Lemma place_ext d d' l : forall a n, (forall j, n <= j < n + len l -> d j = d' j) -> place a n d l = place a n d' l.
Proof.
  induction l as [|[txt u] l IH]; intros a n H; [reflexivity|]. cbn [place]. rewrite (IH (a + len txt) (S n)) by (intros j J; apply H; cbn [List.length]; lia). rewrite (H n) by (cbn [List.length]; lia). reflexivity.
Qed.
(** By a time that has passed, the same is written. *)
Lemma wrote_same up i t t' t1 t2 : t = t1 ++ t2 -> wrote3 up i (t ++ t') t1 = wrote3 up i t t1.
Proof.
  intros ->. unfold wrote3. apply place_ext. intros j J. rewrite said_sayings, length_map in J. unfold written, sayings. rewrite !xs_app, !flat_map_app. rewrite <- app_assoc. rewrite !(nth_error_app1 (flat_map _ (xs t1))) by (unfold sayings in J; lia). reflexivity.
Qed.
Lemma full_more t t' up i : Below (full3 t up i) (full3 (t ++ t') up i).
Proof. unfold full3, wrote3. rewrite (xs_app t t'), said_app. apply place_below. intros j fs _. apply written_more. Qed.
Lemma full_nth t t' i k f z la h : nth_error (spans3 false 0 (full3 t false i)) k = Some (f, z, la, h) -> exists z' h', nth_error (spans3 false 0 (full3 (t ++ t') false i)) k = Some (f, z', la, h').
Proof.
  intros N. destruct (spans3_up false false 0 0 _ _ (le_n 0) (full_more t t' false i) 0 k f z la h (place_sorted _ _ _ _) ltac:(discriminate) N) as (z' & h' & N' & _). eauto.
Qed.
Lemma starts_more t t' i f t1 : Starts_at t i f t1 -> Starts_at (t ++ t') i f t1.
Proof. intros (txt & u & fs & t2 & -> & R). exists txt, u, fs, (t2 ++ t'). split; [now rewrite <- app_assoc|exact R]. Qed.
Lemma decodes_more w i t t' d : Decodes w i (xs t) d -> Decodes w i (xs (t ++ t')) d.
Proof. intros H j fs E. destruct (H _ _ E) as (s & f & I & S). exists s, f. split; [rewrite xs_app; apply in_or_app; now left|exact S]. Qed.
Lemma asked_more i t t' : Asked_by i t -> Asked_by i (t ++ t').
Proof. intros (x & I & M). exists x. split; [rewrite xs_app, heard_app; apply in_or_app; now left|exact M]. Qed.
(** A response that was begun with a request there is not begun again. *)
Lemma asked_stays t t' i f z l h : In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> ~ Unasked_at t i f -> ~ Unasked_at (t ++ t') i f.
Proof.
  intros I N (t1 & (txt & u & fs & t2 & E & Mu & Le) & Na). destruct (made_asked _ _ _ _ _ _ I N) as (t0 & (txt0 & u0 & fs0 & t3 & E0 & _) & A0).
  apply app_eq_app in E as (r & [(-> & E)|(-> & E)]).
  - destruct r as [|e r]; [|injection E as <- E; apply N; exists t1; split; [exists txt, u, fs, r; auto|exact Na]]. rewrite app_nil_r in *. apply Na. rewrite E0. now apply asked_more.
  - apply Na. rewrite E0, <- app_assoc. now apply asked_more.
Qed.
Theorem conn3_more t t' : More (Conn3 t) (Conn3 (t ++ t')).
Proof.
  intros f H. inversion H as [up i t1 t2 m Q E I|up i t1 t2 m Q E I|up i t1 t2 a z Q E N I|up i t1 t2 d m Q E D I|up i t1 t2 d m Q E D I|i a z l h Q I N|i a z l h Q I N]; subst f; clear H.
  - rewrite <- (wrote_same _ _ _ t' _ _ E) in I. refine (N_said _ _ _ t1 (t2 ++ t') _ Q _ I). rewrite E. symmetry. apply app_assoc.
  - rewrite <- (wrote_same _ _ _ t' _ _ E) in I. refine (N_fin _ _ _ t1 (t2 ++ t') _ Q _ I). rewrite E. now rewrite <- app_assoc.
  - rewrite <- (wrote_same _ _ _ t' _ _ E) in I. refine (N_reset _ _ _ t1 (t2 ++ t') _ _ Q _ N I). rewrite E. now rewrite <- app_assoc.
  - refine (N_read _ _ _ t1 (t2 ++ t') _ _ Q _ (decodes_more _ _ _ t' _ D) I). rewrite E. symmetry. apply app_assoc.
  - refine (N_done _ _ _ t1 (t2 ++ t') _ _ Q _ (decodes_more _ _ _ t' _ D) I). rewrite E. now rewrite <- app_assoc.
  - pose proof (asked_stays _ t' _ _ _ _ _ I N) as N'. apply In_nth_error in I as (k & I). destruct (full_nth _ t' _ _ _ _ _ _ I) as (z' & h' & J). exact (N_for _ _ _ _ _ _ Q (nth_error_In _ _ J) N').
  - apply In_nth_error in I as (k & I). destruct (full_nth _ t' _ _ _ _ _ _ I) as (z' & h' & J). exact (N_none _ _ _ _ _ _ Q (nth_error_In _ _ J) (unasked_stays _ _ _ _ N)).
Qed.
Lemma good3_less t t' : Good3 (t ++ t') -> Good3 t.
Proof.
  intros (A & B & C). split; [|split].
  - intros w s s' fs fs' f f' j I I'. apply (A w s s' fs fs' f f' j); rewrite xs_app; apply in_or_app; now left.
  - intros w i t1 t2 E. specialize (B w i t1 (t2 ++ t') ltac:(rewrite E, <- app_assoc; reflexivity)). rewrite xs_app, heard_app in B. now apply app_eq_nil in B.
  - intros w i x I. apply (C w i x). rewrite xs_app, said_app. apply in_or_app. now left.
Qed.

(** ** Two sides *)
Record Keeps_down (a : side_down) : Prop := {
  kd_facts : forall l l' d, FRun (dw_F a) (dw_0 a) (l ++ l') d -> More (dw_K a l) (dw_K a (l ++ l'));
  kd_stood : forall l l' d x m, FRun (dw_F a) (dw_0 a) (l ++ l') d -> dw_Stood a l x m -> dw_Stood a (l ++ l') x m;
  kd_asked : forall l l' d i q, FRun (dw_F a) (dw_0 a) (l ++ l') d -> dw_Asked a l i q -> dw_Asked a (l ++ l') i q;
  kd_good : forall l l', dw_Good a (l ++ l') -> dw_Good a l }.
Record Keeps_up (b : side_up) : Prop := {
  ku_facts : forall l l' s, BConn (uw_B b) (l ++ l') s -> More (uw_K b l) (uw_K b (l ++ l'));
  ku_good : forall l l', uw_Good b (l ++ l') -> uw_Good b l }.
Section Sides.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)).
Hypothesis Ka : Keeps_down a.
Hypothesis Kb : Keeps_up b.
Local Abbreviation event := (bev (dw_F a) (uw_B b)).
Lemma downs_app (t t' : list event) : downs_b (t ++ t') = downs_b t ++ downs_b t'. Proof. apply flat_map_app. Qed.
Lemma ups_app c (t t' : list event) : ups_b c (t ++ t') = ups_b c t ++ ups_b c t'. Proof. apply flat_map_app. Qed.
Lemma holds_app (t t' : list event) : holds_b (t ++ t') = holds_b t ++ holds_b t'. Proof. apply flat_map_app. Qed.
Lemma picks_app (t t' : list event) : picks_b (t ++ t') = picks_b t ++ picks_b t'. Proof. apply flat_map_app. Qed.
Lemma sent_stays (t t' : list event) c q o : SentB (dw_F a) (uw_B b) (uw_q b) t c q o -> SentB (dw_F a) (uw_B b) (uw_q b) (t ++ t') c q o.
Proof.
  intros (x & I & Ec & Eq & O). exists x. split; [unfold sends_b; rewrite flat_map_app; apply in_or_app; now left|]. split; [exact Ec|]. split; [exact Eq|]. unfold origin_b in *. destruct (sn_src x) as [k|]; [|exact O].
  rewrite holds_app. destruct (nth_error (holds_b t) k) as [y|] eqn:N; [|discriminate O]. now rewrite (more_nth _ _ _ _ N).
Qed.
(** Where a response is made of one in hand. *)
Lemma given_stays (t t' : list event) d m i c p : FRun (dw_F a) (dw_0 a) (downs_b (t ++ t')) d -> GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t m i (Some (c, p)) -> GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) (t ++ t') m i (Some (c, p)).
Proof.
  intros R (x & s & I & S & Ei & E). exists x, s. split; [unfold gives_b; rewrite flat_map_app; apply in_or_app; now left|]. split; [rewrite downs_app in *; exact (kd_stood _ Ka _ _ _ _ _ R S)|]. split; [exact Ei|].
  unfold hand_b in *. destruct s as [|k|]; try discriminate E. rewrite picks_app. destruct (nth_error (picks_b t) k) as [h|] eqn:N; [|discriminate E]. now rewrite (more_nth _ _ _ _ N).
Qed.
Theorem facts_more t t' s : BRun G (dw_0 a) (t ++ t') s -> More (facts_all a b t) (facts_all a b (t ++ t')).
Proof.
  intros R. pose proof (down_part _ _ _ _ _ _ R) as D.
  assert (S : forall h, More (side_ (dw_K a (downs_b t)) (fun c => uw_K b (ups_b c t)) h) (side_ (dw_K a (downs_b (t ++ t'))) (fun c => uw_K b (ups_b c (t ++ t'))) h)).
  { intros [c|] f H; cbn [side_] in *.
    - destruct (up_part_all _ _ _ _ _ _ c R) as (u & U). rewrite ups_app in *. inversion H; subst; constructor; now apply (ku_facts _ Kb _ _ _ U).
    - rewrite downs_app in *. inversion H; subst; constructor; now apply (kd_facts _ Ka _ _ _ D). }
  intros f H. unfold facts_all, AllB, Whole_run in *. inversion H as [h c X|h m q X|h m X|h m w X|m r X|m X]; subst f; clear H; [apply J_says|apply J_answers|apply J_stray|apply J_exits|apply J_relays|apply J_own]; try (now apply S).
  - inversion X as [m0 i c p Gv|c q i a0 Se As|]; subst.
    + apply (M_rsp _ _ _ _ i). exact (given_stays _ _ _ _ _ _ _ D Gv).
    + apply (M_req _ _ _ _ _ i); [now apply sent_stays|]. rewrite downs_app in *. exact (kd_asked _ Ka _ _ _ _ _ D As).
  - inversion X; subst. apply M_own. now apply sent_stays.
Qed.
End Sides.

(** ** The sides there are *)
Section H1.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Lemma wire_keeps t t' : More (Wire_ r cc sc t) (Wire_ r cc sc (t ++ t')).
Proof. intros f [H|(a & n & B & ->)]; [left; now apply wire_more|right; exists a, n; split; [now apply bound_more|reflexivity]]. Qed.
Variables (So : Solid r) (Mo : Moves r) (St : Stops r).
Lemma one_keeps : Keeps_down (down_one r cc sc So Mo St).
Proof.
  constructor; [intros l l' d _; apply wire_keeps| | |intros l l' _; exact I].
  - intros l l' d x m _ [-> L]. split; [reflexivity|]. exact (Nat.lt_le_trans _ _ _ L (wrote_more l l')).
  - intros l l' d i q R (b & p & Rb & Sb & ->). apply frun_rule in R. exists d, p. split; [exact R|]. split; [|reflexivity]. exact (stand_stays r cc sc So St _ _ _ _ _ _ Rb R Sb (fun b1 R1 => run_det r cc sc _ _ _ R1 Rb)).
Qed.
Lemma one_keeps_up : Keeps_up (up_one r cc sc So).
Proof. constructor; [intros l l' s _; apply wire_keeps|intros l l' _; exact I]. Qed.
End H1.
Lemma ievs_app l l' : ievs_of (l ++ l') = ievs_of l ++ ievs_of l'. Proof. apply flat_map_app. Qed.
Lemma cevs_app l l' : cevs_of (l ++ l') = cevs_of l ++ cevs_of l'. Proof. apply flat_map_app. Qed.
Lemma find_more {A} (p : A -> bool) l w : find p (l ++ w) = match find p l with Some x => Some x | None => find p w end.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (p x); [reflexivity|exact IH]. Qed.
Lemma begun_app l w a i b : Rows b w -> a < b -> begun_on (l ++ w) a i = begun_on l a i.
Proof.
  intros R L. unfold begun_on. rewrite find_more. destruct (find _ l) as [x|]; [reflexivity|]. destruct (find _ w) as [[[[a0 z0] j] k]|] eqn:F; [|reflexivity]. apply find_some in F as [I E]. cbn in E. apply Nat.eqb_eq in E as ->. destruct (rows_low _ _ _ _ _ _ R I). lia.
Qed.
Lemma iread_app_len t up m i : In m (mess_of up (own i (took2 t up))) -> m_a m < len (HFXH2Free.octets (iread (other (from_ up)) t)).
Proof.
  intros I. destruct (mess_fits _ _ _ _ (rows_own i _ _ (frames_rows _ 0 0 (le_n 0))) I) as (_ & _ & _ & b & J).
  destruct (mess_frames _ _ _ I _ _ J) as (k & K). apply own_in in K. pose proof (frames_high _ _ _ _ _ _ K). destruct (rows_low _ _ _ _ _ _ (frames_rows _ 0 0 (le_n 0)) K). lia.
Qed.
Lemma frun_prefix F d0 l l' d : FRun F d0 (l ++ l') d -> exists d1, FRun F d0 l d1.
Proof.
  revert d. induction l' as [|e l' IH] using rev_ind; intros d R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|l0 d0' e0 d1 R0 _ E]; [destruct (l ++ l'); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0).
Qed.
Lemma free_keeps Fit : Keeps_down (down_free Fit).
Proof.
  constructor; [intros l l' d _; cbn; unfold Dn2f; rewrite ievs_app; apply free_more| | |intros l l' _; exact I].
  - intros l l' d x m _ (y & N & ->). change (Stood2f (l ++ l') x ((fst (fst x), false), m_a y)). unfold Stood2f. rewrite ievs_app. destruct (wrote_free (ievs_of l) (ievs_of l') false) as (w & E & _). destruct (sent_more _ (wrote2 (ievs_of l ++ ievs_of l')) _ _ _ _ (frames_rows _ _ _ (le_n 0)) (ex_intro _ w E) N) as (y' & N' & Q & _). exists y'. now rewrite Q.
  - intros l l' d i q R (m & I & ->). change (Asked2f (l ++ l') i ((begun_on (wrote2 (ievs_of l) true) (m_a m) i, true), m_a m)). unfold Asked2f. rewrite ievs_app. destruct (took_more _ (ievs_of l') true _ _ I) as (m' & I' & E). exists m'. split; [exact I'|]. rewrite E.
    destruct (frun_prefix _ _ _ _ _ R) as (d1 & R1). destruct (read_octets _ _ Server (proj2 (front_free _ _ _ R1))) as (z & Ez). pose proof (iread_app_len _ _ _ _ I) as L. destruct (wrote_free (ievs_of l) (ievs_of l') true) as (w & -> & Rw).
    rewrite (begun_app _ _ _ _ _ Rw); [reflexivity|]. change (from_ true) with Client. change (other Server) with Client in Ez. change (other (from_ true)) with Server in L. rewrite Ez, length_app. lia.
Qed.
Lemma free_keeps_up : Keeps_up up_free.
Proof. constructor; [intros l l' s _; apply free_more|intros l l' _; exact I]. Qed.
Lemma three_keeps : Keeps_down down_three.
Proof.
  constructor.
  - intros l l' d _. cbn. unfold Dn3_. rewrite cevs_app. apply conn3_more.
  - intros l l' d x m _ (Q & f & z & la & h & N & ->). change (Stood3_ (l ++ l') x ((fst (fst x), false), f)). split; [exact Q|]. rewrite cevs_app. destruct (full_nth _ (cevs_of l') _ _ _ _ _ _ N) as (z' & h' & N'). exists f, z', la, h'. split; [exact N'|reflexivity].
  - intros l l' d i q _ H. exact H.
  - intros l l'. cbn. rewrite cevs_app. apply good3_less.
Qed.
Lemma three_keeps_up : Keeps_up up_three.
Proof. constructor; [intros l l' s _; apply conn3_more|exact good3_less]. Qed.

(** An HTTP/1.1 server that answers in any order, the source by the making:
    [TRMade.source_kept_on] is the part that is not plain. *)
Lemma made_keeps_up hd g o c d Te Pl : Keeps_up (up_made hd g o c d Te Pl).
Proof.
  constructor; [|intros l l' _; exact I]. intros l l' s C. pose proof (conn_any _ _ _ _ _ _ _ C) as R. intros f [H|(a & n & (t1 & t2 & E & P) & ->)].
  - left. inversion H as [f0 E W|x j k M N|x M|x cl f0 t1 t2 E N]; subst.
    + apply S_wire; [exact E|]. rewrite wire_app. now apply wire_more.
    + refine (source_kept_on hd g o c d Te Pl _ _ _ _ _ R _). exact (S_for _ _ _ _ M N).
    + apply none_kept_on. exact (S_none _ _ M).
    + refine (source_kept_on hd g o c d Te Pl _ _ _ _ _ R _). exact (S_early _ _ _ _ _ _ eq_refl N).
  - right. exists a, n. split; [|reflexivity]. exists t1, (t2 ++ wire l'). split; [|exact P]. rewrite wire_app, E. symmetry. apply app_assoc.
Qed.

(** Behind any side: the core, and no desync.  [TRMadeVia.made_exact] asked
    for [Given_labelled]. *)
Theorem made_told hd g o c d Te Pl (a : side_down) (G : plan (dw_F a) (uw_B (up_made hd g o c d Te Pl))) t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) ->
  (Core (facts_all a (up_made hd g o c d Te Pl) t) <-> ~ Desync (told_all a (up_made hd g o c d Te Pl) t)).
Proof. intros R Gd. exact (sides_told_core a (up_made hd g o c d Te Pl) G t s R Gd (fun _ => I)). Qed.

(** ** The nine pairs *)
Section Nine.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Variable Fit : nat -> list answer2 -> list meaning -> Prop.
Local Abbreviation Dn := (down_any rd cd sd Sd Md Td Fit).
Local Abbreviation Up := (up_any ru cu su Su).
Lemma any_keeps v : Keeps_down (Dn v).
Proof. destruct v; [apply one_keeps|apply free_keeps|exact three_keeps]. Qed.
Lemma any_keeps_up v : Keeps_up (Up v).
Proof. destruct v; [apply one_keeps_up|exact free_keeps_up|exact three_keeps_up]. Qed.
Variables (vd vu : version) (G : plan (dw_F (Dn vd)) (uw_B (Up vu))) (t t' : list (bev (dw_F (Dn vd)) (uw_B (Up vu)))) (s : bst (dw_F (Dn vd)) (uw_B (Up vu))).
Hypothesis R : BRun G (dw_0 (Dn vd)) (t ++ t') s.
Local Abbreviation Facts := (facts_all (Dn vd) (Up vu)).
Local Abbreviation Units := (nine_facts rd ru cd sd cu su Sd Md Td Su Fit vd vu).
Theorem nine_more : More (Facts t) (Facts (t ++ t')).
Proof. exact (facts_more _ _ G (any_keeps vd) (any_keeps_up vu) _ _ _ R). Qed.
Lemma took_more_all l p n : Took_all (Dn vd) (Up vu) (took_dn rd cd sd Sd Md Td Fit vd) (took_up ru cu su Su vu) t l p n -> Took_all (Dn vd) (Up vu) (took_dn rd cd sd Sd Md Td Fit vd) (took_up ru cu su Su vu) (t ++ t') l p n.
Proof.
  destruct l as [[c|] [x|x]]; cbn [Took_all]; try tauto; intros [E H]; (split; [exact E|]).
  - rewrite ups_app. destruct vu; cbn in *; [exact H|now apply took2_stays|now apply took_stays].
  - rewrite downs_app. destruct vd; cbn in *; [exact H|rewrite ievs_app; now apply took2_stays|rewrite cevs_app; now apply took_stays].
Qed.
Lemma unsent_more_all l p : Unsent_all (Dn vd) (Up vu) (unsent_dn rd cd sd Sd Md Td Fit vd) (unsent_up ru cu su Su vu) t l p -> Unsent_all (Dn vd) (Up vu) (unsent_dn rd cd sd Sd Md Td Fit vd) (unsent_up ru cu su Su vu) (t ++ t') l p.
Proof.
  destruct l as [[c|] [x|x]]; cbn [Unsent_all]; try tauto; intros H.
  - rewrite ups_app. destruct vu; cbn in *; [exact H|now apply unsent2_stays|now apply unsent_stays].
  - rewrite downs_app. destruct vd; cbn in *; [exact H|rewrite ievs_app; now apply unsent2_stays|rewrite cevs_app; now apply unsent_stays].
Qed.
Theorem units_more : More (Units t) (Units (t ++ t')).
Proof.
  intros f H. inversion H as [f0 X|l p n X|l p X]; subst; [apply U_old; inversion X; subst; constructor; now apply nine_more|apply U_took; now apply took_more_all|apply U_none; now apply unsent_more_all].
Qed.
(** What is broken stays broken. *)
Theorem nine_stays : (Breach (Units t) -> Breach (Units (t ++ t'))) /\ (~ Core (Units t) -> ~ Core (Units (t ++ t'))) /\ (~ Core (Facts t) -> ~ Core (Facts (t ++ t'))).
Proof.
  split; [exact (breach_more _ _ units_more)|]. split; intros N C; apply N; [exact (core_less _ _ units_more C)|exact (core_less _ _ nine_more C)].
Qed.
(** By the definition of a desync, which does not know the core. *)
Theorem desync_stays : dw_Good (Dn vd) (downs_b (t ++ t')) -> (forall c, uw_Good (Up vu) (ups_b c (t ++ t'))) ->
  (Desync (told_all (Dn vd) (Up vu) t) -> Desync (told_all (Dn vd) (Up vu) (t ++ t'))) /\
  (nine_desync rd ru cd sd cu su Sd Md Td Su Fit vd vu t -> nine_desync rd ru cd sd cu su Sd Md Td Su Fit vd vu (t ++ t')).
Proof.
  intros Gd Gu. destruct (brun_prefix _ _ _ _ _ _ _ R) as (s0 & R0).
  assert (Gd0 : dw_Good (Dn vd) (downs_b t)) by (rewrite downs_app in Gd; exact (kd_good _ (any_keeps vd) _ _ Gd)).
  assert (Gu0 : forall c, uw_Good (Up vu) (ups_b c t)) by (intros c; specialize (Gu c); rewrite ups_app in Gu; exact (ku_good _ (any_keeps_up vu) _ _ Gu)).
  split; intros H.
  - apply (nine_breach _ _ _ _ _ _ Sd Md Td Su Fit vd vu G _ _ R Gd Gu). apply (breach_more _ _ nine_more). exact (proj2 (nine_breach _ _ _ _ _ _ Sd Md Td Su Fit vd vu G _ _ R0 Gd0 Gu0) H).
  - apply (nine_units _ _ _ _ _ _ Sd Md Td Su Fit vd vu G _ _ R Gd Gu). apply (breach_more _ _ units_more). exact (proj2 (nine_units _ _ _ _ _ _ Sd Md Td Su Fit vd vu G _ _ R0 Gd0 Gu0) H).
Qed.
End Nine.
