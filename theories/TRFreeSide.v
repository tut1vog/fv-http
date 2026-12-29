(** * SD-2.0-X: HTTP/2 at an intermediary, each end reading for itself (SD2-F46)

    [HFXH2Front] and [HFXBackH2] have the two ends of a connection at one
    over what each frame is.  So of an intermediary with HTTP/2 the core
    could not but hold on the connection itself.  Here the connection is
    [HFXH2Free]: the octets are what is carried, and each end has its own
    account of them; the stream too.

    - [free_front]: the intermediary is the server.  What it has in hand is
      what it has read on a stream; [free_back]: it is the client.  What
      the content of a request or a response is to be, for what it was made
      of, is left to a relation ([Fit]) or to the plan;
    - [begun_on]: where a request begins that the intermediary has on a
      stream: on that where its client began a frame there, if it did.  If
      not it is on the one where it was taken to be, and nothing is asked
      of the execution;
    - [down2f_ok], [up2f_ok]: what [TRBack] asks of the two;
    - [down_free], [up_free]: they are sides for [TRDesyncPair], and
      nothing is asked of either ([dw_Good] and [uw_Good] are [True]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Front HFXProxy HFXBack TRCommon TRHop TROrigin TRGate TRCross TRBack TRBackKinds TRDesync TRDesyncVia TRDesyncPair TRBreach TRBreachPair TRFreeTwo TRFreeRun.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** Where a request begins *)
Definition begun_on (l : list frame) (a i : nat) : nat := match find (fun x : frame => fst (fst (fst x)) =? a) l with Some x => snd (fst x) | None => i end.
Lemma begun_there l b a z j k i : Rows b l -> In (a, z, j, k) l -> begun_on l a i = j.
Proof.
  intros R I. unfold begun_on. destruct (find (fun x : frame => fst (fst (fst x)) =? a) l) as [[[[a' z'] j'] k']|] eqn:F.
  - apply find_some in F as [I' E]. cbn in E. apply Nat.eqb_eq in E as ->. destruct (rows_low _ _ _ _ _ _ R I), (rows_low _ _ _ _ _ _ R I'). cbn. exact (proj1 (rows_one _ _ _ _ _ _ _ _ _ _ a R I' I ltac:(lia) ltac:(lia))).
  - apply (find_none _ _ F) in I. cbn in I. rewrite Nat.eqb_refl in I. discriminate I.
Qed.
Definition on_ (i : nat) (l : list (bytes * meaning)) : list meaning := filter (fun x => match x with Some (j, _) => j =? i | None => false end) (map snd l).
Definition req2 (m : @spot line2f) : Prop := snd (fst m) = true.

(** ** The facts of a connection *)
Lemma begins_one t m1 m2 t1 t2 : Begins2 t (fst m1) (snd m1) t1 -> Begins2 t (fst m2) (snd m2) t2 -> snd m1 = snd m2 -> t1 = t2.
Proof.
  intros (x1 & y1 & k1 & r1 & E1 & N1 & _ & L1) (x2 & y2 & k2 & r2 & E2 & N2 & _ & L2) E. rewrite <- L1, <- L2 in E. clear L1 L2. rewrite E1 in E2. clear E1. revert t2 E2 E.
  induction t1 as [|e t1 IH]; intros [|e' t2] E2 E; [reflexivity| | |]; cbn [app] in E2.
  - exfalso. injection E2 as <- _. destruct x1; [now destruct N1|]. cbn in E. lia.
  - exfalso. injection E2 as -> _. destruct x2; [now destruct N2|]. cbn in E. lia.
  - injection E2 as <- E2. f_equal. apply (IH _ E2). change (e :: t1) with ([e] ++ t1) in E. change (e :: t2) with ([e] ++ t2) in E. rewrite !isaid_app, !octets_app, !length_app in E. lia.
Qed.
Lemma mess_one_req r m m' : In m (mess_of true r) -> In m' (mess_of true r) -> m = m'.
Proof.
  destruct r as [|[[a z] [im f|]] r]; try (intros []; fail). cbn [mess_of negb andb]. destruct (if f then _ else _) as [[y e] fr]. now intros [<-|[]] [<-|[]].
Qed.
Lemma mess_last_req r m : In m (mess_of true r) -> m_last m = true.
Proof. destruct r as [|[[a z] [im f|]] r]; try (intros []; fail). cbn [mess_of negb andb]. destruct (if f then _ else _) as [[y e] fr]. now intros [<-|[]]. Qed.
Theorem talk2f t : Talk (Free t) req2.
Proof.
  constructor.
  - intros m r H. inversion H.
  - intros p q H. apply answers2 in H as (i & x & j & a & _ & _ & _ & ->). reflexivity.
  - intros p q Q H. apply answers2 in H as (i & x & j & a & _ & _ & -> & _). discriminate Q.
  - intros p q q' H H'. apply answers2 in H as (i & x & j & a & _ & M & -> & ->), H' as (i' & x' & j' & a' & _ & M' & E & ->). injection E as <- E.
    destruct M as (t1 & r & z & k & B & I & Ea & W), M' as (t2 & r' & z' & k' & B' & I' & Ea' & W'). cbn [fst snd] in *. assert (t1 = t2) as <- by exact (begins_one _ (i, m_a x) (i, m_a x') _ _ B B' E). rewrite (mess_one_req _ _ _ I I') in Ea. rewrite Ea in Ea'. subst a'.
    pose proof (frames_rows (isaid (from_ true) t) 0 0 (le_n 0)) as R. destruct (rows_low _ _ _ _ _ _ R W), (rows_low _ _ _ _ _ _ R W'). destruct (rows_one _ _ _ _ _ _ _ _ _ _ a R W W' ltac:(lia) ltac:(lia)) as [-> _]. reflexivity.
  - intros p q S H. apply answers2 in H as (i & x & j & a & _ & M & -> & _). apply stray2 in S as (i' & x' & _ & U & E). injection E as <- E.
    destruct M as (t1 & r & z & k & B & I & _), U as (t2 & B' & N). cbn [fst snd] in *. assert (t1 = t2) as <- by exact (begins_one _ (i, m_a x) (i, m_a x') _ _ B B' E). rewrite N in I. destruct I.
  - intros a c Q H <- _. unfold req2, c_at in Q. destruct (says2 _ _ _ _ _ H) as [(up & i & n & m & -> & I)|(up & j & i & n & m & m' & -> & I & _)]; cbn in Q |- *; subst up; exact (mess_last_req _ _ I).
Qed.

(** ** Behind the intermediary *)
Record rs2f := Rs2f { r2_on : nat; r2_at : nat * nat; r2_has : list meaning }.
Definition asks2f (past : list iev) (e : iev) : option (nat * nat) := match e with
  | ISay Client (_ :: _) x => match kind_of x with
      | Some (i, KMsg _ _) => match own i (wrote2 past true) with [] => Some (i, len (octets (isaid Client past))) | _ => None end
      | _ => None end
  | _ => None end.
Definition shows2f (past : list iev) (r : rs2f) : Prop :=
  exists m, In m (mess_of false (own (r2_on r) (took2 past false))) /\ r2_at r = (begun_on (wrote2 past false) (m_a m) (r2_on r), m_a m) /\ r2_has r = on_ (r2_on r) (iread Client past).
Definition free_back : back := mkBack ist iev (nat * nat) rs2f (nat * nat) ist0 IStep asks2f (fun q => q) (fun past _ => shows2f past) r2_at.
Definition req_at2 (x : nat * nat) : @spot line2f := ((fst x, true), snd x).
Definition rsp_at2 (x : nat * nat) : @spot line2f := ((fst x, false), snd x).
Lemma asked_own l q : In q (asks_of free_back l) -> own (fst q) (wrote2 l true) <> [].
Proof.
  induction l as [|e l IH] using rev_ind; [intros []|]. rewrite asks_snoc. unfold wrote2. rewrite isaid_app, frames_app, own_app. intros I N. apply app_eq_nil in N as [N N']. apply in_app_or in I as [I|I]; [exact (IH I N)|].
  cbn [b_asks free_back] in I. unfold asks2f in I. destruct e as [[|] [|c txt] x| | | | | | |]; try (destruct I; fail). destruct (kind_of x) as [[i [im f|]]|] eqn:K; try (destruct I; fail). destruct (own i _); [|destruct I]. destruct I as [<-|[]].
  cbn [isaid flat_map from_ app is_end frames_of fst] in N'. rewrite K in N'. unfold own in N'. cbn in N'. rewrite Nat.eqb_refl in N'. discriminate N'.
Qed.
Theorem once2f : Once free_back.
Proof.
  intros l s _. change (b_at free_back) with (fun q : nat * nat => q). rewrite map_id. induction l as [|e l IH] using rev_ind; [constructor|]. rewrite asks_snoc. destruct (b_asks free_back l e) as [q|] eqn:A; cbn [opt]; [|now rewrite app_nil_r].
  apply (NoDup_Add (a := q) (l := asks_of free_back l)); [rewrite <- (app_nil_r (asks_of free_back l)) at 1; apply Add_app|]. split; [exact IH|]. intros I. apply (asked_own _ _ I). cbn [b_asks free_back] in A. unfold asks2f in A.
  destruct e as [[|] [|c txt] x| | | | | | |]; try discriminate A. destruct (kind_of x) as [[i [im f|]]|]; try discriminate A. destruct (own i (wrote2 l true)) eqn:O; [|discriminate A]. injection A as <-. exact O.
Qed.
Theorem up2f_ok : Up_ok_ free_back Free req_at2 req2.
Proof.
  constructor; [intros l b _; exact (talk2f l)|intros l b a _ _; reflexivity|intros [i a] [j b] [= -> ->]; reflexivity|exact once2f].
Qed.

(** ** Before it *)
Section Down.
(** What it writes on a stream, for the responses it has given there. *)
Variable Fit : nat -> list answer2 -> list meaning -> Prop.
Record fst2 := Fst2 { g_t : list iev; g_w : ist; g_ans : list (nat * nat * answer2) }.
Inductive fev2 := GConn (e : iev) | GGive (i k : nat) (a : answer2).
Inductive GStep : fst2 -> fev2 -> fst2 -> Prop :=
| GS_conn t s l e s' : IStep s e s' -> (forall i, Fit i (for_ i l) (on_ i (isaid Server (t ++ [e])))) -> GStep (Fst2 t s l) (GConn e) (Fst2 (t ++ [e]) s' l)
| GS_give t s l i a : GStep (Fst2 t s l) (GGive i (len (for_ i l)) a) (Fst2 t s (l ++ [((i, len (for_ i l)), a)])).
Definition fst20 := Fst2 [] ist0 [].
Definition Shows2f (d : fst2) (i : nat) (v : list meaning) : Prop := mess_of true (own i (took2 (g_t d) true)) <> [] /\ v = on_ i (iread Server (g_t d)).
Definition free_front : front := mkFront fst2 fev2 (list meaning) (nat * nat * answer2) GStep Shows2f (fun e => match e with GGive i k a => [((i, k), a)] | _ => [] end) fst.
Definition ievs_of (l : list fev2) : list iev := flat_map (fun e => match e with GConn e => [e] | _ => [] end) l.
Lemma front_free l d : FRun free_front fst20 l d -> g_t d = ievs_of l /\ IRun (ievs_of l) (g_w d).
Proof.
  induction 1 as [|l d e d' R (A & C) S]; [split; [reflexivity|constructor]|]. replace (ievs_of (l ++ [e])) with (ievs_of l ++ ievs_of [e]) by (symmetry; apply flat_map_app). destruct S as [t s q e s' W _|t s q i a]; cbn [g_t g_w] in *; rewrite <- A in *; cbn [ievs_of flat_map app]; [split; [reflexivity|exact (IR_step _ _ _ _ C W)]|rewrite app_nil_r; auto].
Qed.
Definition Dn2f (l : list fev2) := Free (ievs_of l).
Definition Asked2f (l : list fev2) (i : nat) (q : @spot line2f) : Prop := exists m, In m (mess_of true (own i (took2 (ievs_of l) true))) /\ q = ((begun_on (wrote2 (ievs_of l) true) (m_a m) i, true), m_a m).
Definition Stood2f (l : list fev2) (x : nat * nat * answer2) (m : @spot line2f) : Prop := exists y, nth_error (sent (wrote2 (ievs_of l)) false (fst (fst x))) (snd (fst x)) = Some y /\ m = ((fst (fst x), false), m_a y).
Lemma took_more t t' up i m : In m (mess_of up (own i (took2 t up))) -> exists m', In m' (mess_of up (own i (took2 (t ++ t') up))) /\ m_a m' = m_a m.
Proof.
  intros I. pose proof (rows_own i _ _ (frames_rows (iread (other (from_ up)) (t ++ t')) 0 0 (le_n 0))) as R. unfold took2 in *. rewrite iread_app, frames_app, own_app in *. apply In_nth_error in I as (k & N). destruct (mess_more _ _ _ _ _ _ R N) as (m' & N' & G & _). exists m'. split; [exact (nth_error_In _ _ N')|exact G].
Qed.
Lemma for_free l d x m q : FRun free_front fst20 l d -> In x (flat_map (f_puts free_front) l) -> Stood2f l x m -> Dn2f l (Answers m q) -> Asked2f l (fst (f_at free_front x)) q.
Proof.
  intros _ _ (y & _ & ->) A. apply answers2 in A as (i & y' & j & a & _ & M & E & ->). injection E as <- _. destruct M as (t1 & r & z & k & (txt & x0 & k0 & t2 & Et & _) & I & Ea & W). cbn [fst snd] in *.
  destruct (took_more t1 (ISay Server txt x0 :: t2) true _ _ I) as (r' & I' & Ea'). rewrite <- Et in I'. exists r'. split; [exact I'|]. rewrite Ea', Ea. cbn [f_at free_front fst]. now rewrite (begun_there _ 0 _ _ _ _ _ (frames_rows _ _ _ (le_n 0)) W).
Qed.
Theorem down2f_ok : Down_ok free_front fst20 Dn2f Stood2f Asked2f req2.
Proof.
  constructor.
  - intros l d _. apply talk2f.
  - intros l d i a _ (m & _ & ->). reflexivity.
  - intros l d i a a' _ (m & I & ->) (m' & I' & ->). now rewrite (mess_one_req _ _ _ I I').
  - intros l1 l2 d1 d i v R1 (N & _) _. rewrite (proj1 (front_free _ _ R1)) in N. destruct (mess_of true (own i (took2 (ievs_of l1) true))) as [|m l] eqn:E; [now destruct N|].
    destruct (took_more (ievs_of l1) (ievs_of l2) true i m) as (m' & I' & _); [rewrite E; now left|]. replace (ievs_of l1 ++ ievs_of l2) with (ievs_of (l1 ++ l2)) in I' by apply flat_map_app.
    eexists. split; [exists m'; split; [exact I'|reflexivity]|]. intros j (m2 & I2 & Q). injection Q as _ Q.
    pose proof (frames_rows (iread (other (from_ true)) (ievs_of (l1 ++ l2))) 0 0 (le_n 0)) as Rw. fold (took2 (ievs_of (l1 ++ l2)) true) in Rw.
    assert (Al : forall i0 m0, In m0 (mess_of true (own i0 (took2 (ievs_of (l1 ++ l2)) true))) -> In m0 (by_ (took2 (ievs_of (l1 ++ l2)) true) true (len (took2 (ievs_of (l1 ++ l2)) true)) i0)) by (intros i0 m0 I0; unfold by_; now rewrite firstn_all).
    apply Al in I', I2. destruct (shares_start _ _ (by_fits _ _ Rw _ _ _ _ I') (by_fits _ _ Rw _ _ _ _ I2) Q) as (a0 & b0 & a1 & b1 & F1 & F2 & L1 & L2).
    exact (eq_sym (by_stream2 _ _ Rw _ _ _ _ _ _ _ _ _ _ _ _ I' I2 F1 F2 L1 L2)).
  - intros l d x m q R _. exact (for_free l d x m q R).
Qed.
Definition down_free : side_down.
Proof.
  refine (Side_down free_front fst20 _ _ _ _ _ down2f_ok (fun l => free_deeds (ievs_of l)) (fun _ => True) _ _); [intros l d []; exact I|]. intros l d _ _. symmetry. apply free_core.
Defined.
Lemma free_down : Down_breach down_free. Proof. intros l d _ _. apply free_exact. Qed.
Lemma free_for : Down_for down_free. Proof. intros l d x m q R I. exact (for_free l d x m q R I). Qed.
End Down.
Definition up_free : side_up.
Proof.
  refine (Side_up free_back _ Free req_at2 rsp_at2 _ up2f_ok free_deeds (fun _ => True) _ _ _ _).
  - intros l d []; exact I.
  - intros l b _ _. symmetry. apply free_core.
  - intros l p q. split; intros H; inversion H; subst; [now apply G_made|now apply F_for].
  - intros l p. split; intros H; inversion H; subst; [now apply G_unmade|now apply F_none].
Defined.
Lemma free_up : Up_breach up_free. Proof. intros l s _ _. apply free_exact. Qed.
