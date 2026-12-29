(** * QA-II-B: an intermediary whose connections follow any relation (QA21-QA25)

    [HFXProxy.PStep] leaves the downstream side open ([HFXProxy.front]) and
    fixes the upstream one: every upstream event is a step of
    [HFXRun.XStep].  Here both are parameters: [dn] is what the downstream
    connection may do and [up] what an upstream one may do.  The events and
    the states are those of [HFXProxy], the same types.  What the
    intermediary itself does (it opens a connection, takes a request or a
    response in hand) is [HFXProxy.PStep] itself, not a copy.

    - [Joint]: an execution of the intermediary with [dn] and [up];
    - [joint_std] (B1, QA23): with the two relations of HF-X it is
      [HFXProxy.PRun], for every front and every program, both ways;
    - [joint_down], [joint_up] (B2, QA24): each connection's part is an
      execution by its own relation; [qa_pair_down], [qa_pair_up]: by
      [QARead.Run] of the rule given for that side;
    - [qa_pair_std]: with HF's rule on both sides, HF-X's execution;
    - [joint_more], [qa_pair_any]: more allowed, more executions; so what
      holds with [QARead.any] on both sides holds with every two rules;
    - [begun_recorded], [given_recorded], [held_before], [picked_before],
      [sent_before], [given_before], [read_stays] (QA25): the records of
      where a message comes from, whatever the two relations are;
    - [qa_pair_octets], [qa_pair_ids], [qa_pair_answers]: the octets, the numbers
      and the responses of each connection, from [QAKeep];
    - [traced]: a response given for a response in hand goes back to the
      request that was sent for it, and to what that was made of. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation conn := (cconn * sconn)%type.

Section Joint.
Variable F : front.
Variables (dn : f_st F -> f_ev F -> f_st F -> Prop) (up : conn -> xev -> conn -> Prop).
Variables (G : program F) (cu : ccfg) (su : scfg).

(** ** The execution *)
Definition inner (e : pev F) : bool := match e with POpen | PHold _ _ | PPick _ => true | _ => false end.
Inductive JStep_ (t : list (pev F)) : pst F -> pev F -> pst F -> Prop :=
| J_down d ups e d' : dn d e d' -> f_puts F e = [] -> JStep_ t (mkPst d ups) (PDown e) (mkPst d' ups)
| J_give d ups e d' srcs : dn d e d' -> f_puts F e <> [] -> Forall2 (GivenOf G t) (f_puts F e) srcs -> JStep_ t (mkPst d ups) (PGive e srcs) (mkPst d' ups)
| J_up d l b e b' m : up b e b' -> ev_begun e = [] -> JStep_ t (mkPst d (l ++ b :: m)) (PUp (length l) e) (mkPst d (l ++ b' :: m))
| J_send d l b e b' m x src : up b e b' -> ev_begun e = [x] -> MadeOf G t src (qi_req x) -> JStep_ t (mkPst d (l ++ b :: m)) (PSend (length l) e src) (mkPst d (l ++ b' :: m))
| J_own s e s' : inner e = true -> PStep G cu su t s e s' -> JStep_ t s e s'.
Inductive Joint (d0 : f_st F) : list (pev F) -> pst F -> Prop :=
| Jt_here : Joint d0 [] (mkPst d0 [])
| Jt_step t s e s' : Joint d0 t s -> JStep_ t s e s' -> Joint d0 (t ++ [e]) s'.

(** ** Each connection's part *)
Inductive URun : list xev -> conn -> Prop :=
| UR_here : URun [] jfresh
| UR_step l b e b' : URun l b -> up b e b' -> URun (l ++ [e]) b'.
Inductive DRun (d0 : f_st F) : list (f_ev F) -> f_st F -> Prop :=
| DR_here : DRun d0 [] d0
| DR_step l d e d' : DRun d0 l d -> dn d e d' -> DRun d0 (l ++ [e]) d'.
Theorem joint_down d0 t s : Joint d0 t s -> DRun d0 (down_ev t) (p_dn s).
Proof.
  induction 1 as [|t s e s' _ IH S]; [constructor|]. unfold down_ev in *. rewrite flat_one.
  destruct S as [| | | |s e s' In S]; cbn [ev_down p_dn] in *; rewrite ?app_nil_r; try exact IH; try (eapply DR_step; eassumption).
  destruct S; try discriminate In; cbn [ev_down p_dn] in *; rewrite app_nil_r; exact IH.
Qed.
Theorem joint_up d0 t s : Joint d0 t s ->
  (forall c b, nth_error (p_up s) c = Some b -> URun (up_ev c t) b) /\ (forall c, length (p_up s) <= c -> up_ev c t = []).
Proof.
  induction 1 as [|t s e s' R [IH IN] S]; [split; [intros [|c] b N; discriminate N|reflexivity]|]. unfold up_ev in *.
  assert (Mid : forall d l b0 e0 b1 m, s = mkPst d (l ++ b0 :: m) -> s' = mkPst d (l ++ b1 :: m) -> (forall c, ev_up F c e = if length l =? c then [e0] else []) -> up b0 e0 b1 ->
    (forall c b, nth_error (p_up s') c = Some b -> URun (flat_map (ev_up F c) (t ++ [e])) b) /\ (forall c, length (p_up s') <= c -> flat_map (ev_up F c) (t ++ [e]) = [])).
  { intros d l b0 e0 b1 m -> -> E X. cbn [p_up] in *. split; intros c.
    - intros b N. rewrite flat_one, E. destruct (Nat.eqb_spec (length l) c) as [<-|D].
      + rewrite nth_self in N. injection N as <-. exact (UR_step _ _ _ _ (IH _ _ (nth_self _ _ _)) X).
      + rewrite app_nil_r. apply IH. rewrite (nth_other l m b0 b1) by congruence. exact N.
    - intros L. rewrite length_app in *. cbn [length] in *. rewrite flat_one, E, IN by lia. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity. }
  assert (Same : p_up s' = p_up s -> (forall c, ev_up F c e = []) ->
    (forall c b, nth_error (p_up s') c = Some b -> URun (flat_map (ev_up F c) (t ++ [e])) b) /\ (forall c, length (p_up s') <= c -> flat_map (ev_up F c) (t ++ [e]) = [])).
  { intros -> E. split; intros c; rewrite flat_one, E, app_nil_r; auto. }
  destruct S as [| | | |s e s' In S]; try (apply Same; reflexivity); try (eapply Mid; try reflexivity; eassumption).
  destruct S as [| |d ups| | | |]; try discriminate In; try (apply Same; reflexivity). cbn [p_up] in *. split; intros c; rewrite flat_one; cbn [ev_up]; rewrite app_nil_r.
  - intros b N. destruct (Nat.lt_ge_cases c (length ups)) as [L|L]; [rewrite nth_error_app1 in N by exact L; auto|].
    rewrite nth_error_app2 in N by exact L. rewrite IN by exact L. destruct (c - length ups) as [|[|?]]; try discriminate N. injection N as <-. constructor.
  - rewrite length_app. intros L. apply IN. lia.
Qed.

(** ** The records, for any two relations *)
Lemma joint_app d0 t t' s : Joint d0 (t ++ t') s -> exists s0, Joint d0 t s0.
Proof.
  revert s. induction t' as [|e t' IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|].
  rewrite app_assoc in R. inversion R as [E|t0 s0 e0 s1 R0 _ E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0).
Qed.
Lemma joint_at d0 t e t' s : Joint d0 (t ++ e :: t') s -> exists s0 s1, Joint d0 t s0 /\ JStep_ t s0 e s1.
Proof.
  intros R. change (e :: t') with ([e] ++ t') in R. rewrite app_assoc in R. destruct (joint_app _ _ _ _ R) as (s1 & R1).
  inversion R1 as [E|t0 s0 e0 s2 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto.
Qed.
Theorem begun_recorded d0 t s c : Joint d0 t s -> map sd_inst (filter (fun x => sd_conn x =? c) (sends t)) = begun (up_ev c t).
Proof.
  induction 1 as [|t s e s' _ IH S]; [reflexivity|]. unfold sends, up_ev, begun in *. rewrite !flat_one, filter_app, map_app, flat_map_app, IH. f_equal.
  destruct S as [| |d l b e b' m _ B|d l b e b' m x src _ B _|s e s' In S]; cbn [ev_up flat_map map filter]; try reflexivity.
  - destruct (length l =? c); cbn [flat_map]; rewrite ?B; reflexivity.
  - rewrite B. cbn [map filter sd_conn]. destruct (length l =? c); cbn [flat_map map sd_inst]; rewrite ?B; reflexivity.
  - destruct e; try discriminate In; reflexivity.
Qed.
Theorem given_recorded d0 t s : Joint d0 t s -> map fst (gives t) = flat_map (f_puts F) (down_ev t).
Proof.
  induction 1 as [|t s e s' _ IH S]; [reflexivity|]. unfold gives, down_ev in *. rewrite !flat_one, map_app, flat_map_app, IH. f_equal.
  destruct S as [d ups e d' _ B|d ups e d' srcs _ _ B| | |s e s' In S]; cbn [ev_down flat_map map]; rewrite ?app_nil_r; try reflexivity; [symmetry; exact B| |destruct e; try discriminate In; reflexivity].
  induction B; cbn [combine map fst]; congruence.
Qed.
Theorem held_before d0 t s k i v : Joint d0 t s -> nth_error (holds t) k = Some (i, v) ->
  exists t1 t2 s1, t = t1 ++ PHold i v :: t2 /\ k = length (holds t1) /\ Joint d0 t1 s1 /\ f_shows F (p_dn s1) i v.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (joint_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct e; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as -> ->.
  exists t1, t2, s1. split; [reflexivity|]. split; [unfold holds; lia|]. split; [exact R1|]. inversion S as [| | | |? ? ? _ P]; subst. inversion P; subst. assumption.
Qed.
Theorem picked_before d0 t s k h : Joint d0 t s -> nth_error (picks t) k = Some h ->
  exists t1 t2 s1, t = t1 ++ PPick h :: t2 /\ k = length (picks t1) /\ Joint d0 t1 s1 /\ PickOk t1 (p_up s1) h.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (joint_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct e; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as ->.
  exists t1, t2, s1. split; [reflexivity|]. split; [unfold picks; lia|]. split; [exact R1|]. inversion S as [| | | |? ? ? _ P]; subst. inversion P; subst. assumption.
Qed.
Theorem sent_before d0 t s n x : Joint d0 t s -> nth_error (sends t) n = Some x ->
  exists t1 e t2, t = t1 ++ PSend (sd_conn x) e (sd_src x) :: t2 /\ n = length (sends t1) /\ ev_begun e = [sd_inst x] /\ MadeOf G t1 (sd_src x) (qi_req (sd_inst x)).
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (joint_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct S as [| | |d l b e b' m y src _ B M|s1 e s2 In S]; try (destruct j; discriminate N); [|destruct e; try discriminate In; destruct j; discriminate N].
  cbn beta iota in N. rewrite B in N. destruct j as [|[|j]]; try discriminate N. injection N as <-.
  exists t1, e, t2. cbn [sd_conn sd_src sd_inst]. split; [reflexivity|]. split; [unfold sends; lia|]. auto.
Qed.
Theorem given_before d0 t s n x src : Joint d0 t s -> nth_error (gives t) n = Some (x, src) ->
  exists t1 e srcs t2, t = t1 ++ PGive e srcs :: t2 /\ In (x, src) (combine (f_puts F e) srcs) /\ GivenOf G t1 x src.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (joint_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct S as [|d ups e d' srcs _ _ B| | |s1 e s2 In S]; try (destruct j; discriminate N); [|destruct e; try discriminate In; destruct j; discriminate N].
  cbn beta iota in N. apply nth_error_In in N.
  exists t1, e, srcs, t2. split; [reflexivity|]. split; [exact N|]. clear -B N. induction B as [|y z l l' H _ IH]; [destruct N|]. destruct N as [N|N]; [injection N as -> ->; exact H|auto].
Qed.
Theorem read_stays d0 t s k h n r : Joint d0 t s -> nth_error (picks t) k = Some h -> h_view h = Read n r ->
  exists e fin, nth_error (reads_in (up_ev (h_conn h) t)) n = Some (mkReading (h_for h) r (h_at h) e fin).
Proof.
  intros R N V. destruct (picked_before _ _ _ _ _ R N) as (t1 & t2 & s1 & -> & _ & _ & (k0 & s0 & _ & _ & Ok)). rewrite V in Ok. destruct Ok as (e & fin & Nr).
  exists e, fin. destruct (records_kept F t1 (PPick h :: t2)) as (_ & _ & _ & _ & _ & E). rewrite E. unfold reads_in in *. rewrite flat_map_app. exact (nth_kept _ _ _ _ Nr).
Qed.
End Joint.
Arguments Joint {F}. Arguments JStep_ {F}. Arguments DRun {F}.

(** ** More allowed, more executions *)
Theorem joint_more F dn dn' up up' (G : program F) cu su cu' su' d0 t s :
  (forall d e d', dn d e d' -> dn' d e d') -> (forall l b e b', URun up l b -> up b e b' -> up' b e b') -> Joint dn up G cu su d0 t s -> Joint dn' up' G cu' su' d0 t s.
Proof.
  intros D U R. induction R as [|t s e s' R IH S]; [constructor|]. refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ IH _). pose proof (proj1 (joint_up _ _ _ _ _ _ _ _ _ R)) as P. clear IH R.
  destruct S as [| |d l b e b' m X B|d l b e b' m x src X B M|s e s' In S]; [constructor; auto|constructor; auto| | |].
  - constructor; [exact (U _ _ _ _ (P _ _ (nth_self _ _ _)) X)|exact B].
  - econstructor; [exact (U _ _ _ _ (P _ _ (nth_self _ _ _)) X)|exact B|exact M].
  - apply J_own; [exact In|]. destruct S; try discriminate In; constructor; assumption.
Qed.
(** The same for the downstream side, where it is only needed of states
    that are reached. *)
Theorem joint_same_down F dn dn' up (G : program F) cu su d0 t s :
  (forall l d e d', DRun dn d0 l d -> dn d e d' -> dn' d e d') -> Joint dn up G cu su d0 t s -> Joint dn' up G cu su d0 t s.
Proof.
  intros D R. induction R as [|t s e s' R IH S]; [constructor|]. refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ IH _). pose proof (joint_down _ _ _ _ _ _ _ _ _ R) as P. clear IH R.
  destruct S as [d ups e d' X B|d ups e d' srcs X B Gv| | |s e s' In S]; [exact (J_down _ _ _ _ _ _ _ _ _ _ _ (D _ _ _ _ P X) B)|exact (J_give _ _ _ _ _ _ _ _ _ _ _ _ (D _ _ _ _ P X) B Gv)|constructor; assumption|econstructor; eassumption|apply J_own; assumption].
Qed.

(** ** B1: with HF-X's relations, HF-X's executions (QA23) *)
Theorem joint_std F (G : program F) cu su d0 t s : Joint (f_step F) (XStep cu su) G cu su d0 t s <-> PRun G cu su d0 t s.
Proof.
  split; induction 1 as [|t s e s' _ IH S]; try constructor; (econstructor; [exact IH|]).
  - destruct S as [| | | |s e s' _ S]; [constructor; assumption..|econstructor; eassumption|exact S].
  - destruct S; try (constructor; assumption); [apply J_own; [reflexivity|constructor]|econstructor; eassumption|apply J_own; [reflexivity|constructor; assumption]..].
Qed.

(** ** Two rules for reading, one on each side (QA22) *)
Section Pair.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Definition Pair : list (pev F) -> pst F -> Prop := Joint (F := F) (Step rd cd sd) (Step ru cu su) G cu su jfresh.
Lemma urun_run r c d l b : URun (Step r c d) l b <-> Run r c d l b.
Proof. split; induction 1; econstructor; eassumption. Qed.
Theorem qa_pair_down t s : Pair t s -> Run rd cd sd (down_ev t) (p_dn s).
Proof. intros R. apply joint_down in R. induction R as [|l d e d' _ IH S]; [apply Run_here|exact (Run_step _ _ _ _ _ _ _ IH S)]. Qed.
Theorem qa_pair_up t s : Pair t s ->
  (forall c b, nth_error (p_up s) c = Some b -> Run ru cu su (up_ev c t) b) /\ (forall c, length (p_up s) <= c -> up_ev c t = []).
Proof. intros R. destruct (joint_up _ _ _ _ _ _ _ _ _ R) as (A & B). split; [intros c b N; apply urun_run; exact (A _ _ N)|exact B]. Qed.
(** For a connection that was never opened too: then nothing happened. *)
Corollary qa_pair_each t s c : Pair t s -> exists b, Run ru cu su (up_ev c t) b.
Proof.
  intros R. destruct (qa_pair_up _ _ R) as (A & B). destruct (nth_error (p_up s) c) as [b|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (B _ N). exists jfresh. apply Run_here.
Qed.

(** *** What [QAKeep] says of one connection holds of each (QA25) *)
Theorem qa_pair_octets t s w c p v : Pair t s -> nth_error (ins w (up_ev c t)) p = Some v ->
  exists m, Generated w (up_ev c t) m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v /\ forall m', Generated w (up_ev c t) m' -> Of m' p -> m' = m.
Proof.
  intros R N. destruct (qa_pair_each _ _ c R) as (b & Rb). destruct (octet_origin _ _ _ _ _ _ _ _ Rb N) as (t1 & e & t2 & ta & e' & tb & m & E & _ & E' & _ & Ge & O & V & U).
  exists m. split; [|auto]. unfold Generated, mades in *. rewrite E, E', !flat_map_app, !in_app_iff. auto.
Qed.
Theorem qa_pair_ids t s c : Pair t s -> map qi_num (begun (up_ev c t)) = seq 0 (length (begun (up_ev c t))) /\
  map sd_inst (filter (fun x => sd_conn x =? c) (sends t)) = begun (up_ev c t) /\ NoDup (map key (gens (up_ev c t))).
Proof.
  intros R. destruct (qa_pair_each _ _ c R) as (b & Rb). split; [exact (proj2 (begun_num _ _ _ _ _ Rb))|]. split; [exact (begun_recorded _ _ _ _ _ _ _ _ _ _ R)|exact (gens_key _ _ _ _ _ Rb)].
Qed.
(** The responses given downstream are the ones generated there, each
    once, each with its record, and each for something taken before. *)
Theorem qa_pair_answers t s : Pair t s -> map fst (gives t) = gens (down_ev t) /\ NoDup (map key (gens (down_ev t))).
Proof. intros R. split; [exact (given_recorded _ _ _ _ _ _ _ _ _ R)|exact (gens_key _ _ _ _ _ (qa_pair_down _ _ R))]. Qed.

(** *** From a response given back to what the request was made of *)
Theorem traced t s n x k : Pair t s -> nth_error (gives t) n = Some (x, OfHand k) ->
  exists h y, nth_error (picks t) k = Some h /\ g_pass G h x /\
    nth_error (filter (fun z => sd_conn z =? h_conn h) (sends t)) (h_for h) = Some y /\ sd_conn y = h_conn h /\ qi_num (sd_inst y) = h_for h /\ qi_req (sd_inst y) = h_req h /\
    match sd_src y with None => g_ask G (h_req h) | Some j => exists i v, nth_error (holds t) j = Some (i, v) /\ g_send G v (h_req h) end.
Proof.
  intros R N. destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R N) as (ta & e & srcs & t3 & -> & _ & (h & Nh & P)).
  destruct (joint_app _ _ _ _ _ _ _ _ _ _ R) as (sa & Ra). destruct (picked_before _ _ _ _ _ _ _ _ _ _ _ Ra Nh) as (t1 & t2 & s1 & -> & _ & R1 & (k0 & s0 & Nc & Sent & _)).
  pose proof (proj1 (qa_pair_up _ _ R1) _ _ Nc) as Rc. destruct (begun_num _ _ _ _ _ Rc) as (B1 & B2). cbn [fst] in B1. rewrite <- B1, nth_error_map in Sent.
  pose proof (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R1) as Rec. rewrite <- Rec, nth_error_map in Sent.
  destruct (nth_error (filter _ (sends t1)) (h_for h)) as [y|] eqn:Ny; [|discriminate Sent]. injection Sent as Eq.
  pose proof (nth_error_In _ _ Ny) as Iy. apply filter_In in Iy as (Iy & Cy). apply Nat.eqb_eq in Cy.
  assert (Num : qi_num (sd_inst y) = h_for h).
  { pose proof (f_equal (fun l => nth_error l (h_for h)) B2) as Q. cbn beta in Q. rewrite <- Rec, !nth_error_map, Ny in Q. cbn [option_map] in Q.
    assert (L : h_for h < length (map sd_inst (filter (fun x0 => sd_conn x0 =? h_conn h) (sends t1)))) by (rewrite length_map; apply nth_error_Some; congruence).
    rewrite nth_error_seq in Q. rewrite (proj2 (Nat.ltb_lt _ _) L) in Q. injection Q as Q. exact Q. }
  apply In_nth_error in Iy as (m & Nm). destruct (sent_before _ _ _ _ _ _ _ _ _ _ _ R1 Nm) as (t4 & e4 & t5 & E4 & _ & _ & Md). rewrite Eq in Md.
  exists h, y. pose proof (records_kept F) as K.
  assert (Ks : forall u u' : list (pev F), sends (u ++ u') = sends u ++ sends u') by (intros; apply (K _ _)).
  assert (Kh : forall u u' : list (pev F), holds (u ++ u') = holds u ++ holds u') by (intros; apply (K _ _)).
  assert (Kp : forall u u' : list (pev F), picks (u ++ u') = picks u ++ picks u') by (intros; apply (K _ _)).
  split; [rewrite Kp; exact (nth_kept _ _ _ _ Nh)|]. split; [exact P|]. split; [rewrite <- app_assoc, Ks, filter_app; exact (nth_kept _ _ _ _ Ny)|]. do 3 (split; [assumption|]).
  destruct (sd_src y) as [j|]; [|exact Md]. destruct Md as (i & v & Nj & Gs). exists i, v. split; [|exact Gs]. rewrite E4, <- !app_assoc, Kh. exact (nth_kept _ _ _ _ Nj).
Qed.
End Pair.
Arguments Pair : clear implicits.

(** ** HF's rule on both sides: HF-X's intermediary *)
Theorem qa_pair_std cd sd cu su G t s : Pair (std sd) (std su) cd sd cu su G t s <-> PRun (F := h1_front cd sd) G cu su jfresh t s.
Proof.
  rewrite <- joint_std. unfold Pair. split; intros R.
  - refine (joint_same_down _ _ _ _ _ _ _ _ _ _ _ (joint_more _ _ _ _ _ _ _ _ cu su _ _ _ (fun _ _ _ H => H) _ R)).
    + intros l d e d' Rl S. assert (Rl' : Run (std sd) cd sd l d) by (clear -Rl; induction Rl; econstructor; eassumption). exact (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ Rl')) S).
    + intros l b e b' Rl S. apply urun_run in Rl. exact (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ Rl)) S).
  - refine (joint_same_down _ _ _ _ _ _ _ _ _ _ _ (joint_more _ _ _ _ _ _ _ _ cu su _ _ _ (fun _ _ _ H => H) _ R)).
    + intros l d e d' Rl S. assert (Rl' : XRun cd sd l d) by (clear -Rl; induction Rl; econstructor; eassumption). exact (proj2 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ (run_embeds _ _ _ _ Rl'))) S).
    + intros l b e b' Rl S. assert (Rl' : XRun cu su l b) by (clear -Rl; induction Rl; econstructor; eassumption). exact (proj2 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ (run_embeds _ _ _ _ Rl'))) S).
Qed.
Theorem qa_pair_more rd rd' ru ru' cd sd cu su G t s : Within rd rd' -> Within ru ru' -> Pair rd ru cd sd cu su G t s -> Pair rd' ru' cd sd cu su G t s.
Proof. intros D U. apply joint_more; [intros *; exact (step_more _ _ _ _ _ _ _ D)|intros l b e b' _; exact (step_more _ _ _ _ _ _ _ U)]. Qed.
Corollary qa_pair_any rd ru cd sd cu su G t s : Pair rd ru cd sd cu su G t s -> Pair any any cd sd cu su G t s.
Proof. apply qa_pair_more; repeat split. Qed.
