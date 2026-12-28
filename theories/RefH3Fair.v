(** Two HTTP/3 programs with the dynamic table come to their end while the
    user and the operator go on acting.

    [RefH3Finish] lets the transport alone run on to the end. Here the user
    of the client and the operator of the server may take back, decline or
    close as often as they like in between, and all that is asked of the
    transport is that it is not held up for ever. An act either does
    nothing, or it uses up one of the few things that there are to do: a
    request that has no outcome yet, or the one GOAWAY ([stir]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia Wellfounded.
From FvHttp Require HFQpackTransit.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Through RefH3Press RefH3Joint RefH3Dynamic RefH3Follow RefH3Link RefH3Whole RefH3Inlet RefH3Outlet RefH3Sides RefH3Twin RefH3Deep RefH3Finish RefH3Lone.
Import ListNotations.

(** ** What an act can still do *)
Definition open_one c id := negb (if c_server c then over3 c id else got c id).
Definition stir c := one (match c_cut c with None => true | Some _ => false end) + length (filter (open_one c) (lane_ids (c_in c))).
Lemma cease_ids m id : lane_ids (cease m id) = lane_ids m.
Proof. unfold lane_ids, cease, change. cbn [m_lanes]. rewrite map_map. apply map_ext. intros l. now destruct (_ =? _). Qed.
Lemma fewer (f g : nat -> bool) id ids : (forall i, g i = true -> f i = true) -> In id ids -> f id = true -> g id = false -> length (filter g ids) < length (filter f ids).
Proof.
  intros H I F G. assert (L : forall l, length (filter g l) <= length (filter f l)) by (induction l as [|i l IH]; [apply le_n|]; cbn [filter]; specialize (H i); destruct (g i); [rewrite H by reflexivity; cbn; lia|destruct (f i); cbn; lia]).
  induction ids as [|i ids IH]; [destruct I|]. cbn [filter]. destruct I as [->|I]; [rewrite F, G; cbn; specialize (L ids); lia|]. specialize (IH I). specialize (H i). destruct (g i); [rewrite H by reflexivity; cbn; lia|destruct (f i); cbn; lia].
Qed.
Lemma tell_nothing c c' : m_log (c_in c') = m_log (c_in c) -> tell_back c c' = [].
Proof. unfold tell_back. intros ->. now rewrite skipn_all. Qed.
Theorem act_stirs c e : idle3 e -> conn3_did c e = (c,[]) \/ (c_life c = Running3 /\ stir (fst (conn3_did c e)) < stir c).
Proof.
  intros U. unfold conn3_did. destruct (c_life c) eqn:L; [left; destruct U as [->|(j & ->)]; reflexivity| |now left|now left].
  assert (Same : live_step c e = Goes c [] -> (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) = (c,[])) by now intros ->.
  assert (Q : forall c' a, running_step c e = Goes c' a -> stir c' < stir c -> stir (fst (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end)) < stir c) by (intros c' a R S; unfold live_step; rewrite R; exact S).
  assert (N : running_step c e = Goes c [] -> live_step c e = Goes c []) by (intros R; unfold live_step; now rewrite R, tell_nothing).
  assert (X : running_step c e = Goes c [] \/ exists c' a, running_step c e = Goes c' a /\ stir c' < stir c).
  { destruct U as [->|(id & ->)]; cbn [running_step].
    - unfold leave3. destruct (c_server c) eqn:Sv; [|now left]. destruct (c_cut c) eqn:Ct; [now left|]. destruct (_ <? _)%Z; [|now left]. right. do 2 eexists. split; [reflexivity|]. unfold stir. cbn [with_cut c_cut c_in one]. rewrite Ct. unfold open_one, over3, replied, got. cbn [with_cut c_server c_gone c_out c_got one]. lia.
    - unfold cancel3. destruct (known c id) eqn:K; cbn [negb]; [|now left]. unfold known in K. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:La; [|discriminate]. assert (I : In id (lane_ids (c_in c))) by (destruct (lane_in _ _ _ La) as [I <-]; now apply in_map).
      destruct (c_server c) eqn:Sv.
      + destruct (over3 c id) eqn:O; [now left|]. right. unfold refuse3. rewrite La. do 2 eexists. split; [reflexivity|]. unfold stir. cbn [with_gone with_in c_cut c_in]. rewrite cease_ids. apply Nat.add_lt_mono_l. apply fewer with id; [|exact I| |].
        * intros i. unfold open_one. cbn [with_gone with_in c_server]. rewrite Sv. unfold over3, replied. cbn [with_gone with_in c_gone c_out existsb]. destruct (i =? id); [discriminate|auto].
        * unfold open_one. now rewrite Sv, O.
        * unfold open_one. cbn [with_gone with_in c_server]. rewrite Sv. unfold over3. cbn [with_gone with_in c_gone existsb]. now rewrite Nat.eqb_refl.
      + destruct (got c id) eqn:G; [now left|]. right. unfold leave, and_then. set (c1 := with_in _ _).
        assert (S1 : stir c1 < stir c).
        { unfold stir, c1. cbn [with_got with_in c_cut c_in]. rewrite cease_ids. apply Nat.add_lt_mono_l. apply fewer with id; [|exact I| |].
          - intros i. unfold open_one. cbn [with_got with_in c_server]. rewrite Sv. unfold got. cbn [with_got with_in c_got]. rewrite existsb_app. destruct (existsb _ (c_got c)); [discriminate|auto].
          - unfold open_one. now rewrite Sv, G.
          - unfold open_one. cbn [with_got with_in c_server]. rewrite Sv. unfold got. cbn [with_got with_in c_got]. rewrite existsb_app. cbn [existsb fst]. now rewrite Nat.eqb_refl, orb_true_r. }
        unfold finish. destruct (forallb _ _); do 2 eexists; (split; [reflexivity|]); [exact S1|exact S1]. }
  destruct X as [X|(c' & a & X & S)]; [left; destruct U as [->|(j & ->)]; auto|right; split; [reflexivity|]; pose proof (Q _ _ X S); destruct U as [->|(j & ->)]; assumption].
Qed.
(** The layer adds nothing to an act that does nothing. *)
Theorem act_passes y e : idle3 e -> (forall l, In l (m_lanes (c_in (y_base y))) -> has_in (y_in y) (l_id l) /\ (l_quit l = true -> gone_in (y_in y) (l_id l))) ->
  dyn3_did y e = (y,[]) \/ stir (y_base (fst (dyn3_did y e))) < stir (y_base y).
Proof.
  intros U H. assert (Go : dyn3_did y e = (y,[]) \/ dyn3_did y e = carry_on y y [] [e]) by (unfold dyn3_did; destruct (c_life (y_base y)); [right|right|now left|now left]; destruct U as [->|(j & ->)]; reflexivity).
  destruct Go as [Go|Go]; [now left|]. rewrite Go. unfold carry_on. rewrite feed_one. destruct (act_stirs (y_base y) e U) as [E|(_ & E)].
  - left. rewrite E, follow_done by exact H. cbn [writes]. unfold report_out. rewrite skipn_all. cbn. now destruct y.
  - right. destruct (conn3_did (y_base y) e) as [c acts]. cbn [fst] in E. destruct (writes _ acts) as [y2 o] eqn:W. cbn [fst]. now rewrite (writes_same _ _ _ _ W).
Qed.

(** ** The order of the runs *)
Record rank := Rank { k_moves : nat; k_stir : nat; k_coming : nat; k_answering : nat }.
Definition below p q := k_moves p < k_moves q \/ (k_moves p = k_moves q /\ (k_stir p < k_stir q \/ (k_stir p = k_stir q /\ (k_coming p < k_coming q \/ (k_coming p = k_coming q /\ k_answering p < k_answering q))))).
Definition at_most p q := below p q \/ p = q.
Lemma below_founded : well_founded below.
Proof.
  intros [a b c d]. revert b c d. induction a as [a IHa] using lt_wf_ind. intros b. induction b as [b IHb] using lt_wf_ind. intros c. induction c as [c IHc] using lt_wf_ind. intros d. induction d as [d IHd] using lt_wf_ind.
  constructor. intros [a' b' c' d'] B. unfold below in B. cbn in B. destruct B as [B|[-> [B|[-> [B|[-> B]]]]]]; auto.
Qed.
Lemma below_most p q r : below p q -> at_most q r -> below p r.
Proof. intros A [B| ->]; [|exact A]. unfold below in *. lia. Qed.
Lemma most_trans p q r : at_most p q -> at_most q r -> at_most p r.
Proof. intros [A| ->] B; [left; now apply below_most with q|exact B]. Qed.
Lemma runs_one c0 t c : runs3 c0 t c -> forall c', runs3 c0 t c' -> c = c'.
Proof.
  induction 1 as [|t c e R IH]; intros c' R'; inversion R' as [E|t1 c1 e1 R1 E1 E2]; subst; auto; try (destruct t; discriminate); try (destruct t1; discriminate).
  - apply app_inj_tail in E1 as [-> E1]. injection E1 as -> _. now rewrite (IH _ R1).
Qed.

(** ** Fair runs *)
Section Fair.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (room wait : bool -> nat).
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Local Abbreviation deep_ := (deep3 false (start here c0 room wait false) (start here c0 room wait true)).
Local Abbreviation mirrored_ := (mirrored here there jobs c0 false room wait).
Definition rank_of T c s t := Rank (S (wide_limit here there jobs) - all_moves t) (stir (y_base c) + stir (y_base s)) (coming jobs T) (answering T).
Definition ranked T c s q := exists t l d, mirrored_ T (both c s) t l d /\ q = rank_of T c s t.
(** What the user or the operator does. *)
Inductive acted3 : history * dyn3 * dyn3 -> history * dyn3 * dyn3 -> Prop :=
| A_client T c s e : idle3 e -> acted3 (T,c,s) (T ++ [(false,(e,snd (dyn3_did c e)))],fst (dyn3_did c e),s)
| A_server T c s e : idle3 e -> acted3 (T,c,s) (T ++ [(true,(e,snd (dyn3_did s e)))],c,fst (dyn3_did s e)).
Lemma acted3_deep T c s T' c' s' : deep_ T c s -> acted3 (T,c,s) (T',c',s') -> deep_ T' c' s'.
Proof. intros D O. inversion O; subst; constructor; auto. Qed.
Lemma acted3_which T c s y : acted3 (T,c,s) y -> exists r e, idle3 e /\ exists c' s', y = (T ++ [(r,(e,snd (dyn3_did (both c s r) e)))],c',s') /\ forall w, set_at (both c s) r (fst (dyn3_did (both c s r) e)) w = both c' s' w.
Proof. intros O. inversion O as [? ? ? e B|? ? ? e B]; subst; [exists false|exists true]; exists e; (split; [exact B|]); do 2 eexists; (split; [reflexivity|]); now apply both_set. Qed.
Lemma more_moves_yet t (u : history) : all_moves t <= all_moves (t ++ u).
Proof. unfold all_moves. rewrite !of3_add, !events3_app. unfold moves. rewrite !filter_app, !length_app. lia. Qed.
Theorem brought3_ranked T c s q T' c' s' : deep_ T c s -> ranked T c s q -> brought3 false (T,c,s) (T',c',s') -> exists q', ranked T' c' s' q' /\ below q' q.
Proof.
  intros D (t & l & d & M & ->) O. destruct (brought3_which _ _ _ _ _ O) as (r & e & B & c1 & s1 & Ey & Sa). injection Ey as -> <- <-.
  destruct (mirrored_step here there jobs c0 false room wait Oc Small _ _ _ _ _ r e M (or_intror B)) as (tr & l' & d' & M' & Ni & Hu). apply (mirrored_same _ _ _ _ _ _ _ _ _ _ _ _ _ Sa) in M'.
  assert (Nu : ~ idle3 e) by (intros I; apply idleb_ok in I; rewrite (carried_moves _ _ _ _ B) in I; discriminate). specialize (Ni Nu). eexists. split; [do 3 eexists; split; [exact M'|reflexivity]|]. unfold below, rank_of. cbn [k_moves k_stir k_coming k_answering]. destruct tr as [|x tr].
  - right. cbn [map] in *. rewrite app_nil_r in *. split; [reflexivity|]. right. split.
    + pose proof (wide3_runs _ _ _ _ _ _ (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M)) as [R1 R2]. pose proof (wide3_runs _ _ _ _ _ _ (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M')) as [R3 R4]. cbn [both] in *. now rewrite (runs_one _ _ _ R1 _ R3), (runs_one _ _ _ R2 _ R4).
    + destruct (measures here there jobs c0 false room wait Oc _ _ _ _ _ _ _ M B Hu) as [L|[L1 L2]]; [now left|]. cbv zeta in *. lia.
  - left. pose proof (more_heard t r (x :: tr) Ni) as E. pose proof (wide3_bounded here _ _ _ Oc _ _ _ _ (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M')) as Bd. cbn [length] in E. rewrite E in *. lia.
Qed.
Theorem acted3_ranked T c s q T' c' s' : deep_ T c s -> ranked T c s q -> acted3 (T,c,s) (T',c',s') -> exists q', ranked T' c' s' q' /\ at_most q' q.
Proof.
  intros D (t & l & d & M & ->) O. destruct (acted3_which _ _ _ _ O) as (r & e & U & c1 & s1 & Ey & Sa). injection Ey as -> <- <-.
  destruct (mirrored_step here there jobs c0 false room wait Oc Small _ _ _ _ _ r e M (or_introl U)) as (tr & l' & d' & M' & _ & _). apply (mirrored_same _ _ _ _ _ _ _ _ _ _ _ _ _ Sa) in M'.
  eexists. split; [do 3 eexists; split; [exact M'|reflexivity]|]. pose proof (more_moves_yet t (map (fun a => (r,a)) tr)) as Mo.
  destruct (act_passes (both c s r) e U (be_half _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M r))) as [E|L].
  - rewrite E in *. cbn [fst snd] in *. assert (c' = c /\ s' = s) as [-> ->].
    { pose proof (Sa false) as X. pose proof (Sa true) as Y. unfold set_at, both in X, Y. destruct r; cbn [Bool.eqb] in *; split; congruence. }
    set (T' := T ++ [(r,(e,[]))]) in *. assert (C1 : coming jobs T' <= coming jobs T /\ answering T' <= answering T).
    { unfold T', coming, answering. rewrite !of3_snoc. destruct r; cbn [Bool.eqb]; rewrite !app_nil_r, !events3_snoc, !acts3_snoc, !app_nil_r; (split; apply Nat.add_le_mono; first [apply to_come_grows|apply rest_grows|apply le_n]). }
    unfold at_most, below, rank_of. cbn [k_moves k_stir k_coming k_answering]. set (a := S (wide_limit here there jobs)). destruct C1 as [C1 C2].
    destruct (Nat.eq_dec (a - all_moves (t ++ map (fun x => (r,x)) tr)) (a - all_moves t)) as [E1|N1]; [|left; left; lia]. destruct (Nat.eq_dec (coming jobs T') (coming jobs T)) as [E2|N2]; [|left; right; split; [exact E1|]; right; split; [reflexivity|]; left; lia].
    destruct (Nat.eq_dec (answering T') (answering T)) as [E3|N3]; [right; now rewrite E1, E2, E3|left; right; split; [exact E1|]; right; split; [reflexivity|]; right; split; [exact E2|lia]].
  - left. unfold below, rank_of. cbn [k_moves k_stir k_coming k_answering]. assert (St : stir (y_base c') + stir (y_base s') < stir (y_base c) + stir (y_base s)).
    { pose proof (Sa false) as X. pose proof (Sa true) as Y. unfold set_at in X, Y. destruct r; cbn [Bool.eqb both] in *; subst; lia. }
    lia.
Qed.

(** A schedule without end: at each point the transport brings something,
    or somebody acts, or nothing happens; and as long as there is
    something to bring, sooner or later something is brought. Which it is,
    of which stream and how much of it, is left open. *)
Definition deep_schedule (f : nat -> history * dyn3 * dyn3) := f 0 = ([],start here c0 room wait false,start here c0 room wait true) /\
  (forall n, f (S n) = f n \/ acted3 (f n) (f (S n)) \/ brought3 false (f n) (f (S n))) /\
  forall n, (exists y, brought3 false (f n) y) -> exists m, n <= m /\ brought3 false (f m) (f (S m)).
Theorem deep3_finishes f : deep_schedule f -> exists n, let '(T,c,s) := f n in deep_ T c s /\ deep_well here there jobs c0 room wait T c s.
Proof.
  intros (F0 & Fs & Ff). set (at_ := fun n q => let '(T,c,s) := f n in deep_ T c s /\ ranked T c s q).
  assert (St : forall n q, at_ n q -> exists q', at_ (S n) q' /\ at_most q' q /\ (brought3 false (f n) (f (S n)) -> below q' q)).
  { intros n q A. unfold at_ in *. destruct (Fs n) as [E|O].
    - rewrite E. exists q. split; [exact A|]. split; [now right|]. destruct (f n) as [[T c] s]. intros O. exfalso. inversion O as [? ? ? e B X Y|? ? ? e B X Y]; subst; apply (f_equal (@length _)) in Y; rewrite length_app in Y; cbn in Y; lia.
    - destruct (f n) as [[T c] s], (f (S n)) as [[T' c'] s']. destruct A as [D R]. destruct O as [O|O].
      + destruct (acted3_ranked _ _ _ _ _ _ _ D R O) as (q' & R' & L). exists q'. split; [split; [now apply (acted3_deep _ _ _ _ _ _ D)|exact R']|]. split; [exact L|]. intros B. destruct (brought3_ranked _ _ _ _ _ _ _ D R B) as (q2 & R2 & L2).
        exfalso. inversion O as [? ? ? e U X Y|? ? ? e U X Y]; subst; inversion B as [? ? ? e1 B1 X1 Y1|? ? ? e1 B1 X1 Y1]; subst; apply app_inj_tail in Y1 as [_ Y1]; injection Y1 as; subst; apply idleb_ok in U; rewrite (carried_moves _ _ _ _ B1) in U; discriminate.
      + destruct (brought3_ranked _ _ _ _ _ _ _ D R O) as (q' & R' & L). exists q'. split; [split; [now apply (brought3_deep _ _ _ _ _ _ _ _ _ _ _ D)|exact R']|]. split; [now left|auto]. }
  assert (Up : forall m n q, n <= m -> at_ n q -> exists q', at_ m q' /\ at_most q' q).
  { induction 1 as [|m _ IH]; intros A; [exists q; split; [exact A|now right]|]. destruct (IH A) as (q1 & A1 & L1). destruct (St _ _ A1) as (q2 & A2 & L2 & _). exists q2. split; [exact A2|exact (most_trans _ _ _ L2 L1)]. }
  assert (G : forall q n, at_ n q -> exists n, let '(T,c,s) := f n in deep_ T c s /\ deep_well here there jobs c0 room wait T c s).
  { intros q. induction (below_founded q) as [q _ IH]. intros n A. pose proof A as A0. unfold at_ in A0. destruct (f n) as [[T c] s] eqn:En. destruct A0 as [D _]. destruct (deep3_through here there jobs c0 room wait Oc Small _ _ _ D) as [Y|W]; [|exists n; rewrite En; auto].
    rewrite <- En in Y. destruct (Ff n Y) as (m & Lm & O). destruct (Up _ _ _ Lm A) as (q1 & A1 & L1). destruct (St _ _ A1) as (q2 & A2 & _ & L2). apply (IH q2) with (S m); [exact (below_most _ _ _ (L2 O) L1)|exact A2]. }
  assert (D0 : deep_ [] (start here c0 room wait false) (start here c0 room wait true)) by constructor. destruct (deep3_twin here there jobs c0 false room wait Oc Small _ _ _ D0) as (t & l & d & M). eapply (G _ 0). unfold at_. rewrite F0. split; [exact D0|]. exists t,l,d. split; [exact M|reflexivity].
Qed.
End Fair.
