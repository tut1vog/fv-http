(** Two HTTP/3 programs with the dynamic table come to their end.

    A step of the transport either moves the two controllers on, of which
    there is a bound ([wide3_bounded]); or it brings octets that the layer
    keeps, and nothing is written then but acknowledgments; or it brings
    acknowledgments, and nothing is written.  So the transport alone
    cannot go on for ever ([deep3_ends]), and where it stops the run is
    through ([deep3_completes]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require HFQpackTransit.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Through RefH3Press RefH3Joint RefH3Dynamic RefH3Follow RefH3Link RefH3Whole RefH3Inlet RefH3Outlet RefH3Sides RefH3Twin RefH3Deep.
Import ListNotations.

(** ** What is still to come *)
Definition rest_of (p : list action3) (q : list event3) id := (length (sent p id) - length (heard q id)) + one (negb (finnedb q id)) + one (negb (resetb q id)) + one (negb (stoppedb q id)).
Definition to_come ids p q := list_sum (map (rest_of p q) ids) + one (negb (begunb q)) + one (negb (RefH3Closed.over q)).
Lemma sum_least (f g : nat -> nat) ids : (forall i, In i ids -> f i <= g i) -> list_sum (map f ids) <= list_sum (map g ids).
Proof. induction ids as [|i ids IH]; intros H; [apply Nat.le_refl|]. cbn [map list_sum fold_right]. pose proof (H i (or_introl eq_refl)). unfold list_sum in *. specialize (IH (fun j I => H j (or_intror I))). lia. Qed.
Lemma sum_less (f g : nat -> nat) ids i : (forall i, In i ids -> f i <= g i) -> In i ids -> f i < g i -> list_sum (map f ids) < list_sum (map g ids).
Proof.
  intros H I L. induction ids as [|j ids IH]; [destruct I|]. pose proof (sum_least f g ids (fun j I => H j (or_intror I))) as M. pose proof (H j (or_introl eq_refl)). cbn [map list_sum fold_right] in *. unfold list_sum in *.
  destruct I as [->|I]; [lia|]. specialize (IH (fun j I => H j (or_intror I)) I). lia.
Qed.
Lemma one_less a b : (b = true -> a = true) -> one (negb a) <= one (negb b). Proof. destruct a, b; cbn; auto; intros H; discriminate (H eq_refl). Qed.
Lemma finnedb_grows q e id : finnedb q id = true -> finnedb (q ++ [e]) id = true.
Proof. rewrite !finnedb_ok. apply RefH3Life.finned_app. Qed.
Lemma resetb_grows q e id : resetb q id = true -> resetb (q ++ [e]) id = true. Proof. unfold resetb. rewrite existsb_app. now intros ->. Qed.
Lemma stoppedb_grows q e id : stoppedb q id = true -> stoppedb (q ++ [e]) id = true. Proof. unfold stoppedb. rewrite existsb_app. now intros ->. Qed.
Lemma rest_grows p q e id : rest_of p (q ++ [e]) id <= rest_of p q id.
Proof.
  unfold rest_of. rewrite heard_app, length_app. pose proof (one_less _ _ (finnedb_grows q e id)). pose proof (one_less _ _ (resetb_grows q e id)). pose proof (one_less _ _ (stoppedb_grows q e id)). lia.
Qed.
Lemma flags_grow q e : one (negb (begunb (q ++ [e]))) <= one (negb (begunb q)) /\ one (negb (RefH3Closed.over (q ++ [e]))) <= one (negb (RefH3Closed.over q)).
Proof. unfold begunb, RefH3Closed.over. rewrite !existsb_app. split; apply one_less; now intros ->. Qed.
Lemma to_come_grows ids p q e : to_come ids p (q ++ [e]) <= to_come ids p q.
Proof. unfold to_come. pose proof (sum_least _ _ ids (fun i _ => rest_grows p q e i)). destruct (flags_grow q e). lia. Qed.
Lemma rest_came cuts p q d : carries cuts p q (H3Came d) -> rest_of (acts3 p) (events3 q ++ [H3Came d]) (r3_sid d) < rest_of (acts3 p) (events3 q) (r3_sid d).
Proof.
  intros B. inversion B as [|d' z Op Nf Nr E Some Fin| | |]; subst. unfold rest_of. set (id := r3_sid d) in *.
  pose proof (one_less _ _ (finnedb_grows (events3 q) (H3Came d) id)) as F1. pose proof (one_less _ _ (resetb_grows (events3 q) (H3Came d) id)). pose proof (one_less _ _ (stoppedb_grows (events3 q) (H3Came d) id)).
  assert (Ho : heard (events3 q ++ [H3Came d]) id = heard (events3 q) id ++ r3_data d) by (rewrite heard_snoc; cbn [heard1]; fold id; now rewrite Nat.eqb_refl). rewrite Ho. assert (Le : length (sent (acts3 p) id) = length (heard (events3 q) id) + length (r3_data d) + length z) by (rewrite <- E, !length_app; lia). rewrite length_app.
  destruct Some as [D|D]; [destruct (r3_data d); [now destruct D|]; cbn [length] in *; lia|].
  assert (X : finnedb (events3 q ++ [H3Came d]) id = true) by (apply finnedb_ok; exists d; split; [apply in_or_app; right; now left|auto]). assert (Y : finnedb (events3 q) id = false) by (apply Bool.not_true_iff_false; now rewrite finnedb_ok). rewrite X, Y in *. cbn [negb one] in *. lia.
Qed.
Theorem to_come_less cuts ids p q e : carries cuts p q e -> (forall d, e = H3Came d -> In (r3_sid d) ids) -> (forall id code, e = H3Reset id code \/ e = H3Stopped id code -> In id ids) -> to_come ids (acts3 p) (events3 q ++ [e]) < to_come ids (acts3 p) (events3 q).
Proof.
  intros B Ic Ir. unfold to_come. destruct (flags_grow (events3 q) e) as [G1 G2]. pose proof (sum_least _ _ ids (fun i _ => rest_grows (acts3 p) (events3 q) e i)) as G3.
  assert (Lt : forall i, In i ids -> rest_of (acts3 p) (events3 q ++ [e]) i < rest_of (acts3 p) (events3 q) i -> list_sum (map (rest_of (acts3 p) (events3 q ++ [e])) ids) < list_sum (map (rest_of (acts3 p) (events3 q)) ids)) by (intros i I L; exact (sum_less _ _ ids i (fun j _ => rest_grows _ _ _ j) I L)).
  pose proof B as B0. destruct B as [Id|d z Op Nf Nr E Some Fin|id code Op Nf Nr X|id code Op N X|N X].
  - assert (X : begunb (events3 q) = false). { apply Bool.not_true_iff_false. intros X. apply existsb_exists in X as (e & I & X). rewrite Forall_forall in Id. destruct (Id _ I) as [->|(j & ->)]; discriminate. }
    assert (Y : begunb (events3 q ++ [H3Begin alpn_h3]) = true) by (unfold begunb; rewrite existsb_app; apply orb_true_r). rewrite X, Y in *. cbn [negb one] in *. lia.
  - specialize (Lt _ (Ic d eq_refl) (rest_came _ _ _ _ B0)). lia.
  - specialize (Lt id (Ir id code (or_introl eq_refl))). enough (rest_of (acts3 p) (events3 q ++ [H3Reset id code]) id < rest_of (acts3 p) (events3 q) id) by (specialize (Lt H); lia).
    unfold rest_of. rewrite heard_app, length_app. pose proof (one_less _ _ (finnedb_grows (events3 q) (H3Reset id code) id)). pose proof (one_less _ _ (stoppedb_grows (events3 q) (H3Reset id code) id)).
    assert (Y : resetb (events3 q ++ [H3Reset id code]) id = true) by (apply resetb_ok; exists code; apply in_or_app; right; now left). assert (Z : resetb (events3 q) id = false) by (apply Bool.not_true_iff_false; now rewrite resetb_ok). rewrite Y, Z. cbn [negb one]. lia.
  - specialize (Lt id (Ir id code (or_intror eq_refl))). enough (rest_of (acts3 p) (events3 q ++ [H3Stopped id code]) id < rest_of (acts3 p) (events3 q) id) by (specialize (Lt H); lia).
    unfold rest_of. rewrite heard_app, length_app. pose proof (one_less _ _ (finnedb_grows (events3 q) (H3Stopped id code) id)). pose proof (one_less _ _ (resetb_grows (events3 q) (H3Stopped id code) id)).
    assert (Y : stoppedb (events3 q ++ [H3Stopped id code]) id = true) by (apply stoppedb_ok; exists code; apply in_or_app; right; now left). assert (Z : stoppedb (events3 q) id = false) by (apply Bool.not_true_iff_false; now rewrite stoppedb_ok). rewrite Y, Z. cbn [negb one]. lia.
  - assert (Y : RefH3Closed.over (events3 q ++ [H3Ends]) = true) by (apply over_ok, in_or_app; right; now left). assert (Z : RefH3Closed.over (events3 q) = false) by (apply Bool.not_true_iff_false; now rewrite over_ok). rewrite Y, Z in *. cbn [negb one] in *. lia.
Qed.
Lemma to_come_same ids p p' q : (forall id, In id ids -> sent p' id = sent p id) -> to_come ids p' q = to_come ids p q.
Proof. intros H. unfold to_come. do 2 f_equal. f_equal. apply map_ext_in. intros id I. unfold rest_of. now rewrite H. Qed.

Section Finish.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (cuts : bool) (room wait : bool -> nat).
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Local Abbreviation cd := (start here c0 room wait false).
Local Abbreviation sd := (start here c0 room wait true).
Local Abbreviation mirrored_ := (mirrored here there jobs c0 cuts room wait).
Local Abbreviation streams_ := (map stream_of (seq 0 (length jobs))).
Definition heard_by w := my_control (negb w) :: my_encoder (negb w) :: streams_.
Lemma parts_streams w id : script (parts here there jobs w) id <> None -> In id streams_.
Proof. destruct w; cbn [parts]; [exact (script_stream jobs (ask_parts there) id)|exact (script_stream jobs (answer_parts here there) id)]. Qed.
Lemma streams_req id : In id streams_ -> forall w, id <> my_decoder w.
Proof. intros I w ->. apply in_map_iff in I as (k & E & _). unfold stream_of, my_decoder in E. destruct w; unfold HFH3Transport.number in E; cbn in E; lia. Qed.
Theorem comes_known T Y t l d r e : mirrored_ T Y t l d -> carries cuts (of3 (negb r) T) (of3 r T) e ->
  (forall x, e = H3Came x -> r3_sid x = my_decoder (negb r) \/ In (r3_sid x) (heard_by r)) /\ forall id code, e = H3Reset id code \/ e = H3Stopped id code -> In id (heard_by r).
Proof.
  intros M B. pose proof (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M) as W. pose proof (side_utters here there jobs c0 cuts Oc _ _ W) as Ut. pose proof (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M) as Be.
  assert (Out : forall w a, In a (acts3 (of3 w T)) -> sendless a -> In a (acts3 (of3 w t))).
  { intros w a I Sa. rewrite (mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ w M) in I. now apply (so_acts _ _ _ (be_out _ _ _ _ _ _ _ _ (Be w))). }
  assert (Nm : forall w id code, In (H3Drop id code) (acts3 (of3 w T)) \/ In (H3Quit id code) (acts3 (of3 w T)) -> In id streams_).
  { intros w id code I. apply (parts_streams (negb w)), (ut_named _ _ _ (Ut w) id code). destruct I as [I|I]; [left|right]; now apply Out. }
  split.
  - intros x ->. inversion B as [|x' z Op Nf Nr E Some Fin| | |]; subst. set (id := r3_sid x) in *. rewrite (mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ (negb r) M) in *.
    assert (X : r3_fin x = true \/ sent (acts3 (l (negb r))) id <> []) by (destruct Some as [D|D]; [right; rewrite <- E; intros X; apply app_eq_nil in X as [_ X]; now apply app_eq_nil in X as [X _]|now left]).
    destruct X as [F|N].
    + destruct (Fin F) as [_ X]. apply (so_ended _ _ _ (be_out _ _ _ _ _ _ _ _ (Be (negb r)))) in X as (b & I). destruct (ut_ends _ _ _ (Ut (negb r)) _ _ I) as (ps & P & _). right. right. right. apply (parts_streams (negb (negb r))). congruence.
    + destruct (so_only _ _ _ (be_out _ _ _ _ _ _ _ _ (Be (negb r))) _ N) as [Nu|[X|[X|X]]]; [|right; left; now symmetry|now left|right; right; left; now symmetry]. right. right. right.
      pose proof (tw_back _ _ _ _ _ _ _ _ _ _ r (mi_twin _ _ _ _ _ _ _ _ _ _ _ _ M)) as K. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (e0 & x0 & W0 & z0 & past & fb & due & [A _ _ _ _ _]).
      destruct (rw_whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu) as [X|(ps & P & _)]; [|apply (parts_streams r); congruence]. rewrite (proj1 (rw_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu)), X in N. now destruct N.
  - intros id code E. right. right. destruct E as [->| ->]; inversion B as [| |id' code' _ _ _ X|id' code' _ _ X|]; subst; [destruct X as [X|X]|]; eapply Nm; eauto.
Qed.
(** The first measure: the streams, the control stream and the encoder
    stream; the second: the decoder streams. *)
Definition coming T := to_come (heard_by false) (acts3 (of3 true T)) (events3 (of3 false T)) + to_come (heard_by true) (acts3 (of3 false T)) (events3 (of3 true T)).
Definition answering T := rest_of (acts3 (of3 true T)) (events3 (of3 false T)) (my_decoder true) + rest_of (acts3 (of3 false T)) (events3 (of3 true T)) (my_decoder false).
Lemma apart_heard w : forall id, In id (heard_by (negb w)) -> id <> my_decoder w.
Proof. intros id [<-|[<-|I]]; [destruct w; vm_compute; discriminate..|now apply streams_req]. Qed.
Theorem measures T Y t l d r e : mirrored_ T Y t l d -> carries cuts (of3 (negb r) T) (of3 r T) e -> hushed r (Y r) e [] ->
  let T' := T ++ [(r,(e,snd (dyn3_did (Y r) e)))] in coming T' < coming T \/ (coming T' <= coming T /\ answering T' < answering T).
Proof.
  intros M B Hu. destruct (comes_known _ _ _ _ _ _ _ M B) as [Kc Kr]. specialize (Hu eq_refl). set (out := snd (dyn3_did (Y r) e)) in *.
  assert (Same : forall id, id <> my_decoder r -> sent out id = []) by (intros id N; destruct Hu as [->|[(b & ->) _]]; [reflexivity|]; unfold sent; cbn [flat_map sent1]; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
  assert (Dec : (exists x, e = H3Came x /\ r3_sid x = my_decoder (negb r)) \/ (forall x, e = H3Came x -> In (r3_sid x) (heard_by r))).
  { destruct e as [p|x|? ?|? ?| | |?]; try (right; discriminate). destruct (Kc x eq_refl) as [X|X]; [left; eauto|right; now intros x' [= <-]]. }
  assert (P1 : forall w, to_come (heard_by w) (acts3 (of3 (negb w) T ++ [(e,out)])) (events3 (of3 w T)) = to_come (heard_by w) (acts3 (of3 (negb w) T)) (events3 (of3 w T)) \/ negb w <> r).
  { intros w. destruct (Bool.bool_dec (negb w) r) as [E|E]; [left|now right]. apply to_come_same. intros id I. rewrite acts3_snoc, sent_app, Same, app_nil_r; [reflexivity|]. rewrite <- E. rewrite <- (negb_involutive w) in I. now apply apart_heard. }
  assert (C1 : to_come (heard_by r) (acts3 (of3 (negb r) T)) (events3 (of3 r T) ++ [e]) <= to_come (heard_by r) (acts3 (of3 (negb r) T)) (events3 (of3 r T))) by apply to_come_grows.
  cbv zeta. unfold coming, answering. rewrite !of3_snoc.
  destruct Dec as [(x & -> & Ex)|Ic].
  - right. assert (O : out = []) by (destruct Hu as [O|[_ N]]; [exact O|destruct (N x eq_refl Ex)]). rewrite O in *. pose proof (rest_came _ _ _ _ B) as L. rewrite Ex in L.
    destruct r; cbn [Bool.eqb negb] in *; rewrite !app_nil_r, !events3_snoc, !acts3_snoc, !app_nil_r; lia.
  - left. pose proof (to_come_less _ _ _ _ _ B Ic Kr) as L. destruct r; cbn [Bool.eqb negb] in *; rewrite !app_nil_r, !events3_snoc.
    + destruct (P1 false) as [P|P]; [|now destruct P]. cbn [negb] in P. rewrite P. rewrite acts3_snoc in *. lia.
    + destruct (P1 true) as [P|P]; [|now destruct P]. cbn [negb] in P. rewrite P. lia.
Qed.

(** ** It ends *)
Local Abbreviation deep_ := (deep3 cuts cd sd).
(** What the transport brings next. *)
Inductive brought3 : history * dyn3 * dyn3 -> history * dyn3 * dyn3 -> Prop :=
| B_client T c s e : carries cuts (of3 true T) (of3 false T) e -> brought3 (T,c,s) (T ++ [(false,(e,snd (dyn3_did c e)))],fst (dyn3_did c e),s)
| B_server T c s e : carries cuts (of3 false T) (of3 true T) e -> brought3 (T,c,s) (T ++ [(true,(e,snd (dyn3_did s e)))],c,fst (dyn3_did s e)).
Lemma brought3_deep T c s T' c' s' : deep_ T c s -> brought3 (T,c,s) (T',c',s') -> deep_ T' c' s'.
Proof. intros D O. inversion O; subst; constructor; auto. Qed.
Lemma brought3_which T c s y : brought3 (T,c,s) y -> exists r e, carries cuts (of3 (negb r) T) (of3 r T) e /\ exists c' s', y = (T ++ [(r,(e,snd (dyn3_did (both c s r) e)))],c',s') /\ forall w, set_at (both c s) r (fst (dyn3_did (both c s r) e)) w = both c' s' w.
Proof. intros O. inversion O as [? ? ? e B|? ? ? e B]; subst; [exists false|exists true]; exists e; (split; [exact B|]); do 2 eexists; (split; [reflexivity|]); now apply both_set. Qed.
Lemma more_heard (t : history) r (tr : trace3) : Forall (fun u => ~ idle3 u) (events3 tr) -> all_moves (t ++ map (fun a => (r,a)) tr) = all_moves t + length tr.
Proof.
  intros F. unfold all_moves. rewrite !of3_add.
  assert (X : forall w, w <> r -> of3 w (map (fun a => (r,a)) tr) = []) by (intros w N; assert (w = negb r) as -> by (destruct w, r; cbn; congruence); apply of3_across).
  assert (L : moves (events3 tr) = length tr).
  { clear - F. unfold moves. induction tr as [|[e a] tr IH]; [reflexivity|]. change (events3 ((e,a) :: tr)) with (e :: events3 tr) in *. inversion F as [|? ? F1 F2]; subst. cbn [filter length]. destruct (idleb e) eqn:I; [apply idleb_ok in I; contradiction|]. cbn [negb length]. now rewrite IH. }
  assert (A : forall a b, moves (a ++ b) = moves a + moves b) by (intros a b; unfold moves; now rewrite filter_app, length_app).
  assert (S1 : of3 r (map (fun a => (r,a)) tr) = tr) by apply of3_same.
  destruct r; [rewrite S1, (X false) by discriminate|rewrite S1, (X true) by discriminate]; rewrite app_nil_r, events3_app, A, L; lia.
Qed.
Theorem deep3_ends T c s : deep_ T c s -> Acc (fun y x => brought3 x y) (T,c,s).
Proof.
  intros D. destruct (deep3_twin here there jobs c0 cuts room wait Oc Small _ _ _ D) as (t & l & d & M).
  remember (S (wide_limit here there jobs) - all_moves t) as a eqn:Ea. revert T c s t l d D M Ea. induction a as [a IHa] using lt_wf_ind. intros T c s t l d D M Ea.
  remember (coming T) as b eqn:Eb. revert T c s l d D M Eb. induction b as [b IHb] using lt_wf_ind. intros T c s l d D M Eb.
  remember (answering T) as g eqn:Eg. revert T c s l d D M Eb Eg. induction g as [g IHg] using lt_wf_ind. intros T c s l d D M Eb Eg.
  constructor. intros [[T' c'] s'] O. pose proof (brought3_deep _ _ _ _ _ _ D O) as D'. destruct (brought3_which _ _ _ _ O) as (r & e & B & c1 & s1 & Ey & Sa). injection Ey as -> <- <-.
  destruct (mirrored_step here there jobs c0 cuts room wait Oc Small _ _ _ _ _ r e M (or_intror B)) as (tr & l' & d' & M' & Ni & Hu). apply (mirrored_same _ _ _ _ _ _ _ _ _ _ _ _ _ Sa) in M'.
  assert (Nu : ~ idle3 e) by (intros I; apply idleb_ok in I; rewrite (carried_moves _ _ _ _ B) in I; discriminate). specialize (Ni Nu). destruct tr as [|x tr].
  - cbn [map] in M'. rewrite app_nil_r in M'. destruct (measures _ _ _ _ _ _ _ M B Hu) as [L|[L1 L2]].
    + eapply (IHb (coming _)); [|exact D'|exact M'|reflexivity]. subst b. exact L.
    + destruct (Nat.eq_dec (coming (T ++ [(r,(e,snd (dyn3_did (both c s r) e)))])) (coming T)) as [E|N]; [eapply (IHg (answering _)); [|exact D'|exact M'|congruence|reflexivity]; subst g; exact L2|eapply (IHb (coming _)); [|exact D'|exact M'|reflexivity]; subst b; lia].
  - pose proof (more_heard t r (x :: tr) Ni) as E. pose proof (wide3_bounded here _ _ _ Oc _ _ _ _ (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M')) as Bd. cbn [length] in E. eapply (IHa _); [|exact D'|exact M'|reflexivity]. subst a. rewrite E in *. lia.
Qed.
End Finish.

(** ** It ends well *)
Section Well.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (room wait : bool -> nat).
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Local Abbreviation deep_ := (deep3 false (start here c0 room wait false) (start here c0 room wait true)).
(** Both have closed in order and the user of the client has been given an
    outcome for every request, which says what became of it. *)
Definition deep_well T c s := c_life (y_base c) = Finished3 /\ c_life (y_base s) = Finished3 /\ In (H3Give (outcomes (y_base c))) (acts3 (of3 false T)) /\ closes (acts3 (of3 false T)) /\
  exists t l d, mirrored here there jobs c0 false room wait T (both c s) t l d /\ settled3 here there jobs t (y_base c) (y_base s).
Theorem deep3_through T c s : deep_ T c s -> (exists y, brought3 false (T,c,s) y) \/ deep_well T c s.
Proof.
  intros D. destruct (deep3_twin here there jobs c0 false room wait Oc Small _ _ _ D) as (t & l & d & M). destruct (deep3_done here there jobs c0 room wait Oc _ _ _ _ _ _ D M) as [([|] & e & B)|(F1 & F2 & G & (k & Cl) & S)]; [left; eexists; exact (B_server _ _ _ _ _ B)|left; eexists; exact (B_client _ _ _ _ _ B)|right].
  assert (Out : forall a, In a (acts3 (of3 false t)) -> sendless a -> In a (acts3 (of3 false T))).
  { intros a I Sa. rewrite (mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ false M). now apply (so_acts _ _ _ (be_out _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M false))). }
  split; [exact F1|]. split; [exact F2|]. split; [now apply Out|]. split; [exists k; now apply Out|]. exists t,l,d. auto.
Qed.
Theorem deep3_completes T c s : deep_ T c s -> exists T' c' s', deep_ (T ++ T') c' s' /\ deep_well (T ++ T') c' s'.
Proof.
  intros D. pose proof (deep3_ends here there jobs c0 false room wait Oc Small _ _ _ D) as A. remember (T,c,s) as x eqn:E. revert T c s D E. induction A as [x _ IH]. intros T c s D ->.
  destruct (deep3_through _ _ _ D) as [([[T1 c1] s1] & O)|F]; [|exists [],c,s; rewrite app_nil_r; auto].
  destruct (IH _ O _ _ _ (ltac:(eapply brought3_deep; [exact D|exact O])) eq_refl) as (T' & c' & s' & D' & F). assert (X : exists z, T1 = T ++ z) by (inversion O; subst; eauto). destruct X as (z & ->).
  exists (z ++ T'),c',s'. rewrite app_assoc. auto.
Qed.
End Well.

(** ** What is said of a run *)
Section Statement.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (room wait : bool -> nat).
Local Abbreviation s0 := (conn3_server here).
(** [T] is the run of the two programs, [t] that of their controllers. *)
Record Deep3 cuts (T : history) (c s : dyn3) (t : history) : Prop := {
  (** The controllers do what they do on the static table alone. *)
  d3_wide : wide3 cuts c0 s0 t (y_base c) (y_base s);
  (** What is done besides writing is the same, and so are the streams that
      have been ended; the user's and the operator's wishes in [t] are
      theirs in [T]. *)
  d3_acts : forall w a, sendless a -> In a (acts3 (of3 w T)) <-> In a (acts3 (of3 w t));
  d3_ended : forall w id, ended_by (acts3 (of3 w T)) id <-> ended_by (acts3 (of3 w t)) id;
  d3_users : forall w u, idle3 u -> In u (events3 (of3 w t)) -> In u (events3 (of3 w T));
  (** On a request stream go the frames of the same message, the DATA as
      they are and for each HEADERS a section of its own encoding; and what
      the reader has made of them is the start of that message.  What is
      on its way comes in order. *)
  d3_streams : forall w id, req id -> exists cells, sent (acts3 (of3 w T)) id = flat_map (raw (room (negb w))) cells /\ Forall (cell_ok (room (negb w))) cells /\
    sent (acts3 (of3 w t)) id = flat_map retell (map said cells) /\ (cells = [] \/ exists ps, script (parts here there jobs (negb w)) id = Some ps /\ map said cells = meant ps) /\
    forall lg, lane_of (m_lanes (y_in (both c s (negb w)))) id = Some lg -> exists rest, map said cells = l_events lg ++ rest;
  d3_flows : forall w id, req id -> c_life (y_base (both c s w)) = Running3 -> exists z, heard (events3 (of3 w T)) id ++ z = sent (acts3 (of3 (negb w) T)) id;
  (** Each says in its SETTINGS what it allows, and the other keeps to it:
      encoder, encoder stream and decoder are at a point of an HF history
      with that table and that number of waiting streams. *)
  d3_settings : forall w, sent (acts3 (of3 w T)) (my_control w) = [] \/ exists q, sent (acts3 (of3 w T)) (my_control w) = vint 0 ++ settings_of (room w) (wait w) ++ q;
  d3_tables : forall w, exists e x, HFQpackTransit.history lim (room (negb w)) (wait (negb w)) e x (m_dec (y_in (both c s (negb w)))) /\
    match y_enc (both c s w) with Some e' => e' = e | None => e = fresh (room (negb w)) (wait (negb w)) end;
  (** The reading of the peer's sections and instructions is an HF trace,
      and the decoder stream reports it. *)
  d3_reading : forall w, trace lim (side3 w) [(my_encoder (negb w),HFH3Control.Encoder)] (init_decoder (room w) (wait w)) (m_log (y_in (both c s w))) (m_dec (y_in (both c s w)));
  d3_reports : forall w, sent (acts3 (of3 w T)) (my_decoder w) = [] \/ sent (acts3 (of3 w T)) (my_decoder w) = vint 3 ++ flat_map write_feedback (reports (m_log (y_in (both c s w)))) }.
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Theorem deep3_holds cuts T c s : deep3 cuts (start here c0 room wait false) (start here c0 room wait true) T c s -> exists t, Deep3 cuts T c s t.
Proof.
  intros D. destruct (deep3_twin here there jobs c0 cuts room wait Oc Small _ _ _ D) as (t & l & d & M). exists t. pose proof (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M) as Be.
  pose proof (fun w => mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ w M) as Ma. pose proof (tw_over _ _ _ _ _ _ _ _ _ _ (mi_twin _ _ _ _ _ _ _ _ _ _ _ _ M)) as Ov. constructor.
  - exact (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M).
  - intros w a Sa. rewrite Ma. exact (so_acts _ _ _ (be_out _ _ _ _ _ _ _ _ (Be w)) a Sa).
  - intros w id. rewrite Ma. exact (so_ended _ _ _ (be_out _ _ _ _ _ _ _ _ (Be w)) id).
  - intros w u U I. apply (mi_users _ _ _ _ _ _ _ _ _ _ _ _ M w u U) in I. destruct (mi_split _ _ _ _ _ _ _ _ _ _ _ _ M w) as (-> & _). rewrite events3_app. apply in_or_app. now left.
  - intros w id Nu. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ (Ov w)) as (e0 & x & W & z & past & fb & due & [A _ _ _ _ _]). exists (W id). rewrite Ma. destruct (rw_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu) as [S1 S2].
    split; [exact S1|]. split; [exact (go_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A) id)|]. split; [exact S2|]. split; [exact (rw_whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu)|].
    intros lg L. pose proof (lane_in _ _ _ L) as [Il <-]. pose proof (go_lanes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A)) as Fl. rewrite Forall_forall in Fl. destruct (Fl _ Il) as [(told & todo & Ew & Ev & _) _]. exists (map said todo). now rewrite Ew, map_app, Ev.
  - intros w id Nu L. rewrite Ma, (moment_live _ _ _ _ _ _ _ _ _ _ _ _ M w) by congruence. exact (stream_start _ _ _ _ _ _ _ _ _ _ _ _ M w id Nu).
  - intros w. rewrite Ma. destruct (wo_wrote _ _ _ _ _ _ _ _ _ _ _ _ _ (Ov w)) as [[E _]|(q & E & _)]; [now left|right; now exists q].
  - intros w. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ (Ov w)) as (e0 & x & W & z & past & fb & due & [A _ En _ _ _]). exists e0,x. split; [exact (jn_history _ _ _ _ _ _ _ (go_joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A)))|].
    unfold stands in En. destruct (y_enc _); [now symmetry|exact En].
  - intros w. pose proof (tw_back _ _ _ _ _ _ _ _ _ _ w (mi_twin _ _ _ _ _ _ _ _ _ _ _ _ M)) as K. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (e0 & x & W & z & past & fb & due & [A _ _ _ _ _]).
    pose proof (he_trace _ _ _ _ _ _ (go_held _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A))) as X. unfold reader in X. rewrite negb_involutive in X. exact X.
  - intros w. rewrite Ma. destruct (be_phase _ _ _ _ _ _ _ _ (Be w)) as [(_ & _ & Ns)|(_ & Sd & _)]; [left; now apply sendless_sent|now right].
Qed.
(** The answers: a request that the user has not taken back, that the
    operator has not declined and that is below the number in the GOAWAY
    has its right answer once the client has closed. *)
Definition given_up (T : history) (s : dyn3) id := In (H3Cancel id) (events3 (of3 false T)) \/ In (H3Cancel id) (events3 (of3 true T)) \/ exists n, c_cut (y_base s) = Some n /\ n <= id.
Theorem deep3_served T c s k j : deep3 false (start here c0 room wait false) (start here c0 room wait true) T c s -> c_life (y_base c) = Finished3 -> nth_error jobs k = Some j -> ~ given_up T s (stream_of k) ->
  nth_error (outcomes (y_base c)) k = Some (stream_of k,right3 here there j).
Proof.
  intros D F N Ng. destruct (deep3_holds _ _ _ _ D) as (t & H). apply (wide3_served here _ _ _ Oc _ _ _ _ _ (d3_wide _ _ _ _ _ H) F N). intros [X|[X|X]]; apply Ng; [left|right; left|right; now right]; (eapply (d3_users _ _ _ _ _ H); [right; now eexists|exact X]).
Qed.
End Statement.
