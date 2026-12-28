(** Two HTTP/3 programs with the dynamic table come to their end.

    A step of the transport either moves the two controllers on, of which
    there is a bound ([wide3_bounded]); or it brings octets that the layer
    keeps, and nothing is written then but acknowledgments; or it brings
    acknowledgments, and nothing is written.  So the transport alone
    cannot go on for ever ([deep3_ends]), and where it stops the run is
    through ([deep3_completes]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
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
End Finish.
