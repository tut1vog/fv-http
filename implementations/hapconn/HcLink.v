(** * DELTA-IV-C (file HcLink): two connections and what is between them

    The intermediary is known here by four things of one moment: what is
    known of each of its connections ([g] of the client's, [u] of the one
    behind), of which octets behind it took each octet that it gave
    ([src]), and for which request of the client its own request was sent
    ([fwd]).  What is asked of these is [Joined].

    - [link_run]: they are the end of an execution of [TRLink.JRun], with
      all of it on record;
    - [link_only]: the only desync there can be is of the line of the
      responses to the client: where the client finds the end of a message
      in another place than the intermediary set it;
    - [link_apart]: as long as the client counts the ends right up to each
      octet that it uses, what it uses was made for the request that it uses
      it for, was taken from octets that were made for the request sent for
      that one, and nothing is misdrawn, whether or not the lines agree;
    - [real_is], [real_registers]: the same of the intermediary itself,
      beside the record ([TRLinkReal]).
    [two] and what is said of it is as in IV1323 (PartLink of implementations/pair/),
    which is of nginx + nginx and is not loaded here.  No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlyExact.
From FvHttp Require Import TRCommon TROrigin TRDesync TRBreach TRUnits TRSpots TRRelay TRLink TRLinkReal.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe ConnEngine ConnBook ConnReal.
From IVHapConn Require Import HcRow.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Two executions as one *)
Section TWO.
Variables a b : engine.
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Variables (ds : g_X a -> nat -> option (list (nat * (g_X b * nat)))) (o : nat -> option (Origin nat)).
Definition downs (w : list (g_ev a)) : list (jev a b) := map (fun e => JDn a b e ds) w.
Definition ups0 (w : list (g_ev b)) : list (jev a b) := map (fun e => JUp a b 0 e o) w.
Definition two (w1 : list (g_ev a)) (w : list (g_ev b)) (w2 : list (g_ev a)) : list (jev a b) := downs w1 ++ ups0 w ++ downs w2.
Lemma downs_is w : dn a b (downs w) = w /\ forall c, ups a b c (downs w) = [].
Proof. induction w as [|e w (IH & IH')]; [split; reflexivity|]. split; [cbn; f_equal; exact IH|intros c; exact (IH' c)]. Qed.
Lemma ups0_is w : dn a b (ups0 w) = [] /\ ups a b 0 (ups0 w) = w /\ forall c, ups a b (S c) (ups0 w) = [].
Proof. induction w as [|e w (IH & I0 & I1)]; [repeat split; reflexivity|]. split; [exact IH|]. split; [cbn; f_equal; exact I0|intros c; exact (I1 c)]. Qed.
Lemma two_dn w1 w w2 : dn a b (two w1 w w2) = w1 ++ w2.
Proof. unfold two. rewrite !dn_app, (proj1 (downs_is w1)), (proj1 (downs_is w2)), (proj1 (ups0_is w)). reflexivity. Qed.
Lemma two_up w1 w w2 : ups a b 0 (two w1 w w2) = w.
Proof. unfold two. rewrite !ups_app, !(proj2 (downs_is _)), (proj1 (proj2 (ups0_is w))). apply app_nil_r. Qed.
Lemma two_later w1 w w2 c : ups a b (S c) (two w1 w w2) = [].
Proof. unfold two. rewrite !ups_app, !(proj2 (downs_is _)), (proj2 (proj2 (ups0_is w))). reflexivity. Qed.
Variables (w1 w2 : list (g_ev a)) (w : list (g_ev b)).
Hypotheses (Ra : g_run a (w1 ++ w2)) (Rb : g_run b w).
Hypothesis Quiet1 : forall x p, ~ Is_made (g_side a w1) x p.
Hypothesis Asks1 : forall i, Is_asked (g_side a (w1 ++ w2)) i -> Is_asked (g_side a w1) i.
Hypothesis Came : forall x p l c y q, Is_made (g_side a (w1 ++ w2)) x p -> ds x p = Some l -> In (c, (y, q)) l -> c = 0 /\ g_came b w y q.
Hypothesis For : forall j i, Is_asked (g_side b w) j -> o j = Some (ClientRequest i) -> Is_asked (g_side a (w1 ++ w2)) i.
Lemma made_on u v x p : g_run a (u ++ v) -> Is_made (g_side a u) x p -> Is_made (g_side a (u ++ v)) x p.
Proof. intros R [(q & Q)|Q]; [left; exists q; exact (gr_for _ _ (g_grows _ La _ _ R) _ _ _ Q)|right; exact (gr_none _ _ (g_grows _ La _ _ R) _ _ Q)]. Qed.
Lemma asked_on_ u v j : g_run b (u ++ v) -> Is_asked (g_side b u) j -> Is_asked (g_side b (u ++ v)) j.
Proof. intros R (q & Q). exists q. exact (gr_asked _ _ (g_grows _ Lb _ _ R) _ _ Q). Qed.
Theorem two_run : JRun a b (two w1 w w2).
Proof.
  assert (R1 : forall u v, w1 = u ++ v -> JRun a b (downs u)).
  { induction u as [|e u IH] using rev_ind; intros v E; [constructor|]. unfold downs. rewrite map_app. cbn [map]. fold (downs u).
    assert (Rs : g_run a (u ++ [e])) by (apply (g_front _ La _ (v ++ w2)); rewrite app_assoc, <- E; exact Ra).
    apply JR_dn; [apply (IH (e :: v)); rewrite E, <- app_assoc; reflexivity|rewrite (proj1 (downs_is u)); exact Rs|]. intros x p l c y q (Md & _) _ _. exfalso. rewrite (proj1 (downs_is u)) in Md. apply (Quiet1 x p). rewrite E. apply made_on; [rewrite <- E; exact (g_front _ La _ _ Ra)|exact Md]. }
  assert (R2 : forall u v, w = u ++ v -> JRun a b (downs w1 ++ ups0 u)).
  { induction u as [|e u IH] using rev_ind; intros v E; [cbn; rewrite app_nil_r; exact (R1 w1 [] (eq_sym (app_nil_r _)))|]. unfold ups0. rewrite map_app. cbn [map]. fold (ups0 u). rewrite app_assoc.
    assert (Eu : ups a b 0 (downs w1 ++ ups0 u) = u) by (rewrite ups_app, (proj2 (downs_is _)), (proj1 (proj2 (ups0_is u))); reflexivity). assert (Ed : dn a b (downs w1 ++ ups0 u) = w1) by (rewrite dn_app, (proj1 (downs_is _)), (proj1 (ups0_is u)); apply app_nil_r).
    apply JR_up; [apply (IH (e :: v)); rewrite E, <- app_assoc; reflexivity|rewrite Eu; apply (g_front _ Lb _ v); rewrite <- E; exact Rb|]. rewrite Eu, Ed. intros j i (As & _) Eo. apply Asks1. apply (For j i); [|exact Eo]. rewrite E. apply asked_on_; [rewrite <- E; exact Rb|exact As]. }
  assert (R3 : forall u v, w2 = u ++ v -> JRun a b (two w1 w u)); [|exact (R3 w2 [] (eq_sym (app_nil_r _)))].
  induction u as [|e u IH] using rev_ind; intros v E; [unfold two; cbn; rewrite app_nil_r; exact (R2 w [] (eq_sym (app_nil_r _)))|].
  assert (Es : two w1 w (u ++ [e]) = two w1 w u ++ [JDn a b e ds]) by (unfold two, downs; rewrite map_app, !app_assoc; reflexivity). rewrite Es.
  assert (Rs : g_run a ((w1 ++ u) ++ [e])) by (apply (g_front _ La _ v); rewrite <- !app_assoc; rewrite <- app_assoc in E; rewrite <- E; exact Ra).
  apply JR_dn; [apply (IH (e :: v)); rewrite E, <- app_assoc; reflexivity|rewrite two_dn; exact Rs|]. rewrite two_dn. intros x p l c y q (Md & _) Eo I. destruct (Came x p l c y q) as (-> & Q); [|exact Eo|exact I|rewrite two_up; exact Q].
  rewrite E. replace (w1 ++ (u ++ [e]) ++ v) with (((w1 ++ u) ++ [e]) ++ v) by now rewrite <- !app_assoc. apply made_on; [|exact Md]. rewrite <- !app_assoc. rewrite <- app_assoc in E. rewrite <- E. exact Ra.
Qed.
Lemma two_dn_is e d : In (JDn a b e d) (two w1 w w2) -> d = ds.
Proof. unfold two, downs, ups0. rewrite !in_app_iff, !in_map_iff. intros [(? & [= _ ->] & _)|[(? & X & _)|(? & [= _ ->] & _)]]; try reflexivity. discriminate X. Qed.
Lemma two_up_is c e d : In (JUp a b c e d) (two w1 w w2) -> c = 0 /\ d = o.
Proof. unfold two, downs, ups0. rewrite !in_app_iff, !in_map_iff. intros [(? & X & _)|[(? & [= <- _ <-] & _)|(? & X & _)]]; [discriminate X|auto|discriminate X]. Qed.
Theorem two_rec x p r : Rec_of a b (two w1 w w2) x p r <-> Is_made (g_side a (w1 ++ w2)) x p /\ r = ds x p.
Proof.
  assert (One : forall r, Rec_of a b (two w1 w w2) x p r -> Is_made (g_side a (w1 ++ w2)) x p /\ r = ds x p).
  { intros r0 (t1 & e & d & t2 & E & (Md & _) & ->). assert (d = ds) as -> by (apply (two_dn_is e); rewrite E; apply in_or_app; right; left; reflexivity). split; [|reflexivity].
    pose proof (two_dn w1 w w2) as Q. rewrite E, dn_app in Q. change (dn a b (JDn a b e ds :: t2)) with ([e] ++ dn a b t2) in Q. rewrite app_assoc in Q. rewrite <- Q. apply made_on; [rewrite Q; exact Ra|exact Md]. }
  split; [apply One|]. intros (Md & ->). destruct (rec_there _ _ La _ x p two_run) as (r0 & H); [rewrite two_dn; exact Md|]. pose proof (One _ H) as (_ & ->). exact H.
Qed.
Theorem two_sent c j r : Sent_as a b (two w1 w w2) c j r <-> c = 0 /\ Is_asked (g_side b w) j /\ r = o j.
Proof.
  assert (One : forall r, Sent_as a b (two w1 w w2) c j r -> c = 0 /\ Is_asked (g_side b w) j /\ r = o j).
  { intros r0 (t1 & e & d & t2 & E & (Md & _) & ->). destruct (two_up_is c e d) as (-> & ->); [rewrite E; apply in_or_app; right; left; reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    pose proof (two_up w1 w w2) as Q. rewrite E, ups_app in Q. change (ups a b 0 (JUp a b 0 e o :: t2)) with ([e] ++ ups a b 0 t2) in Q. rewrite app_assoc in Q. rewrite <- Q. apply asked_on_; [rewrite Q; exact Rb|exact Md]. }
  split; [apply One|]. intros (-> & Md & ->). destruct (sent_there _ _ Lb _ 0 j two_run) as (r0 & H); [rewrite two_up; exact Md|]. pose proof (One _ H) as (_ & _ & ->). exact H.
Qed.
End TWO.

(** ** What is asked *)
Local Abbreviation Up := (conn_engine turned made_once).
Record Joined (g u : snap) (src : nat -> list nat) (fwd : nat -> nat) : Prop := mkJoined {
  jn_fair : Fair_g g;
  jn_cut : n_take g = firstn (length (n_take g)) (n_put g);        (* the requests are cut as the client cut them *)
  jn_begun : forall i, In i (n_emit g) -> exists p, In p (n_take g) /\ i_cause i = Some (p_no p);
  jn_order : placed 0 (n_emit g) = true;
  jn_src : forall p m, p < length (n_emit g) -> In m (src p) -> m < length (n_got u) /\ exists i i' j, nth_error (n_emit g) p = Some i /\ nth_error (n_emit u) m = Some i' /\ i_cause i' = Some j /\ i_cause i = Some (fwd j);
  jn_fwd : forall p, In p (n_put u) -> exists q, In q (n_put g) /\ p_no q = fwd (p_no p) }.
(** The client finds as many ends before each octet that it uses as there are. *)
Definition Counts (g : snap) : Prop := forall m, m < length (n_got g) -> fins (firstn m (n_got g)) = fins (firstn m (map i_kind (n_emit g))).

Section DOWN.
Variables (g u : snap) (src : nat -> list nat) (fwd : nat -> nat).
Hypothesis J : Joined g u src fwd.
Local Abbreviation t := (told_as g).
Local Abbreviation P := (px t).
Local Abbreviation Q := (sc t).
Lemma dn_run : crun in_row any_end t. Proof. exact (tale_run g (jn_fair _ _ _ _ J)). Qed.
Lemma dn_sound : Sound P Q. Proof. exact (wide_sound _ dn_run). Qed.
Theorem dn_requests : line_ok P Q true.
Proof.
  destruct (told_is g) as [Pu Ta _ _ _ _ _]. apply fit_same_marks. intros m b N. cbn [read wrote] in *. unfold read_marks, put_marks, lasts in *. rewrite Pu. rewrite Ta, (jn_cut _ _ _ _ J) in N. rewrite <- firstn_map, nth_error_firstn in N.
  destruct (m <? length (n_take g)); [exact N|discriminate N].
Qed.
Lemma dn_begun : all_begun Q.
Proof.
  intros a i b E. destruct (told_is g) as [_ Ta Em _ _ _ _]. assert (I : In i (n_emit g)) by (rewrite <- Em, E, emits_app; apply in_or_app; right; now left). destruct (jn_begun _ _ _ _ J i I) as (p & Ip & C). exists p. split; [|exact C].
  assert (Z : takes a = n_take g); [|now rewrite Z]. rewrite told_sc in E. set (z := map Emit (n_emit g) ++ (if n_shut g then [Shut] else [])) in *.
  assert (G : forall l a, map Take l ++ z = a ++ Emit i :: b -> takes a = l).
  { clear. intros l. induction l as [|q l IH]; intros [|e a] E; cbn [map app] in E.
    - reflexivity.
    - assert (N : takes z = []) by (unfold z; rewrite takes_app, (proj1 (no_takes _)); now destruct (n_shut g)). rewrite E in N. change (e :: a ++ Emit i :: b) with ((e :: a) ++ Emit i :: b) in N. rewrite takes_app in N. now apply app_eq_nil in N.
    - discriminate E.
    - injection E as <- E. cbn. f_equal. exact (IH _ E). }
  exact (G _ _ E).
Qed.
Lemma right_counts : Counts g -> right P Q.
Proof.
  intros C m j Cl. destruct (told_is g) as [_ _ Em Go _ _ Wh]. pose proof (nth_low _ _ _ Cl) as L. rewrite claims_len, Go in L. rewrite (Wh m L) in Cl. injection Cl as <-. pose proof (fg_used _ (jn_fair _ _ _ _ J)) as Lu.
  destruct (nth_in (n_emit g) m ltac:(lia)) as (i & N). exists i. rewrite Em. split; [exact N|]. rewrite (placed_nth _ _ _ (jn_order _ _ _ _ J) N), (C m L). now rewrite firstn_map.
Qed.
Theorem dn_attributed : Counts g -> attributed P Q.
Proof. intros C. apply (attributed_right _ _ dn_sound dn_requests). split; [exact (right_counts C)|exact (begun_grounded _ _ dn_begun)]. Qed.
Lemma ok_counts : line_ok P Q false -> Counts g.
Proof.
  intros K m L. destruct (told_is g) as [_ _ Em Go _ _ _]. pose proof (sound_marks _ _ dn_sound) as [_ Ls]. unfold line_ok in K. cbn [wrote read] in K. unfold used_marks, made_marks in *. rewrite Go, Em in *.
  pose proof (fit_firstn _ _ _ _ Ls K ltac:(unfold finals; rewrite length_map; exact L)) as E. rewrite <- !trues_fins. f_equal. unfold finals in *. rewrite <- !firstn_map. exact (eq_sym E).
Qed.
(** The one way to go wrong on this connection. *)
Theorem dn_only : Conn_desync P Q <-> line_desync P Q false.
Proof.
  rewrite (desync_is _ _ dn_sound). split; [|tauto]. intros D. destruct (ok_or _ _ false dn_sound) as [B|B]; [exfalso|exact B].
  pose proof (dn_attributed (ok_counts B)) as A. apply (attributed_is _ _ (sound_marks _ _ dn_sound) (sound_used _ _ dn_sound)) in A. pose proof (proj1 (ok_line _ _ true dn_sound) dn_requests). pose proof (proj1 (ok_line _ _ false dn_sound) B). tauto.
Qed.
(** The number of the request that an octet was made for. *)
Lemma dn_made p q i : made_for P Q tt p q -> CDeeds P Q (Asked q i) -> exists x, nth_error (n_emit g) p = Some x /\ i_cause x = Some i.
Proof.
  intros (E & N & A) Aq. apply asked_is in Aq as (a & -> & _ & <-). cbn [snd] in N. destruct (told_is g) as [_ Ta Em _ _ _ _]. destruct (root_place _ _ _ (so_takes _ _ dn_sound) N) as (x & j & Nx & C & L & _ & T). exists x. rewrite Em in Nx. split; [exact Nx|]. rewrite C, <- T. f_equal.
  unfold number. f_equal. symmetry. refine (fit_firstn _ _ _ _ (proj1 (sound_marks _ _ dn_sound)) dn_requests _). unfold read_marks, lasts. rewrite length_map. exact L.
Qed.
Lemma dn_there x p : Is_made (side_of t) x p <-> p < length (n_emit g).
Proof. rewrite (made_is in_row any_end t x p dn_run), (td_emit _ (told_is g)). reflexivity. Qed.
Lemma dn_asks i : Is_asked (side_of t) i <-> exists p, In p (n_put g) /\ p_no p = i.
Proof.
  pose proof (td_put _ (told_is g)) as Pu. pose proof (so_puts _ _ dn_sound) as Rw. split.
  - intros (q & A). apply asked_is in A as (a & _ & As & E). destruct (number_is _ _ Rw As) as (p & N & Ep). exists p. rewrite Pu in N. split; [exact (nth_error_In _ _ N)|congruence].
  - intros (p & I & E). destruct (spot_of i (n_put g)) as [a|] eqn:Sp; [|exfalso; exact (proj1 (spot_none _ _) Sp p I E)]. apply spot_some in Sp as ((p0 & N & E0) & F). exists (true, a). apply asked_is. exists a. split; [reflexivity|].
    rewrite <- Pu in N, F. assert (Nu : number P a = i) by (rewrite <- E0; exact (row_number _ Rw _ _ N)). split; [|exact Nu]. split; [|unfold put_marks, lasts; rewrite length_map; exact (nth_low _ _ _ N)].
    destruct a as [|m]; [exact Logic.I|]. cbn. destruct (nth_in (puts P) m ltac:(pose proof (nth_low _ _ _ N); lia)) as [q Nq]. unfold put_marks, lasts. rewrite nth_error_map, Nq. cbn. destruct (is_last (p_at q)) eqn:Lq; [reflexivity|exfalso]. apply (F m q ltac:(lia) Nq).
    rewrite <- (row_number _ Rw _ _ Nq), <- Nu. unfold number. rewrite (count_next _ m false) by (unfold put_marks, lasts; rewrite nth_error_map, Nq; cbn; now rewrite Lq). now rewrite Nat.add_0_r.
Qed.
End DOWN.

(** ** The link *)
Section LINK.
Variables (g u : snap) (src : nat -> list nat) (fwd : nat -> nat) (w : list ev).
Hypothesis J : Joined g u src fwd.
Hypotheses (Rw : crun turned made_once w) (Sw : shows w u) (Nw : ~ Conn_desync (px w) (sc w)).
Definition of_src (_ : unit) (p : nat) : option (list (nat * (unit * nat))) := Some (map (fun m => (0, (tt, m))) (src p)).
Definition for_ (j : nat) : option (Origin nat) := Some (ClientRequest (fwd j)).
Definition link : list (jev wide Up) := two wide Up (fun _ => of_src tt) for_ (asks_ev g) w (serves g ++ uses g).
Local Abbreviation LW := wide_lawful.
Local Abbreviation LU := (conn_lawful turned made_once turned_orderly).
Lemma up_sound : Sound (px w) (sc w). Proof. exact (crun_sound _ _ turned_orderly _ Rw). Qed.
Lemma asks_quiet x p : ~ Is_made (side_of (asks_ev g)) x p.
Proof.
  intros M. apply (made_is in_row any_end _ x p (asks_run g (jn_fair _ _ _ _ J))) in M. rewrite (proj1 (proj2 (asks_px g))) in M. cbn in M. lia.
Qed.
Lemma same_asks i : Is_asked (side_of (told_as g)) i -> Is_asked (side_of (asks_ev g)) i.
Proof.
  intros (q & A). apply asked_is in A as (a & -> & [Op L] & <-). assert (E : put_marks (px (told_as g)) = put_marks (px (asks_ev g))) by (unfold put_marks; now rewrite (td_put _ (told_is g)), (proj1 (asks_px g))).
  exists (true, a). apply asked_is. exists a. split; [reflexivity|]. unfold asks, number in *. rewrite E in *. auto.
Qed.
Lemma src_came x p l c y q : Is_made (side_of (told_as g)) x p -> of_src tt p = Some l -> In (c, (y, q)) l -> c = 0 /\ g_came Up w y q.
Proof.
  intros M [= <-] I. apply (dn_there g u src fwd J) in M. apply in_map_iff in I as (m & [= <- _ <-] & I). split; [reflexivity|]. cbn. rewrite (sh_come _ _ Sw). exact (proj1 (jn_src _ _ _ _ J _ _ M I)).
Qed.
Lemma up_asks j : Is_asked (side_of w) j -> exists p, In p (n_put u) /\ p_no p = j.
Proof. intros (q & A). apply asked_is in A as (a & _ & As & E). destruct (number_is _ _ (so_puts _ _ up_sound) As) as (p & N & Ep). exists p. rewrite (sh_put _ _ Sw) in N. split; [exact (nth_error_In _ _ N)|congruence]. Qed.
Lemma up_for j i : Is_asked (side_of w) j -> for_ j = Some (ClientRequest i) -> Is_asked (side_of (told_as g)) i.
Proof. intros A [= <-]. destruct (up_asks j A) as (p & I & <-). destruct (jn_fwd _ _ _ _ J p I) as (q & Iq & E). apply (dn_asks g u src fwd J). eauto. Qed.
Theorem link_run : JRun wide Up link.
Proof. exact (two_run wide Up LW LU (fun _ => of_src tt) for_ _ _ w (dn_run g u src fwd J) Rw asks_quiet same_asks src_came up_for). Qed.
Lemma link_dn : dn wide Up link = told_as g. Proof. apply two_dn. Qed.
Lemma link_up : ups wide Up 0 link = w. Proof. apply two_up. Qed.
Lemma link_later c : ups wide Up (S c) link = []. Proof. apply two_later. Qed.
Theorem link_rec x p r : Rec_of wide Up link x p r <-> p < length (n_emit g) /\ r = of_src tt p.
Proof. rewrite <- (dn_there g u src fwd J x p). exact (two_rec wide Up LW LU (fun _ => of_src tt) for_ _ _ w (dn_run g u src fwd J) Rw asks_quiet same_asks src_came up_for x p r). Qed.
Theorem link_sent c j r : Sent_as wide Up link c j r <-> c = 0 /\ Is_asked (side_of w) j /\ r = for_ j.
Proof. exact (two_sent wide Up LW LU (fun _ => of_src tt) for_ _ _ w (dn_run g u src fwd J) Rw asks_quiet same_asks src_came up_for c j r). Qed.
Theorem link_record : On_record wide Up link.
Proof. split; [intros x p H; apply link_rec in H as (_ & H); discriminate H|intros c j H; apply link_sent in H as (_ & _ & H); discriminate H]. Qed.
Lemma link_good : Goods wide Up link. Proof. split; [exact I|intros c; exact I]. Qed.

(** *** What can be wrong *)
Lemma none_wrong c : ~ Desync_on (g_side Up (ups wide Up c link)).
Proof.
  destruct c as [|c]; [rewrite link_up; exact Nw|]. rewrite link_later. pose proof (crun_sound _ _ turned_orderly _ (C0 turned made_once)) as So. change (~ Conn_desync (px []) (sc [])). apply (safe_is _ _ So).
  split; [intros m L; cbn in L; lia|]. split; [intros m L; cbn in L; lia|]. intros p n U. unfold used_for in U. destruct p; discriminate U.
Qed.
Lemma up_item c y m q j : s_for (g_side Up (ups wide Up c link)) y m q -> s_deeds (g_side Up (ups wide Up c link)) (Asked q j) -> c = 0 -> exists i, nth_error (n_emit u) m = Some i /\ i_cause i = Some j.
Proof.
  intros F A ->. rewrite link_up in F, A. destruct F as (_ & N & _). apply asked_is in A as (a & -> & _ & <-). cbn [snd] in N. pose proof up_sound as So. destruct (root_place _ _ _ (so_takes _ _ So) N) as (i & j & Ni & C & L & _ & T). exists i. rewrite (sh_emit _ _ Sw) in Ni. split; [exact Ni|]. rewrite C, <- T. f_equal.
  apply (safe_is _ _ So) in Nw as (Fq & _). unfold number. f_equal. symmetry. refine (fit_firstn _ _ _ _ (proj1 (sound_marks _ _ So)) Fq _). unfold read_marks, lasts. rewrite length_map. exact L.
Qed.
Lemma drew_is x p c y m : drew_ wide Up link x p c y m <-> p < length (n_emit g) /\ c = 0 /\ In m (src p).
Proof.
  split; [intros (l & R & I)|intros (L & -> & I)].
  - apply link_rec in R as (L & [= ->]). apply in_map_iff in I as (m' & [= <- _ <-] & I). auto.
  - exists (map (fun m => (0, (tt, m))) (src p)). split; [apply link_rec; auto|]. destruct y. now apply (in_map (fun m => (0, (tt, m)))).
Qed.
(** Nothing is given as the answer to another request, wherever the client finds its ends. *)
Theorem link_drawn : ~ Misdrawn (g_side wide (dn wide Up link)) (fun c => g_side Up (ups wide Up c link)) (snt_ wide Up link) (drew_ wide Up link).
Proof.
  intros (x & p & q & i & c & y & m & F & A & D & H). rewrite link_dn in F, A. destruct x. destruct (dn_made g u src fwd J p q i F A) as (it & Ni & Ci). apply drew_is in D as (L & -> & I). destruct (jn_src _ _ _ _ J p m L I) as (Lm & i1 & i2 & j & N1 & N2 & C2 & C1). assert (Ei : i = fwd j) by congruence.
  destruct H as [Z|(q' & j' & o & F' & A' & Sn & Ne)].
  - rewrite link_up in Z. assert (Dw : sourceless (px w) (sc w)).
    { assert (Lc : m < length (claims (px w))) by (rewrite claims_len, (sh_got _ _ Sw); exact Lm). destruct (nth_in _ _ Lc) as (n & Nn). exists m, n. split; [exact Nn|exact Z]. }
    apply Nw, (desync_is _ _ up_sound). auto.
  - destruct (up_item 0 y m q' j' F' A' eq_refl) as (i3 & N3 & C3). apply link_sent in Sn as (_ & _ & [= ->]). apply Ne. congruence.
Qed.
Theorem link_only : Link_desync wide Up link <-> line_desync (px (told_as g)) (sc (told_as g)) false.
Proof.
  rewrite (link_is wide Up LW LU link link_run link_good). split; [intros [D|[(c & D)|D]]; [|destruct (none_wrong c D)|destruct (link_drawn D)]|intros D; left]; rewrite link_dn in *; apply (dn_only g u src fwd J); exact D.
Qed.
(** An octet that the client uses, and what it was taken from. *)
Theorem link_apart : Counts g -> attributed (px (told_as g)) (sc (told_as g)) /\ forall p n, used_for (px (told_as g)) tt p n -> Rec_of wide Up link tt p (of_src tt p) /\
  forall m, In m (src p) -> exists i j, nth_error (n_emit u) m = Some i /\ i_cause i = Some j /\ fwd j = n /\ snt_ wide Up link 0 j (ClientRequest n).
Proof.
  intros C. split; [exact (dn_attributed g u src fwd J C)|]. intros p n U. destruct (right_counts g u src fwd J C p n U) as (it & Ni & Ci). rewrite (td_emit _ (told_is g)) in Ni. pose proof (nth_low _ _ _ Ni) as L. split; [apply link_rec; auto|]. intros m I.
  destruct (jn_src _ _ _ _ J p m L I) as (Lm & i1 & i2 & j & N1 & N2 & C2 & C1). assert (E : fwd j = n) by congruence. exists i2, j. repeat (split; [assumption|]). apply link_sent. split; [reflexivity|]. split; [|unfold for_; now rewrite E].
  (* the request that it was made for was sent *)
  pose proof up_sound as So. pose proof Nw as Nw'. apply (safe_is _ _ So) in Nw' as (_ & _ & At). assert (Lc : m < length (claims (px w))) by (rewrite claims_len, (sh_got _ _ Sw); exact Lm). destruct (nth_in _ _ Lc) as (k & Nk).
  destruct (At m k Nk) as (a & Mf & Ea). destruct Mf as (E0 & Na & As). assert (Aq : CDeeds (px w) (sc w) (Asked (true, a) (number (px w) a))) by now constructor.
  destruct (up_item 0 tt m (true, a) (number (px w) a)) as (i3 & N3 & C3); [rewrite link_up; exact (conj E0 (conj Na As))|rewrite link_up; exact Aq|reflexivity|]. assert (j = number (px w) a) by congruence. subst j. exists (true, a). exact Aq.
Qed.

(** *** The intermediary itself *)
Variable s_up : side bool unit.
Hypothesis Su : Same_side s_up (conn_side (px w) (sc w)).
Definition itself : real wide Up := @Real wide Up (side_of (told_as g)) (fun c => match c with 0 => s_up | S _ => side_of [] end)
  (fun c j o => c = 0 /\ (exists p, In p (n_put u) /\ p_no p = j) /\ o = ClientRequest (fwd j)) (fun _ p c _ m => p < length (n_emit g) /\ c = 0 /\ In m (src p)).
Lemma up_asked j : Is_asked (side_of w) j <-> exists p, In p (n_put u) /\ p_no p = j.
Proof.
  split; [apply up_asks|]. intros (p & I & E). pose proof (so_puts _ _ up_sound) as Rp. rewrite <- (sh_put _ _ Sw) in I. destruct (spot_of j (puts (px w))) as [a|] eqn:Sp; [|exfalso; exact (proj1 (spot_none _ _) Sp p I E)]. apply spot_some in Sp as ((p0 & N & E0) & F). exists (true, a). apply asked_is. exists a. split; [reflexivity|].
  assert (Nu : number (px w) a = j) by (rewrite <- E0; exact (row_number _ Rp _ _ N)). split; [|exact Nu]. split; [|unfold put_marks, lasts; rewrite length_map; exact (nth_low _ _ _ N)].
  destruct a as [|m]; [exact Logic.I|]. cbn. destruct (nth_in (puts (px w)) m ltac:(pose proof (nth_low _ _ _ N); lia)) as [q Nq]. unfold put_marks, lasts. rewrite nth_error_map, Nq. cbn. destruct (is_last (p_at q)) eqn:Lq; [reflexivity|exfalso]. apply (F m q ltac:(lia) Nq).
  rewrite <- (row_number _ Rp _ _ Nq), <- Nu. unfold number. rewrite (count_next _ m false) by (unfold put_marks, lasts; rewrite nth_error_map, Nq; cbn; now rewrite Lq). now rewrite Nat.add_0_r.
Qed.
Theorem real_registers : Registers wide Up link itself.
Proof.
  constructor; cbn [itself r_dn r_up r_sent r_took].
  - rewrite link_dn. apply same_refl.
  - intros [|c]; [rewrite link_up; exact Su|rewrite link_later; apply same_refl].
  - intros c j o. unfold snt_. rewrite link_sent, <- up_asked. unfold for_. split; [intros (-> & A & ->); auto|intros (-> & A & [= ->]); auto].
  - exact link_record.
  - intros x p c y m H. apply drew_is. exact H.
Qed.
Theorem real_is : Real_desync wide Up itself <-> line_desync (px (told_as g)) (sc (told_as g)) false.
Proof.
  rewrite <- link_only. split.
  - intros H. destruct (ok_or _ _ false (dn_sound g u src fwd J)) as [B|B]; [exfalso|apply link_only; exact B]. refine (registered_safe wide Up link itself real_registers _ H). intros D. apply link_only in D. exact (proj1 (ok_line _ _ false (dn_sound g u src fwd J)) B D).
  - intros D. destruct (registered_back wide Up LW LU link itself real_registers link_run link_good D) as [H|(x & p & c & y & m & H & B)]; [exact H|]. apply B. cbn [itself r_took]. apply drew_is in H. exact H.
Qed.
End LINK.
Print Assumptions real_is.
Print Assumptions link_apart.
