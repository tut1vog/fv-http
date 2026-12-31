(** * SD-2.1, many clients at once: the kinds of connection, and why the
      client is part of who asks (file TRManyEx)

    - [steady1], [steady2], [steady3], [steady_part]: what [TRMany] asks of
      a kind of connection holds of the three versions and of
      [TRPart1.engine_part];
    - [crossed t]: an execution [t] with one client is had again with two.
      Client 1 does what the client of [t] did, and is answered by the
      intermediary itself.  Client 0 does the same, and is given what it was
      given in [t]; but what is sent upstream is now sent for client 1, each
      request for the one with the same number;
    - [cross_seen]: if in [t] all is on record and there is no desync, and
      the client uses an octet that was taken from upstream, then there is a
      desync in [crossed t], though no connection has one by itself, all is
      on record, and every connection has the events that it has in [t];
      [cross_numbers]: each request upstream is still sent for the request
      with the same number, only for another client.  So to compare the
      numbers alone is not enough.  ([t] has one client and [crossed t] two.
      That two executions with many clients look the same without the
      clients is not said.);
    - [cross_there]: such a [t] there is for any two kinds with a
      [TRLinkEx.Sample]; [nine_cross]: so for all nine pairs of versions. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes RRole HFXPairEx HFMultiEx HFExpectConnEx HFServerConn HFClientConn QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRPart1 TRLinkEx TRLinkNine TRMany.
From FvHttp Require TRMade1 TRMade2 TRMade3.
Import ListNotations.
Set Default Goal Selector "!".

Lemma steady1 r cc sc : Steady (engine1 r cc sc). Proof. intros t e. eexists. exact (TRMade1.conn_app t [e]). Qed.
Lemma steady2 : Steady engine2. Proof. intros t e. eexists. exact (flat_map_app _ t [e]). Qed.
Lemma steady3 : Steady engine3. Proof. intros t e. eexists. exact (conn_app3 t [e]). Qed.
Lemma steady_part r cc sc : Steady (engine_part r cc sc). Proof. intros t e. eexists. exact (pconn_app t [e]). Qed.

Section Cross.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Hypothesis St : Steady a.
Local Abbreviation m := (many a).
Definition by_itself (w : list (g_ev a)) : list (jev m b) := map (fun e => JDn m b (1, e) (fun _ _ => Some [])) w.
Definition turn1 (e : jev a b) : jev m b := match e with JDn _ _ e ds => JDn m b (0, e) (fun x p => ds (snd x) p) | JUp _ _ c e o => JUp m b c e (fun j => give 1 (o j)) end.
Definition crossed (t : list (jev a b)) : list (jev m b) := by_itself (dn a b t) ++ map turn1 t.
Lemma itself_ends w : dn m b (by_itself w) = map (pair 1) w /\ forall c, ups m b c (by_itself w) = [].
Proof. induction w as [|e w (A & B)]; [auto|]. split; [exact (f_equal (cons (1, e)) A)|exact B]. Qed.
Lemma turn_ends t : dn m b (map turn1 t) = map (pair 0) (dn a b t) /\ forall c, ups m b c (map turn1 t) = ups a b c t.
Proof.
  induction t as [|e t (A & B)]; [auto|]. change (map turn1 (e :: t)) with ([turn1 e] ++ map turn1 t). change (e :: t) with ([e] ++ t). split; [rewrite !dn_app, A, map_app|intros c; rewrite !ups_app, B]; f_equal; now destruct e.
Qed.
Lemma part_ends w t k : at_c k (dn m b (by_itself w ++ map turn1 t)) = match k with 0 => dn a b t | 1 => w | _ => [] end.
Proof. rewrite dn_app, (proj1 (itself_ends w)), (proj1 (turn_ends t)). rewrite (at_appm a k), (at_map (A := g_ev a) k 1), (at_map (A := g_ev a) k 0). destruct k as [|[|k]]; cbn; now rewrite ?app_nil_r. Qed.
Lemma part_ups w t c : ups m b c (by_itself w ++ map turn1 t) = ups a b c t.
Proof. now rewrite ups_app, (proj2 (itself_ends w)), (proj2 (turn_ends t)). Qed.
Lemma itself_run w : g_run a w -> JRun m b (by_itself w).
Proof.
  induction w as [|e w IH] using rev_ind; intros R; [constructor|]. unfold by_itself. rewrite map_app. cbn [map]. fold (by_itself w). apply JR_dn; [exact (IH (g_front _ La _ _ R))| |intros x p l c y p' _ [= <-] []].
  rewrite (proj1 (itself_ends w)). intros k. rewrite (at_appm a k), (at_map (A := g_ev a) k 1). destruct (Nat.eqb_spec 1 k) as [<-|N]; [rewrite at_onem; exact R|rewrite (at_otherm _ _ _ _ N); exact (g_here _ La)].
Qed.
Lemma turn_run w t : JRun a b t -> g_run a w -> (forall i, Is_asked (g_side a (dn a b t)) i -> Is_asked (g_side a w) i) -> JRun m b (by_itself w ++ map turn1 t).
Proof.
  intros R Rw. induction R as [|t e ds R IH S C|t c e o R IH S C]; intros As; [cbn; rewrite app_nil_r; now apply itself_run| |]; rewrite map_app, app_assoc; cbn [map turn1].
  - apply JR_dn; [apply IH; intros i (q & I); apply As; exists q; rewrite dn_app; exact (gr_asked _ _ (g_grows _ La _ [e] S) _ _ I)| |].
    + intros k. rewrite at_appm, part_ends. destruct k as [|k]; [rewrite at_onem; exact S|rewrite at_otherm by lia; rewrite app_nil_r; destruct k; [exact Rw|exact (g_here _ La)]].
    + intros [k x] p l c y p' [Ma Na] E I. rewrite part_ups. apply made_all in Ma. assert (N' : ~ Is_made (g_side a (at_c k (dn m b (by_itself w ++ map turn1 t)))) x p) by (intros X; apply Na, made_all; exact X). cbn [fst snd] in Ma, E. rewrite at_appm in Ma. rewrite part_ends in Ma, N'.
      destruct k as [|k]; [rewrite at_onem in Ma; exact (C x p l c y p' (conj Ma N') E I)|rewrite at_otherm, app_nil_r in Ma by lia; destruct (N' Ma)].
  - assert (Ed : dn a b (t ++ [JUp a b c e o]) = dn a b t) by (rewrite dn_app; apply app_nil_r). rewrite Ed in As.
    apply JR_up; [exact (IH As)|rewrite part_ups; exact S|]. intros j n Nw E. rewrite part_ups in Nw. destruct (o j) as [[|i]|] eqn:O; try discriminate E. cbn in E. injection E as <-. apply asked_all. rewrite who_code. cbn [fst snd]. rewrite part_ends. exact (As _ (C _ _ Nw O)).
Qed.
Lemma cross_rec t x p r : Rec_of a b t x p r -> Rec_of m b (crossed t) (0, x) p r.
Proof.
  intros (t1 & e & ds & t2 & E & [M N] & ->). exists (by_itself (dn a b t) ++ map turn1 t1), (0, e), (fun x p => ds (snd x) p), (map turn1 t2). split; [unfold crossed; rewrite E at 2; now rewrite map_app, <- app_assoc|]. split; [|reflexivity].
  split; [apply made_all; cbn [fst snd]; rewrite at_appm, part_ends, at_onem; exact M|intros X; apply made_all in X; cbn [fst snd] in X; rewrite part_ends in X; exact (N X)].
Qed.
Lemma cross_sent t c j r : Sent_as a b t c j r -> Sent_as m b (crossed t) c j (give 1 r).
Proof.
  intros (t1 & e & o & t2 & E & M & ->). exists (by_itself (dn a b t) ++ map turn1 t1), e, (fun j => give 1 (o j)), (map turn1 t2). split; [unfold crossed; rewrite E at 2; now rewrite map_app, <- app_assoc|]. rewrite part_ups. auto.
Qed.
Lemma sent_asked (x y : engine) (Lx : Lawful x) (Ly : Lawful y) t c j r : JRun x y t -> Sent_as x y t c j r -> Is_asked (g_side y (ups x y c t)) j.
Proof.
  intros R (t1 & e & o & t2 & -> & [M _] & _). pose proof (jrun_up _ _ Ly _ c R) as Ru. rewrite ups_app in *. change (JUp x y c e o :: t2) with ([JUp x y c e o] ++ t2) in *. rewrite ups_app in *. cbn [ups flat_map app] in Ru |- *. rewrite Nat.eqb_refl in *. cbn [app] in *.
  change (e :: ups x y c t2) with ([e] ++ ups x y c t2) in *. rewrite app_assoc in *. exact (asked_grows _ _ _ (g_grows _ Ly _ _ Ru) M).
Qed.
Section Told.
Variable t : list (jev a b).
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
Local Abbreviation t' := (crossed t).
Lemma cross_run : JRun m b t'.
Proof. apply turn_run; [exact R|exact (jrun_dn _ _ La _ R)|auto]. Qed.
Lemma cross_good : Goods m b t'.
Proof. split; [intros k; unfold crossed; rewrite part_ends; destruct k as [|[|k]]; [apply G|apply G|exact (g_good_front _ La [] _ (proj1 G))]|intros c; unfold crossed; rewrite part_ups; apply G]. Qed.
(** The same connections, and the same numbers on record. *)
Theorem cross_numbers : at_c 0 (dn m b t') = dn a b t /\ at_c 1 (dn m b t') = dn a b t /\ (forall c, ups m b c t' = ups a b c t) /\
  (forall x p l, Rec_of a b t x p (Some l) -> Rec_of m b t' (0, x) p (Some l)) /\ forall c j o, snt_ m b t' c j o <-> exists o0, snt_ a b t c j o0 /\ o = match o0 with ClientRequest i => ClientRequest (code 1 i) | ProxyOwn => ProxyOwn end.
Proof.
  split; [apply (part_ends _ t 0)|]. split; [apply (part_ends _ t 1)|]. split; [intros c; apply part_ups|]. split; [intros x p l; apply cross_rec|]. intros c j o. split.
  - intros S. pose proof (sent_asked _ _ (many_lawful a La St) Lb _ _ _ _ cross_run S) as A. unfold crossed in A. rewrite part_ups in A. destruct (sent_there _ _ Lb _ _ _ R A) as (r & Sr). pose proof (sent_one _ _ Lb _ _ _ _ _ cross_run S (cross_sent _ _ _ _ Sr)) as E.
    destruct r as [o0|]; [|discriminate E]. exists o0. split; [exact Sr|]. destruct o0; cbn in E; now injection E.
  - intros (o0 & S & ->). apply cross_sent in S. now destruct o0.
Qed.
Lemma cross_recorded : On_record a b t -> On_record m b t'.
Proof.
  intros [Ra Rb]. split.
  - intros [k x] p (t1 & [k' e] & ds & t2 & E & [M N] & Ed). apply made_all in M. assert (N' : ~ Is_made (g_side a (at_c k (dn m b t1))) x p) by (intros X; apply N, made_all; exact X). cbn [fst snd] in M. rewrite at_appm in M.
    destruct (Nat.eq_dec k' k) as [->|Ne]; [|rewrite (at_otherm _ _ _ _ Ne), app_nil_r in M; exact (N' M)]. assert (I : In (JDn m b (k, e) ds) t') by (rewrite E; apply in_or_app; right; now left). unfold crossed in I. apply in_app_or in I as [I|I].
    + unfold by_itself in I. apply in_map_iff in I as (? & [= _ _ <-] & _). discriminate Ed.
    + apply in_map_iff in I as (f & Ef & _). assert (k = 0) as -> by (destruct f; cbn in Ef; [now injection Ef|discriminate Ef]). assert (X : Rec_of m b t' (0, x) p None) by (exists t1, (0, e), ds, t2; split; [exact E|split; [split; [apply made_all; cbn [fst snd]; now rewrite at_appm|exact N]|exact Ed]]).
      assert (Mw : Is_made (g_side a (dn a b t)) x p).
      { pose proof (jrun_dn _ _ (many_lawful a La St) _ cross_run 0) as Rd. unfold crossed in Rd at 1. rewrite <- (part_ends (dn a b t) t 0). fold (crossed t). rewrite E, dn_app, at_appm. change (JDn m b (0, e) ds :: t2) with ([JDn m b (0, e) ds] ++ t2). rewrite dn_app, at_appm, app_assoc. refine (made_grows _ _ _ _ (g_grows _ La _ _ _) M).
        fold (crossed t) in Rd. rewrite E, dn_app, at_appm in Rd. change (JDn m b (0, e) ds :: t2) with ([JDn m b (0, e) ds] ++ t2) in Rd. rewrite dn_app, at_appm, app_assoc in Rd. exact Rd. }
      destruct (rec_there _ _ La _ _ _ R Mw) as (r & Rr). pose proof (rec_one _ _ (many_lawful a La St) _ _ _ _ _ cross_run X (cross_rec _ _ _ _ Rr)) as Er. subst r. exact (Ra _ _ Rr).
  - intros c j S. pose proof (sent_asked _ _ (many_lawful a La St) Lb _ _ _ _ cross_run S) as A. unfold crossed in A. rewrite part_ups in A. destruct (sent_there _ _ Lb _ _ _ R A) as (r & Sr). pose proof (sent_one _ _ Lb _ _ _ _ _ cross_run S (cross_sent _ _ _ _ Sr)) as E.
    destruct r as [o0|]; [destruct o0; discriminate E|exact (Rb _ _ Sr)].
Qed.
Theorem cross_seen x p n c y p' : On_record a b t -> ~ Link_desync a b t -> s_takes (g_side a (dn a b t)) x p n -> drew_ a b t x p c y p' ->
  JRun m b t' /\ Goods m b t' /\ On_record m b t' /\ (forall k, ~ Desync_on (g_side a (at_c k (dn m b t')))) /\ (forall c, ~ Desync_on (g_side b (ups m b c t'))) /\ Link_desync m b t'.
Proof.
  intros O N T Dr. split; [exact cross_run|]. split; [exact cross_good|]. split; [exact (cross_recorded O)|]. pose proof N as N'. rewrite (link_is _ _ La Lb _ R G) in N'.
  assert (Qd : ~ Desync_on (g_side a (dn a b t))) by tauto. split; [|split].
  - intros k X. unfold crossed in X. rewrite part_ends in X. destruct k as [|[|k]]; [exact (Qd X)|exact (Qd X)|]. pose proof (jrun_dn _ _ La _ R) as Rd. pose proof (proj1 G) as Gd. apply Qd.
    exact (side_stays _ _ (g_grows _ La [] _ Rd) (g_fair _ La _ (g_here _ La) (g_good_front _ La [] _ Gd)) (g_fair _ La _ Rd Gd) (g_desync_stays _ La [] _ Rd Gd) X).
  - intros c0 X. unfold crossed in X. rewrite part_ups in X. apply N'. eauto.
  - destruct (link_source _ _ La Lb _ R G x p n O N T) as (l & Rl & Src). destruct Dr as (l' & Rl' & I). pose proof (rec_one _ _ La _ _ _ _ _ R Rl Rl') as El. injection El as <-. destruct (Src _ _ _ I) as (q' & j & F' & A' & S).
    pose proof (fair_dn _ _ La _ R G) as Fd. assert (Md : Is_made (g_side a (dn a b t)) x p) by (refine (f_cause _ Fd _ _ _ _ T); intros X; apply Qd; apply (side_desync _ Fd); now right).
    destruct Md as [(q & Fq)|Z]; [|exfalso; apply Qd, (side_desync _ Fd); left; apply (acts_desync _ _ _ _ (f_plain _ Fd)); right; exists x, p, n; auto]. destruct (f_req _ Fd _ _ _ Fq) as (i & Ai & _).
    assert (Ei : i = n). { destruct (Nat.eq_dec i n) as [E|E]; [exact E|exfalso; apply Qd, (side_desync _ Fd); left; apply (acts_desync _ _ _ _ (f_plain _ Fd)); right; exists x, p, n; split; [exact T|right; exists q, i; auto]]. } subst i.
    apply (many_is a La St b Lb _ cross_run cross_good). right. right. exists 0, x, p, q, n, c, y, p'. assert (E0 : at_c 0 (dn m b t') = dn a b t) by apply (part_ends _ t 0). assert (Eu : ups m b c t' = ups a b c t) by apply part_ups. rewrite E0, Eu. split; [exact Fq|]. split; [exact Ai|]. split; [exists l; split; [now apply cross_rec|exact I]|]. right. exists q', j. split; [exact F'|]. split; [exact A'|]. right. exists 1, n.
    split; [|discriminate]. apply cross_sent in S. exact S.
Qed.
End Told.
End Cross.

(** Of any two kinds with samples. *)
Theorem cross_there (a b : engine) (La : Lawful a) (Lb : Lawful b) (St : Steady a) (A : Sample a) (B : Sample b) (Dec : forall x : g_X a, {x = z_x A} + {x <> z_x A}) : exists t, JRun a b t /\ Goods a b t /\ On_record a b t /\ ~ Link_desync a b t /\
  let t' := crossed a b t in JRun (many a) b t' /\ Goods (many a) b t' /\ On_record (many a) b t' /\ (forall k, ~ Desync_on (g_side a (at_c k (dn (many a) b t')))) /\ (forall c, ~ Desync_on (g_side b (ups (many a) b c t'))) /\ Link_desync (many a) b t'.
Proof.
  destruct (right_fine a b La Lb A B Dec) as ((R & G & Ed & _) & O & N & _ & c & y & p' & Dr). eexists. split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [exact N|]. refine (cross_seen a b La Lb St _ R G _ _ _ _ _ _ O N _ Dr). rewrite Ed. exact (proj1 (z_took _ A)).
Qed.

Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Theorem steady_of v : Steady (E_ v). Proof. destruct v; [apply steady1|exact steady2|exact steady3]. Qed.
Theorem nine_cross vd vu : exists t, Nine vd vu t /\ On_record _ _ t /\ ~ Link_desync _ _ t /\ let t' := crossed (E_ vd) (E_ vu) t in
  JRun (many (E_ vd)) (E_ vu) t' /\ Goods _ _ t' /\ On_record _ _ t' /\ (forall k, ~ Desync_on (g_side (E_ vd) (at_c k (dn _ _ t')))) /\ (forall c, ~ Desync_on (g_side (E_ vu) (ups _ _ c t'))) /\ Link_desync _ _ t'.
Proof.
  pose proof (lawful_of (QARead.std px) cl2 px (QABound.solid_std px)) as Law.
  destruct (cross_there (E_ vd) (E_ vu) (Law vd) (Law vu) (steady_of vd) (sample_of vd) (sample_of vu) (lane_dec vd)) as (t & R & G & O & N & X). exists t. split; [|split; [exact O|split; [exact N|exact X]]].
  split; [exact R|]. split; [exact G|]. rewrite (link_is _ _ (Law vd) (Law vu) _ R G) in N. split; [|intros c D; apply N; eauto]. intros D. apply N. left. pose proof (fair_dn _ _ (Law vd) _ R G) as F. apply (side_desync _ F). left. apply (acts_desync _ _ _ _ (f_plain _ F)). now left.
Qed.
