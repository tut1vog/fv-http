(** * IV1323-IV1325 (file PartLink): an intermediary at any moment, as one
      execution of [TRLink.JRun] over the interface of SD 2.1

    [F] tells of a client, an intermediary and its server up to a moment.  Of
    each of the two connections there is an execution of [TRPart1.PRun] on
    which is what [F] tells ([PartFull.Full_seen]).  Here these two are made
    one, with what [TRLink] puts on record: [ds p], what octet [p] of the
    intermediary was taken from, and [o j], what its request [j] was sent for.

    [one_link]: first the requests of the client, then all of the other
    connection, then what the client was sent and has read.  This is one
    order in which each thing comes after what it needs.  It is not said to
    be the order in which it was: [F] is what was seen of each connection.
    What SD 2.1 judges does not ask for another.

    - [one_run] (IV1323): it is an execution of [TRLink.JRun];
    - [one_record], [one_rec], [one_sent]: all is on record, and what is on
      record is [ds] and [o];
    - [one_quiet] (IV1324): no desync, of either connection or between them;
    - [one_source] (IV1325): the source of each octet that the client uses is
      on record, and is of a request sent for that very one.

    Of the server's connection less is enough ([Within]): each request and each
    octet in its history is one of which [F] tells, and not the other way too.
    [join_run] to [join_source] have it so, and the four above follow
    ([fits_near]).  A history that counts octets needs this: a request that
    was begun and of which none is written is told of, but not in it.

    The kind of a connection is left open ([Fits]).  [fits_old] is for
    [TRLinks.engine1], so for the interface [pledge1] as it is, and
    [fits_part] for [TRPart1.engine_part], where a response that was read in
    part has been read and used too.

    What is asked of [ds] and [o] is [Rightly]: it is to be shown of an
    intermediary.  No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRDesync TRRelay TRLink.
From FvHttp Require TRMade1 TRLinks TRPart1 TRHop QARead QABound HFXInst HFClientConn HFServerConn HFXOctets HFXRun.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import PairLined ConnSide PartSeen PartFull.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module M := FvHttp.TRMade1.
Module V := FvHttp.TRPart1.
Module Hp := FvHttp.TRHop.
Module X := FvHttp.HFXInst.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).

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

(** ** A connection on which is what was seen *)
(** [n] octets of responses have been written.  [at_ a] is how the interface
    names the request that begins at [a]. *)
Record Fits (F : nat -> cfact -> Prop) (g : engine) (c : conn) (t : list (g_ev g)) (n : nat) : Prop := mkFits {
  ft_run : g_run g t;
  ft_good : g_good g t;
  ft_quiet : ~ Desync_on (g_side g t);
  ft_made : forall x p, Is_made (g_side g t) x p <-> p < n;
  ft_none : forall x p, ~ s_none (g_side g t) x p;
  ft_wrote : forall m, (exists k, F k (Written (Line c ToClient) m)) <-> m <= n;
  ft_names : exists at_ : nat -> g_L g * nat, (forall a a', at_ a = at_ a' -> a = a') /\
    (forall q j, s_deeds (g_side g t) (Asked q j) <-> exists k a z, q = at_ a /\ F k (Put (Line c ToServer) j a z Complete true)) /\
    (forall x p q, s_for (g_side g t) x p q -> exists k i j a z k', In_put F c k i p /\ F k (Answer c i j) /\ q = at_ a /\ F k' (Put (Line c ToServer) j a z Complete true)) }.

(** *** Of the interface of SD 2.1, and of the one with parts *)
Section FITS.
Variables (r : FvHttp.QARead.rule) (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Hypothesis So : FvHttp.QABound.Solid r.
Variables (F : nat -> cfact -> Prop) (c : conn).
Hypotheses (L : Lined F) (W : Firm F c).
Variables (t0 : list M.rev1) (b0 : HFClientConn.cconn * HFServerConn.sconn).
Hypotheses (R0 : M.RRun r cc sc t0 b0) (Ps : Part_seen r cc sc F c t0).
Lemma asked_old q j : s_deeds (TRLinks.pledge1 r cc sc t0) (Asked q j) <-> exists k a z, q = (true, a) /\ F k (Put (Line c ToServer) j a z Complete true).
Proof.
  split.
  - intros H. apply TRLinks.asked1 in H as (y & N & ->). destruct (proj2 (ps_ask _ _ _ _ _ _ Ps j (X.qi_at y) _) (ex_intro _ y (conj N (conj eq_refl eq_refl)))) as (k & P). eauto.
  - intros (k & a & z & -> & P). destruct (proj1 (ps_ask _ _ _ _ _ _ Ps j a z) (ex_intro _ k P)) as (y & N & -> & _). apply TRLinks.asked1. eauto.
Qed.
Lemma made_old x p q : M.Made_for t0 x p q -> exists k i j a z k', In_put F c k i p /\ F k (Answer c i j) /\ q = (true, a) /\ F k' (Put (Line c ToServer) j a z Complete true).
Proof.
  intros (k0 & j & y & Oc & Ri & N & ->). assert (Lp : p < Hp.wrote_ (M.conn t0)) by (rewrite <- (M.labels_len _ _ _ _ _ R0); apply nth_error_Some; unfold M.Octet in Oc; congruence).
  destruct (proj2 (ps_made _ _ _ _ _ _ Ps p j Lp) (ex_intro _ k0 (conj Oc Ri))) as (k & i & I & An).
  destruct (proj2 (ps_ask _ _ _ _ _ _ Ps j (X.qi_at y) _) (ex_intro _ y (conj N (conj eq_refl eq_refl)))) as (k' & P). exists k, i, j, (X.qi_at y). eauto 9.
Qed.
Lemma at_inj (a a' : nat) : (true, a) = (true, a') -> a = a'. Proof. now intros [= ->]. Qed.
Theorem fits_old : Fits F (TRLinks.engine1 r cc sc) c t0 (Hp.wrote_ (M.conn t0)).
Proof.
  constructor; cbn [g_run g_good g_side TRLinks.engine1].
  - exists b0. exact R0.
  - exact Logic.I.
  - exact (part_quiet _ _ _ F c _ So b0 R0 Ps L W).
  - intros x p. rewrite (TRLinks.made1 _ _ _ _ _ _ _ R0), (M.labels_len _ _ _ _ _ R0). reflexivity.
  - intros [] p Z. exact (ps_none _ _ _ _ _ _ Ps p Z).
  - exact (ps_wrote _ _ _ _ _ _ Ps).
  - exists (fun a => (true, a)). split; [exact at_inj|]. split; [exact asked_old|exact made_old].
Qed.
Variables (t : list V.tev) (b : HFClientConn.cconn * HFServerConn.sconn).
Hypotheses (R : V.PRun r cc sc t b) (Q : Full_seen r cc sc F c t t0).
Theorem fits_part : Fits F (V.engine_part r cc sc) c t (Hp.wrote_ (V.pconn t)).
Proof.
  destruct (fu_same _ _ _ _ _ _ _ Q) as (Ec & El & Em). pose proof (V.prun_bare _ _ _ _ _ R) as Rb. constructor; cbn [g_run g_good g_side V.engine_part].
  - exists b. exact R.
  - exact Logic.I.
  - exact (full_quiet _ _ _ F c _ _ So _ _ R R0 Q L W).
  - intros x p. change (Is_made (V.part_side r cc sc t) x p) with (Is_made (TRLinks.pledge1 r cc sc (V.bare t)) x p). rewrite (TRLinks.made1 _ _ _ _ _ _ _ Rb), (M.labels_len _ _ _ _ _ Rb). reflexivity.
  - intros [] p (k & O & N). apply (ps_none _ _ _ _ _ _ Ps p). exists k. unfold M.Octet in *. rewrite El, Em. auto.
  - rewrite <- Ec. exact (ps_wrote _ _ _ _ _ _ Ps).
  - exists (fun a => (true, a)). split; [exact at_inj|]. split.
    + intros q j. rewrite <- asked_old. split; intros H; [apply V.old_asked, TRLinks.asked1 in H; apply TRLinks.asked1; rewrite Ec; exact H|apply TRLinks.asked1 in H; apply V.old_asked, TRLinks.asked1; rewrite <- Ec; exact H].
    + intros x p q (k & j & y & Oc & Ri & N & ->). apply (made_old x). exists k, j, y. unfold M.Octet, M.Right in *. rewrite El, Em, Ec. auto.
Qed.
End FITS.

(** ** Of an intermediary *)
(** What it is to be right in, where [n] octets for its client are written. *)
Record Rightly {Y : Type} (F : nat -> cfact -> Prop) (n : nat) (ds : nat -> option (list (nat * (Y * nat)))) (o : nat -> option (Origin nat)) : Prop := mkRightly {
  rt_took : forall p, p < n -> exists l, ds p = Some l /\ forall u y q, In (u, (y, q)) l -> u = 0 /\ exists k i m a z g fin, In_put F Down k i p /\ F k (Source i 0 m) /\ F k (Got (Line (Up 0) ToClient) m a z g fin) /\ a <= q < z;
  rt_sent : forall k j a z, F k (Put (Line (Up 0) ToServer) j a z Complete true) -> exists i k', o j = Some (ClientRequest i) /\ F k' (Behalf 0 j i) /\ exists k2 x y, F k2 (Put from_client i x y Complete true) }.
(** What the join needs of the connection to the server is less than [Fits]:
    nothing of what was written, and a request of which [F] tells may be one
    that [t] has not begun. *)
Record Within (F : nat -> cfact -> Prop) (g : engine) (c : conn) (t : list (g_ev g)) : Prop := mkWithin {
  ne_run : g_run g t;
  ne_good : g_good g t;
  ne_quiet : ~ Desync_on (g_side g t);
  ne_none : forall x p, ~ s_none (g_side g t) x p;
  ne_names : exists at_ : nat -> g_L g * nat, (forall a a', at_ a = at_ a' -> a = a') /\
    (forall q j, s_deeds (g_side g t) (Asked q j) -> exists k a z, q = at_ a /\ F k (Put (Line c ToServer) j a z Complete true)) /\
    (forall x p q, s_for (g_side g t) x p q -> exists k i j a z k', In_put F c k i p /\ F k (Answer c i j) /\ q = at_ a /\ F k' (Put (Line c ToServer) j a z Complete true)) }.
Lemma fits_near F g c t n : Fits F g c t n -> Within F g c t.
Proof. intros [A1 A2 A3 _ A5 _ (at_ & Inj & As & Md)]. constructor; try assumption. exists at_. split; [exact Inj|]. split; [intros q j; apply As|exact Md]. Qed.
Section JOIN.
Variables A B : engine.
Hypotheses (LA : Lawful A) (LB : Lawful B).
Variable F : nat -> cfact -> Prop.
Hypothesis L : Lined F.
Variables (w1 w2 : list (g_ev A)) (tu : list (g_ev B)) (nd : nat).
Hypotheses (Qd : Fits F A Down (w1 ++ w2) nd) (Nu : Within F B (Up 0) tu).
(** The execution can be cut after the requests, and what was read of the
    server's responses has come. *)
Hypothesis Cut_made : forall x p, ~ Is_made (g_side A w1) x p.
Hypothesis Cut_asked : forall i, Is_asked (g_side A (w1 ++ w2)) i -> Is_asked (g_side A w1) i.
Hypothesis Arr : forall k m a z g fin q, F k (Got (Line (Up 0) ToClient) m a z g fin) -> a <= q < z -> forall y, g_came B tu y q.
Variables (ds : nat -> option (list (nat * (g_X B * nat)))) (o : nat -> option (Origin nat)).
Hypothesis Rt : Rightly F nd ds o.
Definition one_link : list (jev A B) := two A B (fun _ => ds) o w1 tu w2.

Lemma asks_f g c t n j : Fits F g c t n -> Is_asked (g_side g t) j <-> exists k a z, F k (Put (Line c ToServer) j a z Complete true).
Proof. intros Q. destruct (ft_names _ _ _ _ _ Q) as (at_ & _ & As & _). split; [intros (q & H); apply As in H as (k & a & z & _ & P); eauto|intros (k & a & z & P); exists (at_ a); apply As; eauto]. Qed.
Lemma same_ask c j j' a z z' k k' : F k (Put (Line c ToServer) j a z Complete true) -> F k' (Put (Line c ToServer) j' a z' Complete true) -> j = j'.
Proof. intros P P'. pose proof (li_some _ L _ _ _ _ _ _ _ P). pose proof (li_some _ L _ _ _ _ _ _ _ P'). refine (same_number _ L _ _ _ _ _ _ _ _ _ _ _ _ _ a P P' _ _); lia. Qed.
(** An octet that was made for [q], where [q] asked as number [j]. *)
Lemma made_near g c t x p q j : Within F g c t -> s_for (g_side g t) x p q -> s_deeds (g_side g t) (Asked q j) -> exists k i, In_put F c k i p /\ F k (Answer c i j).
Proof.
  intros Q Fo H. destruct (ne_names _ _ _ _ Q) as (at_ & Inj & As & Md). destruct (Md _ _ _ Fo) as (k & i & j' & a & z & k' & I & An & -> & P). apply As in H as (k2 & a2 & z2 & E & P2). apply Inj in E as <-. rewrite (same_ask _ _ _ _ _ _ _ _ P2 P). eauto.
Qed.
Lemma cut_came x p l u y q : Is_made (g_side A (w1 ++ w2)) x p -> ds p = Some l -> In (u, (y, q)) l -> u = 0 /\ g_came B tu y q.
Proof.
  intros Md E I. apply (ft_made _ _ _ _ _ Qd) in Md. destruct (rt_took _ _ _ _ Rt p Md) as (l' & E' & H). rewrite E in E'. injection E' as <-. destruct (H _ _ _ I) as (-> & k & i & m & a & z & g & fin & _ & _ & G & Q). split; [reflexivity|]. exact (Arr _ _ _ _ _ _ _ G Q y).
Qed.
Lemma cut_for j i : Is_asked (g_side B tu) j -> o j = Some (ClientRequest i) -> Is_asked (g_side A (w1 ++ w2)) i.
Proof.
  intros (q & H) E. destruct (ne_names _ _ _ _ Nu) as (at_ & _ & As & _). apply As in H as (k & a & z & _ & P). destruct (rt_sent _ _ _ _ Rt _ _ _ _ P) as (i' & k' & E' & _ & P2). rewrite E in E'. injection E' as <-. exact (proj2 (asks_f _ _ _ _ _ Qd) P2).
Qed.
Local Abbreviation Ra := (ft_run _ _ _ _ _ Qd).
Local Abbreviation Rb := (ne_run _ _ _ _ Nu).
(** IV1323 *)
Theorem join_run : JRun A B one_link.
Proof. exact (two_run A B LA LB (fun _ => ds) o w1 w2 tu Ra Rb Cut_made Cut_asked cut_came cut_for). Qed.
Lemma one_dn : dn A B one_link = w1 ++ w2. Proof. apply two_dn. Qed.
Lemma one_up : ups A B 0 one_link = tu. Proof. apply two_up. Qed.
Lemma one_later c : ups A B (S c) one_link = []. Proof. apply two_later. Qed.
Theorem join_rec x p r : Rec_of A B one_link x p r <-> p < nd /\ r = ds p.
Proof. rewrite <- (ft_made _ _ _ _ _ Qd x p). exact (two_rec A B LA LB (fun _ => ds) o w1 w2 tu Ra Rb Cut_made Cut_asked cut_came cut_for x p r). Qed.
Theorem join_sent c j r : Sent_as A B one_link c j r <-> c = 0 /\ Is_asked (g_side B tu) j /\ r = o j.
Proof. exact (two_sent A B LA LB (fun _ => ds) o w1 w2 tu Ra Rb Cut_made Cut_asked cut_came cut_for c j r). Qed.
Lemma join_put c j r : Sent_as A B one_link c j r -> exists i k', r = Some (ClientRequest i) /\ F k' (Behalf 0 j i).
Proof.
  intros H. apply join_sent in H as (_ & (q & Hq) & ->). destruct (ne_names _ _ _ _ Nu) as (at_ & _ & As & _). destruct (As _ _ Hq) as (k & a & z & _ & P). destruct (rt_sent _ _ _ _ Rt _ _ _ _ P) as (i & k' & E & Bh & _). eauto.
Qed.
Theorem join_record : On_record A B one_link.
Proof.
  split.
  - intros x p H. apply join_rec in H as (Lp & E). destruct (rt_took _ _ _ _ Rt p Lp) as (l & E' & _). congruence.
  - intros c j H. apply join_put in H as (i & _ & E & _). discriminate E.
Qed.
Hypothesis Gb : g_good B [].
Lemma join_goods : Goods A B one_link.
Proof. split; [rewrite one_dn; exact (ft_good _ _ _ _ _ Qd)|]. intros [|c]; [rewrite one_up; exact (ne_good _ _ _ _ Nu)|rewrite one_later; exact Gb]. Qed.
(** IV1324 *)
Theorem join_quiet : ~ Link_desync A B one_link.
Proof.
  intros D. apply (link_is A B LA LB _ join_run join_goods) in D as [D|[(c & D)|D]].
  - rewrite one_dn in D. exact (ft_quiet _ _ _ _ _ Qd D).
  - apply (ne_quiet _ _ _ _ Nu). destruct c as [|c]; [rewrite one_up in D; exact D|]. rewrite one_later in D. assert (Rt0 : g_run B ([] ++ tu)) by exact Rb.
    exact (side_stays _ _ (g_grows _ LB [] tu Rt0) (g_fair _ LB [] (g_here _ LB) Gb) (g_fair _ LB tu Rt0 (ne_good _ _ _ _ Nu)) (g_desync_stays _ LB [] tu Rt0 (ne_good _ _ _ _ Nu)) D).
  - destruct D as (x & p & q & i & c & y & p' & Fo & As & (l & Rl & I) & W). rewrite one_dn in Fo, As.
    apply join_rec in Rl as (Lp & E). destruct (rt_took _ _ _ _ Rt p Lp) as (l' & E' & H). rewrite <- E in E'. injection E' as <-. destruct (H _ _ _ I) as (-> & k & i1 & m & a & z & g & fin & I1 & So & G & Q). rewrite one_up in W.
    destruct (made_near _ _ _ _ _ _ _ (fits_near _ _ _ _ _ Qd) Fo As) as (k3 & i3 & I3 & A3). assert (i3 = i1) as -> by exact (in_one _ Down L _ _ _ _ _ I3 I1).
    assert (Im : exists k', In_put F (Up 0) k' m p'). { destruct (li_got _ L _ _ _ _ _ _ _ G) as [(X0 & _)|(z' & g' & P & Le & _)]; [discriminate X0|]. exists k. do 4 eexists. split; [exact P|]. lia. }
    destruct Im as (k6 & Im). destruct W as [Z|(q1 & j1 & o1 & Fo1 & As1 & Sn & Ne)]; [exact (ne_none _ _ _ _ Nu _ _ Z)|].
    destruct (made_near _ _ _ _ _ _ _ Nu Fo1 As1) as (k7 & i7 & I7 & A7). assert (i7 = m) as -> by exact (in_one _ (Up 0) L _ _ _ _ _ I7 Im).
    unfold snt_ in Sn. apply join_put in Sn as (i9 & k9 & E9 & B9). injection E9 as ->. apply Ne. f_equal. exact (li_chain _ L _ _ _ _ _ _ _ _ _ _ So A7 B9 A3).
Qed.
Theorem join_core : Core (Link_facts A B one_link).
Proof. exact (proj2 (link_exact A B LA LB _ join_run join_goods) join_quiet). Qed.
(** IV1325 *)
Theorem join_source x p i : s_takes (g_side A (w1 ++ w2)) x p i -> exists l, ds p = Some l /\
  forall u y q, In (u, (y, q)) l -> u = 0 /\ exists q' j, s_for (g_side B tu) y q q' /\ s_deeds (g_side B tu) (Asked q' j) /\ o j = Some (ClientRequest i).
Proof.
  intros T. rewrite <- one_dn in T. destruct (link_source A B LA LB _ join_run join_goods x p i join_record join_quiet T) as (l & Rl & H). exists l. split; [symmetry; exact (proj2 (proj1 (join_rec _ _ _) Rl))|]. intros u y q I. destruct (H _ _ _ I) as (q' & j & S1 & S2 & S3). pose proof (proj1 (join_sent _ _ _) S3) as (-> & _ & E). rewrite one_up in S1, S2. split; [reflexivity|]. exists q', j. auto.
Qed.
End JOIN.
(** Where the server's connection, too, is one of which all is told. *)
Section ONE.
Variables A B : engine.
Hypotheses (LA : Lawful A) (LB : Lawful B).
Variable F : nat -> cfact -> Prop.
Hypothesis L : Lined F.
Variables (w1 w2 : list (g_ev A)) (tu : list (g_ev B)) (nd nu : nat).
Hypotheses (Qd : Fits F A Down (w1 ++ w2) nd) (Qu : Fits F B (Up 0) tu nu).
Hypothesis Cut_made : forall x p, ~ Is_made (g_side A w1) x p.
Hypothesis Cut_asked : forall i, Is_asked (g_side A (w1 ++ w2)) i -> Is_asked (g_side A w1) i.
Hypothesis Al : forall x p, p < nu -> g_came B tu x p.
Variables (ds : nat -> option (list (nat * (g_X B * nat)))) (o : nat -> option (Origin nat)).
Hypothesis Rt : Rightly F nd ds o.
Lemma one_arrived k m a z g fin q : F k (Got (Line (Up 0) ToClient) m a z g fin) -> a <= q < z -> forall y, g_came B tu y q.
Proof. intros G Q y. apply Al. destruct (li_got _ L _ _ _ _ _ _ _ G) as [(X0 & _)|(z' & g' & _ & _ & Wr & _)]; [discriminate X0|]. assert (z <= nu) by (apply (ft_wrote _ _ _ _ _ Qu); eauto). lia. Qed.
Local Abbreviation Nu := (fits_near _ _ _ _ _ Qu).
Local Abbreviation t := (one_link A B w1 w2 tu ds o).
Theorem one_run : JRun A B t.
Proof. exact (join_run A B LA LB F w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt). Qed.
Theorem one_rec x p r : Rec_of A B t x p r <-> p < nd /\ r = ds p.
Proof. exact (join_rec A B LA LB F w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt x p r). Qed.
Theorem one_sent c j r : Sent_as A B t c j r <-> c = 0 /\ (exists k a z, F k (Put (Line (Up 0) ToServer) j a z Complete true)) /\ r = o j.
Proof. rewrite <- (asks_f F _ _ _ _ j Qu). exact (join_sent A B LA LB F w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt c j r). Qed.
Theorem one_record : On_record A B t.
Proof. exact (join_record A B LA LB F w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt). Qed.
Hypothesis Gb : g_good B [].
Lemma one_goods : Goods A B t.
Proof. exact (join_goods A B F w1 w2 tu nd Qd Nu ds o Gb). Qed.
Theorem one_quiet : ~ Link_desync A B t.
Proof. exact (join_quiet A B LA LB F L w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt Gb). Qed.
Theorem one_core : Core (Link_facts A B t).
Proof. exact (join_core A B LA LB F L w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt Gb). Qed.
Theorem one_source x p i : s_takes (g_side A (w1 ++ w2)) x p i -> exists l, ds p = Some l /\
  forall u y q, In (u, (y, q)) l -> u = 0 /\ exists q' j, s_for (g_side B tu) y q q' /\ s_deeds (g_side B tu) (Asked q' j) /\ o j = Some (ClientRequest i).
Proof. exact (join_source A B LA LB F L w1 w2 tu nd Qd Nu Cut_made Cut_asked one_arrived ds o Rt Gb x p i). Qed.
End ONE.
