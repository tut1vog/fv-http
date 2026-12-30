(** * DELTA-F10, DELTA76: the facts [Consumed] and [Dropped], and the octets of the models

    [BodyFacts] reads the two facts off the messages and off what was taken
    away.  [NgxProxyOctets] and [NgxOctets] sort the octets in the models of the
    roles.  They say the same:
    - [consumed_read], [dropped_is]: on a line from a server, for any run;
    - [side_lost]: what a server dropped on the line from its client;
    - [away_stays]: on a line from a server both facts stay, when they hold;
    - [none_lost]: in the domain no octet of a response is dropped, so
      [away_consumed]: each octet that the proxy took away is in a response.

    [none_lost] is of the origin of [BodyPair.BodyDomain]; with
    [NgxProxy.PLeave] and another server octets are dropped.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd ChunkPass BodyPair BodyAgree BodySide BodyFacts Octets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Module SO := DMNginx.NgxOctets.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation good_of := (good_of cd1 cd2 hostv Cl B).

Local Abbreviation Prun := (Y.pbody_run cd1 (zs hostv)).

(** ** The same octets *)
Lemma consumed_read (j : Jt) k u q : Prun (jo_px j) -> nth_error (X.p_cs (jo_px j)) k = Some u -> (jsays j (Consumed (Line (Up k) ToClient) q) <-> OC.OctetRead u q).
Proof.
  intros R E. unfold jsays, BodyFacts.jsays. cbn [says]. rewrite in_msg_is.
  assert (G : forall i, got cd1 cd2 (jo_px j) (jo_or j) (Line (Up k) ToClient) i = rd_at u i) by (intros i; destruct k; cbn [got]; unfold on_conn; rewrite E; reflexivity).
  assert (I : (exists i a z g fin, got cd1 cd2 (jo_px j) (jo_or j) (Line (Up k) ToClient) i = Some (a, z, g, fin) /\ a <= q < z) <-> OC.InRd u q).
  { split.
    - intros (i & a & z & g & fin & H & L). rewrite G in H. unfold rd_at in H. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate H]. injection H as <- <- _ _. exists i, r. split; [exact Er|exact L].
    - intros (i & r & Er & L). eexists i, _, _, _, _. rewrite G. unfold rd_at. rewrite Er. split; [reflexivity|exact L]. }
  rewrite I. split; [|intros (_ & H); exact H]. intros H. split; [|exact H].
  pose proof (OC.px_reach _ _ _ R _ _ E) as P. destruct H as (i & r & Er & L). pose proof (OC.holds_used _ _ _ _ (OC.px_rows _ _ _ R _ _ E) Er L). lia.
Qed.
Lemma dropped_is (j : Jt) k u q : Prun (jo_px j) -> nth_error (X.p_cs (jo_px j)) k = Some u -> (jsays j (Dropped (Line (Up k) ToClient) q) <-> OC.OctetDropped u q).
Proof.
  intros R E. pose proof (consumed_read _ _ _ q R E) as C. pose proof (OC.px_reach _ _ _ R _ _ E) as P. unfold jsays, BodyFacts.jsays in *. cbn [says] in *.
  assert (D : dropped cd1 cd2 (jo_px j) (jo_or j) (Line (Up k) ToClient) q = (q <? X.u_used u) && negb (in_msg cd1 cd2 (jo_px j) (jo_or j) (Line (Up k) ToClient) q)) by (destruct k; cbn [dropped]; unfold on_conn; rewrite E; reflexivity).
  rewrite D, andb_true_iff, negb_true_iff, Nat.ltb_lt. unfold OC.OctetDropped, OC.OctetRead in *. destruct (in_msg _ _ _ _ _ q); split.
  - intros (_ & N). discriminate N.
  - intros (_ & _ & N). destruct N. exact (proj2 (proj1 C eq_refl)).
  - intros (L & _). split; [lia|]. split; [exact L|]. intros I. discriminate (proj2 C (conj (Nat.lt_le_trans _ _ _ L P) I)).
  - intros (_ & L & _). auto.
Qed.
Lemma lost_is n q : lost_at n q = true <-> SO.SideDropped n (Z.of_nat q).
Proof.
  unfold lost_at, SO.SideDropped. rewrite existsb_exists. split.
  - intros (e & I & H). destruct e; try discriminate H. apply andb_true_iff in H as (A & Z). apply Z.leb_le in A. apply Z.ltb_lt in Z. eauto.
  - intros (x & y & I & L). exists (D.Lost x y). split; [exact I|]. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.
Theorem side_lost (j : Jt) q : (jsays j (Dropped from_client q) <-> SO.SideDropped (X.p_n (jo_px j)) (Z.of_nat q)) /\ (jsays j (Dropped asking q) <-> SO.SideDropped (jo_or j) (Z.of_nat q)).
Proof. split; apply lost_is. Qed.

(** ** They stay *)
Lemma no_conn (j : Jt) k q : nth_error (X.p_cs (jo_px j)) k = None -> ~ jsays j (Consumed (Line (Up k) ToClient) q) /\ ~ jsays j (Dropped (Line (Up k) ToClient) q).
Proof.
  intros E. unfold jsays, BodyFacts.jsays. cbn [says]. split.
  - rewrite in_msg_is. intros (i & a & z & g & fin & H & _). destruct k; cbn [got] in H; unfold on_conn in H; rewrite E in H; discriminate H.
  - destruct k; cbn [dropped]; unfold on_conn; rewrite E; intros H; discriminate H.
Qed.
Theorem away_stays (j j' : Jt) k q : Dom j -> Step j j' ->
  (jsays j (Consumed (Line (Up k) ToClient) q) -> jsays j' (Consumed (Line (Up k) ToClient) q)) /\ (jsays j (Dropped (Line (Up k) ToClient) q) -> jsays j' (Dropped (Line (Up k) ToClient) q)).
Proof.
  intros Do St. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:E; [|destruct (no_conn _ _ q E); tauto].
  pose proof (body_px _ _ _ _ _ _ (proj1 Do)) as R. destruct (step_body _ _ _ _ _ _ St) as ([Q|S] & _).
  - assert (E' : nth_error (X.p_cs (jo_px j')) k = Some u) by (rewrite Q; exact E). assert (R' : Prun (jo_px j')) by (rewrite Q; exact R).
    rewrite (consumed_read _ _ _ q R E), (consumed_read _ _ _ q R' E'), (dropped_is _ _ _ q R E), (dropped_is _ _ _ q R' E'). tauto.
  - destruct (OC.step_moved _ _ _ _ R S _ _ E) as (v & E' & _). assert (R' : Prun (jo_px j')) by (econstructor; eassumption).
    rewrite (consumed_read _ _ _ q R E), (consumed_read _ _ _ q R' E'), (dropped_is _ _ _ q R E), (dropped_is _ _ _ q R' E'). split; intros H; [exact (OC.read_stays _ _ _ _ _ _ _ R S E E' _ H)|exact (OC.dropped_stays _ _ _ _ _ _ _ R S E E' _ H)].
Qed.

(** ** In the domain nothing of a response is dropped *)
Theorem none_lost (j : Jt) k q : Dom j -> ~ jsays j (Dropped (Line (Up k) ToClient) q).
Proof.
  intros Do D. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:E; [|exact (proj2 (no_conn _ _ q E) D)].
  apply (dropped_is _ _ _ q (body_px _ _ _ _ _ _ (proj1 Do)) E) in D. exact (none_dropped _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ Do E D).
Qed.
Theorem away_consumed (j : Jt) k q : Dom j -> q < used cd1 cd2 (jo_px j) (jo_or j) (Line (Up k) ToClient) -> jsays j (Consumed (Line (Up k) ToClient) q).
Proof. intros Do L. destruct (away_split cd1 cd2 (jo_client j) (jo_px j) (jo_net j) (jo_or j) k q L) as [(A & _)|(_ & A)]; [exact A|destruct (none_lost _ _ _ Do A)]. Qed.
End PAIR.
