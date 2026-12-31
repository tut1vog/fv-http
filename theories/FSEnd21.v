(** * FS-S10-A: the ends in force, under SD 2.1

    SD 2.1 takes the source and the use from the acts of the execution, and
    the rest from the deeds of the connection ([TRLinkOld.new_split]).  So
    the ends of [FSEnd] can be put there without a change to the source or
    the use.  SD 2.1 itself is not changed.

    - [effective21]: a desync by the ends in force, or by source and use;
    - [split21]: SD 2.1 finds a desync exactly where that does, or at an
      [FSEnd.Edge]; [finished21]: the same without edges;
    - [head8s_calm21]: [FSHead.head8s] with its response made for the HEAD
      has none by the ends in force, and one by SD 2.1 as frozen
      ([FSHead21.sent21]).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkOld TRNumber TRMade1 HSIdle HSRefuse HSLimit HSDOne HSDInterp HSDHead FSHead FSHead21 FSEnd FSEndEx.
From FvHttp Require HSDBound TRSafe TRPledge.
Import ListNotations.
Set Default Goal Selector "!".

Section Any.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation E_ c := (pledged_deeds r cc sc c).
Lemma same_line21 c : Same_line c (E_ c).
Proof.
  assert (Dn : forall d, (forall a z, d <> Got true a z true) -> E_ c d -> deeds1 c d) by (intros d N [H|(a & n & _ & ->)]; [inversion H as [d0 B W|g q I F|g I F]; subst; [exact W|destruct F|destruct F]|destruct (N _ _ eq_refl)]).
  split; [|split].
  - intros a z e. split; [apply Dn; discriminate|]. intros H. left. apply Q_deed; [reflexivity|exact H].
  - intros a z v. split; [apply Dn; discriminate|]. intros H. left. apply Q_deed; [reflexivity|exact H].
  - intros p n. apply Dn. discriminate.
Qed.
Definition effective21 (J : judge) (t : list rev1) : Prop := Desync (effective J (E_ (conn t)) (conn t)) \/ Stray_on (pledge1 r cc sc t).
Theorem split21 J t b : RRun r cc sc t b -> (Desync_on (pledge1 r cc sc t) <-> effective21 J t \/ Edge (conn t)).
Proof.
  intros R. pose proof (new_split r cc sc So Http1 t (ex_intro _ b R) I) as Sp. cbn [g_side g_conn engine_of engine1] in Sp. rewrite Sp. cbn [Rest_on].
  rewrite (frozen_split J _ _ (same_line21 _) (run_within _ _ _ _ _ (rrun_x _ _ _ _ _ R))). unfold effective21. tauto.
Qed.
Theorem finished21 J t b : RRun r cc sc t b -> Finished (conn t) -> (Desync_on (pledge1 r cc sc t) <-> effective21 J t).
Proof.
  intros R Fi. rewrite (split21 J _ _ R). split; [|now left]. intros [D|(g & l & s & i & f & s' & I & Fr & _ & L)]; [exact D|]. pose proof (Fi g (gives_in _ _ _ _ I) Fr). lia.
Qed.
End Any.

Local Abbreviation len := List.length.
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.
(** Every octet is made for the HEAD, and every octet read is used for it. *)
Definition rt8 : list rev1 := lift (fun _ => Some 0) head8s ++ map (fun p => RTake p 0) (seq 0 z8).
Lemma takes_run r cc sc t b ps : RRun r cc sc t b -> (forall p, In p ps -> exists i, Filed_as (conn t) p i) -> Begun1 0 (conn t) -> RRun r cc sc (t ++ map (fun p => RTake p 0) ps) b /\ conn (t ++ map (fun p => RTake p 0) ps) = conn t.
Proof.
  intros R Fi Be. induction ps as [|p ps IH] using rev_ind; [cbn; rewrite app_nil_r; auto|]. destruct IH as [R' C]; [intros q I; apply Fi, in_or_app; now left|]. rewrite map_app, app_assoc. cbn [map]. split.
  - apply RR_take; [exact R'|rewrite C; apply Fi, in_or_app; right; now left|now rewrite C].
  - rewrite conn_app, C. apply app_nil_r.
Qed.
Lemma rt8_run : RRun (std dz) cz dz rt8 (replay head8s) /\ conn rt8 = head8s.
Proof.
  destruct (lift_run _ _ _ _ _ _ (proj2 (run_std _ _ _ _) head8s_xrun) s_ready) as [R C]. destruct (takes_run _ _ _ _ _ (seq 0 z8) R) as [R' C'].
  - intros p I. apply in_seq in I. rewrite C. exists 0, 0, z8, true, false. split; [vm_compute; now left|lia].
  - rewrite C. unfold Begun1. vm_compute. lia.
  - split; [exact R'|unfold rt8; rewrite C'; exact C].
Qed.
Lemma rt8_takes p n : Takes rt8 p n -> n = 0.
Proof. intros T. unfold Takes, rt8 in T. apply in_app_or in T as [T|T]; [destruct (lift_takes _ _ _ _ T)|]. apply in_map_iff in T as (q & [= _ <-] & _). reflexivity. Qed.
Lemma rt8_makes k o : nth_error (makes rt8) k = Some o -> o = Some 0.
Proof.
  intros N. apply nth_error_In in N. assert (A : forallb (fun o => match o with Some 0 => true | _ => false end) (makes rt8) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in A. specialize (A _ N). destruct o as [[|]|]; first [reflexivity|discriminate A].
Qed.
(** The only end the server can be bound to is the end of the HEAD. *)
Lemma bound8 a m : TRPledge.Bound_in (std dz) cz dz head8s a m -> forallb (fun y => apart y (a, m, true)) (begun head8s) = true.
Proof.
  intros (t1 & t2 & E1 & [[At Po] (t' & b' & R & T) _]). set (y0 := mkQinst 0 head_q head_u 0).
  assert (K : forallb (fun k => negb (bk_at (book_of (firstn k head8s))) || (bk_pos (book_of (firstn k head8s)) =? 0) && (0 <? len (begun (firstn k head8s)))) (seq 0 (S (len head8s))) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in K. specialize (K (len t1) ltac:(apply in_seq; rewrite E1, length_app; lia)). rewrite E1, firstn_app, Nat.sub_diag, firstn_all, app_nil_r, At, Po in K. cbn [negb orb] in K.
  apply andb_prop in K as [K1 K2]. apply Nat.eqb_eq in K1 as ->. apply Nat.ltb_lt in K2.
  assert (Y0 : nth_error (begun (t1 ++ t')) 0 = Some y0). { rewrite TRSafe.begun_app, nth_error_app1 by exact K2. rewrite <- (nth_error_app1 _ (begun t2) K2), <- TRSafe.begun_app, <- E1. vm_compute. reflexivity. }
  destruct (HSDBound.run_boundary _ _ _ _ (proj1 (run_std _ _ _ _) R) _ _ _ T) as (y & I & A & _ & W). apply In_nth_error in I as (i & Y).
  assert (i = 0) as ->. { destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y) as (_ & _ & L). apply (of_one _ _ _ _ _ 0 _ _ R); [exists y; split; [exact Y|lia]|exists y0; split; [exact Y0|split; [apply Nat.leb_le|apply Nat.ltb_lt]; vm_compute; reflexivity]]. }
  rewrite Y0 in Y. injection Y as <-. rewrite (W eq_refl). vm_compute. reflexivity.
Qed.
Theorem head8s_calm21 : (exists b, RRun (std dz) cz dz rt8 b) /\ conn rt8 = head8s /\ ~ effective21 (std dz) cz dz by_request rt8 /\ Desync_on (pledge1 (std dz) cz dz rt8).
Proof.
  destruct rt8_run as [R C]. split; [exists (replay head8s); exact R|]. split; [exact C|]. split; [|exact (sent21 _ _ R C)]. intros [D|S].
  - rewrite C in D. revert D.
    assert (He : forall d, pledged_deeds (std dz) cz dz head8s d -> deeds1 head8s d \/ exists a m f, d = Got true a (a + m) f /\ forallb (fun y => apart y (a, m, f)) (begun head8s) = true).
    { intros d [H|(a & m & B & ->)]; [left; inversion H as [d0 B W|g q I F|g I F]; subst; [exact W|destruct F|destruct F]|].
      right. exists a, m, true. split; [reflexivity|exact (bound8 _ _ B)]. }
    eapply (single_calm _ _ _ g8 z8 _ He); try (vm_compute; reflexivity); [apply Nat.leb_le; vm_compute; reflexivity|exact g8_framed|]. intros (y & Y & N). injection Y as <-. exact (N h8_whole).
  - destruct S as (x & p & n & T & S). cbn in T. apply rt8_takes in T as ->. destruct S as [(k & _ & N)|(q & j & (k & j0 & y & _ & Ri & Y & ->) & A & N)].
    + apply rt8_makes in N. discriminate N.
    + apply rt8_makes in Ri. injection Ri as ->. assert (A' : deeds1 head8s (Asked (true, qi_at y) j)) by (rewrite <- C; destruct A as [A|(a & m & _ & A)]; [inversion A as [d0 B W|g q0 I F|g I F]; subst; exact W|discriminate A]). rewrite C in Y. injection Y as <-.
      inversion A' as [|i y0 Y At| | | | | | | | | |]; subst. destruct j as [|[|j]]; [now apply N| |]; vm_compute in Y; [injection Y as <-; vm_compute in At; discriminate At|destruct j; discriminate Y].
Qed.
