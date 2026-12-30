(** * HSD-IV-A: S₂ and H₁ under SD 2.1, on one HTTP/1.1 connection

    SD 2.1 for one HTTP/1.1 connection with no intermediary is
    [TRRelay.Desync_on (TRLinks.pledge1 (std d) c d rt)], on an execution
    [TRMade1.RRun] whose connection events [TRMade1.conn rt] are an HF run.
    Next to the events, [rt] names what each written octet was made for
    ([RMake], [RWrite]) and what the client used it for ([RTake]).  Neither
    is asked to be right; [RMake] asks only that the request it names has
    begun, a rule of the execution and not a fact about programs.

    - [s21_rest]: on S₂ and H₁ (decision-time S₂, [ZRule ZNone]), the part
      of SD 2.1 that the octets show ([TRLinkOld.Rest_on Http1]) has no
      desync: from [HSDVerdict.s2_h1_run] by [TRLinkOld.one_split].
    - [s21_is]: so there SD 2.1 has a desync exactly when an octet is
      astray ([TRMade1.Astray]), by [TRLinkOld.new_split].
    - [s21_counted]: the client files each octet under the number of the
      request the server made it in ([TRMade1.Counted_alike]), from
      [HSDStraight.h1_s2_ends] and [TRNumber.same_number].
    - [s21_safe]: the conditional YES.  Where the server's records say each
      octet was made for the request it is counted for
      ([TRMade1.Made_in_turn]) and the client used each octet for the one it
      filed it for ([TRMade1.Used_as_filed]), there is no SD 2.1 desync.
      Both are facts of the inside of an end, not of the wire.
    - [s21_fine]: the premises are not empty: a run of [HSDH1.head8z] with
      both, an octet used, and no desync.
    - [s21_need]: on that same wire run, with one octet used, a wrong
      source with the use as filed, and a right source with a wrong use,
      are each an SD 2.1 desync; the right registration is none.  So the
      wire run does not decide SD 2.1, and with the other premise kept,
      dropping either one does not keep the YES ([TRMade1.either_way] in
      general).  It does not say that either premise is needed for no
      desync: [s21_cells], [s21_both_off] (HSD-F21): source 1 with use 1
      is no desync though the use is not as filed.  The source may name a
      request that is registered and not yet written.
    - [s21_agree] (HSD-F22): on the premises of [s21_safe] SD 2.0 and SD 2.1
      both say no desync, and so agree there.

    SD 2.0's verdicts are not changed.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkOld TRNumber TRMade1 HSIdle HSRefuse HSDOne HSDInterp HSDZero HSDH1 HSDStraight HSDVerdict.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Std.
Variables (c : ccfg) (d : scfg).
Local Abbreviation So := (solid_std d).

Lemma stray_astray rt b : RRun (std d) c d rt b -> (Stray_on (pledge1 (std d) c d rt) <-> Astray rt).
Proof.
  intros R. rewrite <- (astray_is _ _ _ So _ _ R). unfold Stray_on, Strays. cbn [pledge1 s_deeds s_takes s_for s_none].
  split; intros (x & p & n & T & H); exists x, p, n; split; [exact T| |exact T|];
    (destruct H as [H|(q & j & F & A & Ne)]; [left; exact H|right; exists q, j; split; [exact F|split; [|exact Ne]]]).
  - apply asked_in. apply asked1 in A. exact A.
  - apply asked1. apply asked_in in A. exact A.
Qed.

Lemma xrun_of rt b : RRun (std d) c d rt b -> XRun c d (TRMade1.conn rt) b.
Proof. intros R. apply run_std. exact (rrun_x _ _ _ _ _ R). Qed.

(** The part that the wire shows: SD 2.0's YES carries over. *)
Theorem s21_rest rt b : RRun (std d) c d rt b -> ZRule ZNone (TRMade1.conn rt) -> H1 (TRMade1.conn rt) -> ~ Rest_on (std d) c d Http1 (TRMade1.conn rt).
Proof.
  intros R Z H Rs. apply (s2_h1_run _ _ _ _ (xrun_of _ _ R) Z H). apply (proj2 (desync1_is c d _)). apply (proj2 (one_split (std d) c d _)). left. exact Rs.
Qed.
(** So all that is left of SD 2.1 is the source and the use. *)
Theorem s21_is rt b : RRun (std d) c d rt b -> ZRule ZNone (TRMade1.conn rt) -> H1 (TRMade1.conn rt) -> (Desync_on (pledge1 (std d) c d rt) <-> Astray rt).
Proof.
  intros R Z H. rewrite <- (stray_astray _ _ R). pose proof (new_split (std d) c d So Http1 rt (ex_intro _ b R) I) as Sp. cbn [g_side g_conn engine_of engine1] in Sp. rewrite Sp.
  pose proof (s21_rest _ _ R Z H). tauto.
Qed.
(** The client counts each octet for the request the server made it in. *)
Theorem s21_counted rt b : RRun (std d) c d rt b -> ZRule ZNone (TRMade1.conn rt) -> H1 (TRMade1.conn rt) -> Counted_alike rt.
Proof.
  intros R Z H. pose proof (xrun_of _ _ R) as X. pose proof (rrun_x _ _ _ _ _ R) as Rx. apply (proj2 (zero_idled_iff _ _ _ _ X)) in Z.
  destruct (h1_s2_ends _ _ _ _ X H Z) as (St & En). intros p n g (a & z & f & s & I & L) Ig Lg.
  rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[g0 l] s0] & E & Ig). cbn in E. subst g0.
  destruct (En _ _ _ _ _ _ _ _ Ig I ltac:(lia)) as (Ea & _). subst a. symmetry. exact (same_number (std d) c d So _ _ Rx St En _ _ _ _ _ _ _ Ig I).
Qed.
(** HSD-IV-A: the conditional YES. *)
Theorem s21_safe rt b : RRun (std d) c d rt b -> ZRule ZNone (TRMade1.conn rt) -> H1 (TRMade1.conn rt) -> Made_in_turn rt -> Used_as_filed rt -> ~ Desync_on (pledge1 (std d) c d rt).
Proof. intros R Z H M U Dn. apply (proj1 (s21_is _ _ R Z H)) in Dn. exact (turn_fine _ _ _ So _ _ R M U (s21_counted _ _ R Z H) Dn). Qed.
End Std.

(** ** On one wire run, three registrations *)
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.
Lemma z_run : Run (std dz) cz dz head8z (replay head8z).
Proof. apply run_std. exact head8z_xrun. Qed.
Lemma z_zrule : ZRule ZNone head8z.
Proof. exact (proj1 (proj2 (proj1 (head8z_admit LMust ZNone Lax)))). Qed.
Lemma z_ready j : j < 2 -> Ready (fun _ => Some j) head8z.
Proof.
  intros Lj c1 v c2 p j' E _ S. injection S as <-. unfold head8z in E.
  do 10 (destruct c1 as [|e c1]; [cbn in E; first [discriminate E | unfold Begun1; vm_compute; lia]|cbn in E; first [discriminate E|injection E as <- E]]).
  all: destruct c1; discriminate E.
Qed.
Lemma z_filed : Filed_as head8z 0 0.
Proof. exists 0, (len t408z), true, false. split; [vm_compute; now left|vm_compute; lia]. Qed.
Lemma z_begun j : j < 2 -> Begun1 j head8z.
Proof. intros L. unfold Begun1. vm_compute. lia. Qed.

(** The run with the source named, and one octet used for request [j]. *)
Definition zt (src j : nat) : list rev1 := lift (fun _ => Some src) head8z ++ [RTake 0 j].
Lemma zt_run src j : src < 2 -> j < 2 -> RRun (std dz) cz dz (zt src j) (replay head8z).
Proof.
  intros Ls Lj. destruct (lift_run _ _ _ _ _ _ z_run (z_ready _ Ls)) as [Rl El]. apply RR_take; [exact Rl|rewrite El; exists 0; exact z_filed|rewrite El; exact (z_begun _ Lj)].
Qed.
Lemma zt_conn src j : TRMade1.conn (zt src j) = head8z.
Proof. unfold zt, lift. rewrite TRMade1.conn_app, lifts_conn. apply app_nil_r. Qed.
Lemma zt_takes src j p n : Takes (zt src j) p n <-> p = 0 /\ n = j.
Proof.
  split; [intros T; apply in_app_or in T as [T|[T|[]]]; [destruct (lift_takes _ _ _ _ T)|injection T as -> ->; auto]|intros [-> ->]; apply in_or_app; right; now left].
Qed.
Lemma zt_octet src j p k : Octet (zt src j) p k -> Right (zt src j) k src.
Proof.
  unfold Octet, Right, zt. rewrite labels_app, makes_app. destruct (lifts_labels (fun _ => Some src) head8z 0) as [La Ma]. unfold lift. rewrite La, Ma. cbn [labels makes flat_map]. rewrite !app_nil_r.
  intros O. assert (Lp : p < wrote_ head8z) by (assert (H : p < len (seq 0 (wrote_ head8z))) by (apply nth_error_Some; congruence); rewrite length_seq in H; exact H).
  rewrite nth_error_seq in O. apply Nat.ltb_lt in Lp as Lb. rewrite Lb in O. injection O as <-.
  rewrite nth_error_map, nth_error_seq, Lb. reflexivity.
Qed.
Lemma z_gens g : In g (gens head8z) -> ri_group g = 0.
Proof. intros I. vm_compute in I. destruct I as [<-|[]]. reflexivity. Qed.
Lemma zt_turn j : Made_in_turn (zt 0 j).
Proof. intros p k g O I _. rewrite zt_conn in I. rewrite (z_gens _ I). exact (zt_octet _ _ _ _ O). Qed.
Lemma zt_filed src : Used_as_filed (zt src 0).
Proof. intros p n T. apply zt_takes in T as [-> ->]. rewrite zt_conn. exact z_filed. Qed.
Lemma zt_astray src j : src < 2 -> j < 2 -> (Astray (zt src j) <-> src <> j).
Proof.
  intros Ls Lj. split.
  - intros (p & n & k & T & O & N) ->. apply zt_takes in T as [-> ->]. exact (N (zt_octet _ _ _ _ O)).
  - intros Ne. assert (L : 0 < len (labels (zt src j))).
    { rewrite (labels_len _ _ _ _ _ (zt_run _ _ Ls Lj)), zt_conn. vm_compute. lia. }
    destruct (nth_error (labels (zt src j)) 0) as [k|] eqn:O; [|apply nth_error_None in O; lia].
    exists 0, j, k. split; [apply zt_takes; auto|]. split; [exact O|]. intros Rt. pose proof (zt_octet _ _ _ _ O) as Rs. unfold Right in *. rewrite Rs in Rt. injection Rt as E. exact (Ne E).
Qed.
Lemma z_h1 : H1 head8z. Proof. exact head8z_h1. Qed.
Lemma zt_is src j : src < 2 -> j < 2 -> (Desync_on (pledge1 (std dz) cz dz (zt src j)) <-> src <> j).
Proof.
  intros Ls Lj. rewrite <- (zt_astray _ _ Ls Lj). apply (s21_is cz dz _ _ (zt_run _ _ Ls Lj)); rewrite zt_conn; [exact z_zrule|exact z_h1].
Qed.

(** Both premises hold, an octet is used, no desync: the YES is not empty. *)
Theorem s21_fine : exists c d rt b, RRun (std d) c d rt b /\ ZRule ZNone (TRMade1.conn rt) /\ H1 (TRMade1.conn rt) /\ Made_in_turn rt /\ Used_as_filed rt /\
  (exists p n, Takes rt p n) /\ ~ Desync_on (pledge1 (std d) c d rt).
Proof.
  exists cz, dz, (zt 0 0), (replay head8z). split; [exact (zt_run 0 0 ltac:(lia) ltac:(lia))|]. rewrite zt_conn. split; [exact z_zrule|split; [exact z_h1|]].
  split; [exact (zt_turn 0)|split; [exact (zt_filed 0)|split; [exists 0, 0; apply zt_takes; auto|]]]. rewrite (zt_is 0 0 ltac:(lia) ltac:(lia)). tauto.
Qed.
(** Neither premise can go, and the wire does not decide: on the same run,
    with the client's use as filed and the server's source wrong, or the
    source right and the use wrong, SD 2.1 has a desync. *)
Theorem s21_need : exists c d b, XRun c d head8z b /\ ZRule ZNone head8z /\ H1 head8z /\
  (exists rt, RRun (std d) c d rt b /\ TRMade1.conn rt = head8z /\ Used_as_filed rt /\ ~ Made_in_turn rt /\ (exists p n, Takes rt p n) /\ Desync_on (pledge1 (std d) c d rt)) /\
  (exists rt, RRun (std d) c d rt b /\ TRMade1.conn rt = head8z /\ Made_in_turn rt /\ ~ Used_as_filed rt /\ (exists p n, Takes rt p n) /\ Desync_on (pledge1 (std d) c d rt)) /\
  (exists rt, RRun (std d) c d rt b /\ TRMade1.conn rt = head8z /\ Made_in_turn rt /\ Used_as_filed rt /\ ~ Desync_on (pledge1 (std d) c d rt)).
Proof.
  exists cz, dz, (replay head8z). split; [exact head8z_xrun|]. split; [exact z_zrule|]. split; [exact z_h1|]. split; [|split].
  - exists (zt 1 0). split; [exact (zt_run 1 0 ltac:(lia) ltac:(lia))|]. split; [apply zt_conn|]. split; [exact (zt_filed 1)|]. split; [|split; [exists 0, 0; apply zt_takes; auto|apply zt_is; lia]].
    intros M. apply (s21_safe cz dz _ _ (zt_run 1 0 ltac:(lia) ltac:(lia))) in M; [|rewrite zt_conn; exact z_zrule|rewrite zt_conn; exact z_h1|exact (zt_filed 1)]. apply M. apply zt_is; lia.
  - exists (zt 0 1). split; [exact (zt_run 0 1 ltac:(lia) ltac:(lia))|]. split; [apply zt_conn|]. split; [exact (zt_turn 1)|]. split; [|split; [exists 0, 1; apply zt_takes; auto|apply zt_is; lia]].
    intros U. apply (s21_safe cz dz _ _ (zt_run 0 1 ltac:(lia) ltac:(lia))) in U; [|rewrite zt_conn; exact z_zrule|rewrite zt_conn; exact z_h1|exact (zt_turn 1)]. apply U. apply zt_is; lia.
  - exists (zt 0 0). split; [exact (zt_run 0 0 ltac:(lia) ltac:(lia))|]. split; [apply zt_conn|]. split; [exact (zt_turn 0)|]. split; [exact (zt_filed 0)|]. rewrite (zt_is 0 0 ltac:(lia) ltac:(lia)). tauto.
Qed.

(** HSD-F21: all four registrations of the one used octet of [head8z].  A
    desync exactly where source and use differ; source 1 with use 1 is no
    desync, though neither names the request the client filed it for. *)
Corollary s21_cells : forall src j, src < 2 -> j < 2 -> (Desync_on (pledge1 (std dz) cz dz (zt src j)) <-> src <> j).
Proof. exact zt_is. Qed.
Corollary s21_both_off : RRun (std dz) cz dz (zt 1 1) (replay head8z) /\ ~ Used_as_filed (zt 1 1) /\ (exists p n, Takes (zt 1 1) p n) /\ ~ Desync_on (pledge1 (std dz) cz dz (zt 1 1)).
Proof.
  split; [exact (zt_run 1 1 ltac:(lia) ltac:(lia))|]. split; [|split; [exists 0, 1; apply zt_takes; auto|rewrite (zt_is 1 1 ltac:(lia) ltac:(lia)); tauto]].
  intros U. destruct (U 0 1 (proj2 (zt_takes _ _ _ _) (conj eq_refl eq_refl))) as (a & z & f & s & I & _). rewrite zt_conn in I. vm_compute in I. destruct I as [E|[]]. discriminate E.
Qed.

(** HSD-F22: on the premises of [s21_safe] both versions say no desync, so
    there they agree. *)
Corollary s21_agree c d rt b : RRun (std d) c d rt b -> ZRule ZNone (TRMade1.conn rt) -> H1 (TRMade1.conn rt) -> Made_in_turn rt -> Used_as_filed rt ->
  ~ D c d (TRMade1.conn rt) /\ ~ Desync_on (pledge1 (std d) c d rt) /\ (D c d (TRMade1.conn rt) <-> Desync_on (pledge1 (std d) c d rt)).
Proof.
  intros R Z H M U. pose proof (s2_h1_run _ _ _ _ (xrun_of _ _ _ _ R) Z H) as O. pose proof (s21_safe _ _ _ _ R Z H M U) as N. tauto.
Qed.
