(** * FS-S10-B: SD 2.2, candidate for HTTP/1.1: the executions of before,
      with the full register of SD 2.1 (FS29)

    [FSEndEx.older_same] is of the deeds of the connection.  Here the
    executions have a source for every octet and a request for every octet
    used, as SD 2.1 asks ([TRMade1], [TRLinkHist]).

    - [same_verdict]: with any register, where no response is ended by the
      client short of its text at the place where the writing stopped
      ([no_edge]), the two versions give one verdict, and nothing is
      unsettled;
    - [past_both]: the twenty past executions of [TRLinkHist.of_line], and
      [late_both], the ten of HSD-III: a desync by both, with any register;
      [order_both]: and the four in which one request has the response of
      another;
    - [controls_safe], [view_safe], [ordered_safe], [waits_both]: the
      controls: [Safe], and the server that waits;
    - [head8s_state]: the header section for a HEAD: SD 2.1 has a desync,
      the candidate says [Safe];
    - [head8r_state]: the same before the server shuts: SD 2.1 has a
      desync, the core of the candidate holds, and the state is [Pending]
      and not [Safe]; [head8o_state]: at the shut it is [Safe];
    - [trunc_state], [chop_state]: a content cut short that the client
      takes for whole is a desync by both;
    - [cut_unread]: a response given up, and not ended by the client, is no
      desync; [whole_wrong]: a response written to its end can be one.  So
      incomplete and ended elsewhere are two things;
    - [s21_kept]: the YES of [HSDSd21.s21_safe] holds for the candidate,
      and is [Safe] once the server has shut.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRMade1.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QAKeep QARecv QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRNumber TRStandard TRBind TRBindEx TRCommitEx HXWrite HXReply HSDOne HSDIdle HSDInterp TRNeed HSDHead HSDSent HSDH1 HSDHead2 HSDIdle2 HSDLate HSDClose HSDStrict TRHistRsp .
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QABound TRBook TRSafe TRSettled TRHop TRCommon TRDesync TRSpots TRRelay TRLinks HSIdle HSRefuse HSLimit HSDOne HSDInterp HSDHead HSDSent HSDH1 HSDHead2 HSDIdle HSDIdle2 HSDLate HSDClose HSDStrict HXOrder HXOrderEx TRLinkHist FSHead FSHead21 FSEnd FSEndEx FSEnd21 FSCand FSCandSide FSCandState FSCandAsk.
From FvHttp Require HSDSd21 TRNeed TRPledge TRHistEx HFExpectConnEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := TRMade1.conn.
Local Abbreviation RRun := TRMade1.RRun.

(** ** Where the two cannot differ *)
Definition no_edge (t : list xev) : bool := forallb (fun x => let '(_, a, z, _, _) := x in (z <=? wrote_ t) &&
  forallb (fun g => negb ((ri_at g =? a) && (z =? wrote_ t) && (a <? z) && (z <? stop g))) (gens t)) (files_ t).
Lemma no_edge_is t : no_edge t = true -> Within_sent t /\ forall g, ~ Ended_here t g.
Proof.
  intros H. unfold no_edge in H. rewrite forallb_forall in H. split.
  - intros i a z f s I. specialize (H _ I). apply andb_prop in H as [H _]. now apply Nat.leb_le.
  - intros g (l & s & i & f & s' & I & K & L). specialize (H _ K). apply andb_prop in H as [_ H]. rewrite forallb_forall in H. specialize (H g (gives_in _ _ _ _ I)).
    apply negb_true_iff in H. rewrite !Nat.eqb_refl in H. destruct L as [L1 L2]. apply Nat.ltb_lt in L1, L2. rewrite L1, L2 in H. discriminate H.
Qed.
Lemma old_is r cc sc e : Judged r cc sc e <-> Desync (pledged_deeds r cc sc (conn e)) \/ Stray_on (pledge1 r cc sc e).
Proof. exact (judged_is r cc sc e). Qed.
Theorem same_verdict r cc sc e : no_edge (conn e) = true -> (Judged r cc sc e <-> Viol r cc sc e) /\ ~ Unsettled (conn e).
Proof.
  intros H. apply no_edge_is in H as [W N]. split; [|intros (g & E & _); exact (N g E)]. unfold Viol. rewrite desync22_is, old_is. unfold effective21. rewrite (frozen_split by_request _ _ (same_line21 r cc sc _) W).
  split; [intros [[D|D]|D]; auto|intros [D|D]; auto]. apply edge_ended in D as (g & E & _). destruct (N g E).
Qed.
Corollary same_state r cc sc e : no_edge (conn e) = true -> (~ Judged r cc sc e <-> Safe r cc sc e).
Proof. intros H. destruct (same_verdict r cc sc e H) as [S N]. unfold Safe. rewrite S. tauto. Qed.
(** A desync of the messages is one with any register. *)
Lemma said_both r cc sc e t : Said_wrong t -> no_edge t = true -> conn e = t -> Judged r cc sc e /\ Viol r cc sc e.
Proof. intros D N <-. assert (J : Judged r cc sc e) by exact (said_stands r cc sc e D). split; [exact J|now apply (same_verdict r cc sc e N)]. Qed.

(** ** The register of the past *)
Theorem past_both r cc sc t : In t of_line -> forall e, conn e = t -> Judged r cc sc e /\ Viol r cc sc e.
Proof.
  intros I e E. refine (said_both _ _ _ _ _ (past_wrong _ (past_runs _ I)) _ E). clear E. unfold of_line in I. repeat (destruct I as [<-|I]); [..|destruct I]; vm_compute; reflexivity.
Qed.
Theorem order_both r cc sc t : In t [crossed_half; crossed; alike_half; alike] -> Told (told_ t) /\ Judged r cc sc (told_ t) /\ Viol r cc sc (told_ t).
Proof.
  intros I. destruct (order_stands r cc sc t I) as (_ & T & J). split; [exact T|]. split; [exact J|]. apply (same_verdict r cc sc); [|exact J].
  unfold told_. rewrite enrich_conn. repeat (destruct I as [<-|I]); [..|destruct I]; vm_compute; reflexivity.
Qed.
(** *** The controls *)
Definition Calm (t : list xev) (l : list (option nat)) : Prop := Told (enrich l t) /\ forall r cc sc, Safe r cc sc (enrich l t).
Lemma calm_of t l : Control t l -> no_edge t = true -> Calm t l.
Proof. intros [T N] E. split; [exact T|]. intros r cc sc. apply same_state; [rewrite enrich_conn; exact E|exact (N r cc sc)]. Qed.
Theorem ordered_safe t : In t [straight; ahead; alike_own] -> Calm (HXOrder.wire t) (srcs t).
Proof. intros I. apply calm_of; [exact (proj2 (order_controls t I))|]. repeat (destruct I as [<-|I]); [..|destruct I]; vm_compute; reflexivity. Qed.
Theorem controls_safe t : In t meant -> Calm t (in_turn t).
Proof. intros I. apply calm_of; [exact (controls_stand t I)|]. unfold meant in I. repeat (destruct I as [<-|I]); [..|destruct I]; vm_compute; reflexivity. Qed.
Theorem view_safe q : Calm (TRHistEx.view_ q) (in_turn (TRHistEx.view_ q)).
Proof. apply calm_of; [exact (view_control q)|vm_compute; reflexivity]. Qed.

(** ** The ten of HSD-III *)
(** An execution, and any sources of requests that were there. *)
Lemma run_register c d t b l : XRun c d t b -> there l t = true -> RRun (std d) c d (enrich l t) b /\ conn (enrich l t) = t.
Proof. intros X T. split; [|apply enrich_conn]. apply (told_run _ _ _ _ (told_enrich _ _ T)). rewrite enrich_conn. exact (proj2 (run_std c d _ _) X). Qed.
Lemma short_said t g l s i z f s' : In (g, l, s) (gives_ t) -> Framed g -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z < stop g -> Said_wrong t.
Proof. intros I Fr K L. exact (DM_short _ false (ri_at g) (stop g) Over z (H_reply t g l s I Fr) (H_read t i _ _ f s' K (proj1 L)) (proj2 L)). Qed.
(** A response cut short by its reader: whatever the register. *)
Theorem heads_both r cc sc t : In t [head8; head8c; head8w; head8k; head9] -> forall e, conn e = t -> Judged r cc sc e /\ Viol r cc sc e.
Proof.
  intros I e E. refine (said_both _ _ _ _ _ _ _ E); clear E; repeat (destruct I as [<-|I]); try (now destruct I); try (vm_compute; reflexivity).
  - apply (short_said head8 g8 true false 0 z8 true false); [vm_compute; now left|exact g8_framed|vm_compute; now left|split; apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply (short_said head8c gc true false 0 zc true false); [vm_compute; now left|exact gc_framed|vm_compute; now left|split; apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply (short_said head8w g8 true false 0 z8 true false); [vm_compute; now left|exact g8_framed|vm_compute; now left|split; apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply (short_said head8k gk true false 0 zk true false); [vm_compute; now left|exact gk_framed|vm_compute; now left|split; apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply (short_said head9 g9 true false 0 z9 true false); [vm_compute; now left|exact g9_framed|vm_compute; now left|split; apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
(** The answer to an idle connection, used for a request: it is made for
    none. *)
Lemma none_used r cc sc t : TRMade1.Filed_as t 0 0 -> 0 < wrote_ t -> Judged r cc sc (enrich [] t).
Proof.
  intros F L. apply old_is. right. exists tt, 0, 0. split; [now apply enrich_takes|]. left. exists 0. split; [now apply enrich_there|]. rewrite enrich_makes by exact L. reflexivity.
Qed.
Theorem idle_both r cc sc t : In t [TRNeed.stray_; idle2_; late_; closed_; pipe_] -> Told (enrich [] t) /\ Judged r cc sc (enrich [] t) /\ Viol r cc sc (enrich [] t).
Proof.
  intros I. assert (K : there [] t = true /\ no_edge t = true /\ 0 < wrote_ t /\ (exists z f s, nth_error (files_ t) 0 = Some (0, 0, z, f, s) /\ 0 < z)).
  { repeat (destruct I as [<-|I]); try (now destruct I); (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [apply Nat.ltb_lt; vm_compute; reflexivity|]);
      eexists _, _, _; (split; [vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity]). }
  destruct K as (T & N & L & z & f & s & F & Lz). split; [exact (told_enrich _ _ T)|]. assert (J : Judged r cc sc (enrich [] t)) by (apply none_used; [exists 0, z, f, s; split; [exact (nth_error_In _ _ F)|lia]|exact L]).
  split; [exact J|]. apply (same_verdict r cc sc); [rewrite enrich_conn; exact N|exact J].
Qed.
(** They are executions with that register. *)
Theorem ten_run : Forall (fun t => exists c d b, RRun (std d) c d (enrich (in_turn t) t) b) [head8; head8c; head8w; head8k; head9] /\
  Forall (fun t => exists c d b, RRun (std d) c d (enrich [] t) b) [TRNeed.stray_; idle2_; late_; closed_; pipe_].
Proof.
  assert (K : forall c d t b l, XRun c d t b -> there l t = true -> exists c d b, RRun (std d) c d (enrich l t) b) by (intros c d t b l X T; exists c, d, b; exact (proj1 (run_register _ _ _ _ _ X T))).
  split; repeat (apply Forall_cons); try apply Forall_nil.
  - eapply K; [exact head8_xrun|vm_compute; reflexivity].
  - eapply K; [exact head8c_xrun|vm_compute; reflexivity].
  - eapply K; [exact head8w_xrun|vm_compute; reflexivity].
  - eapply K; [exact head8k_xrun|vm_compute; reflexivity].
  - eapply K; [exact head9_xrun|vm_compute; reflexivity].
  - eapply K; [exact stray_xrun|vm_compute; reflexivity].
  - eapply K; [exact idle2_xrun|vm_compute; reflexivity].
  - eapply K; [exact late_xrun|vm_compute; reflexivity].
  - eapply K; [exact closed_run|vm_compute; reflexivity].
  - eapply K; [exact pipe_xrun|vm_compute; reflexivity].
Qed.
Theorem waits_both : (forall n, n = Some 0 \/ n = None -> Safe (TRPledge.sees n) cl2 HFExpectConnEx.px (enrich [] TRPledge.waits)) /\
  Viol (TRPledge.sees (Some 7)) cl2 HFExpectConnEx.px (enrich [] TRPledge.waits).
Proof.
  destruct waits_stand as [A B]. assert (N : no_edge (conn (enrich [] TRPledge.waits)) = true) by (rewrite enrich_conn; vm_compute; reflexivity).
  split; [intros n E; exact (proj1 (same_state _ _ _ _ N) (A n E))|exact (proj1 (proj1 (same_verdict _ _ _ _ N)) B)].
Qed.

(** ** The response that stands for a HEAD *)
Definition heads_ok (t : list xev) : bool := forallb (fun k => negb (bk_at (book_of (firstn k t))) || (bk_pos (book_of (firstn k t)) =? 0) && (0 <? len (begun (firstn k t)))) (seq 0 (S (len t))).
(** The only end the server can be bound to is the end of the HEAD. *)
Lemma bound_head c d t a m : heads_ok t = true -> nth_error (begun t) 0 = Some (mkQinst 0 head_q head_u 0) -> TRPledge.Bound_in (std d) c d t a m -> a = 0 /\ m = len head_u.
Proof.
  intros K Y1 (t1 & t2 & E1 & [[At Po] (t' & b' & R & T) _]). set (y0 := mkQinst 0 head_q head_u 0) in *.
  unfold heads_ok in K. rewrite forallb_forall in K. specialize (K (len t1) ltac:(apply in_seq; rewrite E1, length_app; lia)). rewrite E1, firstn_app, Nat.sub_diag, firstn_all, app_nil_r, At, Po in K. cbn [negb orb] in K.
  apply andb_prop in K as [K1 K2]. apply Nat.eqb_eq in K1 as ->. apply Nat.ltb_lt in K2.
  assert (Y0 : nth_error (begun (t1 ++ t')) 0 = Some y0) by (rewrite TRSafe.begun_app, nth_error_app1 by exact K2; rewrite E1, TRSafe.begun_app, nth_error_app1 in Y1 by exact K2; exact Y1).
  destruct (HSDBound.run_boundary _ _ _ _ (proj1 (run_std _ _ _ _) R) _ _ _ T) as (y & I & A & _ & W). apply In_nth_error in I as (i & Y).
  assert (i = 0) as ->. { destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y) as (_ & _ & L). apply (of_one _ _ _ _ _ 0 _ _ R); [exists y; split; [exact Y|lia]|exists y0; split; [exact Y0|split; [apply Nat.leb_le|apply Nat.ltb_lt]; vm_compute; reflexivity]]. }
  rewrite Y0 in Y. injection Y as <-. split; [reflexivity|exact (W eq_refl)].
Qed.
(** Where each octet used was made for that request, nothing is astray. *)
Lemma owned_stray r cc sc l t : owned l t = true -> ~ Stray_on (pledge1 r cc sc (enrich l t)).
Proof.
  intros O (x & p & n & T & S). apply enrich_takes in T. pose proof (owned_right _ _ _ _ O T) as Own. destruct S as [(k & Oc & M)|(q & j & (k & j0 & y & Oc & M & B & ->) & A & Ne)].
  - destruct (enrich_octet _ _ _ _ Oc) as [-> L]. rewrite enrich_makes in M by exact L. congruence.
  - destruct (enrich_octet _ _ _ _ Oc) as [-> L]. unfold Right in M. rewrite enrich_makes in M by exact L. rewrite enrich_conn in B. cbn [pledge1 s_deeds] in A. rewrite enrich_conn in A. apply asked1 in A as (y' & B' & E). injection E as E.
    unfold owned in O. apply andb_true_iff in O as [Ap _]. apply Ne. transitivity j0; [|congruence]. apply (apart_one _ Ap _ _ (qi_at y)); [rewrite nth_error_map, B'; cbn; now rewrite E|now rewrite nth_error_map, B].
Qed.
Definition told (t : list xev) := enrich (in_turn t) t.
Lemma head_calm c d t n : heads_ok t = true -> nth_error (begun t) 0 = Some (mkQinst 0 head_q head_u 0) -> forallb (fun y => apart y (0, len head_u, true)) (begun t) = true -> owned (in_turn t) t = true ->
  gives_ t = [(g8, true, false)] -> files_ t = [(0, 0, z8, true, false)] -> wrote_ t = z8 -> nth_error (bk_back (book_of t)) 0 = Some (Some (0, n)) -> reqs_ok t = true -> put_of t g8 = put_of head8s g8 ->
  ~ Viol (std d) c d (told t) /\ Edge t.
Proof.
  intros K Y Ap O G F W B Rq P. split.
  - intros V. apply desync22_is in V as [D|S]; [|exact (owned_stray _ _ _ _ _ O S)]. unfold told in D. rewrite enrich_conn in D. revert D.
    refine (single_calm by_request t _ g8 z8 n _ G eq_refl F W _ g8_framed B Rq _); [|apply Nat.leb_le; vm_compute; reflexivity|].
    + intros e [H|(a & m & Bd & ->)]; [left; inversion H as [d0 B0 X|g q I X|g I X]; subst; [exact X|destruct X|destruct X]|right]. destruct (bound_head _ _ _ _ _ K Y Bd) as [-> ->]. exists 0, (len head_u), true. auto.
    + intros (y & Y' & N). change (ri_group g8) with 0 in Y'. rewrite Y in Y'. injection Y' as <-. rewrite P in N. exact (N h8_whole).
  - exists g8, true, false, 0, true, false. rewrite G, F, W. split; [now left|]. split; [exact g8_framed|]. split; [now left|]. split; apply Nat.ltb_lt; vm_compute; reflexivity.
Qed.
Lemma edge_old r cc sc e : Edge (conn e) -> Judged r cc sc e.
Proof. intros E. apply old_is. left. exact (edge_frozen _ _ (same_line21 r cc sc _) E). Qed.
Lemma head_shut t : In XsShut t -> gens t = [g8] -> nth_error (begun t) 0 = Some (mkQinst 0 head_q head_u 0) -> ~ Unsettled t.
Proof. intros S G Y. apply settled_shut; [exact S|]. intros g (l & s & i & f & s' & I & _). apply gives_in in I. rewrite G in I. destruct I as [<-|[]]. eexists. exact Y. Qed.
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.
Lemma s_calm : ~ Viol (std dz) cz dz (told head8s) /\ Edge head8s.
Proof. eapply head_calm; vm_compute; reflexivity. Qed.
Lemma r_calm : ~ Viol (std dz) cz dz (told head8r) /\ Edge head8r.
Proof. eapply head_calm; vm_compute; reflexivity. Qed.
Lemma o_calm : ~ Viol (std dz) cz dz (told head8o) /\ Edge head8o.
Proof. eapply head_calm; vm_compute; reflexivity. Qed.
Theorem head8s_state : (exists b, RRun (std dz) cz dz (told head8s) b) /\ Judged (std dz) cz dz (told head8s) /\ Safe (std dz) cz dz (told head8s).
Proof.
  destruct s_calm as [N E]. split; [eexists; refine (proj1 (run_register _ _ _ _ _ head8s_xrun _)); vm_compute; reflexivity|]. split; [apply edge_old; unfold told; rewrite enrich_conn; exact E|]. split; [exact N|].
  unfold told. rewrite enrich_conn. apply head_shut; vm_compute; tauto.
Qed.
Theorem head8o_state : (exists b, RRun (std dz) cz dz (told head8o) b) /\ Judged (std dz) cz dz (told head8o) /\ Safe (std dz) cz dz (told head8o).
Proof.
  destruct o_calm as [N E]. destruct head8o_run as (b & X). split; [exists b; refine (proj1 (run_register _ _ _ _ _ X _)); vm_compute; reflexivity|]. split; [apply edge_old; unfold told; rewrite enrich_conn; exact E|]. split; [exact N|].
  unfold told. rewrite enrich_conn. apply head_shut; vm_compute; tauto.
Qed.
(** The core holds, and it is not [Safe]. *)
Theorem head8r_state : (exists b, RRun (std dz) cz dz (told head8r) b) /\ Judged (std dz) cz dz (told head8r) /\ Core22 (std dz) cz dz (told head8r) /\ Pending (std dz) cz dz (told head8r) /\ ~ Safe (std dz) cz dz (told head8r).
Proof.
  destruct r_calm as [N E]. destruct head8o_run as (b & X). unfold head8o in X. destruct (xrun_split _ _ _ _ _ X) as (b0 & X0 & _).
  assert (R : RRun (std dz) cz dz (told head8r) b0) by (refine (proj1 (run_register _ _ _ _ _ X0 _)); vm_compute; reflexivity). split; [eauto|]. split; [apply edge_old; unfold told; rewrite enrich_conn; exact E|].
  split; [exact (proj2 (exact22 _ _ _ (solid_std dz) _ _ R) N)|]. assert (P : Pending (std dz) cz dz (told head8r)); [|split; [exact P|intros S; exact (proj2 (proj2 (state_apart (std dz) cz dz _)) (conj P S))]].
  split; [exact N|]. unfold told. rewrite enrich_conn. exists g8. split.
  - exists true, false, 0, true, false. split; [vm_compute; now left|]. split; [vm_compute; now left|]. split; apply Nat.ltb_lt; vm_compute; reflexivity.
  - intros [L|[S _]]; [apply Nat.leb_le in L; vm_compute in L; discriminate L|]. vm_compute in S. repeat (destruct S as [S|S]; [discriminate S|]). exact S.
Qed.

(** ** A content cut short *)
Lemma stops_cut v y r : hello = v ++ y -> y <> [] -> Is_cut by_request (stops v r) g5.
Proof.
  intros E Ny. assert (W : wrote_ (stops v r) = len v) by (unfold wrote_, outs, stops; cbn; now rewrite app_nil_r). exists (mkQinst 0 qa ga 0). split; [reflexivity|].
  unfold put_of. rewrite W. change (ri_at g5) with 0. rewrite Nat.sub_0_r. change (ri_text g5) with hello. rewrite E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. apply (part_not _ _ y hello_r CKeep); [|exact Ny]. rewrite <- E. exact hello_text.
Qed.
Lemma stops_both rl cc sc v y r e : hello = v ++ y -> v <> [] -> y <> [] -> conn e = stops v r -> Judged rl cc sc e /\ Viol rl cc sc e.
Proof.
  intros E Nv Ny Ce. assert (W : wrote_ (stops v r) = len v) by (unfold wrote_, outs, stops; cbn; now rewrite app_nil_r).
  assert (L : 0 < len v < stop g5). { change (stop g5) with (len hello). rewrite E, length_app. destruct v; [now destruct Nv|]. destruct y; [now destruct Ny|]. cbn. lia. }
  split; [apply edge_old; rewrite Ce; exact (proj2 (proj2 (stops_edge v r)) L)|]. apply deed_viol. rewrite Ce. left. apply (DM_cut _ false 0 (len v) (len v)); [|apply (read_there rl cc sc _ 0 0 (len v) true false); [now left|lia]|lia].
  rewrite <- W. apply (F_cut _ _ _ g5 true false); [now left|exact g5_framed|cbn; tauto|rewrite W; exact L|exact (stops_cut _ _ _ E Ny)].
Qed.
Theorem trunc_state r cc sc : Told (told trunc) /\ forall e, conn e = trunc -> Judged r cc sc e /\ Viol r cc sc e.
Proof. split; [apply told_enrich; vm_compute; reflexivity|]. intros e. apply (stops_both _ _ _ some_t (B "lo") some_r); [vm_compute; reflexivity|vm_compute; discriminate|discriminate]. Qed.
Theorem chop_state r cc sc : Told (told chop) /\ forall e, conn e = chop -> Judged r cc sc e /\ Viol r cc sc e.
Proof. split; [apply told_enrich; vm_compute; reflexivity|]. intros e. apply (stops_both _ _ _ head5_t (B "hello") head5_r); [vm_compute; reflexivity|vm_compute; discriminate|discriminate]. Qed.

(** ** Incomplete, and ended elsewhere *)
(** The response is given up, and the client has not taken it for one. *)
Definition unread_cut : list xev := firstn 9 trunc.
Local Ltac plain5 := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|]]|].
Local Ltac yes5 := first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact hello_text | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Lemma unread_run : exists b, XRun cl2 origin2 unread_cut b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R. change unread_cut with [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [g5] false; XsWrite some_t; XsShut; XcArrive some_t; XcEnd EFin].
  step (XcStart 0 qa ga 0); [side|]. step (XcWrite ga); [side|]. step (XsArrive ga); [side|]. step (XsTake 0 (Took qa) 0 (len ga) Reading false); [side|].
  step (XsAnswer 0 [g5] false); [match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer c d k s _ hello_r hello _ _ _ _ _ _ _ _ _ _) end; yes5|].
  step (XsWrite some_t); [plain5; [|exact (fin_same _ _ _ _)|exists (B "lo"); vm_compute; reflexivity]; split; [exists (B "lo"); vm_compute; reflexivity|auto]|].
  step XsShut; [plain5; [discriminate|exact (fin_same _ _ _ _)|exact I]|].
  step (XcArrive some_t); [side|].
  step (XcEnd EFin); [plain5; [split; [reflexivity|discriminate]| |exact I]; intros _ _; split; [left; reflexivity|vm_compute; reflexivity]|].
  match goal with X : XRun _ _ _ ?b |- _ => exists b; exact X end.
Qed.
Theorem cut_unread : (exists b, XRun cl2 origin2 unread_cut b) /\ Is_cut by_request unread_cut g5 /\ In XsShut unread_cut /\ Told (told unread_cut) /\ forall r cc sc, Safe r cc sc (told unread_cut).
Proof.
  assert (X : exists b, XRun cl2 origin2 unread_cut b) by exact unread_run. split; [exact X|]. split; [exists (mkQinst 0 qa ga 0); split; [reflexivity|]|].
  { change (~ Whole_for (req_method qa) (put_of trunc g5)). intros V. destruct (stops_cut some_t (B "lo") some_r ltac:(vm_compute; reflexivity) ltac:(discriminate)) as (y & Y & N). injection Y as <-. exact (N V). }
  split; [vm_compute; tauto|]. assert (T : there (in_turn unread_cut) unread_cut = true) by (vm_compute; reflexivity). split; [exact (told_enrich _ _ T)|]. intros r cc sc. apply same_state; [unfold told; rewrite enrich_conn; vm_compute; reflexivity|].
  apply owned_fine; [vm_compute; reflexivity|]. apply calm_bound; [vm_compute; reflexivity|]. destruct X as (b & X). refine (proj2 (fine_none_ _ _ _ _ X _)). vm_compute. reflexivity.
Qed.
(** Every response is written to its end, and still there is a desync. *)
Theorem whole_wrong : (exists c d b, RRun (std d) c d (told head8) b) /\ (forall g, In g (gens head8) -> stop g <= wrote_ head8) /\ forall r cc sc, Viol r cc sc (told head8).
Proof.
  split; [exact (Forall_inv (proj1 ten_run))|]. split; [intros g I; vm_compute in I; destruct I as [<-|[]]; apply Nat.leb_le; vm_compute; reflexivity|].
  intros r cc sc. apply (heads_both r cc sc head8 (or_introl eq_refl)). apply enrich_conn.
Qed.

(** ** A YES of SD 2.1 *)
Theorem s21_kept c d rt b : RRun (std d) c d rt b -> HSDInterp.ZRule HSDInterp.ZNone (conn rt) -> H1 (conn rt) -> TRMade1.Made_in_turn rt -> TRMade1.Used_as_filed rt ->
  ~ Viol (std d) c d rt /\ (In XsShut (conn rt) -> Safe (std d) c d rt).
Proof.
  intros R Z H M U. pose proof (HSDSd21.s21_safe c d rt b R Z H M U) as N. split; [exact (proj1 (safe22 _ _ _ (solid_std d) _ _ R N))|]. intros S. apply (old_safe _ _ _ (solid_std d) _ _ R N). auto.
Qed.
