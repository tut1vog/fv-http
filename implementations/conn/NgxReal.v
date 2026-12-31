(** * DELTA-IV (B3): nginx + nginx in the terms of SD 2.1, from its own facts

    [ConnReal.side_from] asks an implementation for three things of its own
    records.  Here they are read from [BodyFacts.jsays], the facts of a state
    in which DELTA-II-C and the safety proof of IV-XV are written:
    - [nx_takes]: the proxy got the octet in a response that it takes for its
      request [n];
    - [nx_for]: the origin put the octet in a response that it gave when it
      was at request [n], and that request the proxy put from octet [q] on;
    - [nx_none]: it gave the response at something that the proxy never put.

    - [nginx_duties]: the two models have all the duties of [ConnDuty.Duties];
    - [nginx_real] (B3-07): these, with the messages that the state shows,
      are the side of SD 2.1 of a history of [crun], in both directions;
      and it has no desync.  So [s_for] is where the octet really came from;
    - [nginx_source]: of an octet that is used: the response it is of, and
      the request of the same number that this is a response to;
    - [old_got], [old_put] (B3-08): each message of that vocabulary that one of
      the two put or got whole on the connection is one of this side.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxContent NgxBodies NgxEnds.
From IVLife Require BodyCount.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd BodyAgree.
From IVPair Require PairPlace.
From IVConn Require HandLen.
From FvHttp Require Import TRCommon TRDesync.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnBook ConnUnits.
From IVConn Require Import NgxHeads.
From DMJoint Require BodyFacts BodySide.
From IVConn Require Import NgxView.
From DMCommon Require Import Compose.
From IVConn Require Import NgxFront.
From DMCommon Require Import Compose.
From IVConn Require Import NgxOwn.
From DMCommon Require Import Compose.
From FvHttp Require TRDesync TRRelay TRLinkReal.
From DMAttr Require Import ConnRun ConnSide ConnSafe ConnReal ConnDuty.
From IVConn Require Import NgxBook.
From DMCommon Require Import Compose.
From DMCommon Require CommFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module CF := DMCommon.CommFacts.
Module FC := DMCommon.Facts.
Local Abbreviation asking := (CF.Line (FC.Up 0) CF.ToServer).
Local Abbreviation answering := (CF.Line (FC.Up 0) CF.ToClient).

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation jsays := (BF.jsays cd1 cd2 hostv).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).

(** ** From the facts of the state *)
Definition nx_takes (j : Jt) (_ : unit) (m n : nat) : Prop := exists i a z gr fin, jsays j (CF.Got answering i a z gr fin) /\ jsays j (CF.Paired (FC.Up 0) i n) /\ a <= m < z.
Definition nx_for (j : Jt) (_ : unit) (m : nat) (q : bool * nat) : Prop := fst q = true /\ exists i a z gr fin n z' gr' fin',
  jsays j (CF.Put answering i a z gr fin) /\ a <= m < z /\ jsays j (CF.Answer (FC.Up 0) i n) /\ jsays j (CF.Put asking n (snd q) z' gr' fin').
Definition nx_none (j : Jt) (_ : unit) (m : nat) : Prop := exists i a z gr fin, jsays j (CF.Put answering i a z gr fin) /\ a <= m < z /\
  forall n, jsays j (CF.Answer (FC.Up 0) i n) -> forall q z' gr' fin', ~ jsays j (CF.Put asking n q z' gr' fin').

(** ** What these are *)
Lemma says_put (j : Jt) i a z gr fin : Dom j -> (jsays j (CF.Put answering i a z gr fin) <-> exists e, nth_error (D.s_resp (jo_or j)) i = Some e /\ a = upto (D.s_resp (jo_or j)) i /\ z = upto (D.s_resp (jo_or j)) (S i) /\ gr = CF.Complete /\ fin = true).
Proof.
  intros Do. unfold BF.jsays. cbn [BF.says BF.put]. unfold BF.resp_at. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:E; cbn [option_map]; [|split; [discriminate|intros (e & H & _); discriminate H]].
  destruct (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do E) as (_ & F & W & _). rewrite F, W. split; [intros [= <- <- <- <-]; exists e; auto|intros (e' & _ & -> & -> & -> & ->); reflexivity].
Qed.
Lemma says_answer (j : Jt) i n : Dom j -> (jsays j (CF.Answer (FC.Up 0) i n) <-> n = i /\ i < len (D.s_resp (jo_or j))).
Proof.
  intros Do. unfold BF.jsays. cbn [BF.says BF.gave_for]. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:E; cbn [option_map].
  - destruct (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do E) as (N & _). rewrite N. assert (i < len (D.s_resp (jo_or j))) by (apply nth_error_Some; congruence). split; [intros [= <-]; auto|intros (-> & _); reflexivity].
  - apply nth_error_None in E. split; [discriminate|lia].
Qed.
Lemma says_asked (j : Jt) n q z gr fin : jsays j (CF.Put asking n q z gr fin) <-> exists a, nth_error (asked (jo_px j)) n = Some a /\ q = X.a_beg a /\ z = X.a_beg a + len (X.a_text a) /\ gr = CF.Complete /\ fin = true.
Proof.
  unfold BF.jsays. cbn [BF.says BF.put]. unfold BF.on_conn, asked. destruct (X.p_cs (jo_px j)) as [|u cs]; cbn [nth_error]; [split; [discriminate|intros (a & H & _); destruct n; discriminate H]|]. unfold BF.att_at. destruct (nth_error (X.u_att u) n) as [a|]; cbn [option_map]; [|split; [discriminate|intros (a & H & _); discriminate H]].
  split; [intros [= <- <- <- <-]; exists a; auto|intros (a' & [= <-] & -> & -> & -> & ->); reflexivity].
Qed.
(** A response that the proxy has begun. *)
Lemma says_got (j : Jt) i a z gr fin n : Dom j -> jsays j (CF.Got answering i a z gr fin) -> jsays j (CF.Paired (FC.Up 0) i n) ->
  n = i /\ i < len (D.s_resp (jo_or j)) /\ a = upto (D.s_resp (jo_or j)) i /\ z <= upto (D.s_resp (jo_or j)) (S i) /\ (gr = CF.Complete -> z = upto (D.s_resp (jo_or j)) (S i)) /\ exists u cs, X.p_cs (jo_px j) = u :: cs /\ z <= X.u_used u.
Proof.
  intros Do G P. destruct (BF.got_is_put_resp _ _ _ _ _ Ct1 Ct2 Nh Ex j i a z gr fin Do G) as (z' & Pz & _ & L2 & L3 & L4). pose proof (proj1 (says_put j i a z' CF.Complete fin Do) Pz) as (e & Ee & -> & -> & _ & _).
  unfold BF.jsays in P. cbn [BF.says BF.took_for] in P. cbn [BF.used] in L3. unfold BF.on_conn in *. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [discriminate P|]. cbn [nth_error] in P, L3. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate P]. injection P as <-.
  destruct (proj2 (body_response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) i r) as (e' & _ & [_ (F & _) _ _ _]); [unfold answered; rewrite Ec; exact Er|]. split; [exact F|]. split; [apply nth_error_Some; congruence|]. repeat split; auto. exists u, cs. auto.
Qed.
(** Each octet that was used is of a response that is on record. *)
Lemma used_there (j : Jt) u cs m : Dom j -> X.p_cs (jo_px j) = u :: cs -> m < X.u_used u -> exists i r e, nth_error (X.u_rd u) i = Some r /\ nth_error (D.s_resp (jo_or j)) i = Some e /\ upto (D.s_resp (jo_or j)) i <= m < upto (D.s_resp (jo_or j)) (S i).
Proof.
  intros Do Ec L. pose proof (got_front _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as G. destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & S2 & S3 & _). rewrite resp_len in S3.
  assert (Lm : m < total (lens (jo_or j))) by lia. destruct (total_find _ _ Lm) as (i & z & E & R). unfold lens in E. rewrite nth_error_map in E. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|discriminate E]. injection E as <-. rewrite <- upto_total in R. rewrite <- (upto_next _ _ _ Ee) in R.
  destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [exists i, r, e; auto|]. exfalso. apply nth_error_None in Er.
  assert (Us : X.u_used u <= upto (D.s_resp (jo_or j)) (len (X.u_rd u))).
  { apply (f_equal (@List.length _)) in G. rewrite length_firstn, kinds_len, Nat.min_l in G by lia. rewrite <- G. unfold used_k. rewrite upto_total. assert (Rk : forall r, len (rd_k (X.u_used u) r) = match X.r_end r with Some e => e | None => X.u_used u end - X.r_beg r) by (intros r; unfold rd_k; destruct (X.r_end r), (X.r_fin r); rewrite ?msg_k_len, ?repeat_length; reflexivity).
    assert (Al : forall i r, nth_error (X.u_rd u) i = Some r -> len (rd_k (X.u_used u) r) <= upto (D.s_resp (jo_or j)) (S i) - upto (D.s_resp (jo_or j)) i).
    { intros i0 r0 E0. rewrite Rk. destruct (says_got j i0 (X.r_beg r0) (match X.r_end r0 with Some e => e | None => X.u_used u end) (match X.r_end r0 with Some _ => CF.Complete | None => if X.u_open u then CF.SoFar else CF.GivenUp end) (X.r_fin r0) (X.r_for r0) Do) as (_ & _ & -> & Q & _); [| |lia].
      - unfold BF.jsays. cbn [BF.says BF.got]. unfold BF.on_conn. rewrite Ec. cbn [nth_error]. unfold BF.rd_at. rewrite E0. reflexivity.
      - unfold BF.jsays. cbn [BF.says BF.took_for]. unfold BF.on_conn. rewrite Ec. cbn [nth_error]. rewrite E0. reflexivity. }
    clear - Al. rewrite <- upto_total. set (E := D.s_resp (jo_or j)) in *. set (k := X.u_used u) in *. clearbody k. revert Al. generalize (X.u_rd u). intros l. induction l as [|r l IH] using rev_ind; intros Al; [cbn; lia|]. rewrite flat_map_app, length_app, length_app. cbn [flat_map]. rewrite app_nil_r.
    pose proof (Al (len l) r) as Ar. rewrite nth_error_app2, Nat.sub_diag in Ar by lia. specialize (Ar eq_refl). cbn [len]. rewrite Nat.add_1_r. specialize (IH (fun i r' E' => Al i r' ltac:(rewrite nth_error_app1; [exact E'|apply nth_error_Some; congruence]))).
    assert (Mo : upto E (len l) <= upto E (S (len l))) by (destruct (nth_error E (len l)) as [e|] eqn:Q; [rewrite (upto_next _ _ _ Q); lia|apply nth_error_None in Q; unfold upto; rewrite !firstn_all2 by lia; lia]). lia. }
  assert (Mo : upto (D.s_resp (jo_or j)) (len (X.u_rd u)) <= upto (D.s_resp (jo_or j)) i) by (rewrite !upto_total; apply total_mono; exact Er). lia.
Qed.
Lemma takes_is (j : Jt) g : Dom j -> shown cd1 cd2 hostv j g -> forall m n, nx_takes j tt m n <-> used_at g tt m n.
Proof.
  intros Do V m n. unfold used_at. rewrite (vw_got _ _ _ _ V). unfold got_of. split.
  - intros (i & a & z & gr & fin & G & P & A). destruct (says_got j i a z gr fin n Do G P) as (-> & Li & -> & L & _ & u & cs & Ec & Us). rewrite Ec. rewrite (got_front _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec).
    destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & S2 & S3 & _). rewrite resp_len in S3. rewrite length_firstn, kinds_len, firstn_firstn. split; [lia|]. rewrite (Nat.min_l m) by lia. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
    rewrite (upto_next _ _ _ Ee) in L. replace m with (upto (D.s_resp (jo_or j)) i + (m - upto (D.s_resp (jo_or j)) i)) by lia. rewrite upto_total at 1. symmetry. eapply kinds_at; [exact (lens_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do)|exact (lens_at _ _ _ Ee)|lia].
  - intros (L & ->). destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [cbn in L; lia|]. rewrite (got_front _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) in *. rewrite length_firstn in L. destruct (used_there j u cs m Do Ec ltac:(lia)) as (i & r & e & Er & Ee & A).
    exists i, (X.r_beg r), (match X.r_end r with Some e => e | None => X.u_used u end), (match X.r_end r with Some _ => CF.Complete | None => if X.u_open u then CF.SoFar else CF.GivenUp end), (X.r_fin r).
    assert (G : jsays j (CF.Got answering i (X.r_beg r) (match X.r_end r with Some e => e | None => X.u_used u end) (match X.r_end r with Some _ => CF.Complete | None => if X.u_open u then CF.SoFar else CF.GivenUp end) (X.r_fin r))) by (unfold BF.jsays; cbn [BF.says BF.got]; unfold BF.on_conn; rewrite Ec; cbn [nth_error]; unfold BF.rd_at; rewrite Er; reflexivity).
    assert (P : jsays j (CF.Paired (FC.Up 0) i (X.r_for r))) by (unfold BF.jsays; cbn [BF.says BF.took_for]; unfold BF.on_conn; rewrite Ec; cbn [nth_error]; rewrite Er; reflexivity).
    destruct (says_got j i _ _ _ _ _ Do G P) as (F & _ & Bg & _ & Cm & _). split; [exact G|]. rewrite firstn_firstn, Nat.min_l by lia. assert (Q : fins (firstn m (kinds (lens (jo_or j)))) = i).
    { rewrite (upto_next _ _ _ Ee) in A. replace m with (upto (D.s_resp (jo_or j)) i + (m - upto (D.s_resp (jo_or j)) i)) by lia. rewrite upto_total at 1. eapply kinds_at; [exact (lens_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do)|exact (lens_at _ _ _ Ee)|lia]. }
    rewrite Q. split; [now rewrite F in P|]. rewrite Bg. destruct (X.r_end r) as [e0|]; [rewrite (Cm eq_refl); exact A|lia].
Qed.
(** The first octet of a request that the origin gave a response to. *)
Lemma begins_at (j : Jt) g i a : Dom j -> shown cd1 cd2 hostv j g -> i < len (D.s_resp (jo_or j)) -> nth_error (asked (jo_px j)) i = Some a -> begins g i (X.a_beg a).
Proof.
  intros Do V Li Ea. destruct (asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i a Ea) as (_ & Bg). pose proof (body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i a Ea) as Bl. pose proof (msgs_pos _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) as Po. pose proof (put_len _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) as Pl.
  assert (La : X.a_beg a < len (put_of (jo_px j))).
  { destruct (vw_begun _ _ _ _ V i Li) as (x & Ix & Nx). destruct (vw_front _ _ _ _ V) as (k & F). assert (I : In x (put_of (jo_px j))) by (rewrite <- (vw_put _ _ _ _ V), <- (firstn_skipn k); apply in_or_app; left; rewrite <- F; exact Ix).
    apply In_nth_error in I as (q & N). assert (Lq : q < len (put_of (jo_px j))) by (apply nth_error_Some; congruence). unfold put_of in N. rewrite nth_error_firstn in N. destruct (Nat.ltb_spec q (len (X.up_gives (jo_px j)))); [|discriminate N]. pose proof (piece_where _ _ _ _ N) as W. rewrite Nx, Nat.sub_0_r, <- Bg in W. lia. }
  rewrite <- (vw_put _ _ _ _ V) in *. apply begins_place; [exact (gd_put _ (view_good _ _ _ _ _ Ct1 Ct2 Nh Ex j g Do V))|exact La| |].
  - rewrite (vw_put _ _ _ _ V). unfold put_of, lasts. rewrite <- firstn_map. fold (lasts (pieces 0 (put_msgs (jo_px j)))). rewrite cuts_pieces. apply opens_first; [lia|]. rewrite Bg, <- firstn_map. apply cuts_open; [exact Po|]. rewrite length_map. unfold put_msgs, msgs_of. rewrite length_map. apply Nat.lt_le_incl, nth_error_Some. congruence.
  - rewrite (vw_put _ _ _ _ V). unfold put_of. eexists. rewrite nth_error_firstn. destruct (Nat.ltb_spec (X.a_beg a) (len (X.up_gives (jo_px j)))); [|lia]. rewrite Bg, <- (Nat.add_0_r (total _)). split; [apply piece_nth; [exact (msgs_at _ _ _ _ Ea)|lia]|reflexivity].
Qed.
Lemma item_of (j : Jt) g i e m : Dom j -> shown cd1 cd2 hostv j g -> nth_error (D.s_resp (jo_or j)) i = Some e -> upto (D.s_resp (jo_or j)) i <= m < upto (D.s_resp (jo_or j)) (S i) -> exists it, nth_error (n_emit g) m = Some it /\ i_cause it = Some i.
Proof.
  intros Do V Ee A. rewrite (upto_next _ _ _ Ee) in A. rewrite (vw_emit _ _ _ _ V), (made_is _ _ _ _ _ Ct1 Ct2 Nh Ex j Do). destruct (item_nth (lens (jo_or j)) 0 i _ (m - upto (D.s_resp (jo_or j)) i) (lens_at _ _ _ Ee) ltac:(lia)) as (kd & N). rewrite <- upto_total in N. replace (upto (D.s_resp (jo_or j)) i + (m - upto (D.s_resp (jo_or j)) i)) with m in N by lia. eexists. split; [exact N|reflexivity].
Qed.
Lemma for_is (j : Jt) g : Dom j -> shown cd1 cd2 hostv j g -> forall m q, nx_for j tt m q <-> made_at g tt m q.
Proof.
  intros Do V m [b q]. unfold nx_for, made_at. cbn [fst snd]. split; intros (-> & H); (split; [reflexivity|]).
  - destruct H as (i & a & z & gr & fin & n & z' & gr' & fin' & P & A & An & As). apply (says_put j i a z gr fin Do) in P as (e & Ee & -> & -> & _). apply (says_answer j i n Do) in An as (-> & Li). apply says_asked in As as (x & Ex0 & -> & _).
    destruct (item_of j g i e m Do V Ee A) as (it & N & C). exists it, i. split; [exact N|]. split; [exact C|]. exact (begins_at j g i x Do V Li Ex0).
  - destruct H as (it & n & N & C & Bn). assert (Lm : m < total (lens (jo_or j))) by (rewrite <- (items_len (lens (jo_or j)) 0), <- (made_is _ _ _ _ _ Ct1 Ct2 Nh Ex j Do), <- (vw_emit _ _ _ _ V); apply nth_error_Some; congruence).
    destruct (total_find _ _ Lm) as (i & z & E & R). unfold lens in E. rewrite nth_error_map in E. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|discriminate E]. injection E as <-. rewrite <- upto_total in R. rewrite <- (upto_next _ _ _ Ee) in R.
    destruct (item_of j g i e m Do V Ee R) as (it' & N' & C'). rewrite N in N'. injection N' as <-. rewrite C in C'. injection C' as ->. assert (Li : i < len (D.s_resp (jo_or j))) by (apply nth_error_Some; congruence).
    destruct (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do Ee) as (_ & _ & _ & x & _ & _ & Ax & _). pose proof (begins_at j g i x Do V Li Ax) as Bx. destruct Bn as (A1 & N1), Bx as (A2 & N2). assert (q = X.a_beg x) as -> by (apply (number_one _ _ _ A1 A2); congruence).
    exists i, (upto (D.s_resp (jo_or j)) i), (upto (D.s_resp (jo_or j)) (S i)), CF.Complete, true, i, (X.a_beg x + len (X.a_text x)), CF.Complete, true. split; [apply (says_put j _ _ _ _ _ Do); eauto 6|]. split; [exact R|]. split; [apply (says_answer j _ _ Do); auto|apply says_asked; eauto 6].
Qed.
Lemma none_is (j : Jt) : Dom j -> forall m, ~ nx_none j tt m.
Proof.
  intros Do m (i & a & z & gr & fin & P & _ & N). apply (says_put j i a z gr fin Do) in P as (e & Ee & _). destruct (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do Ee) as (_ & _ & _ & x & _ & _ & Ax & _).
  apply (N i) with (X.a_beg x) (X.a_beg x + len (X.a_text x)) CF.Complete true; [apply (says_answer j _ _ Do); split; [reflexivity|apply nth_error_Some; congruence]|apply says_asked; eauto 6].
Qed.

(** ** B3-07 *)
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Shown := (shown cd1 cd2 hostv).
(** The two models have all the duties of [ConnDuty]. *)
Theorem nginx_duties : Duties Jt Dom Step Shown nx_takes nx_for nx_none.
Proof.
  constructor.
  - intros j j' g Do V St Do'. exact (step_view _ _ _ _ _ Ct1 Ct2 Nh Ex j j' g Do V St Do').
  - intros j g Do V. destruct (nginx_same _ _ _ _ _ Ct1 Ct2 Nh Ex j g Do V) as (m & k & A & Bk). exact (same_cuts g m k A Bk).
  - exact takes_is.
  - exact for_is.
  - exact none_is.
Qed.
(** For each state: the side that its own facts give is the side of a history
    of [crun], and there is no desync on it. *)
Definition nginx_side : Jt -> snap -> TRRelay.side bool unit := impl_side Jt nx_takes nx_for nx_none.
Theorem nginx_real (j : Jt) : Dom j -> exists t g, crun turned made_once t /\ shows t g /\ Shown j g /\ TRLinkReal.Same_side (nginx_side j g) (conn_side (px t) (sc t)) /\ ~ TRRelay.Desync_on (nginx_side j g).
Proof. intros Do. exact (impl_conn _ _ _ _ _ _ _ nginx_duties j (dom_runs _ _ _ _ _ j Do)). Qed.
(** Of an octet that is used for request [n]: the response that it is of, and
    that this is one to what the proxy sent as request [n]. *)
Theorem nginx_source (j : Jt) m n : Dom j -> nx_takes j tt m n -> exists e a q r, nth_error (D.s_resp (jo_or j)) n = Some e /\ upto (D.s_resp (jo_or j)) n <= m < upto (D.s_resp (jo_or j)) (S n) /\ D.e_no e = n /\
  nth_error (asked (jo_px j)) n = Some a /\ MadeOf hostv (jo_px j) a q /\ O.resp_ok r /\ D.e_text e = O.resp_text (req_method q) r /\ nx_for j tt m (true, X.a_beg a).
Proof.
  intros Do (i & b & z & gr & fin & G & P & A). destruct (says_got j i b z gr fin n Do G P) as (-> & Li & -> & L & _). destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
  destruct (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do Ee) as (E1 & _ & _ & a & q & r & Ea & Mq & Ok & _ & Tx). exists e, a, q, r. split; [reflexivity|]. split; [lia|]. do 5 (split; [assumption|]). split; [reflexivity|].
  exists i, (upto (D.s_resp (jo_or j)) i), (upto (D.s_resp (jo_or j)) (S i)), CF.Complete, true, i, (X.a_beg a + len (X.a_text a)), CF.Complete, true. split; [apply (says_put j _ _ _ _ _ Do); eauto 6|]. split; [lia|]. split; [apply (says_answer j _ _ Do); auto|apply says_asked; eauto 6].
Qed.

(** ** B3-08: the messages of the older vocabulary *)
Lemma asked_block (j : Jt) n a k m : Dom j -> nth_error (asked (jo_px j)) n = Some a -> 0 < k <= len (X.a_text a) -> X.a_beg a + k <= m -> let w := firstn m (lasts (pieces 0 (put_msgs (jo_px j)))) in
  block w (X.a_beg a) (X.a_beg a + k) /\ nth_error w (pred (X.a_beg a + k)) = Some (k =? len (X.a_text a)).
Proof.
  intros Do Ea K M. cbv zeta. rewrite cuts_pieces. destruct (asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do n a Ea) as (_ & Bg). rewrite Bg in *. rewrite <- firstn_map in *. apply cuts_block; [exact (msgs_pos _ _ _ _ _ Ct1 Ct2 Nh Ex j Do)| |exact K|exact M].
  unfold put_msgs. rewrite msgs_snd, nth_error_map, Ea. reflexivity.
Qed.
Lemma resp_block (j : Jt) i e k m : Dom j -> nth_error (D.s_resp (jo_or j)) i = Some e -> 0 < k <= len (D.e_text e) -> upto (D.s_resp (jo_or j)) i + k <= m -> let w := firstn m (finals (kinds (lens (jo_or j)))) in
  block w (upto (D.s_resp (jo_or j)) i) (upto (D.s_resp (jo_or j)) i + k) /\ nth_error w (pred (upto (D.s_resp (jo_or j)) i + k)) = Some (k =? len (D.e_text e)).
Proof. intros Do Ee K M. cbv zeta. rewrite cuts_kinds, upto_total in *. exact (cuts_block _ _ _ _ _ (lens_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) (lens_at _ _ _ Ee) K M). Qed.
Definition way_of (l : CF.line) : bool := match CF.ln_way l with CF.ToServer => true | CF.ToClient => false end.
(** What one of the two got whole, on the connection between them. *)
Theorem old_got (j : Jt) g l i a z fin : Dom j -> shown cd1 cd2 hostv j g -> l = asking \/ l = answering -> jsays j (CF.Got l i a z CF.Complete fin) -> TRRelay.s_deeds (nginx_side j g) (TRDesync.Got (way_of l) a z true).
Proof.
  intros Do V [-> | ->] G; unfold nginx_side, impl_side, own_side, way_of; cbn [TRRelay.s_deeds CF.ln_way]; apply CD_got; cbn [read]; unfold read_marks, used_marks; rewrite ?of_takes, ?of_gots.
  - unfold BF.jsays in G. cbn [BF.says BF.got] in G. unfold BF.req_at in G. destruct (nth_error (D.s_lives (jo_or j)) i) as [l|] eqn:El; [|destruct (i =? _); [|discriminate G]; destruct (half (jo_or j)) as [[b e]|]; discriminate G]. injection G as <- <- <-.
    destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh j Do) i l El) as (x & Ax & [Sb Se _ _]). rewrite (BF.life_whole _ _ (origin_whole _ _ (proj2 (body_roles _ _ _ _ _ j (proj1 Do))) l (nth_error_In _ _ El))). rewrite Sb, Se.
    pose proof (body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i x Ax) as Bl. destruct (asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i x Ax) as (_ & Bg).
    assert (Tk : exists k, n_take g = firstn k (pieces 0 (put_msgs (jo_px j))) /\ X.a_beg x + len (X.a_text x) <= k).
    { assert (Li : i < len (D.s_lives (jo_or j))) by (apply nth_error_Some; congruence). assert (Le : X.a_beg x + len (X.a_text x) <= len (own cd2 (jo_or j))).
      { unfold own. rewrite length_app, (lives_len _ _ _ _ _ Ct1 Ct2 Nh Ex j Do), Bg, <- !firstn_map. rewrite <- (total_next _ i (len (X.a_text x))) by (unfold put_msgs; rewrite msgs_snd, nth_error_map, Ax; reflexivity). pose proof (total_mono (map snd (put_msgs (jo_px j))) (S i) (len (D.s_lives (jo_or j))) Li). lia. }
      destruct (vw_front _ _ _ _ V) as (k & F). rewrite (vw_put _ _ _ _ V) in F. unfold put_of in F. rewrite firstn_firstn in F. exists (min k (len (X.up_gives (jo_px j)))). split; [exact F|].
      assert (Ln : len (own cd2 (jo_or j)) <= len (n_take g)) by (destruct (vw_take _ _ _ _ V) as [(_ & ->)|(_ & ->)]; [lia|rewrite length_app; lia]). rewrite F, length_firstn in Ln. lia. }
    destruct Tk as (k & Tk & Lk). destruct (asked_block j i x (len (X.a_text x)) k Do Ax ltac:(lia) Lk) as (Bk & Nk). rewrite Tk. unfold lasts at 1. rewrite <- firstn_map. fold (lasts (pieces 0 (put_msgs (jo_px j)))). rewrite Nat.eqb_refl in Nk.
    destruct (X.a_beg x + len (X.a_text x)) as [|y] eqn:Ey; [lia|]. exact (LG_all _ _ _ _ _ Bk Nk).
  - assert (exists n, jsays j (CF.Paired (FC.Up 0) i n)) as (n & P).
    { unfold BF.jsays in *. cbn [BF.says BF.got BF.took_for] in *. unfold BF.on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|]; [|discriminate G]. unfold BF.rd_at in G. destruct (nth_error (X.u_rd u) i) as [r|]; [|discriminate G]. eexists. reflexivity. }
    destruct (says_got j i a z CF.Complete fin n Do G P) as (_ & Li & -> & _ & Cm & u & cs & Ec & Us). rewrite (Cm eq_refl) in *. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
    pose proof (gave_some _ _ _ _ (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do Ee)) as Ps. rewrite (upto_next _ _ _ Ee) in *. rewrite (vw_got _ _ _ _ V). unfold got_of. rewrite Ec, (got_front _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec). unfold finals. rewrite <- firstn_map. fold (finals (kinds (lens (jo_or j)))).
    destruct (resp_block j i e (len (D.e_text e)) (X.u_used u) Do Ee ltac:(lia) Us) as (Bk & Nk). rewrite Nat.eqb_refl in Nk. destruct (upto (D.s_resp (jo_or j)) i + len (D.e_text e)) as [|y] eqn:Ey; [lia|]. exact (LG_all _ _ _ _ _ Bk Nk).
Qed.
(** What one of the two put, and wrote to its end. *)
Theorem old_put (j : Jt) g l i a z fin : Dom j -> shown cd1 cd2 hostv j g -> l = asking \/ l = answering -> jsays j (CF.Put l i a z CF.Complete fin) -> jsays j (CF.Written l z) -> TRRelay.s_deeds (nginx_side j g) (TRDesync.Put (way_of l) a z TRDesync.Over).
Proof.
  intros Do V [-> | ->] P W; unfold nginx_side, impl_side, own_side, way_of; cbn [TRRelay.s_deeds CF.ln_way]; apply CD_put; cbn [wrote]; unfold put_marks, made_marks; rewrite ?of_puts, ?of_emits.
  - apply says_asked in P as (x & Ax & -> & -> & _). pose proof (body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i x Ax) as Bl.
    assert (Lw : X.a_beg x + len (X.a_text x) <= len (X.up_gives (jo_px j))) by (unfold BF.jsays in W; cbn [BF.says BF.wrote] in W; unfold BF.on_conn in W; unfold X.up_gives; destruct (X.p_cs (jo_px j)); exact W).
    destruct (asked_block j i x (len (X.a_text x)) _ Do Ax ltac:(lia) Lw) as (Bk & Nk). rewrite (vw_put _ _ _ _ V). unfold put_of, lasts. rewrite <- firstn_map. fold (lasts (pieces 0 (put_msgs (jo_px j)))). rewrite Nat.eqb_refl in Nk. destruct (X.a_beg x + len (X.a_text x)) as [|y] eqn:Ey; [lia|]. exact (LP_over _ _ _ _ _ Bk Nk).
  - apply (says_put j _ _ _ _ _ Do) in P as (e & Ee & -> & -> & _). pose proof (gave_some _ _ _ _ (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j i e Do Ee)) as Ps. rewrite (vw_emit _ _ _ _ V), (made_is _ _ _ _ _ Ct1 Ct2 Nh Ex j Do), items_kinds.
    destruct (resp_block j i e (len (D.e_text e)) (upto (D.s_resp (jo_or j)) i + len (D.e_text e) + len (kinds (lens (jo_or j)))) Do Ee ltac:(lia) ltac:(lia)) as (Bk & Nk). rewrite firstn_all2 in Bk, Nk by (unfold finals; rewrite length_map; lia). rewrite Nat.eqb_refl in Nk. rewrite (upto_next _ _ _ Ee).
    destruct (upto (D.s_resp (jo_or j)) i + len (D.e_text e)) as [|y] eqn:Ey; [lia|]. exact (LP_over _ _ _ _ _ Bk Nk).
Qed.
End PAIR.
