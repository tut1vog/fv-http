(** * SK-Q7-E4-A (file SKStayTwoEx): streams of HTTP/2 that are reset, and
      what the client has of them after (T155, T157, T159, T160)

    - [done_still]: the server sends all of its response before the request
      is complete, and then RST_STREAM with NO_ERROR (RFC 9113 §8.1).  The
      client has read the reset ([SKCut.broke2]) and has the whole response
      still: the verdict is [Complete];
    - [cut_still]: on the connection of [SKMendTwoEx] the pushed stream 2 is
      reset, and two other responses come after.  What the client has of
      stream 2 at the reset and at the end is the same beginning, and was
      made for the promised request ([SKStay.cut2_reset],
      [SKStay.grounded2_reset]);
    - [two_life]: the same connection, with one more use, of the end of the
      third response for the first request.  The whole is an execution and is
      not [SKTurn.Backed]; what the cache had put down before, and its answer,
      are good.

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFOrigin HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx.
From FvHttp Require Import TRGate TRTalk TRLink FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext HFH2Frames HFH2Fields HFH2Message HFH2Examples FSH3Push FSH3Entry QARead HFServerConn HFClientConn Cache HFCachePolicyUse.
From FvHttp Require Import SKPart SKPartRun SKPartLink SKCut SKCutLink SKTurn SKHistRun SKHistLink SKMendEx SKMendTwoEx SKStay SKLife SKLifeEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation base := HFH2Fields.base.
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation lift := SKH2Push23.lift.

(** ** All of it, and then a reset *)
Definition done_moves := hello_ ++ passes Client (HFXH2Ex.head_ 1 4 (HFXH2Ex.get_ ++ HFXH2Ex.auth (B "a"))) ++ passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 1 1 (B "pa")) ++ passes Server (HFXH2Ex.reset_ 1 0).
Definition done_c : list iev := Eval vm_compute in trace_ done_moves.
Lemma done_is : done_c = trace_ done_moves. Proof. vm_compute. reflexivity. Qed.
Theorem done_conf v r : PConf v r lims tops done_c.
Proof. rewrite done_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
Definition done_ : list rev2 := label (fun _ => 0) [] (firstn 20 done_c) ++ [RMake (Some 1)] ++ label (fun _ => 0) (firstn 20 done_c) (firstn 8 (skipn 20 done_c)) ++ use 24 45 1 ++ label (fun _ => 0) (firstn 28 done_c) (skipn 28 done_c).
Lemma done_wire : conn done_ = done_c. Proof. vm_compute. reflexivity. Qed.
Theorem done_formal v r ru cc sc : HConf v r lims tops (lift done_) /\ forall x y, lift done_ = x ++ y -> Trusted_of ru cc sc Http2 x.
Proof.
  pose proof (goes_pconf done_ _ v r ltac:(vm_compute; reflexivity) done_wire (done_conf v r)) as C. pose proof C as ((s & R) & _). pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (F : By_filing done_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source done_) by (apply ownb_ok; vm_compute; reflexivity).
  split; [exact Ch|]. apply (trusted23 _ _ _ _ _ Ch (lift_lane _ F)). apply serves_back. split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)].
Qed.
Definition rst_in (i : nat) (c : list iev) : bool := existsb (fun e => match e with IRead Client _ (Some (j, HFXH2Unit.Rst)) _ => j =? i | _ => false end) c.
Lemma rst_in_is i c : rst_in i c = true -> exists txt kp, In (IRead Client txt (Some (i, HFXH2Unit.Rst)) kp) c.
Proof.
  intros H. apply existsb_exists in H as (e & I & H). destruct e as [| | |w txt [[j y]|] kp| | | |]; try (destruct w); try discriminate H. destruct y; try discriminate H. apply Nat.eqb_eq in H as ->. eauto.
Qed.
Local Abbreviation ans_pa := (mkResp 200 [] (B "pa")).
Lemma whole_pa t : FSH2Msg.heard_on Client 1 (hconn (lift t)) = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk true (B "pa")] -> ans2 (lift t) (code2 (lane 1)) (B "GET") ans_pa.
Proof.
  intros H. exists 1, 200, (status_ (B "200")). split; [reflexivity|]. rewrite H. split; [|vm_compute; reflexivity].
  split; [exact (proj1 (ok_response []))|]. split; [lia|]. split; [reflexivity|]. exists [], false, [HFH2Frames.Chunk true (B "pa")]. split; [reflexivity|]. split; [constructor|]. split; [apply HFH2Message.LastData|]. split; [unfold HFH2Message.trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.
Definition done_front : list rev2 := firstn 50 done_.
Theorem done_still v r ru cc sc : HConf v r lims tops (lift done_) /\ Trusted_of ru cc sc Http2 (lift done_) /\ lift done_ = lift done_front ++ lift (skipn 50 done_) /\
  rst_in 1 (hconn (lift done_front)) = false /\ broke2 (lift done_) (code2 (lane 1)) /\
  Says (ans2 (lift done_front) (code2 (lane 1)) (B "GET")) (cut2 (lift done_front) (code2 (lane 1)) (B "GET")) (broke2 (lift done_front) (code2 (lane 1))) (Complete ans_pa) /\
  Says (ans2 (lift done_) (code2 (lane 1)) (B "GET")) (cut2 (lift done_) (code2 (lane 1)) (B "GET")) (broke2 (lift done_) (code2 (lane 1))) (Complete ans_pa).
Proof.
  destruct (done_formal v r ru cc sc) as (Ch & Tr). split; [exact Ch|]. split; [exact (Tr _ [] (eq_sym (app_nil_r _)))|]. split; [unfold lift; rewrite <- map_app; f_equal; symmetry; apply firstn_skipn|]. split; [vm_compute; reflexivity|]. split; [|split].
  - left. destruct (rst_in_is 1 (hconn (lift done_)) ltac:(vm_compute; reflexivity)) as (txt & kp & I). exists 1, txt, kp. split; [reflexivity|exact I].
  - apply Sy_all, whole_pa. vm_compute. reflexivity.
  - apply Sy_all, whole_pa. vm_compute. reflexivity.
Qed.

(** ** A beginning, a reset, and more on other streams *)
Section Ends.
Variables (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation ru := (QARead.std sc).
Local Abbreviation all2 := (fun _ : unit => Http2).
Local Abbreviation par2 := (fun _ : unit => parent2 (lift two_)).
Local Abbreviation Seen2 f := (Put_ cc sc FSH3Entry.base3 unit all2 (fun _ => []) f (fun _ => clk_m) par2).
Local Abbreviation c2 := (code2 (lane 2)).
Local Abbreviation ans_ab := (mkResp 200 v_begin (B "ab")).
(** The reset is read at event 41; the client uses what it has of the stream
    after that, up to event 71. *)
Definition at_rst : nat := 71.
Definition till : list rev2 := firstn at_rst two_.
Definition rest_ : list rev2 := skipn at_rst two_.
Lemma till_rest : lift two_ = lift till ++ lift rest_. Proof. unfold lift, till, rest_. now rewrite <- map_app, firstn_skipn. Qed.
Lemma till_cut : cut2 (lift till) c2 (B "GET") ans_ab.
Proof.
  exists 2, 200, f_begin, [], [HFH2Frames.Chunk false (B "ab")]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [constructor|]. split; [exact v_200|]. split; [lia|]. split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  constructor; [eexists; reflexivity|constructor].
Qed.
Theorem cut_still v r : HConf v r lims tops (lift two_) /\ lift two_ = lift till ++ lift rest_ /\ (exists txt kp, In (IRead Client txt (Some (2, HFXH2Unit.Rst)) kp) (hconn (lift till))) /\
  rst_in 2 (hconn (firstn 41 (lift two_))) = false /\ rst_in 2 (hconn (firstn 42 (lift two_))) = true /\ FSH2Msg.heard_on Client 1 (hconn (lift rest_)) <> [] /\ FSH2Msg.heard_on Client 3 (hconn (lift rest_)) <> [] /\
  cut2 (lift till) c2 (B "GET") ans_ab /\ cut2 (lift two_) c2 (B "GET") ans_ab /\
  SKCut.Grounded _ (reads2_cut ru cc sc) (lift till) c2 /\ SKCut.Grounded _ (reads2_cut ru cc sc) (lift two_) c2.
Proof.
  destruct (two_formal v r ru cc sc) as (Ch & Tr). destruct (rst_in_is 2 (hconn (lift till)) ltac:(vm_compute; reflexivity)) as (txt & kp & I). pose proof (proj2 Ch) as Pc. rewrite till_rest in Pc. split; [exact Ch|]. split; [exact till_rest|]. split; [eauto|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|]. split; [exact till_cut|]. split; [rewrite till_rest; exact (proj2 (cut2_reset _ _ _ _ _ _ _ _ _ Pc I _ _) till_cut)|].
  assert (G : SKCut.Grounded _ (reads2_cut ru cc sc) (lift till) c2); [|split; [exact G|rewrite till_rest; exact (grounded2_reset _ _ _ _ _ _ _ _ _ Pc I _ _ _ G)]].
  pose proof (Tr _ _ till_rest) as T. refine (taken_grounded _ _ (right2_cut ru cc sc) (lawful23s_of ru cc sc (solid_std sc) Http2) (lift till) (lift till) [] c2 _ Logic.I (proj1 (proj1 T)) (eq_sym (app_nil_r _)) _).
  - rewrite till_rest in Ch. exact (proj1 (hconf_front _ _ _ _ _ _ Ch)).
  - intros [] p O. change (SKCacheLink.octs2 (lift till) c2 tt p) in O. destruct O as (i & Q & O). apply code2_inj, lane_inj in Q as <-. exists (lane 2). split; [exact (booked_ok till 2 ltac:(vm_compute; reflexivity) p O)|reflexivity].
Qed.

(** ** The cache of [SKMendTwoEx], and a wrong use after *)
Definition wrong2 : list hev := lift (use 95 96 1).
Lemma wrong_run (v : endpoint -> FSH2Local.level) (r : endpoint -> reading_of) : exists s, HRun (lift two_ ++ wrong2) s.
Proof.
  assert (W : conn (two_ ++ use 95 96 1) = mend_c) by (vm_compute; reflexivity). pose proof (goes_pconf (two_ ++ use 95 96 1) _ v r ltac:(vm_compute; reflexivity) W (mend_conf v r)) as C.
  pose proof (proj1 (conf_back _ _ _ _ _ C)) as R. unfold lift in R. rewrite map_app in R. exact R.
Qed.
Local Abbreviation whole := (whole_ cc sc unit all2 (fun _ => lift two_) (fun _ => wrong2)).
Theorem two_life (v : endpoint -> FSH2Local.level) (r : endpoint -> reading_of) Sel strict obs : Mended cc sc FSH3Entry.base3 unit all2 (fun _ => []) (fun _ => lift two_) (fun _ => clk_m) par2 (2, 0) (tt, code2 (lane 2)) (tt, code2 (lane 3)) Sel strict obs /\
  Runs_ ru cc sc unit all2 whole /\ ~ Backed cc sc Http2 (whole tt) /\
  Seen2 whole (tt, code2 (lane 2)) (ex_begin (2, 0)) false /\ Seen2 whole (tt, code2 (lane 3)) (ex_rest (2, 0)) true /\
  exists z ez m s, In (z, ez) (exchanges (mend_group (2, 0) (tt, code2 (lane 2)) (tt, code2 (lane 3)) strict)) /\ m <= 17 /\ (11 <= x_sent ez -> 11 <= m) /\ mend_world m (ask_all (2, 0)) = Some s /\ sh_body s = B "abcd".
Proof.
  destruct (two_mended cc sc v r Sel strict obs) as (Ch & _ & M & Pr). split; [exact M|]. 
  assert (Ru : Runs_ ru cc sc unit all2 whole).
  { intros c. split; [exact (wrong_run v r)|exact Logic.I]. }
  split; [exact Ru|]. destruct (mended_life cc sc FSH3Entry.base3 unit all2 (fun _ => []) (fun _ => lift two_) (fun _ => wrong2) (fun _ => clk_m) par2 (2, 0) _ _ Sel strict obs (fun _ => True) M Ru (or_intror Pr)) as (P0 & P1 & b & _ & -> & z & ez & m & s1 & I & L & T & W).
  split; [|split; [exact P0|split; [exact P1|exists z, ez, m, s1; auto 6]]].
  intros ((Sa & _) & _). destruct (Ru tt) as [Rt Gt]. pose proof (lawful23s_of ru cc sc (solid_std sc) Http2) as La.
  refine (used_twice _ _ (whole tt) (HTake 95 (TReq 3)) (HTake 95 (TReq 1)) (code2 (TReq 3)) (code2 (TReq 1)) tt 95 right2 La Rt Gt _ _ _ _ _ Sa).
  - apply in_or_app. left. vm_compute. tauto.
  - exists (TReq 3). auto.
  - apply in_or_app. right. vm_compute. tauto.
  - exists (TReq 1). auto.
  - discriminate.
Qed.
End Ends.
