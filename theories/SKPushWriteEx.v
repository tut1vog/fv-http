(** * SK-Q7-E3-C2 (file SKPushWriteEx): a pushed response and a write (T140)

    What a cache can know of when a pushed response was made.

    Connection [false] (HTTP/1.1) has a POST and its 204: the resource is
    written at 8, and the cache sees it.  Connection [true] (HTTP/2) has a GET
    for the same resource, begun at 9, and a response "css" pushed on a
    promise for it.  There are two records of it, [early_] and [late_]:
    - [same_view]: event for event they have the same wire, and the same
      times;
    - both are in the formal domain and [Trusted_of], and in both each pushed
      octet was made for the promise it is taken for ([pushed_early],
      [pushed_late]);
    - in [early_] the server made the pushed response at 6, before the
      client had begun any request there; in [late_] at 9.

    The cache has the same history in both, keeps every rule of
    [SKPartRun], and is given leave to answer at 14 with "css".
    - [pushed_late]: the resource was "css" at 9, after the write;
    - [pushed_early]: at no time from the write on was it "css".  Each thing
      that the origin made was true when it was made.
    So no rule that goes by what the client sees tells the two apart
    ([no_telling]), and [SKCutLink.Prompted_] is not to be had from it: it is
    a fact of the server.

    Times are not on the wire; the clock is chosen here.  These are
    executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFOrigin HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx.
From FvHttp Require Import TRGate TRTalk TRLink FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext HFMethod Conditional Cache CacheMore HFH2Frames HFH2Fields HFH2Message FSH3Push FSH3Entry SKH2Reach HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheAge HFCacheAgeServe HFCacheAgeEx HFCacheAgeFresh HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheValidate.
From FvHttp Require Facts SpRun Exec Sound HFDuplexEx HFGiven HFAssoc HFDuplex HFMulti HFXInst HSLimit HSDZero HSDHead FSHead FSOrder FSCandSide SKH1Ends HFXRun HFXOctets HFMultiEx HFXPairEx HFServerConn HFClientConn HFSeq HFServerRead HFOctets HFConn HFPersist HFLimits HFClientRead Response RRole H1Ser RSer TRMade1 TRLinkHist HSDInterp HSDH1 HSRefuse HSIdle FSInterp FSApart FSCandState FSLocal SKH1Duty SKCacheOneEx TRNumber QARead TRFound.
From FvHttp Require Import SKCacheGrant SKPart SKPartRun SKPartLink SKCut SKCutOne SKCutLink.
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
Local Abbreviation lift := SKH2Push23.lift.

(** ** The write *)
Module Write.
Import Facts SpRun Exec Sound HFDuplexEx HFGiven HFAssoc HFDuplex HFMulti HFXInst HSLimit HSDZero HSDHead FSHead FSOrder FSCandSide SKH1Ends Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXPairEx HFXOctets QARead TRMade1 TRNumber HSDInterp HSDH1 HSRefuse HSIdle FSInterp FSApart FSCandState FSLocal SKH1Duty SKCacheOneEx.
Definition qw : request := mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Content-Length", B "1")] (B "x") [].
Definition gw : bytes := ser qw.
Definition t204 : bytes := lines [B "HTTP/1.1 204 No Content"; []].
Definition r204 : response := mkResponse (1, 1) 204 (B "No Content") [] [] [].
Lemma fine_w : HFXPairEx.Fine qw. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma text_204 : RspOctets rstrict (B "POST") t204 r204 CKeep.
Proof.
  assert (E : resp_exec rstrict false 200 (B "POST") t204 = Ok (r204, CKeep) []) by (vm_compute; reflexivity). pose proof (resp_exec_sound rstrict false 200 (B "POST") t204 r204 [] CKeep E) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E' & W). rewrite app_nil_r in E'. subst u. exact W.
Qed.
Lemma reads_w ro z : ClientSays ro EOpen (B "POST") (t204 ++ z) (CRead r204 z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (text_204 false) z)). Qed.
Definition one_w := mkRinst 0 0 r204 t204 0.
Definition say_w : list xev := [XcStart 0 qw gw 0; XcWrite gw; XsArrive gw; XsTake 0 (HFSeq.Took qw) 0 (len gw) Reading false; XsAnswer 0 [one_w] false].
Definition got_w : list xev := [XcArrive t204; XcRead 0 r204 0 (len t204) true MSend].
Definition moves : list xev := say_w ++ [XsWrite t204] ++ got_w.
Ltac yesw := first [reflexivity | discriminate | left; reflexivity | exact fine_w | exact text_204 | intros z; exact (reads_w _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac gow e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b) in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _)
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _)
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _)
    | XcRead _ ?r _ _ _ _ => let q := eval cbn [hd c_wait] in (hd qw (c_wait k)) in refine (x_read c d k s q _ r t204 [] _ _ _ _ _ _ _ _)
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _)
    | XsTake _ (HFSeq.Took ?q) _ _ _ _ => refine (x_take c d k s q _ _ _ _ _ _ _ _)
    | XsAnswer _ [?g] _ => refine (x_answer c d k s _ r204 t204 _ _ _ _ _ _ _ _ _ _)
    | XsWrite ?v => refine (x_swrite c d k s v _ _ _ _)
    end end; yesw|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Lemma moves_run : exists b, XRun cl2 origin2 moves b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  unfold moves, say_w, got_w. cbn [app].
  gow (XcStart 0 qw gw 0). gow (XcWrite gw). gow (XsArrive gw). gow (XsTake 0 (HFSeq.Took qw) 0 (len gw) Reading false). gow (XsAnswer 0 [one_w] false). gow (XsWrite t204).
  gow (XcArrive t204). gow (XcRead 0 r204 0 (len t204) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Theorem moves_conf Ls Lc si ci : FSInterp.Conf Ls Lc si ci cl2 origin2 moves.
Proof.
  destruct si as [z h]. pose proof (closed_run _ _ _ moves_run) as X. pose proof (local_of _ _ _ X) as S. apply bare_conf.
  - apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate.
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold moves, say_w, got_w, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]; right.
    exists qw, [XsArrive gw], 0, (len gw), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. refine (proj1 (crule_part Strict moves) _). unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z' & m & E & S' & _); try discriminate E.
    all: injection E as <- <- <- <- <-; vm_compute in S'; discriminate S'.
Qed.
Definition post1 : list rev1 := map ROf say_w ++ made_for 0 (len t204) ++ [RWrite t204 (seq 0 (len t204))] ++ map ROf got_w ++ used_for 0 0 (len t204).
Lemma post_conn : TRMade1.conn post1 = moves. Proof. vm_compute. reflexivity. Qed.
Theorem post_run : exists b, RRun (std origin2) cl2 origin2 post1 b.
Proof.
  destruct moves_run as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite post_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold post1. rewrite !app_assoc.
  apply told_uses; [|intros p L; exists 0, 0, (len t204), true, false; split; [vm_compute; tauto|exact L]|apply Nat.ltb_lt; vm_compute; reflexivity].
  apply told_ofs; [|reflexivity]. apply told_write; [|apply Nat.leb_le; vm_compute; reflexivity]. apply told_made; [|apply Nat.ltb_lt; vm_compute; reflexivity]. apply (told_ofs []); [constructor|reflexivity].
Qed.
Theorem post_trusted : Trusted_of (std origin2) cl2 origin2 Http1 post1.
Proof.
  destruct post_run as (b & R). destruct (conf_fine LMust LMust (mkS WSend HSent) CFiles cl2 origin2 moves eq_refl) as (W & _ & _); [vm_compute; reflexivity|apply moves_conf|].
  split; [|exact I]. split.
  - intros V. apply (viol_is cl2 origin2 _ _ R) in V; [|rewrite post_conn; exact W]. revert V. apply all_right. vm_compute. reflexivity.
  - change (~ FSCandState.Unsettled (TRMade1.conn post1)). rewrite post_conn. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.
End Write.
Import HFMultiEx.

(** ** The two records *)
Definition lanes_ (a : nat) : nat := if a <? 66 then 1 else if a <? 88 then 0 else 2.
Definition makes_ (at_ n : nat) : list (option nat) := if n =? at_ then [Some 2] else if n =? 24 then [Some 1] else if n =? 44 then [Some 3] else [].
Definition record_ (at_ : nat) : list rev2 := SKH2PushEx.weave (makes_ at_) lanes_ [] push_c ++ use 43 66 1 ++ use 66 88 2 ++ use 88 111 3.
Definition early_ := record_ 1. Definition late_ := record_ 21.
(** 6, then 9 from the event number [k] on, then 10. *)
Definition clk_ (k n : nat) : nat := if n <? k then 6 else if n <? 25 then 9 else 10.
Definition clk_e := clk_ 17. Definition clk_l := clk_ 16.
Lemma clk_ok k : k <= 25 -> Clock (clk_ k).
Proof. intros Lk a b L. unfold clk_. destruct (a <? k) eqn:A, (b <? k) eqn:B', (a <? 25) eqn:A', (b <? 25) eqn:B''; rewrite ?Nat.ltb_ge, ?Nat.ltb_lt in *; lia. Qed.
(** All but the making: what is on the wire and what the client uses, with
    the times. *)
Fixpoint view (clk : nat -> nat) (n : nat) (h : list hev) : list (nat * (iev + (nat * FSH3Push.tx))) := match h with
  | [] => [] | HMake _ :: r => view clk (S n) r | HSay _ e :: r | HOf e :: r => (clk n, inl e) :: view clk (S n) r | HTake p x :: r => (clk n, inr (p, x)) :: view clk (S n) r end.
Theorem same_view : view clk_e 0 (lift early_) = view clk_l 0 (lift late_). Proof. vm_compute. reflexivity. Qed.

Theorem record_formal at_ o v r : at_ = 1 \/ at_ = 21 -> Full23 base (fun _ => gets_) o v r lims tops (lift (record_ at_)) /\ hconn (lift (record_ at_)) = push_c /\ By_lane2 (lift (record_ at_)) /\ Serves2 (lift (record_ at_)).
Proof.
  intros D. assert (E : TRMade2.conn (record_ at_) = push_c) by (destruct D as [->| ->]; vm_compute; reflexivity). pose proof (goes_pconf (record_ at_) _ v r ltac:(destruct D as [->| ->]; vm_compute; reflexivity) E (push_conf v r)) as C. pose proof C as ((s & R) & _).
  assert (F : By_filing (record_ at_)) by (apply filedb_ok; destruct D as [->| ->]; vm_compute; reflexivity). assert (O : Own_source (record_ at_)) by (apply ownb_ok; destruct D as [->| ->]; vm_compute; reflexivity).
  split; [exact (full_back _ _ _ _ _ _ _ _ (FSPush23Ex.push_full o _ _ _ C E))|]. split; [exact (eq_trans (lift_conn _) E)|]. split; [exact (lift_lane _ F)|].
  apply serves_back. split; [apply makesb_ok; destruct D as [->| ->]; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)].
Qed.

(** ** What the origin made there *)
Definition says (i : nat) : bytes := match i with 1 => B "page" | 2 => B "css" | _ => B "next" end.
Definition site (i : nat) : bytes := match i with 3 => B "b" | _ => B "a" end.
Lemma lane_says i : i = 1 \/ i = 2 \/ i = 3 -> FSH2Msg.heard_on Client i push_c = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk true (says i)].
Proof. intros [->|[->| ->]]; vm_compute; reflexivity. Qed.
Lemma asked_target a b i m fs d : push_c = a ++ b -> i = 1 \/ i = 2 \/ i = 3 -> Asked_on a i m fs d -> fs = get_by (site i).
Proof.
  intros E D A. destruct D as [->|[->| ->]].
  - destruct A as ((_ & fin & es & A & _) & _). assert (H : FSH2Msg.said_on Client 1 a ++ FSH2Msg.said_on Client 1 b = [HFH2Frames.Head true (get_by (B "a"))]) by (rewrite <- said_on_app, <- E; vm_compute; reflexivity). rewrite A in H. injection H as _ -> _. reflexivity.
  - destruct A as (_ & _ & j & txt & kp & I). assert (J : In (IRead Client txt (Some (j, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise 2) fs))) kp) push_c) by (rewrite E; apply in_or_app; now left).
    unfold push_c in J. cbn [In] in J. repeat (destruct J as [J|J]; [try discriminate J; injection J; intros; subst; vm_compute; reflexivity|]). destruct J.
  - destruct A as ((_ & fin & es & A & _) & _). assert (H : FSH2Msg.said_on Client 3 a ++ FSH2Msg.said_on Client 3 b = [HFH2Frames.Head true (get_by (B "b"))]) by (rewrite <- said_on_app, <- E; vm_compute; reflexivity). rewrite A in H. injection H as _ -> _. reflexivity.
Qed.
Lemma only_three i : i <> 1 -> i <> 2 -> i <> 3 -> FSH2Msg.heard_on Client i push_c = [].
Proof. intros N1 N2 N3. apply (else_quiet [1; 2; 3]); [vm_compute; reflexivity|intros [X|[X|[X|[]]]]; congruence]. Qed.
Lemma one_head f gs es c d infos : infos ++ HFH2Frames.Head f gs :: es ++ d = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk true c] -> infos = [] /\ f = false /\ gs = status_ (B "200") /\ (es = [] \/ es = [HFH2Frames.Chunk true c]).
Proof.
  destruct infos as [|x [|y infos]]; cbn; intros E; [|discriminate E|destruct infos; discriminate E]. injection E as -> -> E. repeat (split; [reflexivity|]). destruct es as [|e [|e' es]]; [now left|injection E as -> _; now right|destruct es; discriminate E].
Qed.
Lemma st_200 st : HFH2Fields.valid base (HFH2Fields.Response st) (status_ (B "200")) -> st = 200.
Proof. intros V. exact (HFH2Fields.status_unique _ _ _ _ V (proj1 (ok_response []))). Qed.

Lemma record_wire at_ : at_ = 1 \/ at_ = 21 -> TRMade2.conn (record_ at_) = push_c. Proof. intros [->| ->]; vm_compute; reflexivity. Qed.
Section Made.
Variables (at_ : nat) (clk : nat -> nat).
Hypothesis D : at_ = 1 \/ at_ = 21.
Local Abbreviation h_ := (lift (record_ at_)).
Definition spot_of (i : nat) : nat := match i with 1 => 25 | 2 => at_ | _ => 46 end.
Theorem made_there ru cc sc e a b q g r : h_ = a ++ b -> Gen _ (reads_at ru cc sc FSH3Entry.base3 [] Http2 e) a clk q g r ->
  exists i, (i = 1 \/ i = 2 \/ i = 3) /\ g = clk (spot_of i) /\ req_target q = B "http://" ++ site i ++ B "/" /\ Received (mkResp 200 [] (says i)) r e.
Proof.
  intros E (j & n & m & [] & p & k & t0 & Rq & An & Oo & _ & Oc & M & -> & _).
  assert (Rq' : SKCacheLink.req2 a j q) by (destruct e; exact Rq). assert (O' : SKCacheLink.octs2 a n tt p) by (destruct e; exact Oo). assert (Oc' : Octet2 a p k) by (destruct e; exact Oc). assert (M' : exists x, j = code2 x /\ Made2 a k (Some x) t0) by (destruct e; exact M). clear Rq Oo Oc M.
  destruct Rq' as (jj & m0 & fs & d & -> & A & ->). destruct O' as (i & -> & O). destruct M' as (x & Ex & M). apply code2_inj in Ex as <-.
  assert (Ew : hconn h_ = push_c) by exact (eq_trans (lift_conn _) (record_wire _ D)). assert (Ec : push_c = hconn a ++ hconn b) by (rewrite <- hconn_app, <- E; symmetry; exact Ew).
  assert (Ow : In p (octets (record_ at_) i)) by (apply octets_are; rewrite E; unfold Octs2; rewrite hconn_app; apply held_more; exact O).
  assert (Hh : FSH2Msg.heard_on Client i (hconn a) ++ FSH2Msg.heard_on Client i (hconn b) = FSH2Msg.heard_on Client i push_c) by (now rewrite <- heard_on_app, <- Ec).
  assert (Ne : exists infos f gs es, FSH2Msg.heard_on Client i (hconn a) = infos ++ HFH2Frames.Head f gs :: es).
  { destruct e; [destruct An as (i' & st & gs & Q & (_ & _ & _ & infos & f & es & H & _) & _)|destruct An as (i' & st & gs & infos & es & Q & H & _)]; apply code2_inj, lane_inj in Q as <-; rewrite H; eauto. }
  assert (I3 : i = 1 \/ i = 2 \/ i = 3).
  { destruct (Nat.eq_dec i 1) as [|N1]; [auto|]. destruct (Nat.eq_dec i 2) as [|N2]; [auto|]. destruct (Nat.eq_dec i 3) as [|N3]; [auto|]. rewrite (only_three _ N1 N2 N3) in Hh. apply app_eq_nil in Hh as [Hh _]. destruct Ne as (x & f & gs & es & Ne). rewrite Hh in Ne. destruct x; discriminate Ne. }
  assert (K : jj = i /\ len t0 = spot_of i).
  { assert (Ok : owner p 0 (record_ at_) = Some (match i with 1 => 1 | 2 => 0 | _ => 2 end, i)).
    { assert (F : forallb (fun p => match owner p 0 (record_ at_) with Some (k', i') => (k' =? match i with 1 => 1 | 2 => 0 | _ => 2 end) && (i' =? i) | None => false end) (octets (record_ at_) i) = true) by (destruct I3 as [->|[->| ->]], D as [->| ->]; vm_compute; reflexivity).
      apply (proj1 (forallb_forall _ _) F) in Ow. cbv beta in Ow. destruct (owner p 0 _) as [[k' i']|]; [|discriminate Ow]. apply andb_true_iff in Ow as [O1 O2]. apply Nat.eqb_eq in O1 as ->, O2 as ->. reflexivity. }
    pose proof (octet2_more _ b _ _ Oc') as Oa. rewrite <- E in Oa. rewrite (octet2_one _ _ _ _ Oa (owner_octet _ _ _ _ Ok)) in M. pose proof (made2_more _ b _ _ _ M) as Ma. rewrite <- E in Ma. destruct Ma as (b' & Et & Kk).
    pose proof (spots_at (Some (lane jj)) b' t0 0) as Q. rewrite <- Et, Kk in Q.
    assert (Sp : spots 0 h_ = [(Some (TPush 2), at_); (Some (TReq 1), 25); (Some (TReq 3), 46)]) by (destruct D as [->| ->]; vm_compute; reflexivity). rewrite Sp in Q.
    destruct I3 as [->|[->| ->]]; cbn in Q; injection Q as Lj Ln; (split; [apply lane_inj; symmetry; exact Lj|symmetry; exact Ln]). }
  destruct K as [-> Ls]. exists i. split; [exact I3|]. split; [now rewrite Ls|]. split; [rewrite (asked_target _ _ _ _ _ _ Ec I3 A); destruct I3 as [->|[->| ->]]; vm_compute; reflexivity|].
  rewrite (lane_says _ I3) in Hh. destruct e.
  - destruct An as (i' & st & gs & Q & (V & _ & _ & infos & f & es & H & _ & Cl & _) & ->). apply code2_inj, lane_inj in Q as <-. rewrite H, <- app_assoc in Hh. cbn [app] in Hh. destruct (one_head _ _ _ _ _ _ Hh) as (-> & -> & -> & Es). rewrite H. rewrite (st_200 _ V).
    destruct Es as [->| ->]; [inversion Cl|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. exists []. cbn. rewrite !app_nil_r. split; reflexivity.
  - destruct An as (i' & st & gs & infos & es & Q & H & _ & V & _ & _ & Pc & ->). apply code2_inj, lane_inj in Q as <-. rewrite H, <- app_assoc in Hh. cbn [app] in Hh. destruct (one_head _ _ _ _ _ _ Hh) as (-> & _ & -> & Es). rewrite (st_200 _ V).
    destruct Es as [->| ->]; [|inversion Pc as [|? ? (d' & X) _]; discriminate X]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. exists (says i). split; [reflexivity|discriminate].
Qed.
End Made.

(** ** Two connections *)
Local Abbreviation ru := (QARead.std origin2).
Local Abbreviation cc := cl2.
Local Abbreviation sc := origin2.
Definition ver_ (c : bool) : version := if c then Http2 else Http1.
Definition tr_ (h : list hev) (c : bool) : list (g_ev (SKCacheLink.sided ru cc sc (ver_ c))) := match c with true => h | false => Write.post1 end.
Definition clks (clk : nat -> nat) (c : bool) : nat -> nat := if c then clk else fun _ => 7.
Definition schm (c : bool) : bytes := if c then [] else B "http".
Definition par_ (c : bool) : nat -> nat -> Prop := if c then parent2 (lift late_) else fun _ _ => False.
Local Abbreviation Seen_h h clk := (Seen_at ru cc sc FSH3Entry.base3 bool ver_ schm (tr_ h) (clks clk) par_).
Local Abbreviation Begun_h h clk := (True_begun ru cc sc FSH3Entry.base3 bool ver_ schm (tr_ h) (clks clk)).
Local Abbreviation Prompted_h h := (Prompted_ ru cc sc FSH3Entry.base3 bool ver_ schm (tr_ h) par_).
Lemma par_same at_ : at_ = 1 \/ at_ = 21 -> forall n j, parent2 (lift late_) n j <-> parent2 (lift (record_ at_)) n j.
Proof. intros D n j. unfold parent2. rewrite !lift_conn, (record_wire _ D). change (TRMade2.conn late_) with (TRMade2.conn (record_ 21)). rewrite (record_wire 21 (or_intror eq_refl)). tauto. Qed.

(** *** The write *)
Definition ex_w := Exch (ask1 (B "http") Write.qw) (mkResp 204 [] []) 7 8.
Lemma post_read n w a z m : In (HFXRun.XcRead n w a z true m) Write.moves -> n = 0 /\ w = Write.r204 /\ a = 0 /\ z = len Write.t204.
Proof. unfold Write.moves, Write.say_w, Write.got_w. cbn [app In]. intros I. repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <- _; tauto|]). destruct I. Qed.
Lemma post_there : In (HFXRun.XcRead 0 Write.r204 0 (len Write.t204) true HFClientConn.MSend) Write.moves.
Proof. unfold Write.moves, Write.say_w, Write.got_w. cbn [app In]. tauto. Qed.
Lemma seen_w h clk : Seen_h h clk (false, 0) ex_w true.
Proof.
  exists Write.post1, []. split; [symmetry; apply app_nil_r|]. split; [|split; [|intros j []]].
  - split; [|split; [|split; [|split; [intros a b _ _; cbn; lia|cbn; lia]]]].
    + change (SKCacheLink.req1 (B "http") Write.post1 0 (x_ask ex_w)). exists (HFXInst.mkQinst 0 Write.qw Write.gw 0). rewrite Write.post_conn. split; vm_compute; reflexivity.
    + change (SKCacheLink.ans1 Write.post1 0 (B "POST") (x_ans ex_w)). exists Write.r204, 0, (len Write.t204), HFClientConn.MSend. rewrite Write.post_conn. split; [exact post_there|reflexivity].
    + exists tt, 0. change (SKCacheLink.octs1 Write.post1 0 tt 0). exists Write.r204, 0, (len Write.t204), HFClientConn.MSend. rewrite Write.post_conn. split; [exact post_there|]. split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity].
  - right. intros [] p O. change (SKCacheLink.octs1 Write.post1 0 tt p) in O. destruct O as (w & a & z & m & J & L). rewrite Write.post_conn in J. apply post_read in J as (_ & _ & -> & ->).
    change (TRMade1.Takes Write.post1 p 0). unfold TRMade1.Takes, Write.post1. rewrite !in_app_iff. do 4 right. unfold SKCacheOneEx.used_for. apply in_map_iff. exists p. split; [reflexivity|apply in_seq; lia].
Qed.
Definition hand_w (t : list TRMade1.rev1) : bool := let k := at_client t in match HFClientConn.c_in k with [] => true | _ => match nth_error (HFClientConn.c_sent k) (HFClientConn.c_owner k) with Some q => bytes_eqb (req_method q) (B "POST") && bytes_eqb (HFClientConn.c_in k) Write.t204 | None => true end end.
Lemma none_w a b i m r : Write.post1 = a ++ b -> ~ cut1 a i m r.
Proof.
  intros E (q & mi & st & rs & fs & d & -> & Q & P & _ & U & _). assert (F : forallb (fun n => hand_w (firstn n Write.post1)) (seq 0 (S (len Write.post1))) = true) by (vm_compute; reflexivity).
  assert (H : hand_w a = true). { replace a with (firstn (len a) Write.post1) by (rewrite E, firstn_app, firstn_all, Nat.sub_diag; apply app_nil_r). apply (proj1 (forallb_forall _ _) F), in_seq. rewrite E, length_app. lia. }
  pose proof (TRFound.part_some _ _ _ _ P) as Ne. unfold hand_w in H. rewrite Q in H. destruct (HFClientConn.c_in (at_client a)) as [|c0 l] eqn:C; [now destruct Ne|]. apply andb_true_iff in H as [H1 H2]. apply bytes_eqb_eq in H1. rewrite H1 in U. apply bytes_eqb_eq in H2.
  refine (U Write.t204 [] Write.r204 _ _ _); [rewrite H2; symmetry; apply app_nil_r|exact (HFDuplex.rsp_octets_mono _ Response.rlenient _ _ _ _ (Response.rprofile_le_lenient _) Write.text_204)].
Qed.

(** *** Worlds *)
Definition plain_ (b : bytes) : shown := Show (Conditional.mkRep true None None false) b.
(** The resource by its history; the other one does not change. *)
Definition world_of (hist : nat -> bytes) : world := fun t q => Some (plain_ (if bytes_eqb (req_target q) (B "http://a/") then hist t else B "next")).
Definition hist_e (t : nat) : bytes := if t <? 8 then B "css" else B "page".
Definition hist_l (t : nat) : bytes := if t <? 8 then B "old" else if t <? 10 then B "css" else B "page".
Lemma world_strong hist : Strong_res (world_of hist).
Proof. intros t t' q q' tg r r' e _ _ E _ T _ _. injection E as <-. discriminate T. Qed.
Lemma true_plain W g q b r : W g q = Some r -> sh_body r = b -> r = plain_ b -> True_all W 2027 g q (mkResp 200 [] b).
Proof.
  intros E Bo ->. split; [split; [intros _ _; eexists; split; [exact E|]; split; [intros x X; vm_compute in X; discriminate X|reflexivity]|discriminate]|]. split; [intros X; discriminate X|].
  intros _ r' n0 _ To. inversion To as [n1 _ V|x z n1 S V|v w h ts ps p0 x z n1 S V]; subst; [vm_compute in V; discriminate V|discriminate S|discriminate S].
Qed.
Lemma true_w W g q : True_all W 2027 g q (mkResp 204 [] []).
Proof.
  split; [split; intros X; discriminate X|]. split; [intros X; discriminate X|]. intros _ r' n0 _ To. inversion To as [n1 S _|x z n1 S V|v w h ts ps p0 x z n1 S V]; subst; discriminate S.
Qed.
Lemma begun_here at_ clk hist : at_ = 1 \/ at_ = 21 -> hist (clk 25) = B "page" -> hist (clk at_) = B "css" -> Begun_h (lift (record_ at_)) clk (world_of hist) 2027.
Proof.
  intros D Hp Hc q g a' e (c & a & b & E & G). destruct c.
  - change (lift (record_ at_) = a ++ b) in E. destruct (made_there at_ clk D _ _ _ _ _ _ _ _ _ E G) as (i & I3 & -> & Tg & Rc). exists (mkResp 200 [] (says i)). split; [exact Rc|]. apply (true_plain _ _ _ _ (plain_ (says i))); [|reflexivity|reflexivity].
    unfold world_of. rewrite Tg. destruct I3 as [->|[->| ->]]; cbn [spot_of says site]; [change (bytes_eqb _ _) with true; cbv iota; now rewrite Hp|change (bytes_eqb _ _) with true; cbv iota; now rewrite Hc|reflexivity].
  - change (Write.post1 = a ++ b) in E. exists (mkResp 204 [] []). split; [|apply true_w]. destruct G as (j & n & m & i0 & p & k & u & _ & An & _). destruct e.
    + change (SKCacheLink.ans1 a n m a') in An. destruct An as (w & x & z & md & J & ->). assert (J' : In (HFXRun.XcRead n w x z true md) Write.moves) by (rewrite <- Write.post_conn, E, TRMade1.conn_app; apply in_or_app; now left). apply post_read in J' as (_ & -> & _).
      split; [reflexivity|]. split; [reflexivity|]. exists []. split; reflexivity.
    + destruct (none_w a b n m a' E An).
Qed.

(** *** The pushed response, put down *)
Definition ex_p := Exch ask_a (mkResp 200 [] (B "css")) 9 10.
Lemma promise_on_1 i : SKH2Push.Promised_on i 2 push_c -> i = 1.
Proof. intros (txt & fs & I). unfold push_c in I. cbn [In] in I. repeat (destruct I as [I|I]; [first [discriminate I|injection I; intros; subst; reflexivity]|]). destruct I. Qed.
Lemma clk_high k n : clk_ k n <= 10. Proof. unfold clk_. destruct (n <? k), (n <? 25); lia. Qed.
Lemma seen_p at_ k : (at_ = 1 /\ k = 17) \/ (at_ = 21 /\ k = 16) -> Seen_h (lift (record_ at_)) (clk_ k) (true, code2 (TPush 2)) ex_p true.
Proof.
  intros D. assert (D' : at_ = 1 \/ at_ = 21) by tauto. assert (Ew : hconn (lift (record_ at_)) = push_c) by exact (eq_trans (lift_conn _) (record_wire _ D')).
  destruct (saw_push _ Ew) as (m & fs & d & st & gs & A & R & Q & An). exists (lift (record_ at_)), []. split; [symmetry; apply app_nil_r|]. split; [|split].
  - split; [|split; [|split; [|split]]].
    + change (SKCacheLink.req2 (lift (record_ at_)) (code2 (lane 2)) (x_ask ex_p)). exists 2, m, fs, d. split; [reflexivity|]. split; [exact A|exact Q].
    + change (ans2 (lift (record_ at_)) (code2 (lane 2)) (req_method (x_ask ex_p)) (x_ans ex_p)). exists 2, st, gs. split; [reflexivity|]. split; [|exact An]. change (req_method (x_ask ex_p)) with (req_method (x_ask ex_push)). rewrite Q. exact R.
    + exists tt, 66. change (SKCacheLink.octs2 (lift (record_ at_)) (code2 (lane 2)) tt 66). exists 2. split; [reflexivity|]. apply octets_are. destruct D' as [->| ->]; vm_compute; tauto.
    + intros a b _ (j & X & _). apply (code2_inj (TPush 2) (TReq j)) in X. discriminate X.
    + exact (clk_high k _).
  - right. intros [] p O. change (SKCacheLink.octs2 (lift (record_ at_)) (code2 (lane 2)) tt p) in O. destruct O as (i & E & O). apply code2_inj, lane_inj in E as <-.
    change (exists e, In e (lift (record_ at_)) /\ exists x, e = HTake p x /\ code2 (lane 2) = code2 x) || change (exists x, Takes2 (lift (record_ at_)) p x /\ code2 (lane 2) = code2 x).
    exists (lane 2). split; [|reflexivity]. refine (booked_ok (record_ at_) 2 _ p O). destruct D' as [->| ->]; vm_compute; reflexivity.
  - intros j P a b E G. cbn [fst snd par_] in P. apply (par_same at_ D') in P. destruct P as (q & i & Eq & -> & P). apply (code2_inj (TPush 2) (TPush q)) in Eq. injection Eq as <-. rewrite Ew in P. apply promise_on_1 in P as ->.
    change (lift (record_ at_) = a ++ b) in E. destruct G as (j' & Ej & G). apply (code2_inj (TReq 1) (TReq j')) in Ej. injection Ej as <-.
    assert (L : k <= len a) by (apply (beg_late (lift (record_ at_)) k 1 a b); [destruct D as [(-> & ->)|(-> & ->)]; vm_compute; reflexivity|exact E|exact G]).
    change (9 <= clk_ k (len a)). unfold clk_. destruct (len a <? k) eqn:X; [apply Nat.ltb_lt in X; lia|destruct (len a <? 25); lia].
Qed.

(** *** The cache *)
Definition tg_a' : ident := match target_of ask_a with Some t => t | None => HFCacheRangeEx.root_uri end.
Definition kept_p : @group (bool * nat) := Group (HFCacheRangeInvalidation.Slot tg_a' (record_of ex_p) false) (Bit (true, code2 (TPush 2)) ex_p true [CacheMore.mkPiece 0 (B "css")]) [] [] 0.
Definition notes_p : list (@pnote (bool * nat)) := [PNote 10 (SKPartRun.PTook (true, code2 (TPush 2)) ex_p true) []; PNote 8 (SKPartRun.PTook (false, 0) ex_w true) []].
Section Hit.
Import Conditional Cache CacheMore HFContext HFCacheValidate HFCacheRangeInvalidation HFCacheRangeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx.
Lemma hit_nine u b : req_method b = s_GET -> req_fields b = [] ->
  exists v life, direct standard (evidence seen_at) (freshness_policy seen_at) (config rl) (req_fields b) (mkSt u s_GET [] 200 [] 9 10) (at_time seen_at) (age_model seen_at) (wishes seen_at) v life (emit 5 []).
Proof.
  intros M G. rewrite G. exists 0%N, (Estimated 21%N). apply ordinary_hit; constructor.
  all: try exact I; try reflexivity; try (split; [reflexivity|apply ordinary_date; reflexivity]); try (split; discriminate); try apply optional_preferences; try (rewrite one_age; reflexivity); try (split; [reflexivity|]; split; [intros Q; discriminate Q|left; reflexivity]).
  all: try (change (Estimated 21%N) with (Estimated (cap (arithmetic local_policy) 21%N)); apply (heuristic_lifetime local_policy _ _ _ 21%N); [reflexivity|left; reflexivity]).
Qed.
End Hit.
Local Abbreviation No := (fun (_ : bool * nat) (_ : nat) => False).
Local Abbreviation reg_ := HFCacheRangeEx.no_extensions.
(** Everything that is asked of the two connections, of the origin and of the
    cache by [SKCutLink.push_after_write], less [SKCutLink.Prompted_]. *)
Definition Stands (h : list hev) (clk : nat -> nat) (W : world) (strict : bool) : Prop :=
  (forall o v r, Full23 base (fun _ => gets_) o v r lims tops h) /\ (forall Ls Lc si ci, FSInterp.Conf Ls Lc si ci cc sc (TRMade1.conn Write.post1)) /\
  Runs_ ru cc sc bool ver_ (tr_ h) /\ Trusted_all ru cc sc bool ver_ (tr_ h) /\ Clocks bool (clks clk) /\ (forall c, Turned ru cc sc FSH3Entry.base3 (schm c) (ver_ c) (tr_ h c)) /\ Begun_h h clk W 2027 /\ Strong_res W /\
  prun (Seen_h h clk) rl sure reg_ strict no_ranges notes_p 10 [kept_p] /\ Strong_checks notes_p /\ Unsafe_done reg_ ex_w (g_id kept_p) /\ 8 <= x_sent (b_ex (g_root kept_p)).
Lemma stands at_ k hist strict o v r : (at_ = 1 /\ k = 17) \/ (at_ = 21 /\ k = 16) -> hist (clk_ k 25) = B "page" -> hist (clk_ k at_) = B "css" -> Full23 base (fun _ => gets_) o v r lims tops (lift (record_ at_)) -> Stands (lift (record_ at_)) (clk_ k) (world_of hist) strict.
Proof.
  intros D Hp Hc Fu. assert (D' : at_ = 1 \/ at_ = 21) by tauto. destruct (record_formal at_ o v r D') as (_ & Ew & Fl & S).
  split; [intros o' v' r'; exact (proj1 (record_formal at_ o' v' r' D'))|]. split; [intros; rewrite Write.post_conn; apply Write.moves_conf|]. split; [|split; [|split; [|split; [|split; [exact (begun_here at_ (clk_ k) hist D' Hp Hc)|split; [apply world_strong|split; [|split; [|split]]]]]]]].
  - intros [|]; [split; [exact (proj1 (proj1 Fu))|exact Logic.I]|split; [exact Write.post_run|exact Logic.I]].
  - intros [|]; [exact (full_trusted23 _ _ _ _ _ _ _ _ Fu Fl S ru cc sc _ [] (eq_sym (app_nil_r _)))|exact Write.post_trusted].
  - intros [|]; [apply clk_ok; destruct D as [(_ & ->)|(_ & ->)]; lia|intros a b _; apply Nat.le_refl].
  - intros [|]; [intros X; discriminate X|]. intros _ a b n m z E An. destruct (none_w a b n m z E An).
  - eapply PR_step with (t0 := 8); [eapply PR_step with (t0 := 0); [constructor|lia|]|lia|].
    + eapply P_took with (c0 := []); [apply seen_w|reflexivity|unfold Swept_g; destruct (target_of _); [exists []; constructor|reflexivity]|apply St_no].
    + eapply P_took with (c0 := []); [exact (seen_p at_ k D)|reflexivity|unfold Swept_g; destruct (target_of _); [exists []; constructor|reflexivity]|].
      eapply (St_new _ _ _ _ _ _ _ _ tg_a'); [|vm_compute; reflexivity]. exists HFCachePolicyEx.client, HFCacheRangeEx.raw, false, False, (HFCacheRangeHeaders.store_headers HFCacheRangeEx.raw []), None. split; [|reflexivity]. apply plain_store; vm_compute; reflexivity.
  - intros t b y ey ch c [I|[I|[]]]; discriminate I.
  - split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|cbn; lia].
  - cbn. lia.
Qed.
(** The leave is the same for both: nothing in it looks at the connection. *)
Theorem given_leave strict : PGrant No rl strict notes_p 14 [kept_p] (Want ask_a 14) seen_at kept_p (HFCacheAge.emit 5 []) On_self /\ Body_get kept_p /\ Whole_of kept_p (B "css").
Proof.
  split; [|split].
  - split; [cbn; lia|]. split.
    + split; [apply key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [now left|]. split; [reflexivity|]. split; [left; intros arg []|].
      exact (hit_nine _ ask_a ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    + intros G' o' g' (_ & _ & H). assert (Q : In G' [kept_p]); [|destruct Q as [<-|[]]; apply Nat.le_refl]. destruct g'; [|exact (proj1 H)..]. destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _) & _). discriminate E.
  - constructor; [split; [vm_compute; reflexivity|now left]|constructor].
  - split; [intros i v0; reflexivity|]. eexists. split; [now left|]. right. repeat split; vm_compute; reflexivity.
Qed.

(** ** Before the write, or after it *)
Theorem pushed_early strict : Stands (lift early_) clk_e (world_of hist_e) strict /\ ~ Prompted_h (lift early_) /\ forall m s, 8 <= m -> world_of hist_e m ask_a = Some s -> sh_body s <> B "css".
Proof.
  split; [|split].
  - destruct (record_formal 1 FSH2Push.ByPromise (fun _ => LShould) (fun _ => Lit) (or_introl eq_refl)) as (Fu & _). eapply (stands 1 17); [left; auto|vm_compute; reflexivity|vm_compute; reflexivity|exact Fu].
  - intros P. destruct (P true true (lift early_) [] 0 (code2 (TPush 2)) (firstn 1 (lift early_)) (eq_sym (app_nil_r _))) as (j & _ & B').
    + exists (TPush 2). split; [reflexivity|]. exists (skipn 2 (lift early_)). split; vm_compute; reflexivity.
    + intros (j & X). apply (code2_inj (TPush 2) (TReq j)) in X. discriminate X.
    + destruct B' as (j' & _ & G). apply begunb_is in G. revert G. vm_compute. destruct j' as [|[|j']]; discriminate.
  - intros m s L E. apply Nat.ltb_ge in L. unfold world_of, hist_e in E. rewrite L in E. injection E as <-. vm_compute. discriminate.
Qed.
Theorem pushed_late strict : Stands (lift late_) clk_l (world_of hist_l) strict /\ Prompted_h (lift late_) /\ exists s, world_of hist_l 9 ask_a = Some s /\ sh_body s = B "css".
Proof.
  split; [|split; [|eexists; split; reflexivity]].
  - destruct (record_formal 21 FSH2Push.ByPromise (fun _ => LShould) (fun _ => Lit) (or_intror eq_refl)) as (Fu & _). eapply (stands 21 16); [right; auto|vm_compute; reflexivity|vm_compute; reflexivity|exact Fu].
  - assert (A : After2 (lift late_)).
    { intros a b k q t0 E (b' & Ea & Ek). pose proof (spots_at (Some (TPush q)) (b' ++ b) t0 0) as Q. assert (E' : lift late_ = t0 ++ HMake (Some (TPush q)) :: b' ++ b) by (rewrite E, Ea, <- app_assoc; reflexivity). rewrite <- E' in Q.
      assert (Sp : spots 0 (lift late_) = [(Some (TPush 2), 21); (Some (TReq 1), 25); (Some (TReq 3), 46)]) by (vm_compute; reflexivity). rewrite Sp in Q.
      destruct (len (hmakes t0)) as [|[|[|[|m]]]]; cbn in Q; try discriminate Q. injection Q as <- L. exists 1. split; [do 2 eexists; vm_compute; tauto|].
      apply begunb_is. assert (Op : begunb 1 (hconn (firstn 21 (lift late_))) = true) by (vm_compute; reflexivity). rewrite E', L, firstn_app, firstn_all, Nat.sub_diag in Op. cbn [firstn] in Op. now rewrite app_nil_r in Op. }
    intros [|] e a b k n t0 Q M N; [|destruct N; exact Logic.I]. exact (after2_prompted ru cc sc FSH3Entry.base3 [] _ A tt e a b k n t0 Q M N).
Qed.

(** ** No telling *)
(** [P] goes by what is on the wire of this connection, what the client uses
    there, and the times.  If [P] is to be enough for a pushed response to be
    no older than the write, then it turns down the record where it is. *)
Definition Enough (P : list (nat * (iev + (nat * FSH3Push.tx))) -> Prop) : Prop := forall h clk W strict, Stands h clk W strict -> P (view clk 0 h) -> exists m s, 8 <= m <= 14 /\ W m ask_a = Some s /\ sh_body s = B "css".
Theorem no_telling P : Enough P -> ~ P (view clk_l 0 (lift late_)).
Proof.
  intros En H. rewrite <- same_view in H. destruct (pushed_early true) as (St & _ & Bad). destruct (En _ _ _ _ St H) as (m & s & (L & _) & E & Bo). exact (Bad m s L E Bo).
Qed.
