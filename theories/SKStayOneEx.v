(** * SK-Q7-E4-A (file SKStayOneEx): a connection of HTTP/1.1 that is lost and
      then closed, and one that goes wrong after (T154, T158, T159, T160)

    The two connections of [SKTurnEx.mended_right].  On the first the client
    has a beginning of the response when the connection is lost; the second
    brings the rest.  Here both go on:

    - the first is closed by both ends ([shut_]).  The client has the same
      beginning still, for the same request, and it reads no whole response
      from it, for ever: [one_still];
    - on the second the client sends one more request, and uses for it an
      octet of the response before ([wrong1]).  The second as a whole is then
      not [SKTurn.Backed]; what was put down of it before is good still, and
      so is the answer: [one_life].

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets QARead QABound TRCommon TRTalk TRMade1 TRNumber HSDInterp HSDH1 HSLimit HSRefuse HSIdle HSDZero HSDHead FSHead FSLocal FSInterp FSOrder FSApart FSUse FSCandSide FSCandState SKH1Ends SKH1Duty FS23Nine FS23Trust.
From FvHttp Require TRLinks HFContext FSH3Entry HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeUnion HFCacheRangeInvalidation HFCachePolicyEx HFMethod HFOrigin Conditional CacheMore HFReceive Client206 Range Cache TRLinkHist TRFound HFRepr RefStream RefChunk SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx SKCacheOneEx.
From FvHttp Require Import SKCacheGrant SKPart SKPartRun SKPartLink SKPartEx SKCut SKCutOne SKCutLink SKPartOneEx SKPartDate SKHistRun SKTurn SKHistLink SKTurnEx SKStay SKLife.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import SKReuse SKCacheRun SKCacheLink SKCacheRunEx SKCacheOneEx.
Local Abbreviation len := List.length.
Local Abbreviation conn := TRMade1.conn.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation rule_ := (std origin2).

(** ** The two go on *)
Definition shut_x : list xev := [XsShut; XsGone; XcClose].
Definition shut_ : list rev1 := map ROf shut_x.
Definition next_x : list xev := [XcStart 1 qb gb (len g1); XcWrite gb].
Definition wrong1 : list rev1 := map ROf next_x ++ [RTake 0 1].
Lemma x_shut c d k s : s_write s <> WGone -> Begins (s_all s) (c_out k) -> XStep c d (k, s) XsShut (xapply XsShut (k, s)).
Proof. intros W Bg. split; [|split; [reflexivity|exact I]]. split; [exact W|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
Lemma x_gone c d k s : s_write s = WShut -> Begins (s_all s) (c_out k) -> XStep c d (k, s) XsGone (xapply XsGone (k, s)).
Proof. intros W Bg. split; [|split; [reflexivity|exact I]]. split; [exact W|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
Lemma one_more rt b e : RRun rule_ cl2 origin2 rt b -> XStep cl2 origin2 b e (xapply e b) -> writes e = false -> RRun rule_ cl2 origin2 (rt ++ [ROf e]) (xapply e b).
Proof. intros R X W. refine (RR_of _ _ _ _ _ _ _ R _ W). apply step_std; [exact (run_kept _ _ _ _ _ (rrun_x _ _ _ _ _ R))|exact X]. Qed.
Lemma at_ rt t b : conn rt = t -> RRun rule_ cl2 origin2 rt b -> b = HFXRun.replay t.
Proof. intros <- R. exact (xrun_state _ _ _ _ (proj1 (run_std _ _ _ _) (rrun_x _ _ _ _ _ R))). Qed.
Ltac ok1 := first [reflexivity|vm_compute; reflexivity|left; reflexivity|discriminate|exact fine_b|intros _; reflexivity|apply begins_firstn'; vm_compute; reflexivity].
Ltac more1 e L := match goal with R : RRun _ _ _ ?t ?b |- _ => let b' := eval vm_compute in b in change b with b' in R; match b' with (?k, ?s) => let X := fresh "X" in assert (X : XStep cl2 origin2 (k, s) e (xapply e (k, s))) by (L k s; ok1); pose proof (one_more _ _ _ R X eq_refl); clear X R end end.
Lemma shut_run a : conn a = lost_ -> (exists b, RRun rule_ cl2 origin2 a b) -> exists b, RRun rule_ cl2 origin2 (a ++ shut_) b.
Proof.
  intros C (b & R). pose proof (at_ _ _ _ C R) as ->. more1 XsShut ltac:(fun k s => refine (x_shut _ _ k s _ _)). more1 XsGone ltac:(fun k s => refine (x_gone _ _ k s _ _)). more1 XcClose ltac:(fun k s => refine (x_close _ _ k s _)).
  rewrite <- !app_assoc in *. eexists. eassumption.
Qed.
Lemma wrong_run b_ : conn b_ = rest1 -> (exists b, RRun rule_ cl2 origin2 b_ b) -> exists b, RRun rule_ cl2 origin2 (b_ ++ wrong1) b.
Proof.
  intros C (b & R). pose proof (at_ _ _ _ C R) as ->. more1 (XcStart 1 qb gb (len g1)) ltac:(fun k s => refine (x_start _ _ k s qb _ _ _ _ _ _ _)). more1 (XcWrite gb) ltac:(fun k s => refine (x_write _ _ k s gb [] _ _ _)).
  rewrite <- !app_assoc in *. match goal with R : RRun _ _ _ ?t ?b |- _ => exists b; unfold wrong1; rewrite app_assoc; apply RR_take; [exact R|..]; change (conn t) with (conn (b_ ++ map ROf next_x)); rewrite conn_app, C end.
  - exists 0, 0, (len t1_), true, false. split; [vm_compute; tauto|vm_compute; lia].
  - unfold Begun1. apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

(** ** Lost, and closed *)
Theorem one_still : exists a : list rev1, conn a = lost_ /\ (exists b, RRun rule_ cl2 origin2 (a ++ shut_) b) /\ c_end (at_client a) = ELost /\ c_mode (at_client (a ++ shut_)) = MClosed /\
  cut1 a 0 (B "GET") ans_l /\ cut1 (a ++ shut_) 0 (B "GET") ans_l /\ SKCut.Grounded _ (reads1_cut rule_ cl2 origin2 http_) (a ++ shut_) 0 /\
  forall u i r x z f md b, XRun cl2 origin2 (conn a ++ u ++ [XcRead i r x z f md]) b -> exists e, In e u /\ on_hand e = true.
Proof.
  destruct (backed_of _ lost_conf) as (a & Ca & Ra & Ea & _). exists a.
  assert (Q : forall e, In e (conn shut_) -> on_hand e = false) by (cbn; intros e [<-|[<-|[<-|[]]]]; reflexivity).
  assert (Cu : cut1 a 0 (B "GET") ans_l).
  { assert (At : at_client a = fst (HFXRun.replay lost_)) by (unfold at_client; now rewrite Ca). exists qa, 1, 200, (B "OK"), (rsp_fields rl_), (B "ab"). rewrite At. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    replace (c_in (fst (HFXRun.replay lost_))) with come_ by (vm_compute; reflexivity). split; [exact come_part|]. split; [lia|]. split; [exact come_open|reflexivity]. }
  assert (L : c_end (at_client a) = ELost) by (unfold at_client; rewrite Ca; vm_compute; reflexivity). assert (O : c_owner (at_client a) = 0) by (unfold at_client; rewrite Ca; vm_compute; reflexivity).
  split; [exact Ca|]. split; [exact (shut_run a Ca Ra)|]. split; [exact L|]. split; [unfold at_client; rewrite conn_app, Ca; vm_compute; reflexivity|]. split; [exact Cu|]. split; [exact (cut1_still a shut_ 0 _ _ Q Cu)|].
  split; [|intros u i r p z f md s R; rewrite <- O in Cu; exact (lost_unread _ _ a u i r p z f md s _ _ R Cu L)].
  apply (grounded1_still rule_ cl2 origin2 http_ a shut_ 0 (solid_std origin2) Q). exact (proj2 (ends_sound cl2 origin2 FSH3Entry.base3 http_ a Ea) eq_refl a [] 0 _ _ (eq_sym (app_nil_r a)) Cu).
Qed.

(** ** The cache of [SKTurnEx], and a wrong use after *)
Definition more_ (c : bool) : list rev1 := if c then wrong1 else shut_.
Local Abbreviation all1 := (fun _ : bool => Http1).
Local Abbreviation sch := (fun _ : bool => http_).
Local Abbreviation alone := (fun (_ : bool) (_ _ : nat) => False).
Theorem one_life Sel strict obs : exists a b : list rev1, let T := both1 a b in let whole := SKLife.whole_ cl2 origin2 bool all1 T more_ in
  conn a = lost_ /\ conn b = rest1 /\ (forall c, Backed cl2 origin2 Http1 (T c)) /\ Runs_ rule_ cl2 origin2 bool all1 whole /\ ~ Backed cl2 origin2 Http1 (whole true) /\
  Put_ cl2 origin2 FSH3Entry.base3 bool all1 sch whole times_ alone (false, 0) ex_l false /\ Put_ cl2 origin2 FSH3Entry.base3 bool all1 sch whole times_ alone (true, 0) ex_r true /\
  HGrant (fun _ _ => False) SKReuseEx.rl SKReuseEx.sure strict Sel notes_ 17 [SKTurnEx.whole_ strict] asks_all obs (SKTurnEx.whole_ strict) (Cache.s_resp (g_st (SKTurnEx.whole_ strict))) On_fill /\
  exists z ez m s, In (z, ez) (exchanges (SKTurnEx.whole_ strict)) /\ m <= 17 /\ World (B "abcd") m whole_ask = Some s /\ sh_body s = B "abcd".
Proof.
  destruct (mended_right Sel strict obs) as (a & b & H). cbv zeta in H. destruct H as (Ca & Cb & Rs & Bk & Ck & Tb & St & Ra & Da & P0 & P1 & R & Gr & Bg & Wh & _). exists a, b. cbv zeta.
  assert (Ru : Runs_ rule_ cl2 origin2 bool all1 (SKLife.whole_ cl2 origin2 bool all1 (both1 a b) more_)).
  { intros [|]; (split; [|exact I]); [exact (wrong_run b Cb (proj1 (Rs true)))|exact (shut_run a Ca (proj1 (Rs false)))]. }
  split; [exact Ca|]. split; [exact Cb|]. split; [exact Bk|]. split; [exact Ru|]. split; [|split; [now apply put_later|split; [now apply put_later|split; [exact Gr|]]]].
  - intros Ba. destruct (Ru true) as [Rt Gt]. destruct (backed_sound cl2 origin2 FSH3Entry.base3 http_ Http1 _ Ba) as [Sa _].
    assert (I0 : In (RTake 0 0) b).
    { destruct P1 as (x & y & E & (_ & An & _) & T & _). change (b = x ++ y) in E. destruct T as [(_ & J)|T]; [discriminate J|]. change (ans1 x 0 (B "GET") (x_ans ex_r)) in An. destruct An as (w & s & z & m & J & _).
      assert (J' : In (XcRead 0 w s z true m) rest1) by (rewrite <- Cb, E, conn_app; apply in_or_app; now left). destruct (only_r _ _ _ _ _ _ J') as (_ & _ & -> & ->). rewrite E. apply in_or_app. left.
      apply (T tt 0). change (octs1 x 0 tt 0). exists w, 0, (len t1_), m. split; [exact J|]. split; [lia|]. apply Nat.ltb_lt. vm_compute. reflexivity. }
    refine (used_twice (FSJoin.with_side (TRLinks.engine1 rule_ cl2 origin2) (side22 rule_ cl2 origin2)) _ (b ++ wrong1) (RTake 0 0) (RTake 0 1) 0 1 tt 0 (right1 rule_ cl2 origin2 (solid_std origin2) http_) (lawful23s_of rule_ cl2 origin2 (solid_std origin2) Http1) Rt Gt _ eq_refl _ eq_refl _ Sa).
    + apply in_or_app. now left.
    + apply in_or_app. right. vm_compute. tauto.
    + discriminate.
  - destruct (life_at_once cl2 origin2 FSH3Entry.base3 bool all1 sch (both1 a b) more_ times_ alone Ru Bk (World (B "abcd")) 2027 (fun t => t) Ck Tb (fun _ _ => False) SKReuseEx.rl SKReuseEx.sure HFCacheRangeEx.no_extensions strict _ Sel St (Da _) (fun q t a _ S => False_ind _ (Bool.diff_false_true S)) (fun a b H => H)
      (fun _ => False) _ 17 17 _ _ obs _ _ On_fill (or_introl (fun x H => False_ind _ H)) Ra R (Nat.le_refl _) Gr Bg) as (_ & w & _ & Hw & _ & _ & W & _).
    destruct (W (or_introl eq_refl)) as (z & ez & m & J & L & _ & s & E & Bo). exists z, ez, m, s. rewrite Bo, <- (Hw _ Wh). auto.
Qed.
