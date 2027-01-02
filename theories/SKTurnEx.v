(** * SK-Q7-E3-C3 (file SKTurnEx): a response over HTTP/1.1 that broke off,
      and a cache that goes on with it (T145; the third level of O8)

    Two connections.  On the first the client asks for /a and /b at once; the
    server writes a 200 of four octets in the first place, two octets of its
    content come, and the connection is lost ([lost_]).  On the second the
    client asks for the rest of /a and reads the 206 to its end ([rest1]).  A
    cache puts down what it has of the 200, puts the 206 to it, and answers a
    GET for /a from the two, with "abcd".

    - [mended_right]: with a server that keeps its contracts
      ([SKTurn.Backed]).  Every condition of [SKHistLink.all_at_once] holds,
      and "abcd" is what /a was;
    - [mended_wrong]: the same octets and events, the same acts of the cache
      and the same answer; but the server has put in the first place what it
      made for /b.  Each connection conforms and is [Trusted_of], in no front
      of the record is there a [Viol], and the origin says the truth.  Yet /a
      never was "abcd".  What does not hold is a contract of the server
      ([SKTurn.Serves1]), and [SKTurn.Put_] has no such exchange.  That the
      octets were made for /b is in the record ([crossed_source]); that a
      cache uses them is not, for SD 2.3 has no use of a response that is
      not there to its end.

    Times are not on the wire; the clocks are chosen here.  These are
    executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets QARead QABound TRCommon TRTalk TRMade1 TRNumber HSDInterp HSDH1 HSLimit HSRefuse HSIdle HSDZero HSDHead FSHead FSLocal FSInterp FSOrder FSApart FSUse FSCandSide FSCandState SKH1Ends SKH1Duty FS23Nine FS23Trust.
From FvHttp Require TRLinks HFContext FSH3Entry HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeUnion HFCacheRangeInvalidation HFCachePolicyEx HFMethod HFOrigin Conditional CacheMore HFReceive Client206 Range Cache TRLinkHist TRFound HFRepr RefStream RefChunk SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx SKCacheOneEx.
From FvHttp Require Import SKCacheGrant SKPart SKPartRun SKPartLink SKPartEx SKCut SKCutOne SKCutLink SKPartOneEx SKPartDate SKHistRun SKTurn SKHistLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import SKReuse SKCacheRun SKCacheLink SKCacheRunEx SKCacheOneEx.
Local Abbreviation len := List.length.
Local Abbreviation conn := TRMade1.conn.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation rule_ := (std origin2).

(** ** The first connection *)
Definition tl_ : bytes := lines [B "HTTP/1.1 200 OK"; B "ETag: ""v"""; B "Content-Length: 4"; []] ++ B "abcd".
Definition rl_ : response := mkResponse (1, 1) 200 (B "OK") [(B "ETag", B """v"""); (B "Content-Length", B "4")] (B "abcd") [].
Definition come_ : bytes := firstn (len tl_ - 2) tl_.
Lemma text_l : RspOctets rstrict (B "GET") tl_ rl_ CKeep. Proof. apply text_whole; vm_compute; reflexivity. Qed.
Definition one_l := mkRinst 0 0 rl_ tl_ 0.
Definition asked_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb); XsTake 0 (HFSeq.Took qa) 0 (len ga) Reading false; XsTake 1 (HFSeq.Took qb) (len ga) (len ga + len gb) Reading false; XsAnswer 0 [one_l] false].
Definition lost_ : list xev := asked_ ++ [XsWrite tl_; XcArrive come_; XcEnd ELost].
Ltac yes4 := first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_b | exact fine_1 | exact text_l | exact text_1 | intros z; exact (reads_it _ _ _ z text_1)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Definition one_r := mkRinst 0 0 r1 t1_ 0.
Ltac go4 e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b) in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _)
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _)
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _)
    | XcRead _ ?r _ _ _ _ => refine (x_read c d k s q1 _ r t1_ [] _ _ _ _ _ _ _ _)
    | XcEnd _ => refine (x_end c d k s _ _)
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _)
    | XsTake _ (HFSeq.Took ?q) _ _ _ _ => refine (x_take c d k s q _ _ _ _ _ _ _ _)
    | XsAnswer _ [?g] _ => let g' := eval cbv delta [one_l one_r] in g in match g' with mkRinst _ _ ?r ?u _ => refine (x_answer c d k s _ r u _ _ _ _ _ _ _ _ _ _) end
    | XsWrite ?v => refine (x_swrite c d k s v _ _ _ _)
    end end; yes4|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Lemma lost_run : exists b, XRun cl2 origin2 lost_ b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  unfold lost_, asked_. cbn [app].
  go4 (XcStart 0 qa ga 0). go4 (XcWrite ga). go4 (XcStart 1 qb gb (len ga)). go4 (XcWrite gb). go4 (XsArrive (ga ++ gb)). go4 (XsTake 0 (HFSeq.Took qa) 0 (len ga) Reading false). go4 (XsTake 1 (HFSeq.Took qb) (len ga) (len ga + len gb) Reading false).
  go4 (XsAnswer 0 [one_l] false). go4 (XsWrite tl_). go4 (XcArrive come_). go4 (XcEnd ELost).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Theorem lost_conf Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 lost_.
Proof.
  destruct si as [z h]. pose proof (closed_run _ _ _ lost_run) as X. pose proof (local_of _ _ _ X) as S. apply bare_conf.
  - apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate.
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold lost_, asked_, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]; right.
    exists qa, [XsArrive (ga ++ gb)], 0, (len ga), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. refine (proj1 (crule_part Strict lost_) _). unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z' & m & E & _); discriminate E.
Qed.

(** ** The second *)
Definition rest1 : list xev := [XcStart 0 q1 g1 0; XcWrite g1; XsArrive g1; XsTake 0 (HFSeq.Took q1) 0 (len g1) Reading false; XsAnswer 0 [one_r] false; XsWrite t1_; XcArrive t1_; XcRead 0 r1 0 (len t1_) true MSend].
Lemma rest_run : exists b, XRun cl2 origin2 rest1 b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R. unfold rest1.
  go4 (XcStart 0 q1 g1 0). go4 (XcWrite g1). go4 (XsArrive g1). go4 (XsTake 0 (HFSeq.Took q1) 0 (len g1) Reading false). go4 (XsAnswer 0 [one_r] false). go4 (XsWrite t1_). go4 (XcArrive t1_). go4 (XcRead 0 r1 0 (len t1_) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Theorem rest_conf Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 rest1.
Proof.
  destruct si as [z h]. pose proof (closed_run _ _ _ rest_run) as X. pose proof (local_of _ _ _ X) as S. apply bare_conf.
  - apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate.
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold rest1, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]; right.
    exists q1, [XsArrive g1], 0, (len g1), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. refine (proj1 (crule_part Strict rest1) _). unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z' & m & E & St & _); try discriminate E.
    injection E as <- <- <- <- <-. vm_compute in St. discriminate St.
Qed.

(** ** What the client has of the first *)
Definition ans_l : HFContext.resp := mkResp 200 (rsp_fields rl_) (B "ab").
Lemma come_part : RspPart (B "GET") come_ (1, 200, B "OK", rsp_fields rl_) (B "ab").
Proof.
  assert (A : rhead_exec rlenient (S (len come_)) come_ = Ok (((1, 1), 200, B "OK"), rsp_fields rl_) (B "ab")) by (vm_compute; reflexivity).
  apply rhead_exec_sound in A. exists (B "ab"). split; [exact A|].
  destruct (framing_exec (rp_base rlenient) 1 (rsp_fields rl_) (B "ab")) as [[[b tr] f] r| | |] eqn:F; [|vm_compute in F; discriminate F..].
  pose proof (framing_exec_sound _ _ _ _ _ _ _ _ F) as (_ & _ & _ & K). split; [unfold RspFramed; eauto 6|]. apply RefStream.available_ok. vm_compute. reflexivity.
Qed.
Lemma come_open : Unended (B "GET") come_.
Proof.
  intros u z r h E O. pose proof (proj2 (O false) z) as O1. rewrite <- E in O1. destruct (resp_exec_complete rlenient false (B "GET") come_ r z h O1 (S (len come_)) (Nat.lt_succ_diag_r _)) as (r' & c' & X & _). vm_compute in X. discriminate X.
Qed.
Lemma same_plain l : forallb (fun f => forallb (fun b => negb (isSP b)) (snd f)) l = true -> forall l', fs_sim l l' -> l' = l.
Proof.
  induction l as [|[n v] l IH]; intros F l' S; inversion S as [|? [n' v'] ? ? [E1 E2] S']; subst; [reflexivity|]. cbn [forallb fst snd] in *. apply andb_true_iff in F as [F1 F2]. subst n'. rewrite <- (RefChunk.sq_plain _ _ F1 E2), (IH F2 _ S'). reflexivity.
Qed.
Lemma come_is mi st rs fs d : RspPart (B "GET") come_ (mi, st, rs, fs) d -> st = 200 /\ fs = rsp_fields rl_ /\ HFGiven.Starts d (B "abcd").
Proof.
  intros P. pose proof (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (text_l false) [])) as R.
  replace (tl_ ++ []) with (come_ ++ B "cd") in R by (vm_compute; reflexivity). destruct (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ P R) as (_ & E & _ & S & D). split; [now rewrite <- E|]. split; [|exact D].
  apply same_plain; [vm_compute; reflexivity|apply fs_sim_sym; exact S].
Qed.
Lemma front_of (rt a b : list rev1) t : conn rt = t -> rt = a ++ b -> conn a = firstn (len (conn a)) t.
Proof. intros <- ->. rewrite conn_app, firstn_app, firstn_all, Nat.sub_diag. symmetry. apply app_nil_r. Qed.
Lemma front_all (P : list xev -> bool) t : forallb (fun n => P (firstn n t)) (seq 0 (S (len t))) = true -> forall rt a b, conn rt = t -> rt = a ++ b -> P (conn a) = true.
Proof.
  intros F rt a b C E. rewrite (front_of rt a b t C E). apply (proj1 (forallb_forall _ _) F), in_seq. rewrite <- C, E, conn_app, length_app. lia.
Qed.
Definition hand_l (t : list xev) : bool := let k := fst (HFXRun.replay t) in match c_in k with [] => true | _ => (c_owner k =? 0) && bytes_eqb (c_in k) come_ && match nth_error (c_sent k) 0 with Some q => bytes_eqb (req_method q) (B "GET") | None => false end end.
Lemma cut_l rt a b n m z : conn rt = lost_ -> rt = a ++ b -> cut1 a n m z -> n = 0 /\ HFContext.status z = 200 /\ HFContext.rfields z = rsp_fields rl_ /\ HFGiven.Starts (HFContext.rbody z) (B "abcd").
Proof.
  intros C E (q & mi & st & rs & fs & d & -> & Q & P & _ & _ & ->). pose proof (front_all hand_l lost_ ltac:(vm_compute; reflexivity) _ _ _ C E) as H. unfold hand_l in H. change (fst (HFXRun.replay (conn a))) with (at_client a) in H.
  pose proof (TRFound.part_some _ _ _ _ P) as Ne. destruct (c_in (at_client a)) as [|c0 l] eqn:Ci; [now destruct Ne|]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2]. apply Nat.eqb_eq in H1. apply bytes_eqb_eq in H2. rewrite H1 in *. rewrite Q in H3. apply bytes_eqb_eq in H3. rewrite H2, H3 in P.
  destruct (come_is _ _ _ _ _ P) as (-> & -> & S). auto.
Qed.
Definition hand_r (t : list xev) : bool := let k := fst (HFXRun.replay t) in match c_in k with [] => true | _ => match nth_error (c_sent k) (c_owner k) with Some q => bytes_eqb (req_method q) (B "GET") && bytes_eqb (c_in k) t1_ | None => true end end.
Lemma none_r rt a b n m z : conn rt = rest1 -> rt = a ++ b -> ~ cut1 a n m z.
Proof.
  intros C E (q & mi & st & rs & fs & d & -> & Q & P & _ & U & _). pose proof (front_all hand_r rest1 ltac:(vm_compute; reflexivity) _ _ _ C E) as H. unfold hand_r in H. change (fst (HFXRun.replay (conn a))) with (at_client a) in H.
  pose proof (TRFound.part_some _ _ _ _ P) as Ne. rewrite Q in H. destruct (c_in (at_client a)) as [|c0 l] eqn:Ci; [now destruct Ne|]. apply andb_true_iff in H as [H1 H2]. apply bytes_eqb_eq in H1, H2. rewrite H1, H2 in U.
  refine (U t1_ [] r1 CKeep _ _); [symmetry; apply app_nil_r|exact (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) text_1)].
Qed.

(** ** The records, and the exchanges *)
Definition Filled (rt : list rev1) : Prop := conn rt = rest1 /\ forall p n, Takes rt p n <-> Filed_as rest1 p n.
Definition both1 (a b : list rev1) (c : bool) : list rev1 := if c then b else a.
Definition times_ (c : bool) (_ : nat) : nat := if c then 16 else 6.
Local Abbreviation all1 := (fun _ : bool => Http1).
Local Abbreviation sch := (fun _ : bool => http_).
Local Abbreviation alone := (fun (_ : bool) (_ _ : nat) => False).
Local Abbreviation Seen2 a b := (Seen_at rule_ cl2 origin2 FSH3Entry.base3 bool all1 sch (both1 a b) times_ alone).
Local Abbreviation begun_2 a b := (True_begun rule_ cl2 origin2 FSH3Entry.base3 bool all1 sch (both1 a b) times_).
Definition on_b : request := mkRequest (B "GET") (B "http://a/b") (1, 1) (req_fields qb) [] [].
Definition ex_l := Exch (on_wire qa) ans_l 5 10.
Definition ex_r := Exch (on_wire q1) (mkResp 206 (rsp_fields r1) (B "cd")) 15 17.
Lemma times_ok : Clocks bool times_. Proof. intros c a b L. apply Nat.le_refl. Qed.
Section Records.
Variables (a_ b_ : list rev1).
Hypothesis Ca : conn a_ = lost_.
Hypothesis Cb : Filled b_.
Lemma seen_l : Seen2 a_ b_ (false, 0) ex_l false.
Proof.
  exists a_, []. split; [symmetry; apply app_nil_r|]. split; [|split; [left; auto|intros j []]].
  assert (At : at_client a_ = fst (HFXRun.replay lost_)) by (unfold at_client; now rewrite Ca). split; [|split; [|split; [|split; [intros; cbn; lia|cbn; lia]]]].
  - exists (mkQinst 0 qa ga 0). change (nth_error (begun (conn a_)) 0 = Some (mkQinst 0 qa ga 0) /\ on_wire qa = ask1 http_ qa). rewrite Ca. split; vm_compute; reflexivity.
  - change (cut1 a_ 0 (B "GET") ans_l). exists qa, 1, 200, (B "OK"), (rsp_fields rl_), (B "ab"). rewrite At. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    replace (c_in (fst (HFXRun.replay lost_))) with come_ by (vm_compute; reflexivity). split; [exact come_part|]. split; [lia|]. split; [exact come_open|reflexivity].
  - exists tt, 0. change (hand1 a_ 0 tt 0). unfold hand1. rewrite At. split; [vm_compute; reflexivity|]. split; [apply Nat.leb_le|apply Nat.ltb_lt]; vm_compute; reflexivity.
Qed.
Lemma read_r : In (XcRead 0 r1 0 (len t1_) true MSend) (conn b_). Proof. rewrite (proj1 Cb). unfold rest1. cbn [In]. tauto. Qed.
Lemma only_r n w a z f m : In (XcRead n w a z f m) rest1 -> n = 0 /\ w = r1 /\ a = 0 /\ z = len t1_.
Proof. unfold rest1. cbn [In]. intros I. repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <- _ _; tauto|]). destruct I. Qed.
Lemma seen_r : Seen2 a_ b_ (true, 0) ex_r true.
Proof.
  exists b_, []. split; [symmetry; apply app_nil_r|]. split; [|split; [|intros j []]].
  - split; [|split; [|split; [|split; [intros; cbn; lia|cbn; lia]]]].
    + exists (mkQinst 0 q1 g1 0). change (nth_error (begun (conn b_)) 0 = Some (mkQinst 0 q1 g1 0) /\ on_wire q1 = ask1 http_ q1). rewrite (proj1 Cb). split; vm_compute; reflexivity.
    + exists r1, 0, (len t1_), MSend. split; [exact read_r|reflexivity].
    + exists tt, 0, r1, 0, (len t1_), MSend. split; [exact read_r|]. split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity].
  - right. intros [] p (w & a & z & m & J & L). change (In (XcRead 0 w a z true m) (conn b_)) in J. rewrite (proj1 Cb) in J. destruct (only_r _ _ _ _ _ _ J) as (_ & _ & -> & ->). change (Takes b_ p 0). apply (proj2 Cb). exists 0, (len t1_), true, false. split; [vm_compute; tauto|exact L].
Qed.

(** ** The worlds: /b is "abcd"; /a is [own], and later something else *)
Definition at_b (q : request) : bool := match target_of q with Some tg => bytes_eqb (HFOrigin.i_path tg) (B "/b") | None => false end.
Definition World (own : bytes) : world := fun t q => Some (if at_b q then shown_ strong_v (B "abcd") else if t <? 20 then shown_ strong_v own else new_).
Lemma world_strong own : Strong_res (World own).
Proof.
  intros t t' q q' tg r r' e Tq Tq' E E' T T' _. unfold World, at_b in *. rewrite Tq in E. rewrite Tq' in E'. injection E as <-. injection E' as <-. unfold tag_is in *. destruct (bytes_eqb _ _); [reflexivity|]. destruct (t <? 20), (t' <? 20); try reflexivity; cbn in T, T'; rewrite <- T in T'; discriminate T'.
Qed.
Lemma world_dated own sec Sel : Dated_world (World own) sec Sel.
Proof. intros t q r l E L. unfold World in E. injection E as <-. destruct (at_b q); [discriminate L|]. destruct (t <? 20); discriminate L. Qed.
Lemma world_ranged own : Ranged_world (World own).
Proof. intros t b q (_ & U & _). unfold World, at_b, target_of. now rewrite U. Qed.
Lemma asked_l a b j q : a_ = a ++ b -> SKCacheLink.Req (reads1_cut rule_ cl2 origin2 http_) a j q -> (j = 0 /\ q = on_wire qa) \/ (j = 1 /\ q = on_b).
Proof.
  intros E (y & N & ->). change (nth_error (begun (conn a)) j = Some y) in N. assert (N' : nth_error (begun lost_) j = Some y).
  { rewrite <- Ca, E, conn_app, TRLinks.begun_app, nth_error_app1; [exact N|]. apply nth_error_Some. congruence. }
  assert (Bg : begun lost_ = [mkQinst 0 qa ga 0; mkQinst 1 qb gb (len ga)]) by (vm_compute; reflexivity). rewrite Bg in N'. destruct j as [|[|j]]; cbn in N'; [injection N' as <-; left; split; [reflexivity|vm_compute; reflexivity]|injection N' as <-; right; split; [reflexivity|vm_compute; reflexivity]|]. destruct j; discriminate N'.
Qed.
Lemma asked_r a b j q : b_ = a ++ b -> SKCacheLink.Req (reads1_cut rule_ cl2 origin2 http_) a j q -> q = on_wire q1.
Proof.
  intros E (y & N & ->). change (nth_error (begun (conn a)) j = Some y) in N. assert (N' : nth_error (begun rest1) j = Some y).
  { rewrite <- (proj1 Cb), E, conn_app, TRLinks.begun_app, nth_error_app1; [exact N|]. apply nth_error_Some. congruence. }
  assert (Bg : begun rest1 = [mkQinst 0 q1 g1 0]) by (vm_compute; reflexivity). rewrite Bg in N'. destruct j as [|j]; cbn in N'; [injection N' as <-; vm_compute; reflexivity|]. destruct j; discriminate N'.
Qed.
(** The origin is honest if each thing that was made was for a resource that
    has "abcd", and /a has "cd" at the end. *)
Lemma begun_true own x y : own = [x; y; "c"%byte; "d"%byte] -> (forall a b k j u, a_ = a ++ b -> Mk (reads1_cut rule_ cl2 origin2 http_) a k j u -> j = 0 -> own = B "abcd") -> begun_2 a_ b_ (World own) 2027.
Proof.
  intros Ow Src q g a' e (c & a & b & E & j & n & m & i0 & p & k & u & Rq & An & _ & _ & _ & M & -> & _). destruct c.
  - change (b_ = a ++ b) in E. destruct e; [|destruct (none_r b_ a b n m a' (proj1 Cb) E An)]. change (ans1 a n m a') in An. destruct An as (w & s & z & md & J & ->). assert (J' : In (XcRead n w s z true md) rest1) by (rewrite <- (proj1 Cb), E, conn_app; apply in_or_app; now left).
    destruct (only_r _ _ _ _ _ _ J') as (_ & -> & _). change (Req (reads1_cut rule_ cl2 origin2 http_) a j q) in Rq. pose proof (asked_r _ _ _ _ E Rq) as ->. exists (mkResp 206 (rsp_fields r1) (B "cd")). split; [split; [reflexivity|]; split; [reflexivity|]; exists []; split; [symmetry; apply app_nil_r|reflexivity]|].
    apply (true_206 _ _ _ _ (shown_ strong_v own) _ 2 3 (Range.CRSat 2 3 4)); [reflexivity|apply tells_; vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|left; rewrite Ow; reflexivity|vm_compute; reflexivity|rewrite Ow; split; [vm_compute; reflexivity|cbn; lia]].
  - change (a_ = a ++ b) in E. destruct e.
    + change (ans1 a n m a') in An. destruct An as (w & s & z & md & J & _). assert (J' : In (XcRead n w s z true md) lost_) by (rewrite <- Ca, E, conn_app; apply in_or_app; now left). exfalso. unfold lost_, asked_ in J'. cbn [app In] in J'. repeat (destruct J' as [J'|J']; [discriminate J'|]). destruct J'.
    + change (Req (reads1_cut rule_ cl2 origin2 http_) a j q) in Rq. change (Mk (reads1_cut rule_ cl2 origin2 http_) a k j u) in M. change (cut1 a n m a') in An. destruct (cut_l a_ a b n m a' Ca E An) as (_ & St & Fs & (z & Bo)).
      exists (mkResp 200 (rsp_fields rl_) (B "abcd")). split; [split; [exact St|]; split; [exact Fs|]; exists z; split; [exact Bo|intros X; discriminate X]|].
      apply (true_200 _ _ _ _ (shown_ strong_v (B "abcd"))); [|apply tells_; vm_compute; reflexivity|reflexivity|reflexivity|right; vm_compute; reflexivity|exact dec_one].
      destruct (asked_l _ _ _ _ E Rq) as [(J & ->)|(J & ->)]; [|reflexivity]. pose proof (Src _ _ _ _ _ E M J) as ->. reflexivity.
Qed.

(** ** The cache *)
Definition bit_l : @bit (bool * nat) := Bit (false, 0) ex_l false [CacheMore.mkPiece 0 (B "ab")].
Definition bit_r : @bit (bool * nat) := Bit (true, 0) ex_r true [CacheMore.mkPiece 2 (B "cd")].
Definition alone_l : @group (bool * nat) := Group (HFCacheRangeInvalidation.Slot tg_1 (record_of ex_l) false) bit_l [] [] 0.
Local Abbreviation raw := HFCacheRangeEx.raw.
Definition whole_ strict : @group (bool * nat) := joined strict (Cache.mkSt (Cache.s_uri (g_st alone_l)) (B "GET") (Cache.s_req (g_st alone_l)) 200 (HFCacheRangeUnion.overlay raw (Cache.s_resp (g_st alone_l)) (HFContext.rfields (x_ans ex_r))) 15 17) bit_r alone_l [].
Definition notes_ : list (@pnote (bool * nat)) := [PNote 17 (SKPartRun.PTook (true, 0) ex_r true) [alone_l]; PNote 10 (SKPartRun.PTook (false, 0) ex_l false) []].
Local Abbreviation cap_ := (HFCacheRange.byte_cache HFCacheRangeEx.clocked).
Local Abbreviation No := (fun (_ : bool * nat) (_ : nat) => False).
Section Bits.
Import HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFMedia HFMultipart HFReceive HFRepr HFCacheRange HFCacheRangeEx HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx.
Local Abbreviation rl := SKReuseEx.rl.
Lemma new_l : New_bit rl cap_ (false, 0) ex_l false bit_l.
Proof.
  exists client, raw, false, False, (rfields (x_ans ex_l)), (Some (HFCacheRange.Entry 200 (rfields (x_ans ex_l)) [mkPiece 0 (B "ab")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of ex_l) raw false False cap_ (x_ask ex_l) (x_ans ex_l) false (HFCacheRange.Entry 200 (rfields (x_ans ex_l)) [mkPiece 0 (B "ab")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now left].
  - split; [now apply interrupted_get|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma new_r : New_bit rl cap_ (true, 0) ex_r true bit_r.
Proof.
  exists client, raw, false, False, (rfields (x_ans ex_r)), (Some (HFCacheRange.Entry 206 (rfields (x_ans ex_r)) [mkPiece 2 (B "cd")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of ex_r) raw false False cap_ (x_ask ex_r) (x_ans ex_r) true (HFCacheRange.Entry 206 (rfields (x_ans ex_r)) [mkPiece 2 (B "cd")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (2, B "cd"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma join_two : Joins raw bit_r strong_v alone_l [].
Proof.
  constructor.
  - split; vm_compute; reflexivity.
  - split; [split; [vm_compute; reflexivity|now right]|vm_compute; reflexivity].
  - intros H [<-|[]]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. constructor; [split; [vm_compute; reflexivity|now left]|constructor].
  - intros H [].
  - apply raw_updates.
Qed.
Lemma quiet_2 t ex c : HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask ex))) = true -> @Swept_g (bool * nat) no_extensions t ex c c.
Proof.
  intros Sf. unfold Swept_g. destruct (target_of _) as [tg|]; [|reflexivity]. exists []. assert (Q : forall G : @group (bool * nat), ~ chosen no_extensions (req_method (x_ask ex)) (status (x_ans ex)) tg [] (g_id G)) by (intros G (F & _); unfold fires in F; rewrite Sf in F; discriminate F).
  induction c as [|G c IH]; [constructor|]. apply GW_keep; [apply Q|exact IH].
Qed.
Definition asks_all := Want whole_ask 11.
(** The acts of the cache, and the answer. *)
Lemma mended strict obs : let G := whole_ strict in prun (Seen2 a_ b_) rl SKReuseEx.sure no_extensions strict cap_ notes_ 17 [G] /\ Strong_checks notes_ /\ PGrant No rl strict notes_ 17 [G] asks_all obs G (s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_of G (B "abcd").
Proof.
  cbv zeta. split; [|split; [|split; [|split]]].
  - eapply PR_step with (t0 := 10); [eapply PR_step with (t0 := 0); [constructor|lia|]|lia|].
    + eapply P_took with (c0 := []); [exact seen_l|reflexivity|apply quiet_2; vm_compute; reflexivity|]. apply (St_new rl strict cap_ (false, 0) ex_l false [] bit_l tg_1); [exact new_l|vm_compute; reflexivity].
    + eapply P_took with (c0 := [alone_l]); [exact seen_r|reflexivity|apply quiet_2; vm_compute; reflexivity|]. apply (St_join rl strict cap_ (true, 0) ex_r true [alone_l] bit_r raw strong_v _ alone_l [] []); [exact new_r|exact join_two|exact (H_over raw ex_r alone_l [] eq_refl)|apply incl_refl|intros ? []].
  - intros t b y ey ch c [I|[I|[]]]; discriminate I.
  - split; [cbn; lia|]. split.
    + split; [apply SKReuseEx.key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [now left|]. split; [|reflexivity]. exists (true, 0), ex_r, true, [mkPiece 2 (B "cd")], [], [alone_l], [PNote 10 (SKPartRun.PTook (false, 0) ex_l false) []]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      intros n N _. change (field_values n [(B "Host", B "a"); (B "Range", B "bytes=2-3")] = field_values n [(B "Host", B "a")]). unfold field_values. cbn [filter map fst snd].
      assert (Z : bytes_eqb (lower (B "Range")) n = false); [|rewrite Z; reflexivity]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. symmetry. exact E.
    + intros G' o g (_ & _ & H). assert (Q : In G' [whole_ strict]); [|destruct Q as [<-|[]]; apply Nat.le_refl]. destruct g; [|exact (proj1 H)..]. destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _) & _). discriminate E.
  - constructor; [split; [vm_compute; reflexivity|now left]|]. constructor; [split; [vm_compute; reflexivity|now right]|constructor].
  - split; [exact (joins_two (B "ab") (B "cd"))|]. exists bit_l. split; [now left|]. left; apply (T_all _ 4); vm_compute; reflexivity.
Qed.
End Bits.
End Records.

Local Abbreviation cap_ := (HFCacheRange.byte_cache HFCacheRangeEx.clocked).
Local Abbreviation No := (fun (_ : bool * nat) (_ : nat) => False).
Local Abbreviation rl := SKReuseEx.rl.
Local Abbreviation reg := HFCacheRangeEx.no_extensions.

(** ** Rightly *)
Lemma formal_send : Formal (mkS WSend HSent) CFiles.
Proof. apply formal_is. auto. Qed.
Lemma backed_of t : (forall Ls Lc si ci, Conf Ls Lc si ci cl2 origin2 t) -> exists rt, conn rt = t /\ (exists b, RRun rule_ cl2 origin2 rt b) /\ Ends1 cl2 origin2 rt /\ forall p n, Takes rt p n <-> Filed_as t p n.
Proof.
  intros C. destruct (make_there LMust LMust (mkS WSend HSent) CFiles formal_send cl2 origin2 t ltac:(discriminate) (C _ _ _ _)) as (rt & by_ & E & Cf & K & H & _ & T). exists rt. split; [exact E|]. split; [exact (proj1 Cf)|]. split; [|exact T].
  exists LMust, LMust, (mkS WSend HSent), CFiles, by_. split; [exact formal_send|auto].
Qed.
Theorem mended_right Sel strict obs : exists a b : list rev1, let T := both1 a b in let G := whole_ strict in
  conn a = lost_ /\ conn b = rest1 /\ Runs_ rule_ cl2 origin2 bool all1 T /\ (forall c, Backed cl2 origin2 Http1 (T c)) /\ Clocks bool times_ /\ begun_2 a b (World (B "abcd")) 2027 /\ Strong_res (World (B "abcd")) /\ Ranged_world (World (B "abcd")) /\
  (forall sec, Dated_world (World (B "abcd")) sec Sel) /\
  Put_ cl2 origin2 FSH3Entry.base3 bool all1 sch T times_ alone (false, 0) ex_l false /\ Put_ cl2 origin2 FSH3Entry.base3 bool all1 sch T times_ alone (true, 0) ex_r true /\
  hrun (Seen2 a b) rl SKReuseEx.sure reg strict cap_ Sel notes_ 17 [G] /\ HGrant No rl SKReuseEx.sure strict Sel notes_ 17 [G] asks_all obs G (Cache.s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_by G (B "abcd") /\
  World (B "abcd") 16 whole_ask = Some (shown_ strong_v (B "abcd")).
Proof.
  destruct (backed_of _ lost_conf) as (a & Ca & Ra & Ea & _). destruct (backed_of _ rest_conf) as (b & Cb & Rb & Eb & Tb). exists a, b. cbv zeta. pose proof (conj Cb Tb : Filled b) as Fb.
  assert (Rs : Runs_ rule_ cl2 origin2 bool all1 (both1 a b)) by (intros [|]; (split; [assumption|exact I])). assert (Bk : forall c, Backed cl2 origin2 Http1 (both1 a b c)) by (intros [|]; assumption).
  destruct (mended a b Ca Fb strict obs) as (R & Sc & Gr & Bg & Wh).
  split; [exact Ca|]. split; [exact Cb|]. split; [exact Rs|]. split; [exact Bk|]. split; [exact times_ok|]. split; [apply (begun_true a b Ca Fb _ "a"%byte "b"%byte); auto|]. split; [apply world_strong|]. split; [apply world_ranged|].
  split; [intros sec; apply world_dated|].
  split; [apply (seen_put cl2 origin2 FSH3Entry.base3 bool all1 sch _ _ _ Rs Bk); exact (seen_l a b Ca)|]. split; [apply (seen_put cl2 origin2 FSH3Entry.base3 bool all1 sch _ _ _ Rs Bk); exact (seen_r a b Fb)|].
  split; [exact (old_hist _ _ _ _ _ _ _ no_sure _ _ _ R Sc)|]. split; [exact (old_grant _ _ _ _ _ _ _ _ no_sure _ _ _ _ _ _ _ _ _ R Sc Gr)|]. split; [exact Bg|]. split; [|reflexivity].
  split; [exact (proj1 Wh)|]. exists bit_l. split; [now left|]. left. split; [split; [apply R_200; reflexivity|intros _ X; discriminate X]|]. left. apply (T_all _ 4); vm_compute; reflexivity.
Qed.

(** ** The same, with what was made for /b in the first place *)
Definition crossed : list rev1 := map ROf asked_ ++ made_for 1 (len tl_) ++ [RWrite tl_ (seq 0 (len tl_))] ++ map ROf [XcArrive come_; XcEnd ELost].
Lemma crossed_conn : conn crossed = lost_. Proof. vm_compute. reflexivity. Qed.
Lemma crossed_run : exists b, RRun rule_ cl2 origin2 crossed b.
Proof.
  destruct lost_run as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite crossed_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold crossed. rewrite !app_assoc.
  apply told_ofs; [|reflexivity]. apply told_write; [|apply Nat.leb_le; vm_compute; reflexivity]. apply told_made; [|apply Nat.ltb_lt; vm_compute; reflexivity]. apply (told_ofs []); [constructor|reflexivity].
Qed.
Lemma crossed_fine a b : crossed = a ++ b -> ~ FSCandState.Viol rule_ cl2 origin2 a.
Proof.
  intros E V. destruct crossed_run as (s & R). rewrite E in R. destruct (rrun_start cl2 origin2 _ _ _ R) as (s1 & R1).
  assert (C : Conf LMust LMust (mkS WSend HSent) CFiles cl2 origin2 (conn a)) by (apply (conf_front _ _ _ _ _ _ _ (conn b)); rewrite <- conn_app, <- E, crossed_conn; apply lost_conf).
  destruct (conf_fine LMust LMust (mkS WSend HSent) CFiles cl2 origin2 (conn a) eq_refl (conf_straight LMust LMust (mkS WSend HSent) CFiles _ _ _ eq_refl (or_intror eq_refl) C) C) as (W & _ & _).
  apply (viol_is cl2 origin2 _ _ R1 W) in V. destruct V as (p & n & _ & T & _).
  assert (F : forallb (fun e => match e with RTake _ _ => false | _ => true end) crossed = true) by (vm_compute; reflexivity).
  assert (I : In (RTake p n) crossed) by (rewrite E; apply in_or_app; left; exact T). apply (proj1 (forallb_forall _ _) F) in I. discriminate I.
Qed.
Lemma crossed_trusted : Trusted_of rule_ cl2 origin2 Http1 crossed.
Proof.
  split; [|exact I]. split; [exact (crossed_fine crossed [] (eq_sym (app_nil_r _)))|].
  change (~ FSCandState.Unsettled (conn crossed)). rewrite crossed_conn. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.
Lemma crossed_mk a b k j u : crossed = a ++ b -> Mk (reads1_cut rule_ cl2 origin2 http_) a k j u -> j = 1.
Proof.
  intros E (t1 & Ea & _). assert (F : forallb (fun e => match e with RMake (Some j) => j =? 1 | _ => true end) crossed = true) by (vm_compute; reflexivity).
  assert (I : In (RMake (Some j)) crossed) by (rewrite E, Ea; apply in_or_app; left; apply in_or_app; right; now left). apply (proj1 (forallb_forall _ _) F) in I. apply Nat.eqb_eq. exact I.
Qed.
(** The record says for which request each octet that came was made. *)
Theorem crossed_source p : p < len come_ -> exists k, Octet crossed p k /\ Right crossed k 1 /\ ~ Right crossed k 0.
Proof.
  intros L. assert (F : forallb (fun p => match nth_error (labels crossed) p with Some k => match nth_error (makes crossed) k with Some (Some 1) => true | _ => false end | None => false end) (seq 0 (len come_)) = true) by (vm_compute; reflexivity).
  assert (I : In p (seq 0 (len come_))) by (apply in_seq; lia). apply (proj1 (forallb_forall _ _) F) in I. cbv beta in I. destruct (nth_error (labels _) p) as [k|] eqn:N; [|discriminate I]. destruct (nth_error (makes _) k) as [[[|[|j]]|]|] eqn:M; try discriminate I.
  exists k. split; [exact N|]. unfold Right. rewrite M. split; [reflexivity|discriminate].
Qed.
Lemma crossed_off a b : crossed = a ++ b -> forall n ex, ~ (Log_front _ (reads1_cut rule_ cl2 origin2 http_) (fun _ => 6) a n ex /\ SKCut.Grounded _ (reads1_cut rule_ cl2 origin2 http_) a n).
Proof.
  intros E n ex ((_ & An & (s & p & O) & _) & G). destruct (cut_l crossed a b n (req_method (x_ask ex)) (x_ans ex) crossed_conn E An) as (-> & _). destruct (G _ _ O) as (k & t0 & _ & M & _). discriminate (crossed_mk _ _ _ _ _ E M).
Qed.
(** /a is "xycd" here, and /b is "abcd". *)
Definition own_x : bytes := B "xycd".
Theorem mended_wrong strict obs : exists b : list rev1, let T := both1 crossed b in let G := whole_ strict in
  (forall Ls Lc si ci c, Conf Ls Lc si ci cl2 origin2 (conn (T c))) /\ conn crossed = lost_ /\ conn b = rest1 /\ Runs_ rule_ cl2 origin2 bool all1 T /\ Trusted_all rule_ cl2 origin2 bool all1 T /\ (forall c x y, T c = x ++ y -> ~ FSCandState.Viol rule_ cl2 origin2 x) /\
  Clocks bool times_ /\ begun_2 crossed b (World own_x) 2027 /\ Strong_res (World own_x) /\ Ranged_world (World own_x) /\
  prun (Seen2 crossed b) rl SKReuseEx.sure reg strict cap_ notes_ 17 [G] /\ Strong_checks notes_ /\ PGrant No rl strict notes_ 17 [G] asks_all obs G (Cache.s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_of G (B "abcd") /\
  (forall t s, World own_x t whole_ask = Some s -> sh_body s <> B "abcd") /\
  ~ Turned rule_ cl2 origin2 FSH3Entry.base3 http_ Http1 crossed /\ (forall Ls Lc si ci by_, Formal si ci -> Conf21 Ls Lc si ci cl2 origin2 crossed -> ~ Serves1 by_ crossed) /\
  forall n ex e, ~ Put_ cl2 origin2 FSH3Entry.base3 bool all1 sch T times_ alone (false, n) ex e.
Proof.
  destruct (backed_of _ rest_conf) as (b & Cb & Rb & Eb & Tb). exists b. cbv zeta. pose proof (conj Cb Tb : Filled b) as Fb. destruct (mended crossed b crossed_conn Fb strict obs) as (R & Sc & Gr & Bg & Wh).
  assert (Nt : ~ Turned rule_ cl2 origin2 FSH3Entry.base3 http_ Http1 crossed).
  { intros Tu. destruct (seen_l crossed b crossed_conn) as (a & z & E & L & _). change (crossed = a ++ z) in E. apply (crossed_off a z E 0 ex_l). split; [exact L|]. exact (Tu eq_refl a z 0 _ _ E (proj1 (proj2 L))). }
  destruct (ends_sound cl2 origin2 FSH3Entry.base3 http_ b Eb) as (Vb & _).
  split; [intros Ls Lc si ci [|]; cbn [both1]; [rewrite Cb; apply rest_conf|rewrite crossed_conn; apply lost_conf]|]. split; [exact crossed_conn|]. split; [exact Cb|].
  split; [intros [|]; (split; [first [exact Rb|exact crossed_run]|exact I])|].
  split; [intros [|]; [|exact crossed_trusted]; split; [|exact I]; split; [exact (Vb b [] (eq_sym (app_nil_r _)))|change (~ FSCandState.Unsettled (conn b)); rewrite Cb; apply settled_full; intros g Ig; vm_compute in Ig; destruct Ig as [<-|[]]; apply Nat.leb_le; vm_compute; reflexivity]|].
  split; [intros [|] x y E; [exact (Vb x y E)|exact (crossed_fine x y E)]|]. split; [exact times_ok|].
  split; [apply (begun_true crossed b crossed_conn Fb _ "x"%byte "y"%byte); [reflexivity|]; intros a z k j u E M J; rewrite (crossed_mk _ _ _ _ _ E M) in J; discriminate J|].
  split; [apply world_strong|]. split; [apply world_ranged|]. split; [exact R|]. split; [exact Sc|]. split; [exact Gr|]. split; [exact Bg|]. split; [exact Wh|].
  split; [intros t s E; unfold World in E; replace (at_b whole_ask) with false in E by (vm_compute; reflexivity); injection E as <-; destruct (t <? 20); discriminate|].
  split; [exact Nt|]. split; [intros Ls Lc si ci by_ F C; exact (unturned_breaks cl2 origin2 _ _ _ Nt _ _ _ _ _ F C)|].
  intros n ex e (a & z & E & L & _ & _ & G). change (crossed = a ++ z) in E. destruct e; [|exact (crossed_off a z E n ex (conj L G))].
  destruct L as (_ & (w & s & y & m & J & _) & _). change (In (XcRead n w s y true m) (conn a)) in J. assert (J' : In (XcRead n w s y true m) lost_) by (rewrite <- crossed_conn, E, conn_app; apply in_or_app; now left). unfold lost_, asked_ in J'. cbn [app In] in J'. repeat (destruct J' as [J'|J']; [discriminate J'|]). destruct J'.
Qed.
