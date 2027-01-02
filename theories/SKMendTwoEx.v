(** * SK-Q7-E3-C3 (file SKMendTwoEx): a pushed response over HTTP/2 that was
      cancelled, and a cache that goes on with it (T149)

    One connection.  On stream 1 the client asks for http://b/; with the
    promise of http://a/ the server takes stream 2.  It says the 200 and "ab"
    of four octets there, begins its response on stream 1, and resets stream
    2.  The client asks for the rest of http://a/ on stream 3, and the 206
    comes there with the rest of the response on stream 1 in between
    ([mend_moves]).  So there are a push, a cancellation and responses at the
    same time.

    - [two_mended]: every condition of [SKHistLink.all_at_once] holds, with
      [SKCutLink.Prompted_], so the times of sending count for the pushed
      response too; what broke off cannot be put down as a whole; and the
      cache answers a GET for http://a/ with what the resource is.

    Times are not on the wire; the clock is chosen here.  An execution of the
    model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFOrigin HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx.
From FvHttp Require Import TRGate TRTalk TRLink FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext HFH2Frames HFH2Fields HFH2Message HFH2Examples FSH3Push FSH3Entry QARead HFServerConn HFClientConn Cache HFCachePolicyUse.
From FvHttp Require Import SKPart SKPartRun SKPartLink SKCut SKCutLink SKTurn SKHistRun SKHistLink SKMendEx.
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

(** ** The connection *)
Definition cut_moves := hello_ ++ passes Client (HFXH2Ex.head_ 1 5 (HFXH2Ex.get_ ++ HFXH2Ex.auth (B "b"))) ++ passes Server (promise_ 1 2 (HFXH2Ex.get_ ++ HFXH2Ex.auth (B "a"))) ++
  passes Server (HFXH2Ex.head_ 2 4 (HFXH2Ex.ok_ ++ map o [92; 1; 52; 98; 3; 34; 118; 34])) ++ passes Server (HFXH2Ex.data_ 2 0 (B "ab")) ++ passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.reset_ 2 8).
Definition mend_moves := cut_moves ++
  passes Client (HFXH2Ex.head_ 3 5 (HFXH2Ex.get_ ++ HFXH2Ex.auth (B "a") ++ map o [114; 9] ++ B "bytes=2-3")) ++ passes Server (HFXH2Ex.head_ 3 4 (map o [138; 190; 94; 11] ++ B "bytes 2-3/4")) ++
  passes Server (HFXH2Ex.data_ 1 1 (B "next")) ++ passes Server (HFXH2Ex.data_ 3 1 (B "cd")).
Definition mend_c : list iev := Eval vm_compute in trace_ mend_moves.
Lemma mend_is : mend_c = trace_ mend_moves. Proof. vm_compute. reflexivity. Qed.
Theorem mend_conf v r : PConf v r lims tops mend_c.
Proof. rewrite mend_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
(** Each response is made when its request is there, or promised; what was
    pushed is taken after the reset, and before the second request. *)
Definition lanes_m (a : nat) : nat := if a <? 72 then 0 else if a <? 82 then 1 else if a <? 95 then 0 else if a <? 119 then 2 else if a <? 132 then 1 else 2.
Definition makes_m (n : nat) : list (option nat) := if n =? 20 then [Some 2] else if n =? 32 then [Some 1] else if n =? 44 then [Some 3] else [].
Definition whole_m : list rev2 := Eval vm_compute in SKH2PushEx.weave makes_m lanes_m [] mend_c.
Definition two_ : list rev2 := firstn 42 whole_m ++ use 43 72 2 ++ use 72 82 1 ++ skipn 42 whole_m ++ use 119 132 1 ++ use 95 119 3 ++ use 132 143 3.
Lemma two_wire : conn two_ = mend_c. Proof. vm_compute. reflexivity. Qed.
Lemma two_hconn : hconn (lift two_) = mend_c. Proof. exact (eq_trans (lift_conn _) two_wire). Qed.
Definition k_m : nat := 81.
Definition clk_m (n : nat) : nat := if n <? k_m then 6 else 16.
Lemma clk_m_ok : Clock clk_m. Proof. intros a b L. unfold clk_m. destruct (a <? k_m) eqn:A, (b <? k_m) eqn:B'; try lia. apply Nat.ltb_ge in A. apply Nat.ltb_lt in B'. lia. Qed.
Lemma clk_m_in n : 6 <= clk_m n <= 16. Proof. unfold clk_m. destruct (n <? k_m); lia. Qed.
Theorem two_formal v r ru cc sc : HConf v r lims tops (lift two_) /\ forall x y, lift two_ = x ++ y -> Trusted_of ru cc sc Http2 x.
Proof.
  pose proof (goes_pconf two_ _ v r ltac:(vm_compute; reflexivity) two_wire (mend_conf v r)) as C. pose proof C as ((s & R) & _). pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (F : By_filing two_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source two_) by (apply ownb_ok; vm_compute; reflexivity).
  split; [exact Ch|]. apply (trusted23 _ _ _ _ _ Ch (lift_lane _ F)). apply serves_back. split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)].
Qed.

(** ** The messages *)
Definition f_begin : list field := status_ (B "200") ++ v_begin.
Definition f_rest : list field := status_ (B "206") ++ v_rest.
Definition q_rest : list field := get_by (B "a") ++ want_rest.
Lemma v_200 : HFH2Fields.valid base (HFH2Fields.Response 200) f_begin.
Proof. HFH2Examples.valid_section (status_ (B "200")) v_begin. exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate]. Qed.
Lemma v_206 : HFH2Fields.valid base (HFH2Fields.Response 206) f_rest.
Proof. HFH2Examples.valid_section (status_ (B "206")) v_rest. exists (B "206"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate]. Qed.
Lemma v_ask : HFH2Fields.valid base (HFH2Fields.Request (B "GET")) q_rest.
Proof.
  HFH2Examples.valid_section (get_by (B "a")) want_rest.
  split; [reflexivity|]. left. split; [discriminate|]. split; [apply matchb_spec; reflexivity|]. exists (B "http"), (B "/"). split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  left. split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|]. constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
Definition head_on (i : nat) : list field := match i with 1 => status_ (B "200") | 2 => f_begin | _ => f_rest end.
Definition code_on (i : nat) : nat := match i with 1 | 2 => 200 | _ => 206 end.
Definition piece_on (i : nat) : bytes := match i with 1 => B "next" | 2 => B "ab" | _ => B "cd" end.
Definition full_on (i : nat) : HFContext.resp := match i with 1 => mkResp 200 [] (B "next") | 2 => mkResp 200 v_begin (B "abcd") | _ => mkResp 206 v_rest (B "cd") end.
Definition asks_on (i : nat) : list field := match i with 1 => get_by (B "b") | 2 => get_by (B "a") | _ => q_rest end.
Definition spot_on (i : nat) : nat := match i with 1 => 33 | 2 => 20 | _ => 85 end.
Definition One_of (i : nat) : Prop := i = 1 \/ i = 2 \/ i = 3.
Lemma heard_is i : One_of i -> FSH2Msg.heard_on Client i mend_c = [HFH2Frames.Head false (head_on i); HFH2Frames.Chunk (negb (i =? 2)) (piece_on i)].
Proof. intros [->|[->| ->]]; vm_compute; reflexivity. Qed.
Lemma heard_else i : ~ One_of i -> FSH2Msg.heard_on Client i mend_c = [].
Proof. intros N. apply (else_quiet [1; 2; 3]); [vm_compute; reflexivity|]. intros [<-|[<-|[<-|[]]]]; apply N; unfold One_of; auto. Qed.
Lemma status_is i st : One_of i -> HFH2Fields.valid base (HFH2Fields.Response st) (head_on i) -> st = code_on i.
Proof. intros [->|[->| ->]] V; eapply HFH2Fields.status_unique; try exact V; [exact (proj1 (ok_response []))|exact v_200|exact v_206]. Qed.
Lemma one_head f gs es c fl g d infos : infos ++ HFH2Frames.Head f gs :: es ++ d = [HFH2Frames.Head false g; HFH2Frames.Chunk fl c] -> infos = [] /\ f = false /\ gs = g /\ (es = [] \/ es = [HFH2Frames.Chunk fl c]).
Proof.
  destruct infos as [|x [|y infos]]; cbn; intros E; [|discriminate E|destruct infos; discriminate E]. injection E as -> -> E. repeat (split; [reflexivity|]). destruct es as [|e [|e' es]]; [now left|injection E as -> _; now right|destruct es; discriminate E].
Qed.
Lemma asked_is a b i m fs d : mend_c = a ++ b -> One_of i -> Asked_on a i m fs d -> fs = asks_on i.
Proof.
  intros E D A. assert (S : forall j, j = 1 \/ j = 3 -> FSH2Msg.said_on Client j mend_c = [HFH2Frames.Head true (asks_on j)]) by (intros j [->| ->]; vm_compute; reflexivity).
  assert (Cl : forall j fin es, (j = 1 \/ j = 3) -> FSH2Msg.said_on Client j a = HFH2Frames.Head fin fs :: es -> fs = asks_on j).
  { intros j fin es J A1. pose proof (S j J) as H. rewrite E, said_on_app, A1 in H. injection H as _ -> _. reflexivity. }
  destruct D as [->|[->| ->]].
  - destruct A as ((_ & fin & es & A & _) & _). eapply Cl; [auto|exact A].
  - destruct A as (_ & _ & j & txt & kp & I). assert (J : In (IRead Client txt (Some (j, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise 2) fs))) kp) mend_c) by (rewrite E; apply in_or_app; now left).
    unfold mend_c in J. cbn [In] in J. repeat (destruct J as [J|J]; [try discriminate J; injection J; intros; subst; vm_compute; reflexivity|]). destruct J.
  - destruct A as ((_ & fin & es & A & _) & _). eapply Cl; [auto|exact A].
Qed.

(** ** What the origin made *)
Lemma made_there ru cc sc e a b q g r : lift two_ = a ++ b -> Gen _ (reads_at ru cc sc FSH3Entry.base3 [] Http2 e) a clk_m q g r ->
  exists i, One_of i /\ g = clk_m (spot_on i) /\ req_target q = req_target (ask_of (B "GET") (asks_on i) []) /\ Received (full_on i) r e.
Proof.
  intros E (j & n & m & [] & p & k & t0 & Rq & An & Oo & _ & Oc & M & -> & _).
  assert (Rq' : SKCacheLink.req2 a j q) by (destruct e; exact Rq). assert (O' : SKCacheLink.octs2 a n tt p) by (destruct e; exact Oo). assert (Oc' : Octet2 a p k) by (destruct e; exact Oc). assert (M' : exists x, j = code2 x /\ Made2 a k (Some x) t0) by (destruct e; exact M). clear Rq Oo Oc M.
  destruct Rq' as (jj & m0 & fs & d & -> & A & ->). destruct O' as (i & -> & O). destruct M' as (x & Ex & M). apply code2_inj in Ex as <-.
  assert (Ec : mend_c = hconn a ++ hconn b) by (rewrite <- hconn_app, <- E; symmetry; exact two_hconn).
  assert (Ow : In p (octets two_ i)) by (apply octets_are; rewrite E; unfold Octs2; rewrite hconn_app; apply held_more; exact O).
  assert (Hh : FSH2Msg.heard_on Client i (hconn a) ++ FSH2Msg.heard_on Client i (hconn b) = FSH2Msg.heard_on Client i mend_c) by (now rewrite <- heard_on_app, <- Ec).
  assert (Ne : exists infos f gs es, FSH2Msg.heard_on Client i (hconn a) = infos ++ HFH2Frames.Head f gs :: es).
  { destruct e; [destruct An as (i' & st & gs & Q & (_ & _ & _ & infos & f & es & H & _) & _)|destruct An as (i' & st & gs & infos & es & Q & H & _)]; apply code2_inj, lane_inj in Q as <-; rewrite H; eauto. }
  assert (I3 : One_of i).
  { unfold One_of. destruct (Nat.eq_dec i 1) as [|N1]; [auto|]. destruct (Nat.eq_dec i 2) as [|N2]; [auto|]. destruct (Nat.eq_dec i 3) as [|N3]; [auto|]. rewrite heard_else in Hh by (unfold One_of; tauto). apply app_eq_nil in Hh as [Hh _]. destruct Ne as (x & f & gs & es & Ne). rewrite Hh in Ne. destruct x; discriminate Ne. }
  assert (K : jj = i /\ len t0 = spot_on i).
  { assert (Ok : owner p 0 two_ = Some (match i with 1 => 1 | 2 => 0 | _ => 2 end, i)).
    { assert (F : forallb (fun p => match owner p 0 two_ with Some (k', i') => (k' =? match i with 1 => 1 | 2 => 0 | _ => 2 end) && (i' =? i) | None => false end) (octets two_ i) = true) by (destruct I3 as [->|[->| ->]]; vm_compute; reflexivity).
      apply (proj1 (forallb_forall _ _) F) in Ow. cbv beta in Ow. destruct (owner p 0 _) as [[k' i']|]; [|discriminate Ow]. apply andb_true_iff in Ow as [O1 O2]. apply Nat.eqb_eq in O1 as ->, O2 as ->. reflexivity. }
    pose proof (octet2_more _ b _ _ Oc') as Oa. rewrite <- E in Oa. rewrite (octet2_one _ _ _ _ Oa (owner_octet _ _ _ _ Ok)) in M. pose proof (made2_more _ b _ _ _ M) as Ma. rewrite <- E in Ma. destruct Ma as (b' & Et & Kk).
    pose proof (spots_at (Some (lane jj)) b' t0 0) as Q. rewrite <- Et, Kk in Q.
    assert (Sp : spots 0 (lift two_) = [(Some (TPush 2), 20); (Some (TReq 1), 33); (Some (TReq 3), 85)]) by (vm_compute; reflexivity). rewrite Sp in Q.
    destruct I3 as [->|[->| ->]]; cbn in Q; injection Q as Lj Ln; (split; [apply lane_inj; symmetry; exact Lj|symmetry; exact Ln]). }
  destruct K as [-> Ls]. exists i. split; [exact I3|]. split; [now rewrite Ls|]. split; [rewrite (asked_is _ _ _ _ _ _ Ec I3 A); reflexivity|].
  rewrite (heard_is _ I3) in Hh. destruct e.
  - destruct An as (i' & st & gs & Q & (V & _ & _ & infos & f & es & H & _ & Cl & _) & ->). apply code2_inj, lane_inj in Q as <-. rewrite H, <- app_assoc in Hh. cbn [app] in Hh. destruct (one_head _ _ _ _ _ _ _ _ Hh) as (-> & -> & -> & Es). rewrite H. rewrite (status_is _ _ I3 V).
    destruct I3 as [->|[->| ->]]; (destruct Es as [->| ->]; [inversion Cl|]).
    2: { inversion Cl as [| |? ? F]; subst. inversion F. }
    all: split; [reflexivity|]; split; [vm_compute; reflexivity|]; exists []; split; reflexivity.
  - destruct An as (i' & st & gs & infos & es & Q & H & _ & V & _ & _ & Pc & ->). apply code2_inj, lane_inj in Q as <-. rewrite H, <- app_assoc in Hh. cbn [app] in Hh. destruct (one_head _ _ _ _ _ _ _ _ Hh) as (-> & _ & -> & Es). rewrite (status_is _ _ I3 V).
    destruct I3 as [->|[->| ->]]; (destruct Es as [->| ->]; [|try (inversion Pc as [|? ? (d' & X) _]; discriminate X)]); (split; [reflexivity|]; split; [vm_compute; reflexivity|]).
    + exists (B "next"). split; [reflexivity|discriminate].
    + exists (B "abcd"). split; [reflexivity|discriminate].
    + exists (B "cd"). split; [reflexivity|discriminate].
    + exists (B "cd"). split; [reflexivity|discriminate].
Qed.
Local Abbreviation all2 := (fun _ : unit => Http2).
Local Abbreviation tr2 := (fun _ : unit => lift two_).
Local Abbreviation par2 := (fun _ : unit => parent2 (lift two_)).
Local Abbreviation x_begin := (tt, code2 (TPush 2)).
Local Abbreviation x_rest := (tt, code2 (TReq 3)).
Section Ends.
Variables (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation ru := (QARead.std sc).
Local Abbreviation Seen2 := (Seen_at ru cc sc FSH3Entry.base3 unit all2 (fun _ => []) tr2 (fun _ => clk_m) par2).
Theorem two_honest : True_begun ru cc sc FSH3Entry.base3 unit all2 (fun _ => []) tr2 (fun _ => clk_m) mend_world 2027.
Proof.
  intros q g a' e (c & a & b & E & G). destruct (made_there _ _ _ _ _ _ _ _ _ E G) as (i & I3 & -> & Tg & Rc). exists (full_on i). split; [exact Rc|]. pose proof (clk_m_in (spot_on i)) as L.
  destruct I3 as [->|[->| ->]]; [apply next_true|apply begin_true|apply rest_true]; try lia; rewrite Tg; vm_compute; try reflexivity; discriminate.
Qed.

(** ** What the client has *)
Lemma seen_begin : Seen2 x_begin (ex_begin (2, 0)) false.
Proof.
  set (t := firstn 71 two_). assert (E : lift two_ = lift t ++ lift (skipn 71 two_)) by (unfold lift, t; rewrite <- map_app, firstn_skipn; reflexivity). exists (lift t), (lift (skipn 71 two_)). split; [exact E|]. split; [|split].
  - split; [|split; [|split; [|split]]].
    + change (SKCacheLink.req2 (lift t) (code2 (lane 2)) (ask_all (2, 0))). exists 2, (B "GET"), (get_by (B "a")), []. split; [reflexivity|]. split; [|vm_compute; reflexivity]. split; [reflexivity|]. split; [apply get_valid; auto|].
      exists 1. do 2 eexists. vm_compute. do 20 right. tauto.
    + change (cut2 (lift t) (code2 (lane 2)) (B "GET") (mkResp 200 v_begin (B "ab"))). exists 2, 200, f_begin, [], [HFH2Frames.Chunk false (B "ab")]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [constructor|]. split; [exact v_200|]. split; [lia|]. split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
      constructor; [eexists; reflexivity|constructor].
    + exists tt, 43. change (SKCacheLink.octs2 (lift t) (code2 (lane 2)) tt 43). exists 2. split; [reflexivity|]. apply octets_are. vm_compute. tauto.
    + intros a b _ (j & X & _). apply (code2_inj (TPush 2) (TReq j)) in X. discriminate X.
    + apply Nat.leb_le. vm_compute. reflexivity.
  - right. intros [] p O. change (SKCacheLink.octs2 (lift t) (code2 (lane 2)) tt p) in O. destruct O as (i & Q & O). apply code2_inj, lane_inj in Q as <-. exists (lane 2). split; [exact (booked_ok t 2 ltac:(vm_compute; reflexivity) p O)|reflexivity].
  - intros j _ a b _ _. change (5 <= clk_m (len a)). pose proof (clk_m_in (len a)). lia.
Qed.
Lemma never_whole ex : ~ Seen2 x_begin ex true.
Proof.
  intros (a & b & E & (_ & A & _) & _). change (lift two_ = a ++ b) in E. change (ans2 a (code2 (lane 2)) (req_method (x_ask ex)) (x_ans ex)) in A. destruct A as (i & st & gs & Q & (_ & _ & _ & infos & f & es & H & _ & Cl & _) & _). apply code2_inj, lane_inj in Q as <-.
  assert (Hh : FSH2Msg.heard_on Client 2 (hconn a) ++ FSH2Msg.heard_on Client 2 (hconn b) = [HFH2Frames.Head false f_begin; HFH2Frames.Chunk false (B "ab")]) by (rewrite <- heard_on_app; etransitivity; [exact (f_equal (FSH2Msg.heard_on Client 2) (eq_trans (eq_sym (hconn_app a b)) (f_equal hconn (eq_sym E))))|rewrite two_hconn; exact (heard_is 2 ltac:(unfold One_of; auto))]).
  rewrite H, <- app_assoc in Hh. cbn [app] in Hh. destruct (one_head _ _ _ _ _ _ _ _ Hh) as (-> & -> & _ & [->| ->]); inversion Cl as [| |? ? F]; subst. inversion F.
Qed.
Lemma seen_rest : Seen2 x_rest (ex_rest (2, 0)) true.
Proof.
  exists (lift two_), []. split; [symmetry; apply app_nil_r|]. split; [|split].
  - split; [|split; [|split; [|split]]].
    + change (SKCacheLink.req2 (lift two_) (code2 (lane 3)) (ask_rest (2, 0))). exists 3, (B "GET"), q_rest, []. split; [reflexivity|]. split; [|vm_compute; reflexivity]. rewrite two_hconn.
      change (HFH2Message.request base (B "GET") q_rest (FSH2Msg.said_on Client 3 mend_c) /\ [] = HFH2Message.body (FSH2Msg.said_on Client 3 mend_c)). replace (FSH2Msg.said_on Client 3 mend_c) with [HFH2Frames.Head true q_rest] by (vm_compute; reflexivity). split; [|reflexivity].
      split; [exact v_ask|]. exists true, []. split; [reflexivity|]. split; [reflexivity|]. intros n [N _]. exfalso. apply N. reflexivity.
    + change (ans2 (lift two_) (code2 (lane 3)) (B "GET") (mkResp 206 v_rest (B "cd"))). exists 3, 206, f_rest. split; [reflexivity|]. rewrite two_hconn, (heard_is 3) by (unfold One_of; auto). split; [|vm_compute; reflexivity].
      split; [exact v_206|]. split; [lia|]. split; [reflexivity|]. exists [], false, [HFH2Frames.Chunk true (B "cd")]. split; [reflexivity|]. split; [constructor|]. split; [apply HFH2Message.LastData|]. split; [unfold HFH2Message.trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
    + exists tt, 95. change (SKCacheLink.octs2 (lift two_) (code2 (lane 3)) tt 95). exists 3. split; [reflexivity|]. apply octets_are. vm_compute. tauto.
    + intros a b E (j & X & G). apply (code2_inj (TReq 3) (TReq j)) in X. injection X as <-. assert (L : k_m <= len a) by (apply (beg_late (lift two_) k_m 3 a b); [vm_compute; reflexivity|exact E|exact G]).
      change (12 <= clk_m (len a)). unfold clk_m. apply Nat.ltb_ge in L. rewrite L. lia.
    + apply Nat.leb_le. vm_compute. reflexivity.
  - right. intros [] p O. change (SKCacheLink.octs2 (lift two_) (code2 (lane 3)) tt p) in O. destruct O as (i & Q & O). apply code2_inj, lane_inj in Q as <-. exists (lane 3). split; [exact (booked_ok two_ 3 ltac:(vm_compute; reflexivity) p O)|reflexivity].
  - intros j (q & i & X & _). apply (code2_inj (TReq 3) (TPush q)) in X. discriminate X.
Qed.
Theorem two_prompted : Prompted_ ru cc sc FSH3Entry.base3 unit all2 (fun _ => []) tr2 par2.
Proof.
  apply after2_prompted. intros a b k q t0 E (b' & Ea & Ek). pose proof (spots_at (Some (TPush q)) (b' ++ b) t0 0) as Q. assert (E' : lift two_ = t0 ++ HMake (Some (TPush q)) :: b' ++ b) by (rewrite E, Ea, <- app_assoc; reflexivity). rewrite <- E' in Q.
  assert (Sp : spots 0 (lift two_) = [(Some (TPush 2), 20); (Some (TReq 1), 33); (Some (TReq 3), 85)]) by (vm_compute; reflexivity). rewrite Sp in Q.
  destruct (len (hmakes t0)) as [|[|[|[|m]]]]; cbn in Q; try discriminate Q. injection Q as <- L. exists 1. split; [do 2 eexists; vm_compute; tauto|].
  apply begunb_is. assert (Op : begunb 1 (hconn (firstn 20 (lift two_))) = true) by (vm_compute; reflexivity). rewrite E', L, firstn_app, firstn_all, Nat.sub_diag in Op. cbn [firstn] in Op. now rewrite app_nil_r in Op.
Qed.
Theorem two_mended v r Sel strict obs : HConf v r lims tops (lift two_) /\ hconn (lift two_) = mend_c /\
  Mended cc sc FSH3Entry.base3 unit all2 (fun _ => []) tr2 (fun _ => clk_m) par2 (2, 0) x_begin x_rest Sel strict obs /\ Prompted_ ru cc sc FSH3Entry.base3 unit all2 (fun _ => []) tr2 par2.
Proof.
  destruct (two_formal v r ru cc sc) as (Ch & Tr). split; [exact Ch|]. split; [exact two_hconn|]. split; [|exact two_prompted]. apply mended_by.
  - intros c. split; [exact (proj1 Ch)|exact Logic.I].
  - intros c. exact (Tr _ [] (eq_sym (app_nil_r _))).
  - intros c. exact clk_m_ok.
  - exact two_honest.
  - exact seen_begin.
  - exact never_whole.
  - exact seen_rest.
Qed.
End Ends.
