(** * SK-Q7-E3-B (file SKCacheLink): the exchanges of a cache, read off
      connections of the three versions

    [SKCacheRun] asks for one thing of what it is given: [SKCacheRun.Owned],
    that what the client has as the answer to a request was made for it.
    Here it is had from SD 2.3, for connections of HTTP/1.1, HTTP/2 and
    HTTP/3, any number of them.

    On one connection ([reads], an instance for each version: [reads1],
    [reads2], [reads3]):
    - [Req], [Ans]: the request that has the name [n] there, and what the
      client reads as the answer to [n];
    - [Mk]: a response was begun for [n], and what had happened by then;
    - [Gen]: what the origin made, when, and for which request.  It goes by
      the source on record, and not by where the octets came.  So a response
      that is taken for the wrong request is in it too, with the request that
      it was made for: what it says is asked to be true of that one (T116);
    - [Log]: what a cache may put down: request and answer, all the octets
      taken for that request, and the two times ([Times]): sent no later than
      when the request is there, received no earlier than when it is taken.

    [kind_own]: no desync, and then what is put down is [SKCacheRun.Owned]
    with [Gen].  The time of making is between the other two; for a pushed
    response only the later bound is there.

    [pushed_decoded] (T119): over HTTP/3, no pushed response without a promise
    that was decoded.

    [history_whole], [history_checked], [history_content],
    [history_after_write] (T120): a cache with a history, over connections
    that are [Trusted_of].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFServerConn HFClientConn QARead QABound TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRUnits2 TRFreeRun FSJoin FS23H2 FS23Nine FS23Trust SKH2Push SKH2PushServe SKH2Push23 SKReuse SKReuseSD SKCacheRun.
From FvHttp Require Import TRFreeTwo FS23Narrow HFConn HFXInst HFXOctets TRTalk SKH2PushDuty FSPush23 FS23H2Old.
From FvHttp Require HFH2State HFH2Control HFCacheValidate HFCacheValidateRequest Cache Conditional HFCachePolicyUse HFContext HFCacheValidateUpdate HFCachePolicyStore HFCacheRangeInvalidation CacheMore HFH2Frames HFH2Fields HFH2Message HFXH2Unit HFXH2Wire HFXH2Free FSH2Local FSH2Msg FSH3Push.
From FvHttp Require TRMade1 TRMade2 HFXRun Response HFXH3Free HFH3ControlWire HFH3Control HFQpackDecode HFQpackSection HFH3Frames HFH3Fields FSH3Msg FSH3PushConf TRUnits3 HXMade3 FSCandSide HFXBackH3 HFXH3End FSJoinGap SKH3Push SKH3Push23.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One connection, of any version *)
Record reads (g : engine) := Reads {
  Oct : list (g_ev g) -> g_X g -> nat -> nat -> Prop;
  Mk : list (g_ev g) -> nat -> nat -> list (g_ev g) -> Prop;
  Beg : list (g_ev g) -> nat -> Prop;
  Asks_ : nat -> Prop;
  Use : g_ev g -> g_X g -> nat -> nat -> Prop;
  Octs : list (g_ev g) -> nat -> g_X g -> nat -> Prop;
  Req : list (g_ev g) -> nat -> request -> Prop;
  Ans : list (g_ev g) -> nat -> bytes -> HFContext.resp -> Prop }.
Arguments Oct {g}. Arguments Mk {g}. Arguments Beg {g}. Arguments Asks_ {g}. Arguments Use {g}. Arguments Octs {g}. Arguments Req {g}. Arguments Ans {g}.
Record Right_reads (g : engine) (R : reads g) : Prop := {
  rr_made : forall t n s p, g_run g t -> Made_for (g_side g t) n s p -> exists k t0, Oct R t s p k /\ Mk R t k n t0 /\ (Asks_ R n -> Beg R t0 n);
  rr_one : forall t s p k k', Oct R t s p k -> Oct R t s p k' -> k = k';
  rr_more : forall t t' s p k, Oct R t s p k -> Oct R (t ++ t') s p k;
  rr_same : forall t k n t0 n' t0', Mk R t k n t0 -> Mk R t k n' t0' -> n = n' /\ t0 = t0';
  rr_stays : forall t t' k n t0, Mk R t k n t0 -> Mk R (t ++ t') k n t0;
  rr_front : forall t k n t0, Mk R t k n t0 -> exists e t1, t = t0 ++ e :: t1;
  rr_list : forall t n s, exists l, forall p, Octs R t n s p <-> In p l;
  rr_use : forall t s p n, s_takes (g_side g t) s p n <-> exists e, In e t /\ Use R e s p n }.

Lemma least (l : list nat) : l <> [] -> exists p, In p l /\ forall q, In q l -> p <= q.
Proof.
  induction l as [|a l IH]; intros N; [now destruct N|]. destruct l as [|b l]; [exists a; split; [now left|]; intros q [<-|[]]; lia|].
  destruct IH as (p & I & L); [discriminate|]. destruct (le_lt_dec a p) as [H|H]; [exists a; split; [now left|]; intros q [<-|J]; [lia|specialize (L _ J); lia]|exists p; split; [now right|]; intros q [<-|J]; [lia|exact (L _ J)]].
Qed.
Lemma splits_apart {A} (a : list A) e t1 a0 e0 b : a0 ++ [e0] = a ++ e :: t1 -> len a <= len a0 /\ exists b', a0 ++ e0 :: b = a ++ b'.
Proof.
  intros E. split; [apply (f_equal (@List.length A)) in E; rewrite !length_app in E; cbn in E; lia|]. exists (e :: t1 ++ b). change (e0 :: b) with ([e0] ++ b). rewrite app_assoc, E, <- app_assoc. reflexivity.
Qed.

Section One.
Variables (g : engine) (R : reads g).
Hypothesis RR : Right_reads g R.
Variable t : list (g_ev g).
(** The time of each act, by how many were before it. *)
Variable clk : nat -> nat.
Definition Clock : Prop := forall a b, a <= b -> clk a <= clk b.
Definition Taken_all (n : nat) : Prop := forall s p, Octs R t n s p -> s_takes (g_side g t) s p n.
Definition Times (n : nat) (ex : exch) : Prop := (forall a b, t = a ++ b -> Beg R a n -> x_sent ex <= clk (len a)) /\
  forall a e b s p, t = a ++ e :: b -> Use R e s p n -> Octs R t n s p -> clk (len a) <= x_got ex.
Definition Log (n : nat) (ex : exch) : Prop := Req R t n (x_ask ex) /\ Ans R t n (req_method (x_ask ex)) (x_ans ex) /\ (exists s p, Octs R t n s p) /\ Taken_all n /\ Times n ex.
(** [n]: where the client has it; [j]: what it was made for.  The time is that
    of the first octet. *)
Definition Gen (q : request) (time : nat) (a : HFContext.resp) : Prop := exists j n m s p k t0, Req R t j q /\ Ans R t n m a /\ Octs R t n s p /\ (forall p', Octs R t n s p' -> p <= p') /\ Oct R t s p k /\ Mk R t k j t0 /\ time = clk (len t0) /\
  forall p', Octs R t n s p' -> exists k' t1, Oct R t s p' k' /\ Mk R t k' j t1.
Hypothesis La : Lawful g.
Hypothesis Run_ : g_run g t.
Hypothesis Good_ : g_good g t.
Hypothesis Safe_ : ~ Desync_on (g_side g t).
Lemma safe_front a b : t = a ++ b -> g_run g a /\ g_good g a /\ ~ Desync_on (g_side g a).
Proof.
  intros E. rewrite E in Run_, Good_, Safe_. pose proof (g_front _ La _ _ Run_) as Ra. pose proof (g_good_front _ La _ _ Good_) as Ga. split; [exact Ra|]. split; [exact Ga|]. intros D. apply Safe_.
  exact (side_stays _ _ (g_grows _ La _ _ Run_) (g_fair _ La _ Ra Ga) (g_fair _ La _ Run_ Good_) (g_desync_stays _ La _ _ Run_ Good_) D).
Qed.
Theorem kind_own n ex : Clock -> Log n ex -> exists time, Gen (x_ask ex) time (x_ans ex) /\ time <= x_got ex /\ (Asks_ R n -> x_sent ex <= time).
Proof.
  intros Ck (Q & An & (s & p1 & O1) & B & T1 & T2). destruct (rr_list _ _ RR t n s) as (l & Hl). destruct (least l) as (p & Ip & Lp); [intros ->; apply Hl in O1; destruct O1|]. apply Hl in Ip.
  assert (F : forall p', Octs R t n s p' -> p <= p') by (intros p' O; apply Lp, Hl, O).
  pose proof (B _ _ Ip) as Tk. apply (rr_use _ _ RR) in Tk as (e & Ie & U). apply in_split in Ie as (a & b & E).
  assert (E' : t = (a ++ [e]) ++ b) by (rewrite <- app_assoc; exact E). destruct (safe_front _ _ E') as (Ra & Ga & Na).
  assert (Ta : s_takes (g_side g (a ++ [e])) s p n) by (apply (rr_use _ _ RR); exists e; split; [apply in_elt|exact U]). pose proof (rightly _ _ _ _ (g_fair _ La _ Ra Ga) Na Ta) as Mf. apply (rr_made _ _ RR _ _ _ _ Ra) in Mf as (k & t0 & O & M & Bg).
  destruct (rr_front _ _ RR _ _ _ _ M) as (x & t1 & Et). destruct (splits_apart _ _ _ _ _ b Et) as (L & b' & Eb). exists (clk (len t0)). split; [|split].
  - exists n, n, (req_method (x_ask ex)), s, p, k, t0. split; [exact Q|]. split; [exact An|]. split; [exact Ip|]. split; [exact F|]. split; [rewrite E'; now apply (rr_more _ _ RR)|]. split; [rewrite E'; now apply (rr_stays _ _ RR)|]. split; [reflexivity|].
    intros p' O'. pose proof (rightly _ _ _ _ (g_fair _ La _ Run_ Good_) Safe_ (B _ _ O')) as Mf. apply (rr_made _ _ RR _ _ _ _ Run_) in Mf as (k' & t2 & Oc & Mk' & _). eauto.
  - etransitivity; [exact (Ck _ _ L)|]. exact (T2 _ _ _ _ _ E U Ip).
  - intros As. exact (T1 t0 b' (eq_trans E Eb) (Bg As)).
Qed.
(** The other way round: what was made for another request is not put down
    for this one, so long as there is no desync. *)
Theorem made_else n ex s p k j t0 : Log n ex -> Octs R t n s p -> Oct R t s p k -> Mk R t k j t0 -> j = n.
Proof.
  intros (_ & _ & _ & B & _) O Oc M. pose proof (rightly _ _ _ _ (g_fair _ La _ Run_ Good_) Safe_ (B _ _ O)) as Mf. apply (rr_made _ _ RR _ _ _ _ Run_) in Mf as (k' & t1 & O' & M' & _). rewrite (rr_one _ _ RR _ _ _ _ _ Oc O') in M. exact (proj1 (rr_same _ _ RR _ _ _ _ _ _ M M')).
Qed.
End One.

(** ** HTTP/2 *)
Lemma held_list c i : exists l, forall p, Held c false i p <-> In p l.
Proof.
  exists (flat_map (fun m => flat_map (fun f => seq (fst f) (snd f - fst f)) (m_fr m)) (mess_of false (TRFreeTwo.own i c))). intros p. split.
  - intros (m & a & z & I & J & L). apply in_flat_map. exists m. split; [exact I|]. apply in_flat_map. exists (a, z). split; [exact J|]. cbn [fst snd]. apply in_seq. lia.
  - intros H. apply in_flat_map in H as (m & I & H). apply in_flat_map in H as ([a z] & J & H). cbn [fst snd] in H. apply in_seq in H. exists m, a, z. split; [exact I|]. split; [exact J|lia].
Qed.
Definition own2 (n : nat) : Prop := exists j, n = code2 (FSH3Push.TReq j).
Definition octs2 (h : list hev) (n : nat) (_ : unit) (p : nat) : Prop := exists i, n = code2 (lane i) /\ Octs2 h i p.
Definition req2 (h : list hev) (n : nat) (q : request) : Prop := exists i m fs d, n = code2 (lane i) /\ Asked_on (hconn h) i m fs d /\ q = ask_of m fs d.
Definition ans2 (h : list hev) (n : nat) (m : bytes) (a : HFContext.resp) : Prop := exists i st gs, n = code2 (lane i) /\ HFH2Message.response HFH2Fields.base m st gs (FSH2Msg.heard_on HFH2Control.Client i (hconn h)) /\
  a = HFContext.mkResp st (regular gs) (HFH2Message.body (FSH2Msg.heard_on HFH2Control.Client i (hconn h))).
Definition reads2 : reads (with_side engine2p side2p) := Reads (with_side engine2p side2p) (fun t _ p k => Octet2 t p k) (fun t k n t0 => exists x, n = code2 x /\ Made2 t k (Some x) t0) (fun t n => exists j, n = code2 (FSH3Push.TReq j) /\ TRMade2.Begun2 j (hconn t)) own2
  (fun e _ p n => exists x, e = HTake p x /\ n = code2 x) octs2 req2 ans2.
Lemma right2 : Right_reads _ reads2.
Proof.
  constructor; cbn [reads2 Oct Mk Beg Asks_ Use Octs g_ev g_X g_side g_run engine2p with_side].
  - intros t n s p _ (l & (x & k & t0 & O & M & Rd & Sp) & A). destruct (asked2_code _ _ _ A) as (y & -> & Sp'). rewrite (spot2_inj _ _ _ _ Sp' Sp). exists k, t0. split; [exact O|]. split; [exists x; auto|]. intros (j & E). apply code2_inj in E as ->. exists j. auto.
  - intros t _ p k k'. apply octet2_one.
  - intros t t' _ p k. apply octet2_more.
  - intros t k n t0 n' t0' (x & -> & M) (y & -> & M'). destruct (made2_one _ _ _ _ _ _ M M') as [E ->]. injection E as ->. auto.
  - intros t t' k n t0 (x & -> & M). exists x. split; [reflexivity|]. now apply made2_more.
  - intros t k n t0 (x & _ & b & E & _). eauto.
  - intros t n []. assert (D : (exists i, n = code2 (lane i)) \/ ~ exists i, n = code2 (lane i)).
    { destruct (Nat.Even_or_Odd n) as [(j & ->)|(j & ->)]; (destruct (HFH2State.owner j) eqn:W; [|]).
      - left. exists j. unfold lane. rewrite W. reflexivity.
      - right. intros (i & E). unfold lane in E. destruct (HFH2State.owner i) eqn:V; cbn in E; [|lia]. assert (i = j) by lia. congruence.
      - right. intros (i & E). unfold lane in E. destruct (HFH2State.owner i) eqn:V; cbn in E; [lia|]. assert (i = j) by lia. congruence.
      - left. exists j. unfold lane. rewrite W. cbn. lia. }
    destruct D as [(i & ->)|D]; [|exists []; intros p; split; [intros (i & E & _); destruct D; eauto|intros []]]. destruct (held_list (took2 (hconn t) false) i) as (l & H). exists l. intros p. rewrite <- H. split; [intros (i' & E & O); apply code2_inj, lane_inj in E as <-; exact O|intros O; exists i; auto].
  - intros t s p n. split; [intros (x & T & ->); exists (HTake p x); eauto|intros (e & I & x & -> & ->); exists x; auto].
Qed.
(** What [SKReuseSD] puts down, with the times. *)
Lemma log2_old t clk n ex : Log _ reads2 t clk n ex -> exists i, n = code2 (lane i) /\ Saw2 t i ex /\ Booked2 t i.
Proof.
  intros ((i & m & fs & d & -> & A & Q) & (i' & st & gs & E & Rs & An) & _ & B & _). apply code2_inj, lane_inj in E as <-. exists i. split; [reflexivity|]. split.
  - exists m, fs, d, st, gs. split; [exact A|]. split; [|split; [exact Q|exact An]]. rewrite Q in Rs. exact Rs.
  - intros p O. specialize (B tt p (ex_intro _ i (conj eq_refl O))). destruct B as (x & T & E). apply code2_inj in E as <-. exact T.
Qed.

(** ** HTTP/3 *)
(** [reads3] does not ask for the end of the stream: without Content-Length it
    takes the beginning of a response for the whole
    ([SKPartThreeEx.short_as_whole]).  For whole exchanges use
    [SKPartLink.reads3_end] (SK-Q7-F44). *)
Section Three.
Import FSJoinGap HFXBackH3 HFXH3Free HFH3ControlWire HFH3Control HFQpackDecode HFQpackSection FSH3Push.
(** The readings of the checks on fields that HF leaves open. *)
Variable pl : FSH3Msg.policy.
Definition on_lane (c : list HFXH3End.cev) (i : nat) (x : tx) : Prop := (on_request i = true /\ x = TReq i) \/ exists q, Push_seen c i q /\ x = TPush q.
(** What the client has read and decoded, from unit number [n] on. *)
Inductive got3 (c : list HFXH3End.cev) (i : nat) : nat -> list (bytes * unit3) -> list HFH3Frames.event -> Prop :=
| G_end n : got3 c i n [] []
| G_head n txt blk s fs f l es : In (XDec AtClient (Deliver s fs f) n) (HFXH3End.xs c) -> stream s = i -> got3 c i (S n) l es -> got3 c i n ((txt, UFrame (FHeaders blk)) :: l) (HFH3Frames.Headers fs :: es)
| G_data n txt d l es : got3 c i (S n) l es -> got3 c i n ((txt, UFrame (FData d)) :: l) (HFH3Frames.Data d :: es)
| G_promise n txt q blk l es : got3 c i (S n) l es -> got3 c i n ((txt, UFrame (FPromise q blk)) :: l) (HFH3Frames.Promise :: es)
| G_other n txt ty d l es : got3 c i (S n) l es -> got3 c i n ((txt, UFrame (FUnknown ty d)) :: l) (HFH3Frames.Unknown :: es).
(** The first two units of a push stream say what it is. *)
Definition skips (i : nat) : nat := if on_request i then 0 else 2.
Definition ends3 (d : HFH3Frames.direction) (es : list HFH3Frames.event) (h : list field) (b : bytes) : Prop := FSH3Msg.accepted pl d es /\ exists is_ bs, b = concat bs /\
  (HFH3Frames.scan d es = Some (HFH3Frames.Content is_ h bs) \/ exists tr, HFH3Frames.scan d es = Some (HFH3Frames.Ended is_ h bs tr)).
Definition ask3 (m : bytes) (fs : list field) (d : bytes) : request := let q := ask_of m fs d in mkRequest m (req_target q) (3, 0) (req_fields q) d [].
Definition asked3 (c : list HFXH3End.cev) (x : tx) (q : request) : Prop := exists m fs d, FSH3Msg.method_in fs = Some m /\ q = ask3 m fs d /\ match x with
  | TReq i => ends3 HFH3Frames.Request (FSH3Msg.events AtClient i c) fs d | TPush p => d = [] /\ FSH3PushConf.Decoded_promise c p fs end.
Definition octs3 (t : list qev) (n i p : nat) : Prop := exists x, n = code x /\ on_lane (conn t) i x /\ TRUnits3.In_message (heard AtClient i (HFXH3End.xs (conn t))) p.
Definition req3 (t : list qev) (n : nat) (q : request) : Prop := exists x, n = code x /\ asked3 (conn t) x q.
Definition ans3 (t : list qev) (n : nat) (m : bytes) (a : HFContext.resp) : Prop := exists x i es st gs d, n = code x /\ on_lane (conn t) i x /\
  got3 (conn t) i (skips i) (skipn (skips i) (heard AtClient i (HFXH3End.xs (conn t)))) es /\ ends3 (if on_request i then HFH3Frames.Reply m else HFH3Frames.Push m) es gs d /\ HFH3Fields.response_control gs st /\ a = HFContext.mkResp st (regular gs) d.
Definition reads3 : reads (with_side engine3p (side23 RUse)) := Reads (with_side engine3p (side23 RUse)) Octet (fun t k n t0 => exists x, n = code x /\ Made t k (Some x) t0) (fun t n => exists j, n = code (TReq j) /\ Opened j (conn t)) (fun n => exists j, n = code (TReq j))
  (fun e i p n => exists x, e = QTake i p x /\ n = code x) octs3 req3 ans3.
Lemma right3 : Right_reads _ reads3.
Proof.
  constructor; cbn [reads3 Oct Mk Beg Asks_ Use Octs].
  - intros t n i p _ (l & (x & k & t0 & O & M & Rd & ->) & A). exists k, t0. split; [exact O|]. apply askq_is in A.
    assert (E : n = code x) by (destruct A as [(j & E & -> & _)|(q & E & -> & _)]; destruct x; cbn in *; congruence). subst n. split; [exists x; auto|]. intros (j & E). apply code_inj in E as ->. exists j. auto.
  - intros t i p k k'. apply octet_one.
  - intros t t' i p k. apply octet_more.
  - intros t k n t0 n' t0' (x & -> & M) (y & -> & M'). destruct (made_one _ _ _ _ _ _ M M') as [E ->]. injection E as ->. auto.
  - intros t t' k n t0 (x & -> & M). exists x. split; [reflexivity|]. now apply made_more.
  - intros t k n t0 (x & _ & b & E & _). eauto.
  - intros t n i. set (u := heard AtClient i (HFXH3End.xs (conn t))). assert (D : (exists x, n = code x /\ on_lane (conn t) i x) \/ ~ exists x, n = code x /\ on_lane (conn t) i x).
    { destruct (on_request i) eqn:Rq.
      - destruct (Nat.eq_dec n (code (TReq i))) as [->|N]; [left; exists (TReq i); split; [reflexivity|now left]|right]. intros (x & -> & [(_ & ->)|(q & (U & _) & _)]); [now apply N|]. rewrite (SKH3Push23.uni_req _ U) in Rq. discriminate Rq.
      - destruct (own_uni i) eqn:U; [|right; intros (x & _ & [(Q & _)|(q & (U' & _) & _)]); congruence]. destruct (SKH3Push.header_of u) as [q|] eqn:H.
        + destruct (Nat.eq_dec n (code (TPush q))) as [->|N]; [left; exists (TPush q); split; [reflexivity|right; exists q; split; [split; [exact U|now apply SKH3Push23.heads_is]|reflexivity]]|right]. intros (x & -> & [(Q & _)|(q' & (_ & H') & ->)]); [congruence|]. apply SKH3Push23.heads_is in H'. apply N. fold u in H'. congruence.
        + right. intros (x & -> & [(Q & _)|(q' & (_ & H') & ->)]); [congruence|]. apply SKH3Push23.heads_is in H'. fold u in H'. congruence. }
    destruct D as [(x & En & Ol)|D]; [|exists []; intros p; split; [intros (x & E & L & _); destruct D; eauto|intros []]].
    exists (filter (TRUnits3.in_message 0 u) (seq 0 (len (octets u)))). intros p. rewrite filter_In, TRUnits3.in_message_is, in_seq. split.
    + intros (_ & _ & _ & H). fold u in H. split; [|exact H]. destruct H as (v & txt & w & z & E & _ & L). rewrite E. unfold octets in *. rewrite flat_map_app, length_app. cbn [flat_map fst]. rewrite length_app. destruct L as [_ L]. split; [apply Nat.le_0_l|]. eapply Nat.lt_le_trans; [exact L|]. rewrite Nat.add_0_l. apply Nat.add_le_mono_l, Nat.le_add_r.
    + intros (_ & H). exists x. auto.
  - intros t i p n. split; [intros (x & T & ->); exists (QTake i p x); eauto|intros (e & I & x & -> & ->); exists x; auto].
Qed.
(** T119: a pushed response goes down in the cache only for a promise that
    the client has read and decoded, and with the request of that promise. *)
Theorem pushed_decoded t clk q ex : Log _ reads3 t clk (code (TPush q)) ex -> exists m fs, FSH3Msg.method_in fs = Some m /\ FSH3PushConf.Decoded_promise (conn t) q fs /\ x_ask ex = ask3 m fs [].
Proof. intros ((x & E & m & fs & d & M & Q & A) & _). apply code_inj in E as <-. destruct A as [-> D]. exists m, fs. auto. Qed.
End Three.

(** ** HTTP/1.1 *)
Section OneOne.
Import FSCandSide HFXRun TRMade1.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
(** "http" or "https", by the connection (RFC 9110 §7.1). *)
Variable scheme : bytes.
Definition uri1 (q : request) : bytes := match req_target q with
  | c :: u => if byte_eqb c Byte.x2f then scheme ++ HFUri.B "://" ++ one (HFUri.B "host") (req_fields q) ++ c :: u else c :: u | [] => [] end.
Definition ask1 (q : request) : request := mkRequest (req_method q) (uri1 q) (req_version q) (req_fields q) (req_body q) (req_trailers q).
Definition octs1 (t : list rev1) (i : nat) (_ : unit) (p : nat) : Prop := exists w a z m, In (XcRead i w a z true m) (conn t) /\ a <= p < z.
Definition req1 (t : list rev1) (i : nat) (q : request) : Prop := exists y, nth_error (begun (conn t)) i = Some y /\ q = ask1 (qi_req y).
Definition ans1 (t : list rev1) (i : nat) (_ : bytes) (a : HFContext.resp) : Prop := exists w x z m, In (XcRead i w x z true m) (conn t) /\ a = HFContext.mkResp (Response.rsp_status w) (Response.rsp_fields w) (Response.rsp_body w).
Definition reads1 : reads (with_side (engine1 r cc sc) (side22 r cc sc)) := Reads (with_side (engine1 r cc sc) (side22 r cc sc)) (fun t _ p k => Octet t p k) (fun t k n t0 => exists t1, t = t0 ++ RMake (Some n) :: t1 /\ len (makes t0) = k) (fun t n => Begun1 n (conn t)) (fun _ => True)
  (fun e _ p n => e = RTake p n) octs1 req1 ans1.
Lemma nth_split_make t : forall k n, nth_error (makes t) k = Some (Some n) -> exists t0 t1, t = t0 ++ RMake (Some n) :: t1 /\ len (makes t0) = k.
Proof.
  unfold makes. induction t as [|e t IH]; intros k n H; [destruct k; discriminate H|]. cbn [flat_map] in H.
  destruct e as [src|v ks|e|p m]; cbn [app] in H.
  - destruct k as [|k]; [injection H as ->; exists [], t; auto|]. destruct (IH _ _ H) as (t0 & t1 & -> & <-). exists (RMake src :: t0), t1. auto.
  - destruct (IH _ _ H) as (t0 & t1 & -> & <-). exists (RWrite v ks :: t0), t1. auto.
  - destruct (IH _ _ H) as (t0 & t1 & -> & <-). exists (ROf e :: t0), t1. auto.
  - destruct (IH _ _ H) as (t0 & t1 & -> & <-). exists (RTake p m :: t0), t1. auto.
Qed.
Lemma right1 : Right_reads _ reads1.
Proof.
  constructor; cbn [reads1 Oct Mk Beg Asks_ Use Octs].
  - intros t n [] p Rt (l & (k & j & y & O & M & N & ->) & A). apply asked22 in A as (y' & N' & E). injection E as E. destruct Rt as (b & Rt).
    rewrite (one_place _ _ _ So _ _ Rt _ _ _ _ N N' E) in M. destruct (nth_split_make _ _ _ M) as (t0 & t1 & Et & K). exists k, t0. split; [exact O|]. split; [eauto|]. intros _.
    assert (Rf : g_run (engine1 r cc sc) (t0 ++ [RMake (Some n)])) by (apply (g_front _ (lawful1 r cc sc So) _ t1); rewrite <- app_assoc; cbn [app]; rewrite <- Et; exists b; exact Rt).
    destruct Rf as (b' & Rf). inversion Rf as [Q|u b0 src R0 B Q|u b0 v ks b1 R0 S L F Q|u b0 e b1 R0 S W Q|u b0 p0 m R0 W1 W2 Q]; [destruct t0; discriminate Q|..]; apply app_inj_tail in Q as [-> Q]; try discriminate Q. injection Q as ->. exact (B _ eq_refl).
  - intros t _ p k k' O O'. unfold Octet in *. congruence.
  - intros t t' _ p k O. unfold Octet, labels in *. rewrite flat_map_app, nth_error_app1; [exact O|]. apply nth_error_Some. intros Z. pose proof (eq_trans (eq_sym O) Z) as Q. discriminate Q.
  - intros t k n t0 n' t0' (t1 & -> & K) (t2 & E & K'). revert t0' E K'. revert k K. induction t0 as [|e t0 IH]; intros k K t0' E K'.
    + destruct t0' as [|e' t0']; [injection E as -> _; auto|]. injection E as <- _. rewrite <- K in K'. discriminate K'.
    + destruct t0' as [|e' t0']; [injection E as -> _; rewrite <- K' in K; discriminate K|]. injection E as <- E. destruct (IH (len (makes t0)) eq_refl t0' E) as [-> ->]; [|auto]. unfold makes in *. cbn [flat_map] in K, K'. rewrite length_app in K, K'. lia.
  - intros t t' k n t0 (t1 & -> & K). exists (t1 ++ t'). rewrite <- app_assoc. auto.
  - intros t k n t0 (t1 & -> & _). eauto.
  - intros t n []. exists (flat_map (fun e => match e with XcRead i w a z true m => if i =? n then seq a (z - a) else [] | _ => [] end) (conn t)). intros p. rewrite in_flat_map. split.
    + intros (w & a & z & m & I & L). eexists. split; [exact I|]. cbn. rewrite Nat.eqb_refl. apply in_seq. lia.
    + intros (e & I & H). destruct e; try (destruct H; fail). destruct fin; [|destruct H]. destruct (i =? n) eqn:En; [|destruct H]. apply Nat.eqb_eq in En as ->. apply in_seq in H. do 4 eexists. split; [exact I|]. lia.
  - intros t [] p n. split; [intros T; exists (RTake p n); auto|intros (e & I & ->); exact I].
Qed.
End OneOne.

(** ** T120: a cache over connections of the three versions *)
Section Cache.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Variable pl : FSH3Msg.policy.
Local Abbreviation E := (engine23_of r cc sc).
Definition sided (v : version) : engine := with_side (E v) (side23_of r cc sc v).
(** "http" or "https": only HTTP/1.1 has to be told. *)
Definition reads_of (scheme : bytes) (v : version) : reads (sided v) := match v with Http1 => reads1 r cc sc scheme | Http2 => reads2 | Http3 => reads3 pl end.
Theorem right_of scheme v : Right_reads _ (reads_of scheme v).
Proof. destruct v; [exact (right1 r cc sc So scheme)|exact right2|exact (right3 pl)]. Qed.

(** The connections, each with its version, its execution, and its clock. *)
Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
Variable tr : forall c, list (g_ev (sided (ver c))).
Variable clk : Co -> nat -> nat.
Definition Runs_ : Prop := forall c, g_run (E (ver c)) (tr c) /\ g_good (E (ver c)) (tr c).
Definition Trusted_all : Prop := forall c, Trusted_of r cc sc (ver c) (tr c).
Definition Clocks : Prop := forall c, Clock (clk c).
(** An exchange: the connection, and the name it has there. *)
Definition Seen_ (x : Co * nat) (ex : exch) : Prop := Log _ (reads_of (scheme (fst x)) (ver (fst x))) (tr (fst x)) (clk (fst x)) (snd x) ex.
Definition Made_ (q : request) (time : nat) (a : HFContext.resp) : Prop := exists c, Gen _ (reads_of (scheme c) (ver c)) (tr c) (clk c) q time a.
(** Not by a promise. *)
Definition By_client (x : Co * nat) : Prop := Asks_ (reads_of (scheme (fst x)) (ver (fst x))) (snd x).
Hypothesis Runs : Runs_.
Hypothesis Trust : Trusted_all.
Hypothesis Ticks : Clocks.
Theorem all_own x ex : Seen_ x ex -> Owned Made_ By_client x ex.
Proof.
  destruct x as [c n]. intros L. destruct (Runs c) as [Ru Go]. destruct (kind_own _ _ (right_of (scheme c) (ver c)) _ (clk c) (lawful23s_of r cc sc So (ver c)) Ru Go (proj1 (proj1 (Trust c))) n ex (Ticks c) L) as (g & G & H). exists g. split; [exists c; exact G|exact H].
Qed.

Variable Window : Co * nat -> nat -> Prop.
Variable rl : HFCacheValidate.rules.
Variable sure : list field -> bool.
Variable reg : HFCacheRangeInvalidation.registry.
Variable strict : bool.
Local Abbreviation Run := (run Seen_ Window rl sure reg strict).
Local Abbreviation Leaves := (Leave Window rl strict).
(** All that a use rests on was made for the request that it is the answer
    to, and was there before. *)
Theorem history_whole past t c b i out v : Run past t c -> Leaves past t c b i out v ->
  (forall z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) -> Seen_ z ez /\ x_got ez <= t /\ Owned Made_ By_client z ez) /\
  match v with Checked_ t0 y => exists ey, Seen_ y ey /\ x_got ey = t0 /\ t0 <= t /\ Owned Made_ By_client y ey | _ => True end.
Proof.
  intros R L. split.
  - intros z ez Z. assert (H : exists p t1 c1, Run p t1 c1 /\ t1 <= t /\ In i c1).
    { destruct v as [obs|t0 y|]; cbn in L; [exists past, t, c; split; [exact R|]; split; [lia|exact (proj1 (proj2 L))]| |exists past, t, c; split; [exact R|]; split; [lia|exact (proj1 L)]].
      destruct L as (ey & ch & c0 & st' & I & Ii & _). pose proof (run_time _ _ _ _ _ _ _ _ _ R _ I) as Lt. destruct (run_back _ _ _ _ _ _ _ _ _ _ R I) as (p & t1 & _ & _ & R1 & Le & _). cbn in *. exists p, t1, c0. split; [exact R1|]. split; [lia|exact Ii]. }
    destruct H as (p & t1 & c1 & R1 & Le & I). destruct (run_seen _ _ _ _ _ _ _ _ _ R1 _ I _ _ Z) as [S G]. split; [exact S|]. split; [lia|exact (all_own _ _ S)].
  - destruct v as [obs|t0 y|]; auto. destruct L as (ey & ch & c0 & st' & I & _). destruct (checked_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R I) as (S & G & _ & Le & _). exists ey. split; [exact S|]. split; [exact G|]. split; [exact Le|exact (all_own _ _ S)].
Qed.

(** What the origin says of its resources is true where it says it: of each
    response that it made, for the request that it made it for, when it made
    it.  Nothing is asked of how responses arrive. *)
Variable W : world.
Variable year : nat.
Hypothesis True_ : True_made W year Made_.
Hypothesis Plain_ : Plain_world W.
Hypothesis Strong_ : Strong_world W.
Hypothesis No_dates : forall fs, sure fs = false.
Hypothesis Same_uri : forall u v, HFCacheValidate.same_target rl u v -> u = v.
Theorem history_checked past t c b i out t0 y : Run past t c -> Leaves past t c b i out (Checked_ t0 y) -> Full_get i ->
  exists ey, Seen_ y ey /\ HFContext.status (x_ans ey) = 304 /\ x_got ey = t0 /\ t0 <= t /\ forall e, CacheMore.resp_etag (HFContext.rfields (x_ans ey)) = Some e -> Conditional.weak e = false ->
    exists g s, Made_ (x_ask ey) g (x_ans ey) /\ g <= t0 /\ (By_client y -> x_sent ey <= g) /\ W g b = Some s /\ tag_is s e /\ it_body i = sh_body s.
Proof. exact (checked_content Seen_ Window rl sure reg strict No_dates W year Made_ By_client True_ all_own Same_uri Plain_ Strong_ past t c b i out t0 y). Qed.
(** Every use, by a 304 or not, and of a pushed response too: the content is
    what the resource had each time that it was made or confirmed. *)
Theorem history_content past t c b i out v : Run past t c -> Strong_304 past -> Leaves past t c b i out v -> Full_get i ->
  forall z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) -> x_got ez <= t /\ exists g s, Was Seen_ W Made_ By_client z ez g s /\ it_body i = sh_body s.
Proof.
  intros R St L F z ez Z. assert (H : exists p t1 c1, Run p t1 c1 /\ t1 <= t /\ In i c1 /\ Strong_304 p).
  { destruct v as [obs|t0 y|]; cbn in L; [exists past, t, c; split; [exact R|]; split; [lia|split; [exact (proj1 (proj2 L))|exact St]]| |exists past, t, c; split; [exact R|]; split; [lia|split; [exact (proj1 L)|exact St]]].
    destruct L as (ey & ch & c0 & st' & I & Ii & _). pose proof (run_time _ _ _ _ _ _ _ _ _ R _ I) as Lt. destruct (run_back _ _ _ _ _ _ _ _ _ _ R I) as (p & t1 & _ & l & R1 & Le & _ & Ep). cbn in *. exists p, t1, c0. split; [exact R1|]. split; [lia|split; [exact Ii|]].
    intros ? ? ? ? ? ? K. refine (St _ _ _ _ _ _ _). rewrite Ep. apply in_or_app. right. right. exact K. }
  destruct H as (p & t1 & c1 & R1 & Le & I & S1). destruct (every_content Seen_ Window rl sure reg strict No_dates W year Made_ By_client True_ all_own Same_uri Strong_ _ _ _ R1 S1 _ I F _ _ Z) as (G & _ & H). split; [lia|exact H].
Qed.
(** After a write that this cache saw end well: not older than the write. *)
Theorem history_after_write past t c t0 x ex c0 tg b i out v : strict = true -> Run past t c -> Strong_304 past -> In (Note t0 (Took x ex) c0) past -> Unsafe_done reg ex tg -> Leaves past t c b i out v -> HFCacheRangeInvalidation.identity (it_slot i) = tg -> Full_get i ->
  (t0 <= x_got (it_first i) -> t0 <= x_sent (it_first i)) -> (forall z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) -> By_client z) -> match v with Checked_ _ _ => True | _ =>
    exists z ez g s, Seen_ z ez /\ t0 <= g <= t /\ req_target (x_ask ez) = Cache.s_uri (it_st i) /\ W g (x_ask ez) = Some s /\ it_body i = sh_body s end.
Proof. exact (after_write_content Seen_ Window rl sure reg strict No_dates W year Made_ By_client True_ all_own Same_uri Strong_ past t c t0 x ex c0 tg b i out v). Qed.
End Cache.
