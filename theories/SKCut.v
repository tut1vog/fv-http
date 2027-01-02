(** * SK-Q7-E3-C2 (file SKCut): what a client has of a response, read off a
      connection at a moment (T132, T133, T135, T136)

    [SKCacheLink.Log] is of a whole execution.  A cache puts an exchange down
    at a moment, and uses it after.  So here an exchange is read off a
    beginning [a] of the execution, and the time at which it is received is
    no earlier than the end of [a].  Whatever [a] has is before every use.

    - [Log_front], [front_own]: if all the octets in hand were made for the
      request, the exchange is of it, and the time of making is between the
      two of the exchange.  No act of use is looked at;
    - [taken_grounded]: on a connection that is safe in the sense of SD 2.3
      the octets that are used are of this kind;
    - [verdict]: what has come of one response: all of it, a beginning that
      may go on, a beginning that was given up, or not so much as its header
      section.  [verdict_apart]: one at a time;
    - [cut2], [cut3]: the beginning of a response over HTTP/2 and HTTP/3: its
      header section is there, and was checked, and the end is not;
    - [cut2_said], [cut3_said]: and it is the beginning of what the server
      said;
    - [end_read3], [reset_no_end], [end_ungiven]: over HTTP/3, how the end
      goes with the octets, and with a reset.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFServerConn HFClientConn QARead QABound TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRUnits2 TRFreeRun FSJoin FS23H2 FS23Nine FS23Trust SKH2Push SKH2PushServe SKH2Push23 SKReuse SKReuseSD SKCacheRun SKCacheLink SKPart.
From FvHttp Require Import TRFreeTwo FS23Narrow HFConn HFXInst HFXOctets TRTalk SKH2PushDuty FSPush23 FS23H2Old.
From FvHttp Require HFH2State HFH2Control HFContext HFH2Frames HFH2Fields HFH2Message HFXH2Unit HFXH2Wire HFXH2Free FSH2Local FSH2Msg FSH3Push.
From FvHttp Require TRMade1 TRMade2 HFXRun Response HFXH3Free HFH3ControlWire HFH3Control HFQpackDecode HFQpackSection HFH3Frames HFH3Fields FSH3Msg FSH3PushConf TRUnits3 HFXBackH3 HFXH3End HFH3Transport FSJoinGap SKPartLink SKH3Push SKH3Push23.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** At a moment *)
Section Front.
Variables (g : engine) (R : reads g).
Variable clk : nat -> nat.
Definition Log_front (a : list (g_ev g)) (n : nat) (ex : exch) : Prop := Req R a n (x_ask ex) /\ Ans R a n (req_method (x_ask ex)) (x_ans ex) /\ (exists s p, Octs R a n s p) /\
  (forall a1 a2, a = a1 ++ a2 -> Beg R a1 n -> x_sent ex <= clk (len a1)) /\ clk (len a) <= x_got ex.
(** All that is in hand for [n] was made for [n]. *)
Definition Grounded (a : list (g_ev g)) (n : nat) : Prop := forall s p, Octs R a n s p -> exists k t0, Oct R a s p k /\ Mk R a k n t0 /\ (Asks_ R n -> Beg R t0 n).
Hypothesis Front : forall t k n t0, Mk R t k n t0 -> exists e t1, t = t0 ++ e :: t1.
Hypothesis Few : forall t n s, exists l, forall p, Octs R t n s p <-> In p l.
Theorem front_own a n ex : Clock clk -> Log_front a n ex -> Grounded a n -> exists time, Gen g R a clk (x_ask ex) time (x_ans ex) /\ time <= x_got ex /\ (Asks_ R n -> x_sent ex <= time).
Proof.
  intros Ck (Q & An & (s & p1 & O1) & T1 & T2) G. destruct (Few a n s) as (l & Hl). destruct (least l) as (p & Ip & Lp); [intros ->; apply Hl in O1; destruct O1|]. apply Hl in Ip.
  destruct (G _ _ Ip) as (k & t0 & O & M & Bg). destruct (Front _ _ _ _ M) as (e & t1 & E). exists (clk (len t0)). split; [|split].
  - exists n, n, (req_method (x_ask ex)), s, p, k, t0. split; [exact Q|]. split; [exact An|]. split; [exact Ip|]. split; [intros p' O'; apply Lp, Hl, O'|]. split; [exact O|]. split; [exact M|]. split; [reflexivity|].
    intros p' O'. destruct (G _ _ O') as (k' & t2 & Oc & M' & _). eauto.
  - etransitivity; [|exact T2]. apply Ck. rewrite E, length_app. lia.
  - intros As. exact (T1 _ _ E (Bg As)).
Qed.
End Front.

Section Safe.
Variables (g : engine) (R : reads g).
Hypothesis RR : Right_reads g R.
Hypothesis La : Lawful g.
Theorem taken_grounded t a b n : g_run g t -> g_good g t -> ~ Desync_on (g_side g t) -> t = a ++ b -> Taken_all g R a n -> Grounded g R a n.
Proof.
  intros Ru Go Sa E T s p O. destruct (safe_front g t La Ru Go Sa a b E) as (Ra & Ga & Na). pose proof (rightly _ _ _ _ (g_fair _ La _ Ra Ga) Na (T _ _ O)) as Mf. apply (rr_made _ _ RR _ _ _ _ Ra) in Mf as (k & t0 & H). eauto.
Qed.
End Safe.

(** ** What has come of one response (T133) *)
Inductive verdict := Complete (a : HFContext.resp) | Beginning (a : HFContext.resp) | Given_up (a : HFContext.resp) | Headless.
Section Verdict.
(** [Whole_ a]: all of it; [Part_ a]: the beginning of it, with the header
    section; [Broke]: what was seen says that no more will come. *)
Variables (Whole_ Part_ : HFContext.resp -> Prop) (Broke : Prop).
Inductive Says : verdict -> Prop :=
| Sy_all a : Whole_ a -> Says (Complete a)
| Sy_some a : Part_ a -> ~ Broke -> Says (Beginning a)
| Sy_cut a : Part_ a -> Broke -> Says (Given_up a)
| Sy_none : (forall a, ~ Whole_ a) -> (forall a, ~ Part_ a) -> Says Headless.
(** What a cache may put down, and whether as a whole. *)
Definition kept_as (v : verdict) : option (HFContext.resp * bool) := match v with Complete a => Some (a, true) | Beginning a | Given_up a => Some (a, false) | Headless => None end.
Definition sort_of (v : verdict) : nat := match v with Complete _ => 0 | Beginning _ => 1 | Given_up _ => 2 | Headless => 3 end.
Hypothesis Apart_ : forall a a', Whole_ a -> ~ Part_ a'.
Theorem verdict_apart v v' : Says v -> Says v' -> sort_of v = sort_of v'.
Proof.
  intros H H'. destruct H as [a W|a P N|a P B|N1 N2], H' as [a' W'|a' P' N'|a' P' B'|N1' N2']; try reflexivity; exfalso; try contradiction; try (eapply N1; eassumption); try (eapply N2; eassumption); try (eapply N1'; eassumption); try (eapply N2'; eassumption); eapply Apart_; eassumption.
Qed.
Theorem whole_only v a : Says v -> kept_as v = Some (a, true) -> Whole_ a.
Proof. intros [b H|b H _|b H _|_ _] E; try discriminate E. injection E as <-. exact H. Qed.
Theorem cut_only v a : Says v -> kept_as v = Some (a, false) -> Part_ a.
Proof. intros [b H|b H _|b H _|_ _] E; try discriminate E; injection E as <-; exact H. Qed.
End Verdict.

(** ** HTTP/2 (T135) *)
Section Two.
Import HFH2Control HFH2Frames HFH2Message HFXH2Free.
Local Abbreviation base := HFH2Fields.base.
Definition pieces2 (es : list event) : Prop := Forall (fun e => exists d, e = Chunk false d) es.
Definition cut2 (h : list hev) (n : nat) (m : bytes) (a : HFContext.resp) : Prop := exists i st gs infos es, n = code2 (lane i) /\ FSH2Msg.heard_on Client i (hconn h) = infos ++ Head false gs :: es /\
  HFH2Message.informational base infos /\ HFH2Fields.valid base (HFH2Fields.Response st) gs /\ ~ 100 <= st < 200 /\ Response.tunnel m st = false /\ pieces2 es /\ a = HFContext.mkResp st (regular gs) (body es).
(** A reset of the stream, or the end of the connection, seen by the client. *)
Definition broke2 (h : list hev) (n : nat) : Prop := (exists i txt b, n = code2 (lane i) /\ In (IRead Client txt (Some (i, HFXH2Unit.Rst)) b) (hconn h)) \/ (exists w c, In (IEnd w c) (hconn h)) \/ In (ILeave Client) (hconn h) \/ exists why, In (IRefuse Client why) (hconn h).

Lemma pieces_open es k : pieces2 es -> ~ finish base k es.
Proof. induction 1 as [|e es (d & ->) _ IH]; intros F; inversion F; subst. auto. Qed.
Lemma finish_apart k es e r : pieces2 es -> finish base k (es ++ e :: r) -> finish base k (e :: r).
Proof. induction 1 as [|x es (d & ->) _ IH]; intros F; [exact F|]. cbn in F. inversion F; subst. auto. Qed.
(** The first section that is not interim is the same, in the two readings of
    one stream. *)
Lemma final_same infos infos' f gs st es f' gs' st' es' : HFH2Message.informational base infos -> HFH2Message.informational base infos' -> HFH2Fields.valid base (HFH2Fields.Response st) gs -> ~ 100 <= st < 200 -> HFH2Fields.valid base (HFH2Fields.Response st') gs' -> ~ 100 <= st' < 200 ->
  infos ++ Head f gs :: es = infos' ++ Head f' gs' :: es' -> infos = infos' /\ f = f' /\ gs = gs' /\ st = st' /\ es = es'.
Proof.
  intros I. revert infos'. induction I as [|e infos (s1 & f1 & -> & V1 & L1) I IH]; intros infos' I' V N V' N' E; destruct I' as [|e' infos' (s2 & f2 & -> & V2 & L2) I'].
  - injection E as -> -> ->. rewrite (HFH2Fields.status_unique _ _ _ _ V V'). auto.
  - injection E as -> -> ->. destruct N. now rewrite (HFH2Fields.status_unique _ _ _ _ V V2).
  - injection E as <- -> _. destruct N'. now rewrite (HFH2Fields.status_unique _ _ _ _ V' V1).
  - injection E as -> E. destruct (IH _ I' V N V' N' E) as (-> & H). auto.
Qed.
Theorem cut2_apart h n m m' a a' : ans2 h n m a -> ~ cut2 h n m' a'.
Proof.
  intros (i & st & gs & -> & (V & N & _ & infos & fin & es & E & I & C & _) & _) (i' & st' & gs' & infos' & es' & Q & E' & I' & V' & N' & _ & P & _). apply code2_inj, lane_inj in Q as <-. rewrite E in E'.
  destruct (final_same _ _ _ _ _ _ _ _ _ _ I I' V N V' N' E') as (_ & -> & _ & _ & ->). exact (pieces_open _ _ P C).
Qed.
(** One beginning, for one stream. *)
Theorem cut2_one h n m m' a a' : cut2 h n m a -> cut2 h n m' a' -> a = a'.
Proof.
  intros (i & st & gs & infos & es & -> & E & I & V & N & _ & _ & ->) (i' & st' & gs' & infos' & es' & Q & E' & I' & V' & N' & _ & _ & ->). apply code2_inj, lane_inj in Q as <-. rewrite E in E'.
  destruct (final_same _ _ _ _ _ _ _ _ _ _ I I' V N V' N' E') as (_ & _ & -> & -> & ->). reflexivity.
Qed.
(** What the client has is a beginning of what the server says on the stream,
    then and later. *)
Theorem cut2_said h h' i m m' a st gs : Consistent Client (hconn h) -> cut2 h (code2 (lane i)) m a -> HFH2Message.response base m' st gs (FSH2Msg.said_on Server i (hconn (h ++ h'))) ->
  Received (HFContext.mkResp st (regular gs) (body (FSH2Msg.said_on Server i (hconn (h ++ h'))))) a false.
Proof.
  intros C (i' & st1 & gs1 & infos1 & es1 & Q & E1 & I1 & V1 & N1 & _ & P1 & ->) (V & N & _ & infos & fin & es & E & I & _). apply code2_inj, lane_inj in Q as <-.
  destruct (FSH2Msg.heard_said _ Client i C) as (z & Z). change (other Client) with Server in Z. rewrite E1 in Z. pose proof E as E0. rewrite hconn_app, FSH2Msg.said_on_app, Z, <- !app_assoc in E0. cbn [app] in E0.
  destruct (final_same _ _ _ _ _ _ _ _ _ _ I1 I V1 N1 V N E0) as (_ & _ & -> & -> & Es). rewrite E. unfold Received. cbn. split; [reflexivity|]. split; [reflexivity|].
  exists (body (z ++ FSH2Msg.said_on Server i (hconn h'))). split; [|discriminate]. pose proof (HFH2Message.info_no_content _ _ I) as Ni. unfold body in *. rewrite flat_map_app, Ni, <- Es. cbn. rewrite flat_map_app. reflexivity.
Qed.
(** Without a header section there is nothing to put down. *)
Theorem headless2 h i : (forall fs, ~ In (Head false fs) (FSH2Msg.heard_on Client i (hconn h))) -> forall m a, ~ cut2 h (code2 (lane i)) m a.
Proof. intros H m a (i' & st & gs & infos & es & Q & E & _). apply code2_inj, lane_inj in Q as <-. apply (H gs). rewrite E. apply in_elt. Qed.
End Two.

(** ** HTTP/3 (T132, T136) *)
Section Three.
Import FS23Narrow HFXBackH3 HFXH3End HFQpackDecode HFQpackSection HFH3ControlWire HFH3Control HFH3Transport HFXH3Free FSH3Push HFH3Frames.
Variable pl : FSH3Msg.policy.
Definition dir3 (i : nat) (m : bytes) : direction := if on_request i then Reply m else Push m.
Definition Scans (d : direction) (es : list event) (gs : list field) (bs : list bytes) : Prop := exists is_, scan d es = Some (Content is_ gs bs) \/ exists tr, scan d es = Some (Ended is_ gs bs tr).
Definition cut3 (t : list qev) (n : nat) (m : bytes) (a : HFContext.resp) : Prop := exists x i es st gs bs, n = code x /\ on_lane (conn t) i x /\
  got3 (conn t) i (skips i) (skipn (skips i) (heard AtClient i (xs (conn t)))) es /\ Scans (dir3 i m) es gs bs /\ HFH3Fields.response_control gs st /\ switches (dir3 i m) gs = false /\ ~ In (CEnd AtClient i) (conn t) /\ a = HFContext.mkResp st (regular gs) (concat bs).
(** The client has given up, or the server has.  Of the latter HF has no
    event for the client ([XReset] is the act of the writer). *)
Definition broke3 (t : list qev) (n : nat) : Prop := (exists x i, n = code x /\ on_lane (conn t) i x /\ (In (XReset AtServer i) (xs (conn t)) \/ In (XStop AtClient i) (xs (conn t)))) \/ In (XLeave AtClient) (xs (conn t)) \/ exists why, In (XRefuse AtClient why) (xs (conn t)).

Lemma push_uni c i q : Push_seen c i q -> on_request i = false. Proof. intros (U & _). exact (SKH3Push23.uni_req _ U). Qed.
Lemma lane_one c i x y : on_lane c i x -> on_lane c i y -> x = y.
Proof.
  intros [(R & ->)|(q & P & ->)] [(R' & ->)|(q' & P' & ->)]; [reflexivity|rewrite (push_uni _ _ _ P') in R; discriminate R|rewrite (push_uni _ _ _ P) in R'; discriminate R'|]. destruct P as (_ & H), P' as (_ & H'). apply SKH3Push23.heads_is in H, H'. congruence.
Qed.
(** All of it, or a beginning: not both, where the answer has one stream. *)
Theorem cut3_apart t n m m' a a' : (forall i j x, on_lane (conn t) i x -> on_lane (conn t) j x -> i = j) -> SKPartLink.ans3_end pl t n m a -> ~ cut3 t n m' a'.
Proof.
  intros One (x & i & es & st & gs & d & (-> & Ol & _) & I) (y & j & es' & st' & gs' & bs & Q & Ol' & _ & _ & _ & _ & N & _). apply code_inj in Q as <-. rewrite (One _ _ _ Ol Ol') in I. exact (N I).
Qed.

(** *** The end, the octets and the decoding *)
Lemma crun_det t s s' : CRun t s -> CRun t s' -> s = s'. Proof. intros A B. exact (xrun_det _ _ _ (crun_x _ _ A) (crun_x _ _ B)). Qed.
(** When the client is told of the end: the server has ended the stream, and
    every octet of it was read before.  So no more comes, and what is read by
    then is all that is ever said on it. *)
Theorem end_read3 c1 c2 s i : CRun (c1 ++ CEnd AtClient i :: c2) s -> In (XFin AtServer i) (xs c1) /\ octets (said AtServer i (xs c1)) = octets (heard AtClient i (xs c1)) /\ said AtServer i (xs (c1 ++ CEnd AtClient i :: c2)) = said AtServer i (xs c1).
Proof.
  intros R. destruct (crun_at _ _ _ _ R) as (s1 & s2 & R1 & S). destruct (end_inv _ _ _ _ S) as [F T]. cbn [opposite] in F, T. pose proof (crun_x _ _ R1) as X. destruct (carried _ _ X AtServer i) as [Ct Ck _]. cbn [opposite] in Ck.
  assert (Fi : In (XFin AtServer i) (xs c1)).
  { clear - X F. revert F. induction X as [|t s e s' X IH S]; intros F; [discriminate F|]. inversion S; subst; cbn [x_fin] in F; try (apply in_or_app; left; exact (IH F)). destruct (lane_cases who AtServer sid i) as [(_ & -> & ->)|(_ & N)]; [apply in_or_app; right; now left|]. rewrite at_lane_there in F by exact N. apply in_or_app. left. exact (IH F). }
  split; [exact Fi|]. split.
  - destruct (read_octets _ _ AtServer i X) as (z & Z). cbn [opposite] in Z. rewrite Z. destruct z as [|b z]; [apply app_nil_r|]. exfalso. rewrite Ck, Ct, Z, length_app in T. cbn in T. lia.
  - assert (Q : FSH3Msg.events AtServer i (CEnd AtClient i :: c2) = []) by exact (proj2 (FSH3Msg.fin_events AtServer i _ _ _ R Fi)).
    rewrite xs_app, said_app. unfold FSH3Msg.events in Q. apply map_eq_nil in Q. rewrite (said_sayings _ _ (xs (CEnd AtClient i :: c2))), Q. cbn. apply app_nil_r.
Qed.
(** A stream that the server abandoned without having ended it: the client is
    never told of an end, whatever comes after. *)
Theorem reset_no_end c1 c2 s i : CRun (c1 ++ CX (XReset AtServer i) :: c2) s -> ~ In (XFin AtServer i) (xs c1) -> ~ In (CEnd AtClient i) (c1 ++ CX (XReset AtServer i) :: c2).
Proof.
  intros R N I. apply in_split in I as (a & b & E). rewrite E in R. destruct (end_read3 _ _ _ _ R) as (F & _). rewrite <- E in R. assert (F' : In (XFin AtServer i) (xs (c1 ++ CX (XReset AtServer i) :: c2))) by (rewrite E, xs_app; apply in_or_app; now left).
  rewrite xs_app in F'. apply in_app_or in F' as [F'|F']; [exact (N F')|]. apply FSH3Msg.in_xs_split in F' as (u & v & Eu). destruct u as [|e u]; [discriminate Eu|]. injection Eu as <- ->.
  change (CX (XReset AtServer i) :: u ++ CX (XFin AtServer i) :: v) with ((CX (XReset AtServer i) :: u) ++ CX (XFin AtServer i) :: v) in R. rewrite app_assoc in R. destruct (crun_at _ _ _ _ R) as (s1 & s2 & R1 & S). inversion S as [e s0 X| |]; subst. inversion X; subst.
  pose proof (proj2 (flags_run _ _ (crun_x _ _ R1) AtServer i)) as Fr. rewrite Fr in *; [discriminate|]. rewrite xs_app. apply in_or_app. right. now left.
Qed.
(** The header section: until the instruction that decodes it is there, no
    response can be put down, whole or in part, whatever octets have come. *)
Theorem undecoded3 t i x blk txt r : on_lane (conn t) i x -> skipn (skips i) (heard AtClient i (xs (conn t))) = (txt, UFrame (FHeaders blk)) :: r -> (forall s fs f, stream s = i -> ~ In (XDec AtClient (Deliver s fs f) (skips i)) (xs (conn t))) ->
  (forall es, ~ got3 (conn t) i (skips i) (skipn (skips i) (heard AtClient i (xs (conn t)))) es) /\ (forall m a, ~ (exists es st gs bs, got3 (conn t) i (skips i) (skipn (skips i) (heard AtClient i (xs (conn t)))) es /\ Scans (dir3 i m) es gs bs /\ a = HFContext.mkResp st (regular gs) (concat bs))).
Proof.
  intros _ E N. assert (G : forall es, ~ got3 (conn t) i (skips i) (skipn (skips i) (heard AtClient i (xs (conn t)))) es).
  { intros es G. rewrite E in G. inversion G; subst. eapply N; [reflexivity|eassumption]. }
  split; [exact G|]. intros m a (es & st & gs & bs & H & _). exact (G _ H).
Qed.

(** *** It is the beginning of what the server said *)
(** As [FSH3Msg.events], with promises. *)
Definition frame3 (x : bytes * unit3 * option (list field)) : event := match x with
  | (_, UFrame (FHeaders _), Some fs) => Headers fs | (_, UFrame (FData b), _) => Data b | (_, UFrame (FPromise _ _), _) => Promise | (_, UFrame (FUnknown _ _), _) => Unknown | _ => InvalidPlacement end.
Definition told3 (i : nat) (c : list cev) : list event := map frame3 (skipn (skips i) (sayings AtServer i (xs c))).
Lemma got3_same c i n l es : got3 c i n l es -> forall (Sy : list (bytes * unit3 * option (list field))), (forall k txt blk fs, nth_error l k = Some (txt, UFrame (FHeaders blk)) -> (exists s f, stream s = i /\ In (XDec AtClient (Deliver s fs f) (n + k)) (xs c)) -> exists txt' blk', nth_error Sy k = Some (txt', UFrame (FHeaders blk'), Some fs)) ->
  l = firstn (len l) (map fst Sy) -> es = firstn (len es) (map frame3 Sy).
Proof.
  induction 1 as [n|n txt blk s fs f l es D St G IH|n txt d l es G IH|n txt q blk l es G IH|n txt ty d l es G IH]; intros Sy H E; [reflexivity|..]; (destruct Sy as [|[[t0 u0] o] Sy]; [discriminate E|]); cbn [len firstn map fst] in E; injection E as Et Eu E; subst t0 u0.
  - destruct (H 0 _ _ fs eq_refl) as (t' & b' & Q); [exists s, f; split; [exact St|rewrite Nat.add_0_r; exact D]|]. cbn in Q. injection Q as _ _ ->. cbn [len map firstn frame3]. f_equal. apply IH; [|exact E]. intros k t1 b1 g N (s1 & f1 & S1 & D1). apply (H (S k) t1 b1 g N). exists s1, f1. split; [exact S1|]. now rewrite <- plus_n_Sm.
  - cbn [len map firstn frame3]. f_equal. apply IH; [|exact E]. intros k t1 b1 g N (s1 & f1 & S1 & D1). apply (H (S k) t1 b1 g N). exists s1, f1. split; [exact S1|]. now rewrite <- plus_n_Sm.
  - cbn [len map firstn frame3]. f_equal. apply IH; [|exact E]. intros k t1 b1 g N (s1 & f1 & S1 & D1). apply (H (S k) t1 b1 g N). exists s1, f1. split; [exact S1|]. now rewrite <- plus_n_Sm.
  - cbn [len map firstn frame3]. f_equal. apply IH; [|exact E]. intros k t1 b1 g N (s1 & f1 & S1 & D1). apply (H (S k) t1 b1 g N). exists s1, f1. split; [exact S1|]. now rewrite <- plus_n_Sm.
Qed.
Lemma firstn_skipn_same {A} k n (l r : list A) : l = firstn n r -> skipn k l = firstn (len (skipn k l)) (skipn k r).
Proof. intros ->. rewrite skipn_firstn_comm. rewrite length_firstn. set (x := skipn k r). destruct (le_lt_dec (n - k) (len x)) as [L|L]; [now rewrite Nat.min_l by exact L|]. rewrite Nat.min_r by lia. now rewrite !firstn_all2 by lia. Qed.
Theorem got3_said P o v r cfg c i es : FSH3PushConf.PushConf P o v r cfg c -> got3 c i (skips i) (skipn (skips i) (heard AtClient i (xs c))) es -> exists z, told3 i c = es ++ z.
Proof.
  intros C G. assert (Q : es = firstn (len es) (told3 i c)).
  { unfold told3. apply (got3_same _ _ _ _ _ G).
    - intros k txt blk fs N (s & f & St & D). apply in_split in D as (a & b & D). destruct (FSH3PushConf.sections_alike _ _ _ _ _ _ C AtServer a b s fs f (skips i + k) D) as (t' & u & blk' & N' & Su). rewrite St in N'.
      rewrite nth_error_skipn. pose proof (FSH3PushConf.units_alike _ _ _ _ _ _ C AtServer i) as Al. cbn [opposite] in Al. rewrite nth_error_skipn, Al in N. rewrite nth_error_firstn in N. destruct (_ <? _); [|discriminate N]. rewrite said_sayings, nth_error_map, N' in N. cbn in N. injection N as -> ->.
      destruct Su as [Su|(q & Su)]; [|discriminate Su]. injection Su as <-. eauto.
    - rewrite <- skipn_map, <- said_sayings. apply (firstn_skipn_same _ (len (heard AtClient i (xs c)))). exact (FSH3PushConf.units_alike _ _ _ _ _ _ C AtServer i). }
  exists (skipn (len es) (told3 i c)). rewrite Q at 1. symmetry. apply firstn_skipn.
Qed.
(** The head that was read stays, and the content only grows. *)
Lemma content_kept d : forall l s gs bs, (exists is_, s = Content is_ gs bs \/ exists tr, s = Ended is_ gs bs tr) -> forall s', consume d s l = Some s' -> exists is_ z, s' = Content is_ gs (bs ++ z) \/ exists tr, s' = Ended is_ gs (bs ++ z) tr.
Proof.
  induction l as [|e l IH]; intros s gs bs (is_ & H) s' E.
  - cbn in E. injection E as <-. exists is_, []. rewrite app_nil_r. destruct H as [->|(tr & ->)]; [now left|right; now exists tr].
  - cbn [consume] in E. destruct (step d s e) as [s1|] eqn:S; [|discriminate E].
    assert (K : exists is1 z1, s1 = Content is1 gs (bs ++ z1) \/ exists tr, s1 = Ended is1 gs (bs ++ z1) tr).
    { destruct H as [->|(tr & ->)]; destruct e; cbn in S; try discriminate S.
      - destruct (switches d gs); [discriminate S|]. injection S as <-. exists is_, []. rewrite app_nil_r. right. eauto.
      - injection S as <-. exists is_, [payload]. now left.
      - destruct d; try discriminate S. destruct (switches _ _); [discriminate S|]. injection S as <-. exists is_, []. rewrite app_nil_r. now left.
      - injection S as <-. exists is_, []. rewrite app_nil_r. now left.
      - destruct (if switches d gs then _ else _); [|discriminate S]. injection S as <-. exists is_, []. rewrite app_nil_r. now left.
      - destruct d; try discriminate S. injection S as <-. exists is_, []. rewrite app_nil_r. right. eauto.
      - injection S as <-. exists is_, []. rewrite app_nil_r. right. eauto.
      - destruct permitted_http; [|discriminate S]. injection S as <-. exists is_, []. rewrite app_nil_r. right. eauto. }
    destruct K as (is1 & z1 & K). destruct (IH s1 gs (bs ++ z1) (ex_intro _ is1 K) s' E) as (is2 & z2 & K2). exists is2, (z1 ++ z2). rewrite app_assoc. exact K2.
Qed.
Lemma scans_more d a z gs bs gs' bs' : Scans d a gs bs -> Scans d (a ++ z) gs' bs' -> gs' = gs /\ exists w, bs' = bs ++ w.
Proof.
  intros (is_ & H) (is' & H'). unfold scan in H, H'. rewrite resume in H'. destruct (consume d (Await []) a) as [s|] eqn:E; [|destruct H as [H|(tr & H)]; discriminate H].
  destruct (consume d s z) as [s'|] eqn:E'; [|destruct H' as [H'|(tr & H')]; discriminate H'].
  destruct (content_kept d z s gs bs) with (s' := s') as (is2 & w & K); [exists is_; destruct H as [H|(tr & H)]; injection H as ->; [now left|right; now exists tr]|exact E'|].
  destruct H' as [H'|(tr & H')]; injection H' as ->; (destruct K as [K|(tr' & K)]; try discriminate K; injection K as _ -> ->; eauto).
Qed.
Theorem cut3_said P o v r cfg t t' i m a st gs bs : FSH3PushConf.PushConf P o v r cfg (conn t) -> (exists x, on_lane (conn t) i x /\ cut3 t (code x) m a) ->
  HFH3Fields.response_control gs st -> Scans (dir3 i m) (told3 i (conn (t ++ t'))) gs bs -> (forall j x, on_lane (conn t) i x -> on_lane (conn t) j x -> j = i) -> skips i <= len (sayings AtServer i (xs (conn t))) ->
  Received (HFContext.mkResp st (regular gs) (concat bs)) a false.
Proof.
  intros C (x & Ol & (y & j & es & st1 & gs1 & bs1 & Q & Oj & G & Sc & Rc & _ & _ & ->)) Rs S One Lk. apply code_inj in Q as <-. pose proof (One _ _ Ol Oj) as ->. destruct (got3_said _ _ _ _ _ _ _ _ C G) as (z & Z).
  assert (T : told3 i (conn (t ++ t')) = told3 i (conn t) ++ map frame3 (sayings AtServer i (xs (conn t')))).
  { unfold told3. rewrite conn_app, xs_app, FSH3Msg.sayings_app, skipn_app. replace (skips i - _) with 0 by lia. now rewrite map_app. }
  rewrite T, Z, <- app_assoc in S. destruct (scans_more _ _ _ _ _ _ _ Sc S) as (-> & w & ->). rewrite (HFH3Fields.status_unique _ _ _ Rc Rs). unfold Received. cbn. split; [reflexivity|]. split; [reflexivity|]. exists (concat w). split; [apply concat_app|discriminate].
Qed.
End Three.
