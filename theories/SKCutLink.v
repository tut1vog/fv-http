(** * SK-Q7-E3-C2 (file SKCutLink): a cache over connections that break off,
      in the three versions (T132, T133, T136, T140)

    - [reads_at]: the reading of a response that is there to its end
      ([SKPartLink.reads_end]), or of its beginning ([SKCutOne.cut1],
      [SKCut.cut2], [SKCut.cut3]);
    - [Seen_at]: an exchange that a cache puts down at a moment of the
      connection, whole or not, pushed or not.  [x_got] is no earlier than
      this moment;
    - [Turned]: over HTTP/1.1 only, and only for what broke off: the octets
      in hand were made for the request ([SKCutOne.cut1_duty] has it for
      conforming ends, and [SKCutOneEx.cut_unturned] that SD 2.3 has not);
    - [cut_own]: then the exchange is [SKPartRun.Owned_part];
    - [whole_ended], [grant_ended] (T132): over HTTP/3, before any use that
      rests on a whole response, ordinary or pushed, the client was told of
      the end of its stream;
    - [cut_answers], [cut_fill], [cut_after_write]: [SKPartRun] over such
      connections;
    - [Prompted_], [push_after_write] (T140): for a pushed response, the
      request that carries its promise stands in for its own, if the server
      makes pushed responses only after that request.  [asked_after_write]:
      without that, one later exchange that the client asked for is enough,
      such as a 304.  [SKPushWriteEx] has that what the client sees is not.

    The origin says the truth of what it begins ([True_begun]): what has come
    is the beginning of something that is true.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFServerConn HFClientConn QARead QABound TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRUnits2 TRFreeRun FSJoin FS23H2 FS23Nine FS23Trust SKH2Push SKH2PushServe SKH2Push23 SKReuse SKReuseSD SKCacheRun SKCacheLink SKCacheGrant SKPart SKPartRun SKPartLink SKCut SKCutOne.
From FvHttp Require Import TRFreeTwo FS23Narrow HFConn HFXInst HFXOctets TRTalk SKH2PushDuty FSPush23 FS23H2Old.
From FvHttp Require HFCacheValidate HFContext HFCacheRange HFCacheRangeInvalidation HFH2Frames HFXH2Free FSH3Msg FSH3Push HFXH3Free HFXH3End HFH3Control HFH3Transport TRMade1 TRMade2 FSJoinGap.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.

Section Link.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Variable pl : FSH3Msg.policy.
Local Abbreviation E := (sided r cc sc).

(** ** One connection *)
Definition reads2_cut : reads (E Http2) := Reads _ (Oct reads2) (Mk reads2) (Beg reads2) (Asks_ reads2) (Use reads2) (Octs reads2) (Req reads2) cut2.
Definition reads3_cut : reads (E Http3) := let R := reads3 pl in Reads _ (Oct R) (Mk R) (Beg R) (Asks_ R) (Use R) (Octs R) (Req R) cut3.
Definition reads_at (scheme : bytes) (v : version) (ended : bool) : reads (E v) := if ended then reads_end r cc sc pl scheme v else match v with Http1 => reads1_cut r cc sc scheme | Http2 => reads2_cut | Http3 => reads3_cut end.
Lemma right2_cut : Right_reads _ reads2_cut. Proof. destruct right2 as [A B C D F G H I]. constructor; assumption. Qed.
Lemma right3_cut : Right_reads _ reads3_cut. Proof. destruct (right3 pl) as [A B C D F G H I]. constructor; assumption. Qed.
Lemma at_front scheme v e : forall t k n t0, Mk (reads_at scheme v e) t k n t0 -> exists x t1, t = t0 ++ x :: t1.
Proof. destruct e; [exact (rr_front _ _ (right_end r cc sc So pl scheme v))|]. destruct v; [exact (rr_front _ _ (right1 r cc sc So scheme))|exact (rr_front _ _ right2_cut)|exact (rr_front _ _ right3_cut)]. Qed.
Lemma at_few scheme v e : forall t n s, exists l, forall p, Octs (reads_at scheme v e) t n s p <-> In p l.
Proof. destruct e; [exact (rr_list _ _ (right_end r cc sc So pl scheme v))|]. destruct v; [exact hand_few|exact (rr_list _ _ right2_cut)|exact (rr_list _ _ right3_cut)]. Qed.

(** What the client used so far is taken for [n]; the beginning of a response
    over HTTP/1.1 has no such act. *)
Definition Took_ (scheme : bytes) (v : version) (e : bool) (a : list (g_ev (E v))) (n : nat) : Prop := (v = Http1 /\ e = false) \/ Taken_all _ (reads_at scheme v e) a n.
Definition Turned (scheme : bytes) (v : version) (t : list (g_ev (E v))) : Prop := v = Http1 -> forall a b n m z, t = a ++ b -> Ans (reads_at scheme v false) a n m z -> Grounded _ (reads_at scheme v false) a n.
Theorem at_grounded scheme v e t a b n m z : g_run (E v) t -> g_good (E v) t -> Trusted_of r cc sc v t -> Turned scheme v t -> t = a ++ b -> Took_ scheme v e a n -> Ans (reads_at scheme v e) a n m z -> Grounded _ (reads_at scheme v e) a n.
Proof.
  intros Ru Go Tr Tu Q T An. destruct T as [(V & ->)|T]; [exact (Tu V _ _ _ _ _ Q An)|]. pose proof (lawful23s_of r cc sc So v) as La. pose proof (proj1 (proj1 Tr)) as Sa.
  destruct e; [exact (taken_grounded _ _ (right_end r cc sc So pl scheme v) La t a b n Ru Go Sa Q T)|]. destruct v; [exact (Tu eq_refl _ _ _ _ _ Q An)|exact (taken_grounded _ _ right2_cut La t a b n Ru Go Sa Q T)|exact (taken_grounded _ _ right3_cut La t a b n Ru Go Sa Q T)].
Qed.
(** Over HTTP/3 the whole has the end of the stream before it. *)
Definition Ended_ (v : version) : list (g_ev (E v)) -> nat -> Prop := match v with
  | Http3 => fun a n => exists x i, n = FSH3Push.code x /\ on_lane (FSH3Push.conn a) i x /\ exists c1 c2, FSH3Push.conn a = c1 ++ HFXH3End.CEnd HFH3Control.AtClient i :: c2 /\
      HFXH3Free.octets (HFXH3Free.said HFH3Control.AtServer i (HFXH3End.xs (FSH3Push.conn a))) = HFXH3Free.octets (HFXH3Free.heard HFH3Control.AtClient i (HFXH3End.xs c1))
  | _ => fun _ _ => True end.
Theorem whole_ended scheme v a n m z : g_run (E v) a -> Ans (reads_at scheme v true) a n m z -> Ended_ v a n.
Proof.
  destruct v; cbn [Ended_]; auto. intros (s & R) (x & i & es & st & gs & d & (Q & Ol & _) & I). exists x, i. split; [exact Q|]. split; [exact Ol|]. apply in_split in I as (c1 & c2 & I). exists c1, c2. split; [exact I|].
  pose proof (FSH3Push.qrun_c _ _ R) as C. rewrite I in C |- *. destruct (end_read3 _ _ _ _ C) as (_ & O & F). now rewrite F.
Qed.

(** ** A cache *)
Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
Variable tr : forall c, list (g_ev (E (ver c))).
Variable clk : Co -> nat -> nat.
(** For a pushed response: the request that stands for it, where there is
    one.  [fun _ _ _ => False]: none. *)
Variable par : Co -> nat -> nat -> Prop.
Local Abbreviation R_ := (fun (x : Co * nat) (e : bool) => reads_at (scheme (fst x)) (ver (fst x)) e).
(** The time of sending, for a pushed response, is no later than when the
    request with the promise is there. *)
Definition After_parent (x : Co * nat) (ex : exch) (a : list (g_ev (E (ver (fst x))))) : Prop := forall j, par (fst x) (snd x) j -> forall a1 a2, a = a1 ++ a2 -> Beg (R_ x true) a1 j -> x_sent ex <= clk (fst x) (len a1).
Definition Seen_at (x : Co * nat) (ex : exch) (ended : bool) : Prop := exists a b, tr (fst x) = a ++ b /\ Log_front _ (R_ x ended) (clk (fst x)) a (snd x) ex /\ Took_ (scheme (fst x)) (ver (fst x)) ended a (snd x) /\ After_parent x ex a.
Definition Begun_at (q : request) (time : nat) (a' : HFContext.resp) (ended : bool) : Prop := exists c a b, tr c = a ++ b /\ Gen _ (reads_at (scheme c) (ver c) ended) a (clk c) q time a'.
Definition Asked_at (x : Co * nat) : Prop := Asks_ (R_ x true) (snd x).
Variable W : world.
Variable year : nat.
Definition Made_at (q : request) (time : nat) (a : HFContext.resp) : Prop := True_all W year time q a /\ exists a' e, Begun_at q time a' e /\ Received a a' e.
Definition True_begun : Prop := forall q time a' e, Begun_at q time a' e -> exists a, Received a a' e /\ True_all W year time q a.
Hypothesis Runs : Runs_ r cc sc Co ver tr.
Hypothesis Trust : Trusted_all r cc sc Co ver tr.
Hypothesis Ticks : Clocks Co clk.
Hypothesis Turns : forall c, Turned (scheme c) (ver c) (tr c).
Hypothesis Honest : True_begun.
Lemma same_asks x e : Asks_ (R_ x e) (snd x) <-> Asked_at x.
Proof. unfold Asked_at, reads_at. destruct e, (ver (fst x)); cbn; tauto. Qed.

Lemma cut_front x ex e : Seen_at x ex e -> exists time a t0 k, Made_at (x_ask ex) time a /\ Received a (x_ans ex) e /\ time <= x_got ex /\ (Asked_at x -> x_sent ex <= time) /\
  exists a1 a2, tr (fst x) = a1 ++ a2 /\ After_parent x ex a1 /\ Mk (R_ x e) a1 k (snd x) t0 /\ time = clk (fst x) (len t0).
Proof.
  destruct x as [c n]. intros (a & b & Q & L & T & P). cbn [fst snd] in *. destruct (Runs c) as [Ru Go]. pose proof (at_grounded _ _ _ _ _ _ _ _ _ Ru Go (Trust c) (Turns c) Q T (proj1 (proj2 L))) as G.
  destruct L as (Rq & An & (s1 & p1 & O1) & T1 & T2). destruct (at_few (scheme c) (ver c) e a n s1) as (l & Hl). destruct (least l) as (p0 & Ip & Lp); [intros ->; apply Hl in O1; destruct O1|]. apply Hl in Ip. destruct (G _ _ Ip) as (k1 & t1 & Oc1 & M1 & B1).
  assert (Ge1 : Gen _ (reads_at (scheme c) (ver c) e) a (clk c) (x_ask ex) (clk c (len t1)) (x_ans ex)).
  { exists n, n, (req_method (x_ask ex)), s1, p0, k1, t1. split; [exact Rq|]. split; [exact An|]. split; [exact Ip|]. split; [intros p' O'; apply Lp, Hl, O'|]. split; [exact Oc1|]. split; [exact M1|]. split; [reflexivity|]. intros p' O'. destruct (G _ _ O') as (k' & t2 & Oc & M' & _). eauto. }
  assert (B2 : Begun_at (x_ask ex) (clk c (len t1)) (x_ans ex) e) by (exists c, a, b; auto). destruct (Honest _ _ _ _ B2) as (w1 & Rc1 & Tw1). destruct (at_front _ _ _ _ _ _ _ M1) as (y & t2 & Ey).
  exists (clk c (len t1)), w1, t1, k1. split; [split; [exact Tw1|eauto]|]. split; [exact Rc1|]. split; [etransitivity; [|exact T2]; apply (Ticks c); rewrite Ey, length_app; lia|]. split; [|exists a, b; auto].
  intros As. apply (T1 _ _ Ey). apply B1. apply (same_asks (c, n) e). exact As.
Qed.
Theorem cut_own x ex e : Seen_at x ex e -> Owned_part Made_at Asked_at x ex e.
Proof. intros S. destruct (cut_front _ _ _ S) as (g & a & t0 & k & M & Rc & L & As & _). exists g, a. auto. Qed.

(** ** What follows *)
Variable Window : Co * nat -> nat -> Prop.
Variable rl : HFCacheValidate.rules.
Variable sure : list field -> bool.
Variable reg : HFCacheRangeInvalidation.registry.
Variable strict : bool.
Variable cap : HFCacheRange.capability.
Local Abbreviation Run := (prun Seen_at rl sure reg strict cap).
Hypothesis Strong_ : Strong_res W.
Hypothesis No_dates : forall fs, sure fs = false.
Hypothesis Same_uri : forall u v, HFCacheValidate.same_target rl u v -> u = v.
Let Real : forall q t a, Made_at q t a -> True_all W year t q a := fun q t a H => proj1 H.
Theorem cut_answers past t0 t c w obs G out g : Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G ->
  exists b, (forall z ez, In (z, ez) (exchanges G) -> x_got ez <= t /\ target_of (x_ask ez) = Some (g_id G) /\ exists m, Had W Asked_at b z ez m) /\ (forall d, Whole_of G d -> d = b) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error b i = Some v.
Proof. exact (grant_answers Seen_at Window rl sure reg strict cap No_dates Same_uri W year Made_at Asked_at Real cut_own Strong_ past t0 t c w obs G out g). Qed.
Theorem cut_fill past t0 t c w obs G out g : Ranged_world W -> Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> g = On_fill \/ g = On_check ->
  exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ exists tm s, tm <= t /\ (w_at w <= x_sent ez -> Asked_at z -> w_at w <= tm) /\ W tm (w_ask w) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof. exact (fill_while_waiting Seen_at Window rl sure reg strict cap No_dates Same_uri W year Made_at Asked_at Real cut_own Strong_ past t0 t c w obs G out g). Qed.
Theorem cut_after_write past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> In (PNote tw (SKPartRun.PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))) -> (forall z ez, In (z, ez) (exchanges G) -> Asked_at z) ->
  exists z ez m s, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof. exact (pread_after_write Seen_at Window rl sure reg strict cap No_dates Same_uri W year Made_at Asked_at Real cut_own Strong_ past t0 t c w obs G out g tw x ex ended c1 tg). Qed.
(** T132.  Before a use, the end of each response that is taken for a whole,
    or for a 304, was seen; and every octet of it was read by then. *)
Theorem grant_ended past t0 t c w obs G out g : Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g ->
  (forall z, In z (bits G) -> b_end z = true -> exists a b, tr (fst (b_from z)) = a ++ b /\ Ended_ (ver (fst (b_from z))) a (snd (b_from z)) /\ clk (fst (b_from z)) (len a) <= x_got (b_ex z) <= t) /\
  (forall y ey, In (y, ey) (g_checks G) -> exists a b, tr (fst y) = a ++ b /\ Ended_ (ver (fst y)) a (snd y) /\ clk (fst y) (len a) <= x_got ey <= t).
Proof.
  intros R L St Gr. pose proof (grant_inv Seen_at Window rl sure reg strict cap No_dates Same_uri _ _ _ _ _ _ _ _ _ R L Gr) as Iv.
  assert (K : forall x ex, Seen_at x ex true -> x_got ex <= t -> exists a b, tr (fst x) = a ++ b /\ Ended_ (ver (fst x)) a (snd x) /\ clk (fst x) (len a) <= x_got ex <= t).
  { intros x ex (a & b & Q & (_ & An & _ & _ & Gt) & _) Lt. exists a, b. split; [exact Q|]. split; [|lia]. apply (whole_ended _ _ _ _ _ _) with (2 := An). pose proof (proj1 (Runs (fst x))) as Ru. rewrite Q in Ru. exact (g_front _ (lawful23s_of r cc sc So (ver (fst x))) _ _ Ru). }
  split.
  - intros z I Ez. destruct (iv_bits _ _ _ _ Iv _ I) as (S & Lt & _). rewrite Ez in S. exact (K _ _ S Lt).
  - intros y ey I. destruct (iv_checks _ _ _ _ Iv _ _ I) as (S & Lt & _). exact (K _ _ S Lt).
Qed.

(** ** Pushed responses after a write (T140) *)
(** One exchange of the group that the client asked for after the write is
    enough, such as the 304 to a validation of a pushed response: all rest on
    one content. *)
Theorem asked_after_write past t0 t c w obs G out g tw y ey : Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> In (y, ey) (exchanges G) -> Asked_at y -> tw <= x_sent ey ->
  exists m s, tw <= m <= t /\ W m (x_ask ey) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof.
  intros R L St Gr B I A T. destruct (cut_answers _ _ _ _ _ _ _ _ _ R L St Gr B) as (b & Al & Wh & Oc). destruct (Al _ _ I) as (Lt & _ & m & Lm & As & s & E & <-). exists m, s. specialize (As A). split; [lia|]. split; [exact E|]. split; [exact Wh|exact Oc].
Qed.
(** The server makes what is not asked for by the client only after the
    request that stands for it. *)
Definition Prompted_ : Prop := forall c e a b k n t0, tr c = a ++ b -> Mk (reads_at (scheme c) (ver c) e) a k n t0 -> ~ Asks_ (reads_at (scheme c) (ver c) true) n -> exists j, par c n j /\ Beg (reads_at (scheme c) (ver c) true) t0 j.
Lemma some_code (f : nat -> nat) n : (forall j, j <= f j) -> (exists j, n = f j) \/ ~ exists j, n = f j.
Proof.
  intros G. destruct (Exists_dec (fun j => n = f j) (seq 0 (S n)) (fun j => Nat.eq_dec n (f j))) as [X|X]; [left; apply Exists_exists in X as (j & _ & X); eauto|right].
  intros (j & Q). apply X. apply Exists_exists. exists j. split; [apply in_seq; pose proof (G j); lia|exact Q].
Qed.
Lemma Asks_dec x : Asked_at x \/ ~ Asked_at x.
Proof.
  unfold Asked_at, reads_at. destruct (ver (fst x)); cbn; [now left|apply (some_code (fun j => code2 (TReq j))); cbn; lia|apply (some_code (fun j => FSH3Push.code (TReq j)))].
  intros j. cbn [FSH3Push.code]. destruct (FSH3Push.xl_cases j) as [(A & ->)|[(A & ->)|(_ & _ & ->)]]; [lia| |lia]. pose proof (Nat.div_mod_eq j 4). lia.
Qed.
Theorem prompted_own : Prompted_ -> forall x ex e, Seen_at x ex e -> Owned_part Made_at (fun _ => True) x ex e.
Proof.
  intros Pr x ex e S. destruct (cut_front _ _ _ S) as (g & a & t0 & k & M & Rc & L & As & a1 & a2 & Q & P & Mk_ & ->). exists (clk (fst x) (len t0)), a. split; [exact M|]. split; [exact Rc|]. split; [exact L|]. intros _. destruct (Asks_dec x) as [Y|N]; [exact (As Y)|].
  destruct (Pr _ _ _ _ _ _ _ Q Mk_ N) as (j & Pj & B). destruct (at_front _ _ _ _ _ _ _ Mk_) as (y & t1 & Ey). exact (P j Pj _ _ Ey B).
Qed.
Theorem push_after_write past t0 t c w obs G out g tw x ex ended c1 tg : Prompted_ -> strict = true -> Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> In (PNote tw (SKPartRun.PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))) ->
  exists z ez m s, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof.
  intros Pr Sr R L St Gr B I U Ti Nf. exact (pread_after_write Seen_at Window rl sure reg strict cap No_dates Same_uri W year Made_at (fun _ => True) Real (prompted_own Pr) Strong_ past t0 t c w obs G out g tw x ex ended c1 tg Sr R L St Gr B I U Ti Nf (fun _ _ _ => Logic.I)).
Qed.
End Link.

(** ** Which request carries the promise *)
(** On the connection as it is in the end.  A promise of one identifier for
    two requests gives two parents, and then both have to be there. *)
Definition parent2 (t : list hev) (n j : nat) : Prop := exists q i, n = code2 (TPush q) /\ j = code2 (TReq i) /\ SKH2Push.Promised_on i q (hconn t).
Definition parent3 (t : list FSH3Push.qev) (n j : nat) : Prop := exists q i, n = FSH3Push.code (TPush q) /\ j = FSH3Push.code (TReq i) /\ FSH3Push.Promised_on q i (FSH3Push.conn t).
(** Each pushed response is made after the client has begun the request on
    whose stream it is promised. *)
Definition After2 (t : list hev) : Prop := forall a b k q t0, t = a ++ b -> Made2 a k (Some (TPush q)) t0 -> exists i, SKH2Push.Promised_on i q (hconn t) /\ TRMade2.Begun2 i (hconn t0).
Definition After3 (t : list FSH3Push.qev) : Prop := forall a b k q t0, t = a ++ b -> FSH3Push.Made a k (Some (TPush q)) t0 -> exists i, FSH3Push.Promised_on q i (FSH3Push.conn t) /\ FSJoinGap.Opened i (FSH3Push.conn t0).
Theorem after2_prompted r cc sc pl scheme t : After2 t -> Prompted_ r cc sc pl unit (fun _ => Http2) (fun _ => scheme) (fun _ => t) (fun _ => parent2 t).
Proof.
  intros A c e a b k n t0 Q M N. assert (M' : exists x, n = code2 x /\ Made2 a k (Some x) t0) by (destruct e; exact M). destruct M' as (x & -> & M'). destruct x as [j|q]; [destruct N; exists j; reflexivity|].
  destruct (A _ _ _ _ _ Q M') as (i & P & B). exists (code2 (TReq i)). split; [exists q, i; auto|exists i; auto].
Qed.
Theorem after3_prompted r cc sc pl scheme t : After3 t -> Prompted_ r cc sc pl unit (fun _ => Http3) (fun _ => scheme) (fun _ => t) (fun _ => parent3 t).
Proof.
  intros A c e a b k n t0 Q M N. assert (M' : exists x, n = FSH3Push.code x /\ FSH3Push.Made a k (Some x) t0) by (destruct e; exact M). destruct M' as (x & -> & M'). destruct x as [j|q]; [destruct N; exists j; reflexivity|].
  destruct (A _ _ _ _ _ Q M') as (i & P & B). exists (FSH3Push.code (TReq i)). split; [exists q, i; auto|exists i; auto].
Qed.
