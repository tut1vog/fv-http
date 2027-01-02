(** * SK-Q7-E3-C3 (file SKHistLink): what a cache uses of responses, whole or
      begun, over connections of the three versions (T146, T150)

    [SKHistRun] over connections that are [SKTurn.Backed].  Of HTTP/1.1 that
    is: the connection conforms and both ends keep their contracts.  There is
    no [SKCutLink.Turned] among the conditions.

    - [used_source]: each exchange that an answer rests on was read at a
      moment of its connection that is no later than the use, and every octet
      of it that was in hand then was made for its request;
    - [used_ended]: what is taken for a whole response was there to its end
      (over HTTP/3, with the end seen);
    - [used_content] (T146): and all of them are of one content, which the
      resource had when each was made.  A whole answer is this content;
    - [used_fill], [used_after_write], [used_asked], [used_pushed]: with a
      request that waits, and after a write: if all was asked for by the
      client, by one exchange asked for after it, or with [Prompted_];
    - [all_at_once] (T150): these together, of one execution and one answer.

    What the origin has to do: [True_begun], [Strong_res]; and where the
    client trusts dates, [Dated_world] and [Told_dates].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec FSInterp FSUse HFServerConn HFClientConn HFXInst HFXOctets QARead QABound TRHop TRRelay TRTalk TRLink FSJoin FS23Nine SKReuse SKReuseSD SKCacheRun SKCacheLink SKCacheGrant SKPart SKPartRun SKPartLink SKPartDate SKCut SKCutLink SKTurn SKHistRun.
From FvHttp Require HFCacheValidate HFContext HFCacheRange HFCachePolicyUse HFCacheRangeInvalidation FSH3Msg.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Link.
Variables (cc : ccfg) (sc : scfg).
Variable pl : FSH3Msg.policy.
Local Abbreviation r := (std sc).
Local Abbreviation E := (sided r cc sc).
Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
Variable tr : forall c, list (g_ev (E (ver c))).
Variable clk : Co -> nat -> nat.
Variable par : Co -> nat -> nat -> Prop.
Local Abbreviation R_ := (fun (x : Co * nat) (e : bool) => reads_at r cc sc pl (scheme (fst x)) (ver (fst x)) e).
Local Abbreviation Seen := (Seen_at r cc sc pl Co ver scheme tr clk par).
Local Abbreviation Put := (Put_ cc sc pl Co ver scheme tr clk par).
Variable W : world.
Variable year : nat.
Variable sec : nat -> nat.
Local Abbreviation Made := (Made_at r cc sc pl Co ver scheme tr clk W year).
Local Abbreviation Asked := (Asked_at r cc sc pl Co ver scheme).
Hypothesis Runs : Runs_ r cc sc Co ver tr.
Hypothesis Backs : forall c, Backed cc sc (ver c) (tr c).
Hypothesis Ticks : Clocks Co clk.
Hypothesis Honest : True_begun r cc sc pl Co ver scheme tr clk W year.

Theorem seen_own x ex e : Seen x ex e -> Owned_part Made Asked x ex e.
Proof. intros S. apply (put_own cc sc pl Co ver scheme tr clk par W year Ticks Honest). exact (proj1 (seen_put cc sc pl Co ver scheme tr clk par Runs Backs x ex e) S). Qed.
(** For a pushed response the request that carries the promise stands in. *)
Theorem prompted_seen : Prompted_ r cc sc pl Co ver scheme tr par -> forall x ex e, Seen x ex e -> Owned_part Made (fun _ => True) x ex e.
Proof.
  intros Pr x ex e S. apply (seen_put cc sc pl Co ver scheme tr clk par Runs Backs) in S. destruct x as [c n]. destruct S as (a & b & Q & L & T & P & G). cbn [fst snd] in *. destruct L as (Rq & An & (s1 & p1 & O1) & T1 & T2).
  pose proof (solid_std sc) as So. destruct (at_few r cc sc So pl (scheme c) (ver c) e a n s1) as (l & Hl). destruct (least l) as (p0 & Ip & Lp); [intros ->; apply Hl in O1; destruct O1|]. apply Hl in Ip. destruct (G _ _ Ip) as (k1 & t1 & Oc1 & M1 & B1).
  assert (Ge1 : Gen _ (reads_at r cc sc pl (scheme c) (ver c) e) a (clk c) (x_ask ex) (clk c (len t1)) (x_ans ex)).
  { exists n, n, (req_method (x_ask ex)), s1, p0, k1, t1. split; [exact Rq|]. split; [exact An|]. split; [exact Ip|]. split; [intros p' O'; apply Lp, Hl, O'|]. split; [exact Oc1|]. split; [exact M1|]. split; [reflexivity|]. intros p' O'. destruct (G _ _ O') as (k' & t2 & Oc & M' & _). eauto. }
  assert (B2 : Begun_at r cc sc pl Co ver scheme tr clk (x_ask ex) (clk c (len t1)) (x_ans ex) e) by (exists c, a, b; auto). destruct (Honest _ _ _ _ B2) as (w1 & Rc1 & Tw1). destruct (at_front r cc sc So pl _ _ _ _ _ _ _ M1) as (y & t2 & Ey).
  exists (clk c (len t1)), w1. split; [split; [exact Tw1|eauto]|]. split; [exact Rc1|]. split; [etransitivity; [|exact T2]; apply (Ticks c); rewrite Ey, length_app; lia|]. intros _.
  destruct (Asks_dec r cc sc pl Co ver scheme par (fun _ _ => True) (c, n)) as [Y|N]; [apply (T1 _ _ Ey), B1, (asks_one cc sc pl (scheme c) (ver c) e n); exact Y|]. destruct (Pr _ _ _ _ _ _ _ Q M1 N) as (j & Pj & B). exact (P j Pj _ _ Ey B).
Qed.

(** ** A cache *)
Variable Window : Co * nat -> nat -> Prop.
Variable rl : HFCacheValidate.rules.
Variable sure : list field -> bool.
Variable reg : HFCacheRangeInvalidation.registry.
Variable strict : bool.
Variable cap : HFCacheRange.capability.
Variable Sel : request -> request -> Prop.
Local Abbreviation Run := (hrun Seen rl sure reg strict cap Sel).
Local Abbreviation Grant := (HGrant Window rl sure strict Sel).
Hypothesis Strong_ : Strong_res W.
Hypothesis Dated_ : Dated_world W sec Sel.
(** The dates that the client trusts, as the origin writes them. *)
Definition Told_dates : Prop := forall q t a, Made q t a -> sure (HFContext.rfields a) = true -> Tells_dates W (HFCacheValidate.config rl) sec t q a.
Hypothesis Dates_ : Told_dates.
Hypothesis Same_uri : forall u v, HFCacheValidate.same_target rl u v -> u = v.
Let Real : forall q t a, Made q t a -> True_all W year t q a := fun q t a H => proj1 H.

Section Answer.
Variables (past : list (@pnote (Co * nat))) (t0 t : nat) (c : list (@group (Co * nat))) (w : want) (obs : HFCachePolicyUse.observation) (G : @group (Co * nat)) (out : list field) (g : basis).
Hypothesis Past : Run past t0 c.
Hypothesis Later : t0 <= t.
Hypothesis Granted : Grant past t c w obs G out g.
Lemma rests z ez : In (z, ez) (exchanges G) -> exists e, Seen z ez e /\ x_got ez <= t /\ ((exists b, In b (bits G) /\ b_from b = z /\ b_ex b = ez /\ b_end b = e) \/ (In (z, ez) (g_checks G) /\ e = true)).
Proof.
  destruct (hgrant_good Seen Window rl sure reg strict cap Sel W year sec Made Asked Real seen_own Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ Past Later Granted) as ([A _ _ C] & _).
  intros I. unfold exchanges in I. apply in_app_or in I as [I|I].
  - apply in_map_iff in I as (b & Q & I). injection Q as <- <-. destruct (A _ I) as (S & L & _). exists (b_end b). split; [exact S|]. split; [exact L|]. left. exists b. auto.
  - destruct (C _ _ I) as (S & L & _). exists true. split; [exact S|]. split; [exact L|]. right. auto.
Qed.
Theorem used_source z ez : In (z, ez) (exchanges G) -> exists e a b, tr (fst z) = a ++ b /\ Ans (R_ z e) a (snd z) (req_method (x_ask ez)) (x_ans ez) /\ clk (fst z) (len a) <= x_got ez <= t /\
  forall s p, Octs (R_ z e) a (snd z) s p -> exists k u, Oct (R_ z e) a s p k /\ Mk (R_ z e) a k (snd z) u /\ (Asks_ (R_ z e) (snd z) -> Beg (R_ z e) u (snd z)).
Proof.
  intros I. destruct (rests _ _ I) as (e & S & L & _). apply (seen_put cc sc pl Co ver scheme tr clk par Runs Backs) in S as (a & b & Q & (_ & An & _ & _ & T) & _ & _ & Gr). exists e, a, b. split; [exact Q|]. split; [exact An|]. split; [lia|exact Gr].
Qed.
Theorem used_ended : (forall z, In z (bits G) -> b_end z = true -> exists a b, tr (fst (b_from z)) = a ++ b /\ Ended_ r cc sc (ver (fst (b_from z))) a (snd (b_from z)) /\ clk (fst (b_from z)) (len a) <= x_got (b_ex z) <= t) /\
  (forall y ey, In (y, ey) (g_checks G) -> exists a b, tr (fst y) = a ++ b /\ Ended_ r cc sc (ver (fst y)) a (snd y) /\ clk (fst y) (len a) <= x_got ey <= t).
Proof.
  destruct (hgrant_good Seen Window rl sure reg strict cap Sel W year sec Made Asked Real seen_own Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ Past Later Granted) as ([A _ _ C] & _).
  assert (K : forall x ex, Seen x ex true -> x_got ex <= t -> exists a b, tr (fst x) = a ++ b /\ Ended_ r cc sc (ver (fst x)) a (snd x) /\ clk (fst x) (len a) <= x_got ex <= t).
  { intros x ex (a & b & Q & (_ & An & _ & _ & Gt) & _) Lt. exists a, b. split; [exact Q|]. split; [|lia]. apply (whole_ended r cc sc pl _ _ _ _ _ _) with (2 := An). pose proof (proj1 (Runs (fst x))) as Ru. rewrite Q in Ru. exact (g_front _ (lawful23s_of r cc sc (solid_std sc) (ver (fst x))) _ _ Ru). }
  split.
  - intros z I Ez. destruct (A _ I) as (S & Lt & _). rewrite Ez in S. exact (K _ _ S Lt).
  - intros y ey I. destruct (C _ _ I) as (S & Lt & _). exact (K _ _ S Lt).
Qed.
Hypothesis Bodies : Body_get G.
Theorem used_content : exists b, (forall z ez, In (z, ez) (exchanges G) -> x_got ez <= t /\ target_of (x_ask ez) = Some (g_id G) /\ exists m, Had W Asked b z ez m) /\ (forall d, Whole_by G d -> d = b) /\
  forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error b i = Some v.
Proof. exact (hist_answers Seen Window rl sure reg strict cap Sel W year sec Made Asked Real seen_own Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ Past Later Granted Bodies). Qed.
Theorem used_fill : Ranged_world W -> g = On_fill \/ g = On_check -> exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ exists m s, m <= t /\ (w_at w <= x_sent ez -> Asked z -> w_at w <= m) /\ W m (w_ask w) = Some s /\
  (forall d, Whole_by G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof. intros Rw Hg. exact (hist_fill Seen Window rl sure reg strict cap Sel W year sec Made Asked Real seen_own Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ Rw Past Later Granted Bodies Hg). Qed.
(** Nothing of the answer is from before the write of [ex], done at [tw]. *)
Definition New_since (tw : nat) : Prop := exists z ez m s, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some s /\ (forall d, Whole_by G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
(** The write is in the history; and what the group began with, if it came
    after the write was done, was asked for after it. *)
Definition Written (tw : nat) : Prop := strict = true /\ (exists x ex ended c1, In (PNote tw (SKPartRun.PTook x ex ended) c1) past /\ Unsafe_done reg ex (g_id G)) /\ (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))).
Theorem used_after_write tw : Written tw -> (forall z ez, In (z, ez) (exchanges G) -> Asked z) -> New_since tw.
Proof.
  intros (Sr & (x & ex & ended & c1 & I & U) & Nf) As. exact (hist_after_write Seen Window rl sure reg strict cap Sel W year sec Made Asked Real seen_own Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ tw x ex ended c1 (g_id G) Sr Past Later Granted Bodies I U eq_refl Nf As).
Qed.
Theorem used_pushed tw : Prompted_ r cc sc pl Co ver scheme tr par -> Written tw -> New_since tw.
Proof.
  intros Pr (Sr & (x & ex & ended & c1 & I & U) & Nf). exact (hist_after_write Seen Window rl sure reg strict cap Sel W year sec Made (fun _ => True) Real (prompted_seen Pr) Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ tw x ex ended c1 (g_id G) Sr Past Later Granted Bodies I U eq_refl Nf (fun _ _ _ => Logic.I)).
Qed.
Theorem used_asked tw y ey : In (y, ey) (exchanges G) -> Asked y -> tw <= x_sent ey -> New_since tw.
Proof.
  intros I A T. destruct used_content as (b & Al & Wh & Oc). destruct (Al _ _ I) as (Lt & _ & m & Lm & As & s & Q & <-). specialize (As A). exists y, ey, m, s. split; [exact I|]. split; [lia|]. split; [exact Q|]. split; [exact Wh|exact Oc].
Qed.
End Answer.

(** ** All of it at once (T150) *)
(** [By]: the exchanges whose time of sending counts.  Those of the client;
    or, with [Prompted_], all. *)
Definition Counts (By : Co * nat -> Prop) : Prop := (forall x, By x -> Asked x) \/ Prompted_ r cc sc pl Co ver scheme tr par.
Lemma counted By : Counts By -> forall x ex e, Seen x ex e -> Owned_part Made By x ex e.
Proof.
  intros [H|H] x ex e S; [destruct (seen_own _ _ _ S) as (g & a & M & Rc & L & As)|destruct (prompted_seen H _ _ _ S) as (g & a & M & Rc & L & As)]; exists g, a; (split; [exact M|]; split; [exact Rc|]; split; [exact L|]; intros B; apply As; auto).
Qed.
Theorem all_at_once By past t0 t c w obs G out g : Counts By -> Ranged_world W -> Run past t0 c -> t0 <= t -> Grant past t c w obs G out g -> Body_get G ->
  PGrant Window rl strict past t c w obs G out g /\
  exists b, (forall z ez, In (z, ez) (exchanges G) -> target_of (x_ask ez) = Some (g_id G) /\ (exists m, Had W By b z ez m) /\
      exists e a a', tr (fst z) = a ++ a' /\ Ans (R_ z e) a (snd z) (req_method (x_ask ez)) (x_ans ez) /\ clk (fst z) (len a) <= x_got ez <= t /\
        forall s p, Octs (R_ z e) a (snd z) s p -> exists k u, Oct (R_ z e) a s p k /\ Mk (R_ z e) a k (snd z) u) /\
    (forall d, Whole_by G d -> d = b) /\ (forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error b i = Some v) /\
    (forall z, In z (bits G) -> b_end z = true -> exists a a', tr (fst (b_from z)) = a ++ a' /\ Ended_ r cc sc (ver (fst (b_from z))) a (snd (b_from z)) /\ clk (fst (b_from z)) (len a) <= x_got (b_ex z) <= t) /\
    (g = On_fill \/ g = On_check -> exists z ez m, In (z, ez) (exchanges G) /\ m <= t /\ (w_at w <= x_sent ez -> By z -> w_at w <= m) /\ exists s, W m (w_ask w) = Some s /\ sh_body s = b) /\
    forall tw, Written past G tw -> (forall z ez, In (z, ez) (exchanges G) -> By z) -> exists z ez m s, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some s /\ sh_body s = b.
Proof.
  intros Cb Rw Past Later Gr Bg. split; [exact (proj1 Gr)|].
  destruct (hist_answers Seen Window rl sure reg strict cap Sel W year sec Made By Real (counted By Cb) Strong_ Dated_ Dates_ Same_uri _ _ _ _ _ _ _ _ _ Past Later Gr Bg) as (b & Al & Wh & Oc). exists b.
  split; [|split; [exact Wh|split; [exact Oc|split; [exact (proj1 (used_ended _ _ _ _ _ _ _ _ _ Past Later Gr))|split]]]].
  - intros z ez I. destruct (Al _ _ I) as (_ & T & H). split; [exact T|]. split; [exact H|]. destruct (used_source _ _ _ _ _ _ _ _ _ Past Later Gr _ _ I) as (e & a & a' & Q & An & L & O). exists e, a, a'. split; [exact Q|]. split; [exact An|]. split; [exact L|].
    intros s p Os. destruct (O _ _ Os) as (k & u & K & M & _). eauto.
  - intros Hg. destruct (hist_waited Seen Window rl sure reg strict cap Sel _ _ _ _ _ _ _ _ _ Past Gr Hg) as (z & ez & I & Gt & Fp). destruct (Al _ _ I) as (_ & _ & m & Lm & As & s & Q & B). exists z, ez, m. split; [exact I|]. split; [lia|]. split; [intros Lw Bz; specialize (As Bz); lia|]. exists s. split; [now rewrite <- (Rw _ _ _ Fp)|exact B].
  - intros tw (Sr & (x & ex & ended & c1 & I & U) & Nf) As. destruct (hist_later Seen Window rl sure reg strict cap Sel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sr Past Gr I U eq_refl Nf) as (z & ez & Iz & Lz). destruct (Al _ _ Iz) as (Lt & _ & m & Lm & Am & s & Q & B). specialize (Am (As _ _ Iz)). exists z, ez, m, s. split; [exact Iz|]. split; [lia|auto].
Qed.
End Link.
