(** * SK-Q7-E3-C (file SKPartLink): parts, over connections of the three
      versions (T130)

    [SKPartRun] asks for what the client has of each exchange, and for what
    was made.  Here both are read off connections of SD 2.3, as
    [SKCacheLink] does it, with one thing put right:

    - [reads3_end]: over HTTP/3, an answer is read to its end only when the
      client has seen the end of its stream ([HFXH3End.CEnd]).
      [SKCacheLink.reads3] does not ask for it, and without Content-Length
      it lets the beginning of a response pass for the whole
      ([SKPartThreeEx.short_as_whole]).  HTTP/2 has END_STREAM in its reading,
      and HTTP/1.1 the end of the message;
    - [all_parts_own]: on connections that are [Trusted_of], what is read to
      the end was made for the request, and between the two times;
    - [linked_answers], [linked_fill], [linked_after_write]: [SKPartRun] over
      such connections, with an origin that says the truth when it makes a
      response.

    A response that broke off is not read off a connection here: [Seen_end]
    has none.  [SKPartRun] has them, from whatever says what was there.  No
    axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFServerConn HFClientConn QARead QABound TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRUnits2 TRFreeRun FSJoin FS23H2 FS23Nine FS23Trust SKH2Push SKH2PushServe SKH2Push23 SKReuse SKReuseSD SKCacheRun SKCacheLink SKCacheGrant SKPart SKPartRun.
From FvHttp Require Import TRFreeTwo FS23Narrow HFConn HFXInst HFXOctets TRTalk SKH2PushDuty FSPush23 FS23H2Old.
From FvHttp Require HFH2State HFH2Control HFCacheValidate HFCacheValidateRequest Cache Conditional HFCachePolicyUse HFContext HFCacheValidateUpdate HFCachePolicyStore HFCacheRangeInvalidation CacheMore HFH2Frames HFH2Fields HFH2Message HFXH2Unit HFXH2Wire HFXH2Free FSH2Local FSH2Msg FSH3Push.
From FvHttp Require TRMade1 TRMade2 HFXRun Response HFXH3Free HFH3ControlWire HFH3Control HFQpackDecode HFQpackSection HFH3Frames HFH3Fields FSH3Msg FSH3PushConf TRUnits3 HXMade3 FSCandSide HFXBackH3 HFXH3End FSJoinGap SKH3Push SKH3Push23.
From FvHttp Require HFUri HFOrigin HFCacheRange HFCacheRangeUnion.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section Three.
Import FS23Narrow HFXBackH3 HFXH3End HFH3Control HFXH3Free FSH3Push.
Variable pl : FSH3Msg.policy.
Definition ans3_end (t : list qev) (n : nat) (m : bytes) (a : HFContext.resp) : Prop := exists x i es st gs d, (n = code x /\ on_lane (conn t) i x /\
  got3 (conn t) i (skips i) (skipn (skips i) (HFXH3Free.heard AtClient i (xs (conn t)))) es /\ ends3 pl (if on_request i then HFH3Frames.Reply m else HFH3Frames.Push m) es gs d /\ HFH3Fields.response_control gs st /\ a = HFContext.mkResp st (SKReuseSD.regular gs) d) /\ In (CEnd AtClient i) (conn t).
Definition reads3_end := let R := reads3 pl in Reads _ (Oct R) (Mk R) (Beg R) (Asks_ R) (Use R) (Octs R) (Req R) ans3_end.
Lemma right3_end : Right_reads _ reads3_end.
Proof. destruct (right3 pl) as [A B C D E F G H]. constructor; assumption. Qed.
Lemma end_log t clk n ex : Log _ reads3_end t clk n ex -> Log _ (reads3 pl) t clk n ex.
Proof. intros (Q & (x & i & es & st & gs & d & H & _) & R). split; [exact Q|]. split; [exists x, i, es, st, gs, d; exact H|exact R]. Qed.
End Three.

Section Cache.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Variable pl : FSH3Msg.policy.
Definition reads_end (scheme : bytes) (v : version) : reads (sided r cc sc v) := match v with Http1 => reads1 r cc sc scheme | Http2 => reads2 | Http3 => reads3_end pl end.
Theorem right_end scheme v : Right_reads _ (reads_end scheme v).
Proof. destruct v; [exact (right1 r cc sc So scheme)|exact right2|exact (right3_end pl)]. Qed.

Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
Variable tr : forall c, list (g_ev (sided r cc sc (ver c))).
Variable clk : Co -> nat -> nat.
Definition Seen_end (x : Co * nat) (ex : exch) (ended : bool) : Prop := ended = true /\ Log _ (reads_end (scheme (fst x)) (ver (fst x))) (tr (fst x)) (clk (fst x)) (snd x) ex.
Definition Made_end (q : request) (time : nat) (a : HFContext.resp) : Prop := exists c, Gen _ (reads_end (scheme c) (ver c)) (tr c) (clk c) q time a.
Definition Asked_end (x : Co * nat) : Prop := Asks_ (reads_end (scheme (fst x)) (ver (fst x))) (snd x).
Hypothesis Runs : Runs_ r cc sc Co ver tr.
Hypothesis Trust : Trusted_all r cc sc Co ver tr.
Hypothesis Ticks : Clocks Co clk.
Theorem all_parts_own x ex ended : Seen_end x ex ended -> Owned_part Made_end Asked_end x ex ended.
Proof.
  destruct x as [c n]. intros (-> & L). destruct (Runs c) as [Ru Go]. destruct (kind_own _ _ (right_end (scheme c) (ver c)) _ (clk c) (lawful23s_of r cc sc So (ver c)) Ru Go (proj1 (proj1 (Trust c))) n ex (Ticks c) L) as (g & G & H1 & H2).
  exists g, (x_ans ex). split; [exists c; exact G|]. split; [|split; [exact H1|exact H2]]. split; [reflexivity|]. split; [reflexivity|]. exists []. split; [symmetry; apply app_nil_r|reflexivity].
Qed.

Variable Window : Co * nat -> nat -> Prop.
Variable rl : HFCacheValidate.rules.
Variable sure : list field -> bool.
Variable reg : HFCacheRangeInvalidation.registry.
Variable strict : bool.
Variable cap : HFCacheRange.capability.
Local Abbreviation Run := (prun Seen_end rl sure reg strict cap).
Variable W : world.
Variable year : nat.
Hypothesis True_ : forall q t a, Made_end q t a -> True_all W year t q a.
Hypothesis Strong_ : Strong_res W.
Hypothesis No_dates : forall fs, sure fs = false.
Hypothesis Same_uri : forall u v, HFCacheValidate.same_target rl u v -> u = v.
Theorem linked_answers past t0 t c w obs G out g : Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G ->
  exists b, (forall z ez, In (z, ez) (exchanges G) -> x_got ez <= t /\ target_of (x_ask ez) = Some (g_id G) /\ exists m, Had W Asked_end b z ez m) /\ (forall d, Whole_of G d -> d = b) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error b i = Some v.
Proof. exact (grant_answers Seen_end Window rl sure reg strict cap No_dates Same_uri W year Made_end Asked_end True_ all_parts_own Strong_ past t0 t c w obs G out g). Qed.
Theorem linked_fill past t0 t c w obs G out g : Ranged_world W -> Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> g = On_fill \/ g = On_check ->
  exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ exists tm s, tm <= t /\ (w_at w <= x_sent ez -> Asked_end z -> w_at w <= tm) /\ W tm (w_ask w) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof. exact (fill_while_waiting Seen_end Window rl sure reg strict cap No_dates Same_uri W year Made_end Asked_end True_ all_parts_own Strong_ past t0 t c w obs G out g). Qed.
Theorem linked_after_write past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> Run past t0 c -> t0 <= t -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> In (PNote tw (SKPartRun.PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))) -> (forall z ez, In (z, ez) (exchanges G) -> Asked_end z) ->
  exists z ez m s, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof. exact (pread_after_write Seen_end Window rl sure reg strict cap No_dates Same_uri W year Made_end Asked_end True_ all_parts_own Strong_ past t0 t c w obs G out g tw x ex ended c1 tg). Qed.
End Cache.
