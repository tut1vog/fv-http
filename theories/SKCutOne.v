(** * SK-Q7-E3-C2 (file SKCutOne): the beginning of a response over HTTP/1.1
      (T134)

    The client has no act of use for the octets of a response that is not
    there to its end: in SD 2.3 an octet is used ([TRMade1.RTake]) only of
    what was read as a whole ([TRMade1.Filed_as]).  So the beginning of a
    response is read here off the state of the client: what has arrived and
    is unused ([HFClientConn.c_in]), for the request that waits
    ([HFClientConn.c_owner]).

    - [cut1]: the header section is there ([HFGiven.RspPart]), it is no 1xx,
      and there is no complete response yet;
    - [broke1]: the connection was lost, or is over, or what has come does
      not end well;
    - [cut1_apart]: a request whose answer was read has no beginning of one;
    - [in_hand]: the octets in hand are all of the one response that the
      server put in this place, and it is counted for the same request;
    - [cut1_grounded]: with a server that makes each response for the request
      it is counted for, they were made for that request;
    - [cut1_duty]: both ends conform and keep their contracts
      ([SKH1Duty.Contracts]): then it is so;
    - [cut1_said]: and it is the beginning of the response that was sent.

    [SKCutOneEx] has that the verdict of SD 2.3 does not give it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require FSThree.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HFXHops HSAlign TRMade1 TRLevel QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber HXRead Server TRStand TREnd TRPairs TROrigin TRAcross TRFound TRStandard HSIdle HSRefuse HSDInterp HSDUnasked HSDEnds HSDWire HSDEndsH HSDStraight HSDOut HSDBound HSDH1 TRDesync TRShape FSEnd FSCand FSCandSide FSPledge FSHead FSLocal FSInterp FSOrder FSUse SKH1Ends SKH1Duty.
From FvHttp Require HFGiven HFContext SKReuse SKCacheRun SKCacheLink SKCut FSJoin TRLink TRLinks SKPart.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition at_client (t : list rev1) : cconn := fst (replay (conn t)).
(** No complete response at the front of [x]. *)
Definition Unended (m x : bytes) : Prop := forall u z r h, x = u ++ z -> ~ RspOctets rlenient m u r h.
Definition cut1 (t : list rev1) (i : nat) (_ : bytes) (a : HFContext.resp) : Prop := let k := at_client t in exists q minor st rs fs d, i = c_owner k /\ nth_error (c_sent k) i = Some q /\
  HFGiven.RspPart (req_method q) (c_in k) (minor, st, rs, fs) d /\ 200 <= st /\ Unended (req_method q) (c_in k) /\ a = HFContext.mkResp st fs d.
Definition hand1 (t : list rev1) (i : nat) (_ : unit) (p : nat) : Prop := i = c_owner (at_client t) /\ kpos (at_client t) <= p < kpos (at_client t) + len (c_in (at_client t)).
(** The connection is lost or over, or nothing that could come would make a
    response of it. *)
Definition broke1 (ro : rrole) (t : list rev1) (i : nat) : Prop := let k := at_client t in i = c_owner k /\ (c_end k <> EOpen \/ c_mode k = MClosed \/ exists q, nth_error (c_sent k) i = Some q /\ ClientSays ro (c_end k) (req_method q) (c_in k) CIncomplete).

Section Read.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Variable scheme : bytes.
Local Abbreviation R1 := (SKCacheLink.reads1 r cc sc scheme).
Definition reads1_cut : SKCacheLink.reads (FSJoin.with_side (TRLinks.engine1 r cc sc) (side22 r cc sc)) :=
  SKCacheLink.Reads _ (SKCacheLink.Oct R1) (SKCacheLink.Mk R1) (SKCacheLink.Beg R1) (SKCacheLink.Asks_ R1) (SKCacheLink.Use R1) hand1 (SKCacheLink.Req R1) cut1.
Lemma hand_few t n s : exists l, forall p, hand1 t n s p <-> In p l.
Proof.
  destruct (Nat.eq_dec n (c_owner (at_client t))) as [->|N]; [|exists []; intros p; split; [intros (E & _); contradiction|intros []]].
  exists (seq (kpos (at_client t)) (len (c_in (at_client t)))). intros p. rewrite in_seq. unfold hand1. tauto.
Qed.
Lemma cut_some t i m a : cut1 t i m a -> exists s p, hand1 t i s p.
Proof.
  intros (q & mi & st & rs & fs & d & -> & _ & P & _). exists tt, (kpos (at_client t)). split; [reflexivity|]. apply part_some in P. destruct (c_in (at_client t)); [now destruct P|cbn; lia].
Qed.
Lemma run_state t b : QARead.Run r cc sc t b -> b = replay t.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & _)]; [reflexivity|]. rewrite replay_snoc, <- IH. reflexivity. Qed.
Theorem cut1_apart t b i m m' a a' : RRun r cc sc t b -> SKCacheLink.ans1 t i m a -> ~ cut1 t i m' a'.
Proof.
  intros R (w & x & z & md & I & _) (q & mi & st & rs & fs & d & E & _). pose proof (rrun_x _ _ _ _ _ R) as X. pose proof (run_state _ _ X) as Eb. destruct (TRNumber.client_counts _ _ _ _ _ X) as (C & _).
  destruct (counts_up _ _ _ C) as (_ & Up). assert (J : In (i, true) (map fnum (files_ (conn t)))).
  { apply in_split in I as (u & v & ->). unfold files_. rewrite flat_map_app, map_app. apply in_or_app. right. cbn. now left. }
  destruct (Up _ _ J) as (_ & L). specialize (L eq_refl). unfold at_client in E. rewrite <- Eb in E. lia.
Qed.
Lemma made_begun1 t b k i : Solid r -> RRun r cc sc t b -> Right t k i -> exists t0 t1, t = t0 ++ RMake (Some i) :: t1 /\ len (makes t0) = k /\ Begun1 i (conn t0).
Proof.
  intros So R M. destruct (SKCacheLink.nth_split_make _ _ _ M) as (t0 & t1 & Et & K). exists t0, t1. split; [exact Et|]. split; [exact K|].
  assert (Rf : exists b', RRun r cc sc (t0 ++ [RMake (Some i)]) b') by (destruct (TRLinks.lawful1 r cc sc So) as [_ _ _ Fr _ _ _ _ _ _ _]; cbn in Fr; apply (Fr _ t1); rewrite <- app_assoc; cbn [app]; rewrite <- Et; exists b; exact R).
  destruct Rf as (b' & Rf). inversion Rf as [Q|u b0 src R0 B Q|u b0 v ks b1 R0 S L F Q|u b0 e b1 R0 S W Q|u b0 p0 m R0 W1 W2 Q]; [destruct t0; discriminate Q|..]; apply app_inj_tail in Q as [-> Q]; try discriminate Q. injection Q as ->. exact (B _ eq_refl).
Qed.
End Read.

(** ** What is in hand is of one response *)
Section Std.
Variables (c : ccfg) (d : scfg).
Lemma head_done t g z : SentHead t g -> (exists minor, rsp_version (ri_rsp g) = (1, minor)) -> rsp_status (ri_rsp g) <> 101 -> ~ Unended s_HEAD (ri_text g ++ z).
Proof.
  intros (h0 & x & Et & Hh & _) (minor & Ve) N U. rewrite Ve in Hh. destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & Ev & _ & Hv). assert (v = h0) as -> by (rewrite Et in Ev; symmetry; exact (app_inv_tail _ _ _ Ev)).
  pose proof (Hv []) as H3. rewrite app_nil_r in H3. destruct (head_whole h0 minor _ _ _ N H3) as (r & k & O). apply (U h0 (x ++ z) r k); [now rewrite Et, <- app_assoc|]. exact (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) O).
Qed.
Theorem in_hand t k s q h dd : XRun c d t (k, s) -> H1sent t -> Straight_ t -> nth_error (c_sent k) (c_owner k) = Some q -> HFGiven.RspPart (req_method q) (c_in k) h dd -> Unended (req_method q) (c_in k) ->
  exists g y, In g (gens t) /\ ri_group g = c_owner k /\ ri_at g = kpos k /\ ri_text g = c_in k ++ y.
Proof.
  intros X Hs St Q P U. pose proof (proj2 (run_std c d _ _) X) as R0. pose proof (ends_sent c d _ _ X Hs St) as En2. pose proof (solid_std d) as So. pose proof (part_some _ _ _ _ P) as Ne.
  destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB. assert (Wr : wrote_ t = len (s_out s)) by (unfold wrote_; now rewrite <- (state_outs _ _ _ ToClient _ _ R0)).
  assert (Lk : kpos k < wrote_ t) by (pose proof (proj2 (in_kept _ _ _ _ _ R0)) as Lk; cbn [fst] in Lk; rewrite Wr, EB, length_app; unfold kpos; destruct (c_in k); [now destruct Ne|cbn in *; lia]).
  pose proof (ends2_before c d _ _ _ X St En2 Lk) as En. destruct (next_start _ _ _ _ _ So R0 St En) as (g & l & s0 & Ig & Ag); [exact Lk|]. cbn [fst] in Ag. pose proof (gives_in _ _ _ _ Ig) as Gg. destruct (gens_lie _ _ _ So _ _ R0) as [Ti _].
  assert (Gn : ri_group g = c_owner k).
  { destruct (TRNumber.client_counts _ _ _ _ _ R0) as [Cf Rw]. pose proof (server_counts _ _ _ _ _ R0) as Cg. cbn [fst snd] in *. pose proof Ti as Ti'. rewrite <- gives_gens in Ti'. set (i := c_owner k). set (a := kpos k).
    refine (both_count (files_ t ++ [(i, a, S a, l, false)]) (gives_ t) 0 0 (if l then S i else i) _ (S a) (row_app _ _ _ _ (Rw St) _ _) Ti' _ _ Cg _ g l s0 i (S a) l false Ig _).
    - cbn. repeat split; unfold a; lia.
    - intros [[g1 l1] s1] J. exact (gens_text _ _ _ _ _ _ R0 (gives_in _ _ _ _ J)).
    - rewrite map_app. apply counts_app. exists i. split; [exact Cf|]. cbn. destruct l; auto.
    - intros g1 l1 s1 i1 a1 z1 f1 s1' J J' M. apply in_app_or in J' as [J'|[[= <- <- <- <- <-]|[]]]; [destruct (En _ _ _ _ _ _ _ _ J J' M) as (E1 & E2 & _); auto|].
      pose proof (gen_some _ _ _ _ _ _ R0 Gg) as Sg. assert (E : g1 = g) by (apply (gen_same _ _ _ So _ _ _ _ a R0 (gives_in _ _ _ _ J) Gg); unfold a in *; lia). subst g1. pose proof (give_same _ _ _ So _ _ _ _ R0 J Ig eq_refl) as E. injection E as -> ->. unfold a. split; [lia|reflexivity].
    - apply in_or_app. right. left. unfold i, a. rewrite Ag. reflexivity. }
  destruct (place_at c d _ _ _ _ X Gg Ag) as (B' & Y & Ec & _ & _). exists g. rewrite <- Gn in Q.
  assert (Le : len (c_in k) <= len (ri_text g)).
  { destruct (le_lt_dec (len (c_in k)) (len (ri_text g))) as [L|L]; [exact L|exfalso]. assert (Ex : exists w, c_in k = ri_text g ++ w).
    { exists (skipn (len (ri_text g)) (c_in k)). rewrite <- (firstn_skipn (len (ri_text g)) (c_in k)) at 1. f_equal. apply (f_equal (firstn (len (ri_text g)))) in Ec. rewrite !firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Ec. replace (len (ri_text g) - len (c_in k)) with 0 in Ec by lia. rewrite firstn_O, app_nil_r in Ec. exact Ec. }
    destruct Ex as (w & Ew). destruct (framed_or c d _ _ _ _ _ X Gg Q) as [Fg|(Hq & N101)].
    - destruct (asked_at c d _ _ _ _ _ X Fg Gg Q) as [(h1 & O)|C]; [exact (U _ _ _ _ Ew (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) O))|].
      pose proof (closes_at c d _ _ _ _ _ X Fg Gg Q C) as La. destruct (text_place t g Ti Gg) as (Pr & Y' & Ex & Lp). rewrite Ex, !length_app in La. unfold stop in La.
      pose proof (proj2 (in_kept _ _ _ _ _ R0)) as Lk'. cbn [fst] in Lk'. assert (W : wrote_ t <= len (texts (map IRsp (gens t)))).
      { destruct (place_at c d _ _ _ _ X Gg Ag) as (B2 & Y2 & E2 & L2 & L3). destruct (mades_tile ToClient _ _ _ _ X) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx.
        assert (Em : mades ToClient t = map IRsp (gens t)) by (unfold mades, gens; clear; induction t as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em in Tx. rewrite Tx, length_app, Wr. lia. }
      rewrite Ex, !length_app in W. rewrite Wr, EB, length_app in W. unfold kpos in *. rewrite Ew, length_app in *. lia.
    - destruct (made_rhead c d _ _ _ _ X Gg) as (mi & _ & Ve & _). refine (head_done t g w _ (ex_intro _ mi Ve) N101 _); [apply (Hs g q Gg); [rewrite <- (xrun_state _ _ _ _ X); exact Q|exact Hq]|]. rewrite <- Ew, <- Hq. exact U. }
  exists (skipn (len (c_in k)) (ri_text g)). split; [exact Gg|]. split; [exact Gn|]. split; [exact Ag|]. rewrite <- (firstn_skipn (len (c_in k)) (ri_text g)) at 1. f_equal.
  apply (f_equal (firstn (len (c_in k)))) in Ec. rewrite !firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Ec. replace (len (c_in k) - len (ri_text g)) with 0 in Ec by lia. rewrite firstn_O, app_nil_r in Ec. symmetry. exact Ec.
Qed.

(** ** And it was made for the request *)
Theorem cut1_grounded scheme t b i m a : RRun (std d) c d t b -> H1sent (conn t) -> Straight_ (conn t) -> Made_in_turn t -> cut1 t i m a -> SKCut.Grounded _ (reads1_cut (std d) c d scheme) t i.
Proof.
  intros R Hs St Mt (q & mi & st & rs & fs & dd & Ei & Q & P & _ & U & _) [] p (_ & Lp). pose proof (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) as X. pose proof (xrun_state _ _ _ _ X) as Eb. unfold at_client in *. rewrite <- Eb in *. destruct b as [k s]. cbn [fst] in *. subst i.
  destruct (in_hand _ _ _ _ _ _ X Hs St Q P U) as (g & y & Ig & Eg & Ag & Et). pose proof (rrun_x _ _ _ _ _ R) as R0.
  assert (Lw : p < wrote_ (conn t)).
  { destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB. unfold wrote_. rewrite <- (state_outs _ _ _ ToClient _ _ R0). cbn [s_side snd]. rewrite EB, length_app. pose proof (proj2 (in_kept _ _ _ _ _ R0)) as Lk. cbn [fst] in Lk. unfold kpos in Lp. lia. }
  rewrite <- (labels_len _ _ _ _ _ R) in Lw. destruct (nth_error (labels t) p) as [kk|] eqn:N; [|apply nth_error_None in N; lia]. assert (Rt : Right t kk (c_owner k)) by (rewrite <- Eg; apply (Mt p kk g N Ig); unfold stop; rewrite Et, length_app; lia).
  destruct (made_begun1 _ _ _ _ _ _ _ (solid_std d) R Rt) as (t0 & t1 & E & K & Bg). exists kk, t0. split; [exact N|]. split; [exists t1; auto|]. intros _. exact Bg.
Qed.
Theorem cut1_duty Ls Lc si ci scheme t by_ i m a : Formal si ci -> Conf21 Ls Lc si ci c d t -> Contracts by_ t -> Heard_make by_ t -> cut1 t i m a -> SKCut.Grounded _ (reads1_cut (std d) c d scheme) t i.
Proof.
  intros F ((b & R) & C) (_ & O & G) H K. pose proof (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) as X. pose proof (conf_sent _ _ _ _ _ _ _ (formal_head _ _ F) C) as Hs.
  exact (cut1_grounded scheme t b i m a R Hs (heard_straight c d _ _ X Hs (heard_out c d _ _ _ R O H)) (duty_turn c d _ _ _ R O G H) K).
Qed.

(** ** And it is the beginning of what was sent *)
Theorem cut1_said t k s q mi st rs fs dd : XRun c d t (k, s) -> H1sent t -> Straight_ t -> nth_error (c_sent k) (c_owner k) = Some q -> HFGiven.RspPart (req_method q) (c_in k) (mi, st, rs, fs) dd -> Unended (req_method q) (c_in k) -> FramedAt (c_owner k) k s ->
  exists g, In g (gens t) /\ ri_group g = c_owner k /\ rsp_status (ri_rsp g) = st /\ fs_sim fs (rsp_fields (ri_rsp g)) /\ exists z, rsp_body (ri_rsp g) = dd ++ z.
Proof.
  intros X Hs St Q P U Fg. destruct (in_hand _ _ _ _ _ _ X Hs St Q P U) as (g & y & Ig & Eg & _ & Et). exists g. split; [exact Ig|]. split; [exact Eg|]. rewrite <- Eg in Q, Fg.
  assert (F : exists x' k0, Resp rlenient true (req_method q) (c_in k ++ y) (ri_rsp g) x' k0).
  { rewrite <- Et. destruct (asked_at c d _ _ _ _ _ X Fg Ig Q) as [(h & O)|C].
    - exists [], h. pose proof (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) O true) []) as Z. cbv beta in Z. now rewrite app_nil_r in Z.
    - exists [], CClose. apply rsp_octets_or_close. right. split; [exact (byclose_mono _ _ _ C)|auto]. }
  destruct F as (x' & k0 & F). destruct (HFGiven.rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ P F) as (_ & E1 & _ & E2 & E3). auto.
Qed.
End Std.
