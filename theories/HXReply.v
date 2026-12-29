(** * HFX99 to HFX103 (file HXReply): the rules by which responses are
      written, and by which one is the last, taken out

    A semantics of differences, as [HXWrite] is; nothing of HF or HF-X is
    changed, and that an execution is here does not say that the RFC
    allows it.  Two more rules are parameters now ([rules]):

    - [srule], how a server gives responses: which responses, in which
      octets, for the entry of its log whose turn it is, and whether the
      connection ends with them.  HF's conditions on this are [sstd];
    - [lrule], when a client has a response for the last one of its
      request, and when a server has one it gives before the content for
      the last one.  HF decides both by the status ([lstd]).  What the
      server decides is no part of the events here; [HXPledge.HEarly]
      records it, and [HXFinal.Server_final] speaks of it.

    What stays: a server answers the entries one after another; it begins
    when nothing is left to write; the responses have their numbers and
    places; and a response before the content is given for the request
    whose header section was read.  All other events are steps of
    [HXWrite.WStep] itself.

    - [gstep_std], [reply_std], [reply_hf]: with HF's two rules the
      executions are those of [HXWrite.WRun], and with all five HF's those
      of [HFXRun.XRun];
    - [reply_more]: more allowed, more executions;
    - [reply_any]: all that the rule allows is given, and any part of its
      octets written, from every state in which it is a server's turn;
    - [reply_octets], [reply_lies], [reply_overs], [reply_nums],
      [reply_keys]: what holds under all rules;
    - [Client_final]: that the client is done with a request;
      [Server_done]: that the server has settled an entry, so that nothing
      more is given for it.  Both are facts of the execution, and neither
      looks at a status or at the other end.  [Server_done] is not that
      the last response was given: that may be so before, with a response
      ahead of the content ([HXFinal.Server_final]).  [finals_in_turn],
      [dones_in_turn]: each once, in the order of the requests.

    No rule and no condition here speaks of safety. *)
From Stdlib Require Import List Bool Arith Lia FinFun.
From FvHttp Require Import Bytes Spec Response Server HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QARecv HXWrite.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The rules *)
Definition pieces := list (response * bytes).
Definition pairs (gs : list rinst) : pieces := map (fun g => (ri_rsp g, ri_text g)) gs.
(** What was given for this entry before the content, whether the
    connection is due to end, and whether the entry is the last one. *)
Record sgiven := mkSgiven { g_pre : pieces; g_due : bool; g_newest : Prop }.
Record srule := mkSrule {
  sr_answer : sgiven -> entry -> pieces -> bool -> Prop;
  sr_switch : sgiven -> entry -> pieces -> Prop;
  sr_early : sgiven -> request -> response * bytes -> bool -> Prop }.
Definition sstd (d : scfg) : srule := mkSrule
  (fun v a ps cl => Cut (amethod a) (map fst ps) (map snd ps) /\ exists k,
    Replied a (map fst (g_pre v) ++ map fst ps) (pre_text (g_pre v) ++ concat (map snd ps)) k /\ k <> CTunnel /\ (k = CClose -> cl = true) /\
    (g_due v = true -> g_newest v -> cl = true) /\ Told (k_lv d) (map fst (g_pre v) ++ map fst ps) (if cl then Stop else Next []) /\
    SaysAlways (k_persist d) (rsp_fields (last (map fst (g_pre v) ++ map fst ps) none_yet)) /\ (pre_final (g_pre v) = true -> map fst ps = [] /\ concat (map snd ps) = []))
  (fun v a ps => Cut (amethod a) (map fst ps) (map snd ps) /\ g_newest v /\
    Replied a (map fst (g_pre v) ++ map fst ps) (pre_text (g_pre v) ++ concat (map snd ps)) CTunnel /\
    (rsp_status (last (map fst (g_pre v) ++ map fst ps) none_yet) <> 101 -> SaysAlways (k_persist d) (rsp_fields (last (map fst (g_pre v) ++ map fst ps) none_yet))) /\
    (forall q, a = Took q -> SwitchOk q (map fst (g_pre v) ++ map fst ps)) /\ pre_final (g_pre v) = false)
  (fun v q p cl => Cut (req_method q) [fst p] [snd p] /\ pre_final (g_pre v) = false /\ exists k, RspOctets rstrict (req_method q) (snd p) (fst p) k /\ k <> CTunnel /\
    (interim (rsp_status (fst p)) = true -> 1 <= snd (req_version q) /\ says_close (rsp_fields (fst p)) = false /\ cl = false) /\ (k = CClose -> cl = true) /\
    (cl = true -> Told (k_lv d) (map fst (g_pre v) ++ [fst p]) Stop /\ SaysAlways (k_persist d) (rsp_fields (fst p)))).
Definition sany : srule := mkSrule (fun _ _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ => True).
(** Of a response read, and of one passed over, by the client; and of one
    the server gives before the content. *)
Record lrule := mkLrule { lr_read : request -> response -> bool -> Prop; lr_skip : request -> nat -> bool -> Prop; lr_early : request -> response -> bool -> Prop }.
Definition lstd : lrule := mkLrule (fun q r f => f = is_final q r) (fun q st f => f = negb (interim_up (offers_upgrade q) st)) (fun _ r f => f = negb (interim (rsp_status r))).
Definition lany : lrule := mkLrule (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True).
Record rules := mkRules { R_write : wrule; R_read : rule; R_recv : krule; R_reply : srule; R_last : lrule }.
Definition SWithin (a a' : srule) : Prop := (forall v en ps cl, sr_answer a v en ps cl -> sr_answer a' v en ps cl) /\ (forall v en ps, sr_switch a v en ps -> sr_switch a' v en ps) /\
  (forall v q p cl, sr_early a v q p cl -> sr_early a' v q p cl).
Definition LWithin (l l' : lrule) : Prop := (forall q r f, lr_read l q r f -> lr_read l' q r f) /\ (forall q st f, lr_skip l q st f -> lr_skip l' q st f) /\
  (forall q r f, lr_early l q r f -> lr_early l' q r f).
Definition GWithin (g g' : rules) : Prop := WWithin (R_write g) (R_write g') /\ Within (R_read g) (R_read g') /\ KWithin (R_recv g) (R_recv g') /\ SWithin (R_reply g) (R_reply g') /\ LWithin (R_last g) (R_last g').
Definition gany : rules := mkRules freely any kany sany lany.
Definition ghf (c : ccfg) (d : scfg) : rules := mkRules strictly (std d) (kstd c) (sstd d) lstd.

(** ** The execution *)
Definition sview (s : sconn) : sgiven := mkSgiven (s_pre s) (s_due s) (S (s_done s) = len (s_log s)).
(** The part of [HFXRun.Answers] on numbers and places. *)
Definition Placed (s : sconn) (i : nat) (gs : list rinst) : Prop :=
  s_left s = [] /\ i = s_done s /\ gs = insts i (len (s_pre s)) (len (s_out s)) (news gs) (map ri_text gs).
Definition Placed1 (s : sconn) (g : rinst) : Prop :=
  s_left s = [] /\ ri_group g = s_done s /\ s_done s = len (s_log s) /\ ri_ord g = len (s_pre s) /\ ri_at g = len (s_out s).
Definition Stands (k : cconn) (i a z : nat) : Prop := i = c_owner k /\ a = kpos k.
Definition Gives (g : rules) (c : ccfg) (e : xev) (k : cconn) (s : sconn) : Prop :=
  match e with
  | XcRead i r a z fin m => Stands k i a z /\ a < z <= len (c_all k) /\ reads k /\ exists q os ck, c_wait k = q :: os /\ kr_read (R_recv g) (c_end k) q (c_in k) r (skipn (z - a) (c_in k)) ck /\
      lr_read (R_last g) q r fin /\ m = (if fin then match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end else if says_close (rsp_fields r) then MClosed else c_mode k)
  | XcSkip i st a z fin m => Stands k i a z /\ a <= z <= len (c_all k) /\ reads k /\ exists q os, c_wait k = q :: os /\ kr_skip (R_recv g) (c_end k) q (c_in k) st (skipn (z - a) (c_in k)) /\
      lr_skip (R_last g) q st fin /\ m = (if fin then after_final q (c_mode k) else c_mode k)
  | XsAnswer i gs cl => Placed s i gs /\ s_write s = WOpen /\ exists a, nth_error (s_log s) (s_done s) = Some a /\ sr_answer (R_reply g) (sview s) a (pairs gs) cl
  | XsSwitch i gs => Placed s i gs /\ s_write s = WOpen /\ exists a, nth_error (s_log s) (s_done s) = Some a /\ sr_switch (R_reply g) (sview s) a (pairs gs)
  | XsEarly x cl => Placed1 s x /\ s_write s = WOpen /\ exists q, s_mode s = Bodying q /\ sr_early (R_reply g) (sview s) q (ri_rsp x, ri_text x) cl
  | _ => False end.
Definition ruled (e : xev) : bool := match e with XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ | XsAnswer _ _ _ | XsSwitch _ _ | XsEarly _ _ => true | _ => false end.
Definition Both (b : cconn * sconn) : Prop := Begins (s_all (snd b)) (c_out (fst b)) /\ Begins (c_all (fst b)) (s_out (snd b)).
Definition GStep (g : rules) (c : ccfg) (d : scfg) (b : cconn * sconn) (e : xev) (b' : cconn * sconn) : Prop :=
  if ruled e then Gives g c e (fst b) (snd b) /\ (if server_ev e then Begins (s_all (snd b)) (c_out (fst b)) else Begins (c_all (fst b)) (s_out (snd b))) /\ b' = xapply e b
  else WStep (R_write g) (R_recv g) (R_read g) c d b e b'.
Inductive GRun (g : rules) (c : ccfg) (d : scfg) : list xev -> cconn * sconn -> Prop :=
| GR_here : GRun g c d [] jfresh
| GR_step t b e b' : GRun g c d t b -> GStep g c d b e b' -> GRun g c d (t ++ [e]) b'.

(** ** HF's two rules give the executions back *)
Lemma pairs_rsp gs : map fst (pairs gs) = news gs.
Proof. unfold pairs, news. rewrite map_map. reflexivity. Qed.
Lemma pairs_text gs : map snd (pairs gs) = map ri_text gs.
Proof. unfold pairs. rewrite map_map. reflexivity. Qed.
Theorem gstep_std w h r c d b e b' : GStep (mkRules w r h (sstd d) lstd) c d b e b' <-> WStep w h r c d b e b'.
Proof.
  unfold GStep. destruct (ruled e) eqn:Ru; [|reflexivity]. destruct b as [k s]. destruct e; try discriminate Ru;
    cbn [server_ev Gives WStep RStep RAsks Asks SAsks asks KAsks xfacts SOccurs R_recv R_reply R_last fst snd lstd lr_read lr_skip sstd sr_answer sr_switch sr_early];
    unfold RStep, RAsks, Asks, SAsks, Stands, Placed, Placed1, Answers; cbn [server_ev asks KAsks xfacts SOccurs fst snd]; rewrite ?pairs_rsp, ?pairs_text; cbn [sview g_pre g_due g_newest].
  - split.
    + intros (((A & B) & L & Rd & q & os & ck & W & K & F & M) & Bg & E). split; [split; [split; [exact Rd|exists q, os, ck; auto]|split; [exact Bg|apply fin_same]]|]. split; [exact E|]. split; [exact A|]. split; [exact B|]. split; [exact L|eauto].
    + intros (((Rd & q & os & ck & W & K & F & M) & Bg & _) & E & A & B & L & _). split; [|auto]. split; [auto|]. split; [exact L|]. split; [exact Rd|]. exists q, os, ck. auto.
  - split.
    + intros (((A & B) & L & Rd & q & os & W & K & F & M) & Bg & E). split; [split; [split; [exact Rd|exists q, os; auto]|split; [exact Bg|apply fin_same]]|]. split; [exact E|]. split; [exact A|]. split; [exact B|]. split; [exact L|eauto].
    + intros (((Rd & q & os & W & K & F & M) & Bg & _) & E & A & B & L & _). split; [|auto]. split; [auto|]. split; [exact L|]. split; [exact Rd|]. exists q, os. auto.
  - split.
    + intros (((L & I & G) & W & a & N & C & kk & H) & Bg & E). split; [split; [split; [exact W|split; [exact L|exists a, kk; split; [exact N|exact H]]]|split; [exact Bg|apply fin_same]]|]. split; [exact E|]. split; [exact L|]. split; [exact I|]. split; [exact G|]. exists a. rewrite I. auto.
    + intros (((W & L & a & kk & N & H) & Bg & _) & E & _ & I & G & en & N' & C). split; [|auto]. split; [auto|]. split; [exact W|]. exists a. split; [exact N|]. rewrite I, N in N'. injection N' as <-. split; [exact C|]. exists kk. exact H.
  - split.
    + intros (((L & I & G) & W & a & N & C & H) & Bg & E). split; [split; [split; [exact W|split; [exact L|exists a; split; [exact N|exact H]]]|split; [exact Bg|apply fin_same]]|]. split; [exact E|]. split; [exact L|]. split; [exact I|]. split; [exact G|]. exists a. rewrite I. auto.
    + intros (((W & L & a & N & H) & Bg & _) & E & _ & I & G & en & N' & C). split; [|auto]. split; [auto|]. split; [exact W|]. exists a. split; [exact N|]. rewrite I, N in N'. injection N' as <-. split; [exact C|exact H].
  - split.
    + intros (((L & G & D & O & A) & W & q & M & C & P & kk & H) & Bg & E). split; [split; [split; [exact W|split; [exact L|split; [exact D|split; [exact P|exists q, kk; split; [exact M|exact H]]]]]|split; [exact Bg|apply fin_same]]|]. split; [exact E|]. eauto 10.
    + intros (((W & L & D & P & q & kk & M & H) & Bg & _) & E & _ & G & _ & O & A & q' & M' & C). split; [|auto]. split; [auto|]. split; [exact W|]. exists q. split; [exact M|]. rewrite M in M'. injection M' as <-. split; [exact C|]. split; [exact P|]. exists kk. exact H.
Qed.
Theorem reply_std w h r c d t b : GRun (mkRules w r h (sstd d) lstd) c d t b <-> WRun w h r c d t b.
Proof. split; induction 1 as [|t b e b' _ IH S]; try constructor; (econstructor; [exact IH|]); now apply gstep_std. Qed.
Corollary reply_hf c d t b : GRun (ghf c d) c d t b <-> XRun c d t b.
Proof. unfold ghf. rewrite reply_std. apply write_hf. Qed.
Theorem gstep_other g c d b e b' : ruled e = false -> (GStep g c d b e b' <-> WStep (R_write g) (R_recv g) (R_read g) c d b e b').
Proof. intros E. unfold GStep. rewrite E. reflexivity. Qed.

(** ** More allowed, more executions *)
Lemma gstep_more g g' c d b e b' : GWithin g g' -> GStep g c d b e b' -> GStep g' c d b e b'.
Proof.
  intros (W & R & K & (S1 & S2 & S3) & (L1 & L2 & _)). unfold GStep. destruct (ruled e) eqn:Ru; [|apply wstep_more; assumption]. intros (G & X). split; [|exact X].
  destruct K as (K1 & K2). destruct e; try discriminate Ru; cbn [Gives] in *.
  - destruct G as (A & B & C & q & os & ck & D & E & F & M). split; [exact A|]. split; [exact B|]. split; [exact C|]. exists q, os, ck. auto.
  - destruct G as (A & B & C & q & os & D & E & F & M). split; [exact A|]. split; [exact B|]. split; [exact C|]. exists q, os. auto.
  - destruct G as (A & B & x & C & D). eauto 6.
  - destruct G as (A & B & x & C & D). eauto 6.
  - destruct G as (A & B & x & C & D). eauto 6.
Qed.
Theorem reply_more g g' c d t b : GWithin g g' -> GRun g c d t b -> GRun g' c d t b.
Proof. intros W. induction 1 as [|t b e b' _ IH S]; [constructor|]. econstructor; [exact IH|exact (gstep_more _ _ _ _ _ _ _ W S)]. Qed.
Corollary reply_gany g c d t b : GRun g c d t b -> GRun gany c d t b.
Proof. apply reply_more. repeat split. Qed.

(** ** What every event still says of itself *)
Definition gfacts (e : xev) (b : cconn * sconn) : Prop :=
  let k := fst b in let s := snd b in match e with
  | XcRead i _ a z _ _ => Stands k i a z /\ a < z <= len (c_all k) /\ c_wait k <> []
  | XcSkip i _ a z _ _ => Stands k i a z /\ a <= z <= len (c_all k) /\ c_wait k <> []
  | XsAnswer i gs _ | XsSwitch i gs => Placed s i gs /\ s_done s < len (s_log s)
  | XsEarly x _ => Placed1 s x
  | _ => wfacts e b end.
Theorem gstep_facts g c d b e b' : GStep g c d b e b' -> b' = xapply e b /\ gfacts e b.
Proof.
  unfold GStep. destruct (ruled e) eqn:Ru.
  - intros (G & _ & E). split; [exact E|]. destruct e; try discriminate Ru; cbn [Gives gfacts] in *.
    + destruct G as (A & B & _ & q & os & ck & D & _). rewrite D. repeat split; try apply A; try apply B; discriminate.
    + destruct G as (A & B & _ & q & os & D & _). rewrite D. repeat split; try apply A; try apply B; discriminate.
    + destruct G as (A & _ & x & C & _). split; [exact A|]. apply nth_error_Some. congruence.
    + destruct G as (A & _ & x & C & _). split; [exact A|]. apply nth_error_Some. congruence.
    + exact (proj1 G).
  - intros (E & F)%wstep_facts. split; [exact E|]. destruct e; try discriminate Ru; exact F.
Qed.

(** ** What holds under all rules *)
Section Any.
Variables (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation run := (GRun g c d).
Lemma reply_last t e b : run (t ++ [e]) b -> exists b0, run t b0 /\ GStep g c d b0 e b.
Proof. intros R. inversion R as [E|t0 b0 e0 b1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma reply_split t t' b : run (t ++ t') b -> exists b0, run t b0.
Proof.
  revert b. induction t' as [|e t' IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (reply_last _ _ _ R) as (b0 & R0 & _). exact (IH _ R0).
Qed.
Lemma reply_at t1 e t2 b : run (t1 ++ e :: t2) b -> exists b0 b1, run t1 b0 /\ GStep g c d b0 e b1.
Proof. intros R. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (reply_split _ _ _ R) as (b1 & R1). destruct (reply_last _ _ _ R1) as (b0 & R0 & S). eauto. Qed.
Theorem reply_state t b : run t b -> b = replay t.
Proof. induction 1 as [|t b e b' _ IH S]; [reflexivity|]. rewrite replay_snoc, <- IH. exact (proj1 (gstep_facts _ _ _ _ _ _ S)). Qed.
Theorem reply_both t b : run t b -> Both b.
Proof.
  induction 1 as [|t [k s] e b' _ (A & B) S]; [split; exists []; reflexivity|]. unfold Both in *. cbn [fst snd] in *. destruct (ruled e) eqn:Ru.
  - unfold GStep in S. rewrite Ru in S. destruct S as (_ & _ & ->). destruct e; try discriminate Ru; split; assumption.
  - apply (gstep_other _ _ _ _ _ _ Ru) in S. destruct (ev_begun e) as [|y l] eqn:Eb.
    + apply (wstep_other _ _ _ _ _ _ _ _ Eb) in S as (O & -> & _). unfold RAsks, Asks, xapply in *. cbn [fst snd] in *. destruct (server_ev e) eqn:E; destruct O as (_ & O & _).
      * rewrite (kapply_server _ _ E). split; [exact O|]. destruct e; try discriminate E; cbn [sapply s_out]; try exact B. exact (begins_more _ _ _ B).
      * rewrite (sapply_client _ _ E). split; [|exact O]. destruct e; try discriminate E; cbn [kapply with_mode c_out]; try exact A. exact (begins_more _ _ _ A).
    + destruct e; try discriminate Eb. destruct S as (_ & _ & ->). split; assumption.
Qed.
Theorem reply_octets v t b : run t b -> s_side v b = outs v t /\ r_side v b = ins v t /\ Begins (ins v t) (outs v t).
Proof.
  intros R. assert (E : s_side v b = outs v t /\ r_side v b = ins v t).
  { induction R as [|t b e b' _ (A & B) S]; [destruct v; split; reflexivity|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). unfold outs, ins in *. rewrite !snoc_flat, <- A, <- B. destruct v, e; cbn; rewrite ?app_nil_r; split; reflexivity. }
  destruct E as (<- & <-). destruct (reply_both _ _ R). destruct v; auto.
Qed.
Theorem reply_lies v t b : run t b -> Tiles 0 (mades v t) /\ texts (mades v t) = outs v t ++ to_go v b.
Proof.
  intros R. rewrite <- (proj1 (reply_octets v _ _ R)). induction R as [|t [k s] e b' R (T & X) S]; [destruct v; split; [exact I|reflexivity|exact I|reflexivity]|].
  destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S. rewrite mades_one, tiles_app, texts_app, X. cbn [Nat.add]. unfold xapply. cbn [fst snd] in *.
  assert (An : forall i gs, Placed s i gs -> Tiles (len (s_out s ++ s_left s)) (map IRsp gs) /\ texts (map IRsp gs) = text_of gs /\ s_left s = []).
  { intros i gs (L & -> & E). rewrite L, app_nil_r. split; [rewrite E; apply tiles_insts|]. split; [|reflexivity]. unfold texts, text_of. rewrite map_map. reflexivity. }
  destruct v; cbn [s_side to_go fst snd] in *; destruct e; cbn [made ev_gens ev_begun map kapply sapply with_mode s_out s_left c_out c_left Tiles];
    try (split; [split; [exact T|exact I]|unfold texts; cbn; apply app_nil_r]); cbn [gfacts wfacts xfacts fst snd] in Fa.
  - destruct (An _ _ (proj1 Fa)) as (A & B & C). rewrite B, C, app_nil_r. rewrite C, app_nil_r in A. auto.
  - destruct (An _ _ (proj1 Fa)) as (A & B & C). rewrite B, C, app_nil_r. rewrite C, app_nil_r in A. auto.
  - destruct Fa as (L & _ & _ & _ & A). rewrite L, app_nil_r. split; [split; [exact T|]; split; [exact A|exact I]|]. unfold texts. cbn. rewrite app_nil_r. reflexivity.
  - destruct Fa as (u & L). rewrite L, skipn_cut by reflexivity. split; [split; [exact T|exact I]|]. unfold texts. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
  - destruct Fa as (_ & A & L). rewrite L, app_nil_r. split; [split; [exact T|]; split; [exact A|exact I]|]. unfold texts. cbn. rewrite app_nil_r. reflexivity.
  - destruct Fa as (u & L). rewrite L, skipn_cut by reflexivity. split; [split; [exact T|exact I]|]. unfold texts. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.
Corollary reply_one v t b m m' p : run t b -> Generated v t m -> Generated v t m' -> Of m p -> Of m' p -> m = m'.
Proof. intros R. exact (tile_one _ _ _ _ _ (proj1 (reply_lies v _ _ R))). Qed.
Lemma skip_front (x y : bytes) n : n <= len x -> skipn n (x ++ y) = skipn n x ++ y.
Proof. intros L. rewrite skipn_app. replace (n - len x) with 0 by lia. reflexivity. Qed.
(** Where each end stands, and what it has before it. *)
Theorem reply_before t b : run t b -> spos (snd b) <= len (s_all (snd b)) /\ s_in (snd b) = skipn (spos (snd b)) (s_all (snd b)) /\ kpos (fst b) <= len (c_all (fst b)) /\ c_in (fst b) = skipn (kpos (fst b)) (c_all (fst b)).
Proof.
  intros R. assert (H : (exists n, n <= len (s_all (snd b)) /\ s_in (snd b) = skipn n (s_all (snd b))) /\ exists n, n <= len (c_all (fst b)) /\ c_in (fst b) = skipn n (c_all (fst b))).
  { induction R as [|t [k s] e b' _ ((n & L & E) & (m & M & F)) S]; [split; exists 0; split; auto|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S. cbn [fst snd] in *.
    assert (Sk : forall a z, a = spos s -> z <= len (s_all s) -> exists n', n' <= len (s_all s) /\ skipn (z - a) (s_in s) = skipn n' (s_all s)).
    { intros a z -> Le. exists (n + (z - spos s)). rewrite E, skipn_skipn, Nat.add_comm. split; [|reflexivity]. unfold spos. rewrite E, length_skipn. lia. }
    assert (Kk : forall a z, a = kpos k -> z <= len (c_all k) -> exists n', n' <= len (c_all k) /\ skipn (z - a) (c_in k) = skipn n' (c_all k)).
    { intros a z -> Le. exists (m + (z - kpos k)). rewrite F, skipn_skipn, Nat.add_comm. split; [|reflexivity]. unfold kpos. rewrite F, length_skipn. lia. }
    destruct e; cbn [xapply kapply sapply with_mode fst snd s_all s_in c_all c_in gfacts wfacts xfacts] in *; try (split; [now exists n|now exists m]).
    - split; [now exists n|]. exists m. split; [rewrite length_app; lia|]. rewrite F. symmetry. apply skip_front. exact M.
    - split; [now exists n|]. destruct Fa as ((_ & A) & L' & _). apply Kk; [exact A|lia].
    - split; [now exists n|]. destruct Fa as ((_ & A) & L' & _). apply Kk; [exact A|lia].
    - split; [now exists n|]. destruct Fa as (A & L' & _). apply Kk; [exact A|lia].
    - split; [|now exists m]. exists n. split; [rewrite length_app; lia|]. rewrite E. symmetry. apply skip_front. exact L.
    - split; [|now exists m]. destruct Fa as (_ & A & L'). apply Sk; [exact A|lia].
    - split; [|now exists m]. destruct Fa as (A & L' & _). apply Sk; [exact A|lia]. }
  destruct H as ((n & L & E) & (m & M & F)). unfold spos, kpos.
  assert (P : len (s_all (snd b)) - len (s_in (snd b)) = n) by (rewrite E, length_skipn; lia). assert (Q : len (c_all (fst b)) - len (c_in (fst b)) = m) by (rewrite F, length_skipn; lia).
  rewrite P, Q. auto.
Qed.
Theorem reply_overs v t b : run t b -> Chain 0 (overs v t) (stands v b) /\ stands v b <= len (ins v t).
Proof.
  intros R. split.
  - induction R as [|t [k s] e b' R IH S]; [destruct v; reflexivity|]. destruct (reply_before _ _ R) as (L & L1 & M & M1). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S.
    apply (f_equal (@len _)) in L1, M1. rewrite length_skipn in L1, M1.
    unfold overs in *. rewrite snoc_flat. apply chain_app. exists (stands v (k, s)). split; [exact IH|].
    destruct v, e; cbn [over gfacts wfacts xfacts sapply kapply with_mode xapply stands fst snd Chain] in *; unfold Stands, spos, kpos in *; cbn [s_all s_in c_all c_in fst snd] in *; rewrite ?length_app, ?length_skipn; try lia; try reflexivity.
  - rewrite <- (proj1 (proj2 (reply_octets v _ _ R))). destruct v; cbn [stands r_side]; apply (reply_before _ _ R).
Qed.
Theorem reply_nums t b : run t b -> map qi_req (begun t) = c_sent (fst b) /\ map qi_num (begun t) = seq 0 (len (begun t)) /\
  map tk_entry (takes t) = s_log (snd b) /\ map tk_num (takes t) = seq 0 (len (takes t)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & B & C & D) S]; [repeat split; reflexivity|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S. unfold begun, takes in *. rewrite !flat_snoc, !map_app, A, B, C, D, !length_app. cbn [fst snd] in *.
  destruct e; cbn [ev_begun ev_takes map len kapply sapply with_mode xapply fst snd c_sent s_log]; rewrite ?app_nil_r, ?Nat.add_0_r; try (repeat split; reflexivity); cbn [gfacts wfacts xfacts fst snd] in Fa; destruct Fa as (-> & _); rewrite Nat.add_1_r, seq_S.
  - rewrite <- A, length_map. repeat split; reflexivity.
  - rewrite <- C, length_map. repeat split; reflexivity.
Qed.
(** A response is known by the number of its entry and its place there. *)
Theorem reply_keys t b : run t b -> NoDup (map key (gens t)) /\ forall x, In x (gens t) -> ri_group x < s_done (snd b) \/ ri_group x = s_done (snd b) /\ ri_ord x < len (s_pre (snd b)).
Proof.
  induction 1 as [|t [k s] e b' R (N & Low) S]; [split; [constructor|intros x []]|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S. unfold gens in *. rewrite flat_snoc, map_app. cbn [fst snd xapply] in *.
  assert (A : forall ks, NoDup ks -> (forall y, In y ks -> fst y = s_done s /\ len (s_pre s) <= snd y) -> NoDup (map key (flat_map ev_gens t) ++ ks)).
  { intros ks Nk H. apply NoDup_app; [exact N|exact Nk|]. intros y I1 I2. apply in_map_iff in I1 as (x & <- & J). destruct (H _ I2) as (E1 & E2). cbn in E1, E2. destruct (Low _ J); lia. }
  assert (B : forall i gs, Placed s i gs -> NoDup (map key (flat_map ev_gens t) ++ map key gs) /\ forall x, In x gs -> ri_group x = s_done s).
  { intros i gs (_ & -> & E). assert (K : map key gs = map (pair (s_done s)) (seq (len (s_pre s)) (len gs))) by (rewrite E at 1; rewrite insts_keys; unfold news; now rewrite !length_map). split.
    - rewrite K. apply A; [apply Injective_map_NoDup; [intros x y Z; congruence|apply seq_NoDup]|]. intros y J. apply in_map_iff in J as (n & <- & J). apply in_seq in J. cbn. lia.
    - intros x J. apply (in_map key) in J. rewrite K in J. apply in_map_iff in J as (n & J & _). unfold key in J. congruence. }
  destruct e; cbn [ev_gens map sapply s_done s_pre]; rewrite ?app_nil_r; try (split; [exact N|exact Low]); cbn [gfacts fst snd] in Fa.
  - destruct (B _ _ (proj1 Fa)) as (X & Y). split; [exact X|]. intros x J. apply in_app_or in J as [J|J]; [destruct (Low _ J); lia|rewrite (Y _ J); lia].
  - destruct (B _ _ (proj1 Fa)) as (X & Y). split; [exact X|]. intros x J. apply in_app_or in J as [J|J]; [destruct (Low _ J); lia|rewrite (Y _ J); lia].
  - destruct Fa as (_ & G1 & _ & G2 & _). split.
    + apply A; [constructor; [intros []|constructor]|]. intros y [<-|[]]. cbn. lia.
    + intros x J. rewrite length_app. cbn [len]. apply in_app_or in J as [J|[<-|[]]]; [destruct (Low _ J); lia|lia].
Qed.
End Any.

(** ** The last response, as a fact
    Of a request the client is done with it when it has read, or passed
    over, what it has for the last response.  The server has settled an
    entry when it has given its answer: it goes on to the next one.  (Its
    last response may have been given before: [HXFinal].)  Read off the
    events: no status, no octets, and not what the other end thinks. *)
Definition ev_final (e : xev) : list nat := match e with XcRead i _ _ _ true _ | XcSkip i _ _ _ true _ => [i] | _ => [] end.
Definition ev_done (e : xev) : list nat := match e with XsAnswer i _ _ | XsSwitch i _ => [i] | _ => [] end.
Definition Client_final (t : list xev) (i : nat) : Prop := In i (flat_map ev_final t).
Definition Server_done (t : list xev) (i : nat) : Prop := In i (flat_map ev_done t).
Theorem finals_in_turn g c d t b : GRun g c d t b -> flat_map ev_final t = seq 0 (c_owner (fst b)) /\ len (c_wait (fst b)) <= len (c_sent (fst b)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & L) S]; [split; [reflexivity|apply Nat.le_refl]|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S. rewrite flat_snoc, A. unfold c_owner in *. cbn [fst snd] in *.
  assert (Sn : c_wait k <> [] -> [len (c_sent k) - len (c_wait k)] = seq (len (c_sent k) - len (c_wait k)) 1 /\ len (c_sent k) - len (tl (c_wait k)) = len (c_sent k) - len (c_wait k) + 1 /\ len (tl (c_wait k)) <= len (c_sent k)).
  { intros N. destruct (c_wait k); [now destruct N|]. cbn [len tl] in *. repeat split; lia. }
  destruct e; cbn [ev_final kapply with_mode xapply fst c_sent c_wait gfacts] in *; rewrite ?app_nil_r, ?length_app; cbn [len]; try (split; [f_equal; lia|lia]).
  - destruct fin; [|rewrite app_nil_r; auto]. destruct Fa as ((-> & _) & _ & N). destruct (Sn N) as (E & F & G). unfold c_owner. rewrite E, F, seq_app. auto.
  - destruct fin; [|rewrite app_nil_r; auto]. destruct Fa as ((-> & _) & _ & N). destruct (Sn N) as (E & F & G). unfold c_owner. rewrite E, F, seq_app. auto.
Qed.
Theorem dones_in_turn g c d t b : GRun g c d t b -> flat_map ev_done t = seq 0 (s_done (snd b)).
Proof.
  induction 1 as [|t [k s] e b' _ A S]; [reflexivity|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). clear S. rewrite flat_snoc, A. cbn [fst snd] in *.
  destruct e; cbn [ev_done sapply xapply snd s_done]; rewrite ?app_nil_r; try reflexivity; cbn [gfacts snd] in Fa; destruct Fa as ((_ & -> & _) & _); rewrite seq_S; reflexivity.
Qed.
(** By HF's rule it is the status that decides, and nothing else. *)
Theorem final_by_status g c d t1 i r a z fin m t2 b : R_last g = lstd -> GRun g c d (t1 ++ XcRead i r a z fin m :: t2) b -> exists b0 q, GRun g c d t1 b0 /\ hd_error (c_wait (fst b0)) = Some q /\ fin = is_final q r.
Proof.
  intros E R. destruct (reply_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & (G & _)). cbn [Gives] in G. destruct G as (_ & _ & _ & q & os & ck & W & _ & F & _). rewrite E in F. exists b0, q. rewrite W. auto.
Qed.

(** ** All that a rule allows is given *)
Definition placed (s : sconn) (ps : pieces) : list rinst := insts (s_done s) (len (s_pre s)) (len (s_out s)) (map fst ps) (map snd ps).
Lemma placed_pairs i o a ps : pairs (insts i o a (map fst ps) (map snd ps)) = ps.
Proof. revert o a. induction ps as [|[r u] ps IH]; intros o a; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Theorem reply_any g c d t k s a ps cl v u : GRun g c d t (k, s) -> s_write s = WOpen -> s_left s = [] -> nth_error (s_log s) (s_done s) = Some a -> sr_answer (R_reply g) (sview s) a ps cl ->
  concat (map snd ps) = v ++ u -> let e := XsAnswer (s_done s) (placed s ps) cl in
  exists b, GRun g c d ((t ++ [e]) ++ [XsWrite v]) b /\ pairs (ev_gens e) = ps /\ outs ToClient ((t ++ [e]) ++ [XsWrite v]) = outs ToClient t ++ v /\ s_left (snd b) = u.
Proof.
  intros R W L N A V e. pose proof (reply_both _ _ _ _ _ R) as (Bg & _). cbn [fst snd] in Bg. assert (P : pairs (placed s ps) = ps) by apply placed_pairs.
  assert (T : text_of (placed s ps) = v ++ u) by (unfold text_of; rewrite <- pairs_text, P; exact V).
  assert (S1 : GStep g c d (k, s) e (xapply e (k, s))).
  { split; [|split; [exact Bg|reflexivity]]. split; [|split; [exact W|exists a; split; [exact N|rewrite P; exact A]]]. split; [exact L|]. split; [reflexivity|]. rewrite <- pairs_rsp, <- pairs_text, P. reflexivity. }
  assert (Lf : s_left (sapply e s) = v ++ u) by exact T.
  exists (xapply (XsWrite v) (xapply e (k, s))). split; [|split; [exact P|split]].
  - econstructor; [econstructor; [exact R|exact S1]|]. split; [|split; [reflexivity|cbn; eauto]]. split; [split; [cbn; eauto|]|]; [cbn; destruct cl; auto|]. split; [exact Bg|apply fin_same].
  - unfold outs. rewrite !snoc_flat. cbn. now rewrite app_nil_r.
  - cbn [snd xapply sapply s_left]. change (text_of (placed s ps)) with (s_left (sapply e s)). rewrite Lf. now apply skipn_cut.
Qed.
