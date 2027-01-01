(** * FS-III-B, FS60: what the three versions hand over, in one shape

    HTTP/1.1, HTTP/2 and HTTP/3 keep their own executions, connections and
    definitions.  [delivery] only names, for each, the things that SK asks
    for, and [Delivers] says what has been shown of them:

    - [v_of]: the connection under an execution; [v_conf], [v_msgs]: the
      rules of the connection and of messages, of the connection alone.
      For HTTP/1.1 [v_msgs] is [True]: how a message is framed, for its
      method too, is in HF's steps and so in [v_conf], and nothing else of
      its meaning is there;
    - [v_source], [v_use]: what the two ends have to show of their own
      acts.  Nothing on the connection gives either;
    - [v_alike]: the two ends count the responses alike.  HTTP/2 and HTTP/3
      number them, and it is [True].  HTTP/1.1 does not, and there it is a
      duty of its own;
    - [v_wire], [v_stray]: the two parts of a desync, what the connection
      shows by itself and what is used for a wrong request;
    - [v_viol]: the verdict.  In the instances here it is that of SD 2.1,
      which is kept for what was shown of it; [FSThree22] has those of
      SD 2.2, the formal definition.

    [d_verdict]: a desync is one of these two; [d_own]: with a right source,
    a right use and the same count nothing is used for a wrong request;
    [d_open]: one connection, by all the rules, with three executions: all
    is right, the source alone is wrong, the use alone is wrong.  So the two
    duties are there in each version, whatever its rules are.

    [conn_blind] is over the domain of conforming executions, where the
    source and the use may be registered in any way.  It says that on this
    domain no property of the connection is there exactly when there is no
    desync.  It does not say that the safety of one implementation cannot be
    judged by its connections, nor that no such judgement is there once more
    is known of an implementation, nor that an RFC allows a wrong source or
    a wrong use.

    [h1_delivers], [h2_delivers], [h3_delivers]: at every level, under every
    reading.

    The versions are not alike in [v_wire], and it is not in [Delivers]:
    - [h2_quiet]: an HTTP/2 connection that conforms shows no desync;
    - [h3_quiet]: an HTTP/3 connection that conforms shows none if and only
      if its declarations are [TRJust.Unmet] (HSD-H3-G5);
      [h3_open]: and some are not.  Those fail the duty to complete, which
      was ruled to be required and is in [FSH3Full.FullMessageConf21];
    - HTTP/1.1: [FSUse.formal_no] and [HSDSd21.s21_rest].

    That a server's early answer does not look at what has not come is of
    two executions ([FSH3Early.Independent]) and cannot be a field here
    ([FSH3Peek.no_trace_property]).  Claims on servers are in [FSServer],
    and for HTTP/3 with its messages in [FSH3Duty].  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec TRCommon TRDesync TRUnits TRRelay TRLinks.
From FvHttp Require HFHpack HFH2Fields HFH2Control HFXH2Unit HFXH2Free HFXH2Ex TRFreeTwo TRFreeRun TRMade2Ex FSH2Local FSH2Resp HFH3Control HFXH3Free HFXH3Units HFXH3Plays HFXH3End HXMade3 TRHop HFServerConn HFClientConn HFConn TRTalk HFXRun HFXInst HFXOctets TRMade1 TRMade2 TRMade3 TRUnits2 TRConn3 TRUnits3 TRDesyncThree TRLinkOld TRJust TRVia3Ex TRMade3Ex QARead QABound HSDInterp HSDH1 HSIdle HSRefuse FSInterp FSUse HSDSd21 FSH3Runs FSH2Conf FSH2Msg FSH2Use FSH2Entry FSH3Local FSH3Conf FSH3Msg FSH3Use FSH3Done FSH3Entry.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Record delivery := Delivery {
  v_ex : Type; v_conn : Type; v_of : v_ex -> v_conn;
  v_run : v_ex -> Prop;
  v_conf : v_conn -> Prop; v_msgs : v_conn -> Prop; v_alike : v_conn -> Prop;
  v_source : v_ex -> Prop; v_use : v_ex -> Prop;
  v_wire : v_conn -> Prop; v_stray : v_ex -> Prop; v_viol : v_ex -> Prop }.
Record Delivers (V : delivery) : Prop := {
  d_verdict e : v_run V e -> v_conf V (v_of V e) -> (v_viol V e <-> v_wire V (v_of V e) \/ v_stray V e);
  d_own e : v_run V e -> v_conf V (v_of V e) -> v_alike V (v_of V e) -> v_source V e -> v_use V e -> ~ v_stray V e;
  d_open : exists k, v_conf V k /\ v_msgs V k /\ v_alike V k /\ ~ v_wire V k /\
    (exists e, v_of V e = k /\ v_run V e /\ v_source V e /\ v_use V e /\ ~ v_viol V e) /\
    (exists e, v_of V e = k /\ v_run V e /\ ~ v_source V e /\ v_use V e /\ v_viol V e) /\
    (exists e, v_of V e = k /\ v_run V e /\ v_source V e /\ ~ v_use V e /\ v_viol V e) }.
(** What SK starts from, for any of them. *)
Theorem safe_from V : Delivers V -> forall e, v_run V e -> v_conf V (v_of V e) -> ~ v_wire V (v_of V e) -> v_alike V (v_of V e) -> v_source V e -> v_use V e -> ~ v_viol V e.
Proof. intros D e R C W A S U X. apply (d_verdict V D e R C) in X as [X|X]; [exact (W X)|exact (d_own V D e R C A S U X)]. Qed.
(** The connection does not tell, by any property of it. *)
Theorem conn_blind V : Delivers V -> ~ exists P : v_conn V -> Prop, forall e, v_run V e -> v_conf V (v_of V e) -> v_msgs V (v_of V e) -> (P (v_of V e) <-> ~ v_viol V e).
Proof.
  intros D (P & H). destruct (d_open V D) as (k & C & M & _ & _ & (e & E & R & _ & _ & N) & (e' & E' & R' & _ & _ & X) & _). pose proof (H e R) as H1. pose proof (H e' R') as H2. rewrite E in H1. rewrite E' in H2. apply (proj1 (H2 C M)); [|exact X]. now apply (H1 C M).
Qed.

(** ** HTTP/1.1 *)
Section One.
Import HFServerConn HFClientConn HFConn TRTalk HFXRun HFXInst HFXOctets QARead QABound TRSettled TRMade1 TRLinkOld HSDInterp HSDH1 HSIdle HSRefuse HSDSd21 FSInterp FSUse.
Variables (Ls Lc : lvl) (si : sreading) (ci : creading).
Definition alike1 (t : list xev) : Prop := forall p n g, Filed_as t p n -> In g (gens t) -> ri_at g <= p < TRHop.stop g -> n = ri_group g.
Definition http1 : delivery := Delivery (ccfg * scfg * list rev1) (ccfg * scfg * list xev) (fun e => (fst e, conn (snd e)))
  (fun e => exists b, RRun (std (snd (fst e))) (fst (fst e)) (snd (fst e)) (snd e) b) (fun k => Conf Ls Lc si ci (fst (fst k)) (snd (fst k)) (snd k)) (fun _ => True) (fun k => alike1 (snd k))
  (fun e => Made_in_turn (snd e)) (fun e => Used_as_filed (snd e)) (fun k => Desync (pledged_deeds (std (snd (fst k))) (fst (fst k)) (snd (fst k)) (snd k))) (fun e => Astray (snd e))
  (fun e => Desync_on (pledge1 (std (snd (fst e))) (fst (fst e)) (snd (fst e)) (snd e))).
Theorem h1_delivers : Delivers http1.
Proof.
  constructor; cbn [http1 v_of v_run v_conf v_msgs v_alike v_source v_use v_wire v_stray v_viol].
  - intros [[c d] rt] (b & R) _. cbn [fst snd] in *. rewrite <- (stray_astray _ _ _ _ R). exact (new_split (std d) c d (solid_std d) TRTalk.Http1 rt (ex_intro _ b R) I).
  - intros [[c d] rt] (b & R) _ A S U. cbn [fst snd] in *. exact (turn_fine _ _ _ (solid_std d) _ _ R S U A).
  - assert (Z0 : 0 < 2) by lia. assert (Z1 : 1 < 2) by lia. pose proof (s21_counted _ _ _ _ (zt_run _ _ Z0 Z0)) as Ct. rewrite zt_conn in Ct. specialize (Ct z_zrule z_h1). unfold Counted_alike in Ct. rewrite zt_conn in Ct.
    assert (No : forall src j, src < 2 -> j < 2 -> src <> j -> ~ (Made_in_turn (zt src j) /\ Used_as_filed (zt src j))).
    { intros src j A B Ne (M & U). refine (s21_safe _ _ _ _ (zt_run _ _ A B) _ _ M U (proj2 (zt_is _ _ A B) Ne)); rewrite zt_conn; [exact z_zrule|exact z_h1]. }
    exists (cl_should, origin_late, head8z). cbn [fst snd]. split; [apply z_conf|]. split; [exact I|]. split; [exact Ct|]. split; [|split; [|split]].
    + pose proof (s21_rest _ _ _ _ (zt_run _ _ Z0 Z0)) as Rs. rewrite zt_conn in Rs. exact (Rs z_zrule z_h1).
    + exists (cl_should, origin_late, zt 0 0). cbn [fst snd]. split; [now rewrite zt_conn|]. split; [eexists; exact (zt_run _ _ Z0 Z0)|]. split; [exact (zt_turn 0)|]. split; [exact (zt_filed 0)|]. rewrite (zt_is _ _ Z0 Z0). intros X. exact (X eq_refl).
    + exists (cl_should, origin_late, zt 1 0). cbn [fst snd]. split; [now rewrite zt_conn|]. split; [eexists; exact (zt_run _ _ Z1 Z0)|]. split; [intros M; exact (No _ _ Z1 Z0 ltac:(discriminate) (conj M (zt_filed 1)))|]. split; [exact (zt_filed 1)|]. rewrite (zt_is _ _ Z1 Z0). discriminate.
    + exists (cl_should, origin_late, zt 0 1). cbn [fst snd]. split; [now rewrite zt_conn|]. split; [eexists; exact (zt_run _ _ Z0 Z1)|]. split; [exact (zt_turn 1)|]. split; [intros U; exact (No _ _ Z0 Z1 ltac:(discriminate) (conj (zt_turn 1) U))|]. rewrite (zt_is _ _ Z0 Z1). discriminate.
Qed.
End One.

(** ** HTTP/2 *)
Section Two.
Import HFH2Control HFXH2Unit HFXH2Free TRFreeTwo TRFreeRun TRMade2 TRMade2Ex TRUnits2 FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp FSH2Entry.
Variables (c : HFH2Fields.policy) (v : endpoint -> level) (r : endpoint -> reading_of).
Definition own2 : Type := (endpoint -> HFHpack.policy) * (endpoint -> Z).
Definition http2 : delivery := Delivery (own2 * list rev2) (own2 * list iev) (fun e => (fst e, conn (snd e))) (fun e => exists s, RRun (snd e) s)
  (fun k => Conf v r (fst (fst k)) (snd (fst k)) (snd k)) (fun k => Asks c (snd k) /\ Answers c (snd k)) (fun _ => True)
  (fun e => Grounded2 (snd e) /\ Own_source (snd e)) (fun e => By_filing (snd e)) (fun k => Desync_u (wire_deeds (snd k)) (Took2 (snd k)) (Unsent2 (snd k))) (fun e => Astray (snd e)) (fun e => Desync_plus (snd e)).
Theorem h2_quiet k : v_conf http2 k -> ~ v_wire http2 k.
Proof.
  destruct k as [[pol limit] t]. intros C. destruct (conf21_onto _ _ _ _ _ C None) as (C' & E). pose proof (same_quiet _ (conf21_consistent _ _ _ _ _ C')) as Q. rewrite E in Q. exact Q.
Qed.
Lemma h2_laws : (forall e, v_run http2 e -> v_conf http2 (v_of http2 e) -> (v_viol http2 e <-> v_wire http2 (v_of http2 e) \/ v_stray http2 e)) /\
  forall e, v_run http2 e -> v_conf http2 (v_of http2 e) -> v_source http2 e -> v_use http2 e -> ~ v_stray http2 e.
Proof.
  split; [intros [g t] (s & R) _; exact (desync_is _ _ R)|]. intros [[pol limit] t] (s & R) C [G O] F. exact (own_fine _ _ R (conf_consistent _ _ _ _ _ C) G O F).
Qed.
End Two.
Section TwoThere.
Import HFH2Control HFXH2Unit HFXH2Free TRFreeTwo TRFreeRun TRMade2 TRMade2Ex TRUnits2 FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp FSH2Entry.
Theorem h2_delivers v r : Delivers (http2 HFH2Fields.base v r).
Proof.
  destruct (h2_laws HFH2Fields.base v r) as [L1 L2]. constructor; [exact L1|intros e R C _; exact (L2 e R C)|]. set (g := ((fun _ => HFXH2Ex.lim) : endpoint -> HFHpack.policy, (fun _ => HFXH2Ex.top) : endpoint -> Z)).
  pose proof (crossing_conf v r : v_conf (http2 HFH2Fields.base v r) (g, pair_c)) as C. pose proof (h2_quiet HFH2Fields.base v r _ C) as Q.
  assert (V : forall t s, RRun t s -> conn t = pair_c -> Astray t -> Desync_plus t) by (intros t s R _ A; apply (desync_is _ _ R); now right).
  exists (g, pair_c). split; [exact C|]. split; [split; [exact asks_pair|exact answers_pair]|]. split; [exact I|]. split; [exact Q|]. split; [|split].
  - exists (g, right_). assert (E : conn right_ = pair_c) by (vm_compute; reflexivity). assert (R : exists s, RRun right_ s) by (apply goes_run; vm_compute; reflexivity). assert (G : Grounded2 right_) by (apply grounded_ok; vm_compute; reflexivity). assert (F : By_filing right_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source right_) by (apply ownb_ok; vm_compute; reflexivity).
    split; [exact (f_equal (pair g) E)|]. split; [exact R|]. split; [exact (conj G O)|]. split; [exact F|]. intros X. assert (C' : v_conf (http2 HFH2Fields.base v r) (v_of (http2 HFH2Fields.base v r) (g, right_))) by (cbn [v_of http2 fst snd]; rewrite E; exact C).
    apply (L1 (g, right_) R C') in X as [X|X]; [exact (h2_quiet _ _ _ _ C' X)|exact (L2 (g, right_) R C' (conj G O) F X)].
  - exists (g, wrong_source). assert (E : conn wrong_source = pair_c) by (vm_compute; reflexivity). assert (R : exists s, RRun wrong_source s) by (apply goes_run; vm_compute; reflexivity). assert (F : By_filing wrong_source) by (apply filedb_ok; vm_compute; reflexivity).
    assert (A : Astray wrong_source) by (apply (astray_at _ 24 3 3); [vm_compute; tauto|vm_compute; reflexivity]). assert (C' : v_conf (http2 HFH2Fields.base v r) (v_of (http2 HFH2Fields.base v r) (g, wrong_source))) by (cbn [v_of http2 fst snd]; rewrite E; exact C).
    split; [exact (f_equal (pair g) E)|]. split; [exact R|]. split; [intros S; exact (L2 (g, wrong_source) R C' S F A)|]. split; [exact F|]. destruct R as (s & R). exact (V _ _ R E A).
  - exists (g, wrong_use). assert (E : conn wrong_use = pair_c) by (vm_compute; reflexivity). assert (R : exists s, RRun wrong_use s) by (apply goes_run; vm_compute; reflexivity). assert (G : Grounded2 wrong_use) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_source wrong_use) by (apply ownb_ok; vm_compute; reflexivity).
    assert (A : Astray wrong_use) by (apply (astray_at _ 24 1 3); [vm_compute; tauto|vm_compute; reflexivity]). assert (C' : v_conf (http2 HFH2Fields.base v r) (v_of (http2 HFH2Fields.base v r) (g, wrong_use))) by (cbn [v_of http2 fst snd]; rewrite E; exact C).
    split; [exact (f_equal (pair g) E)|]. split; [exact R|]. split; [exact (conj G O)|]. split; [intros F; exact (L2 (g, wrong_use) R C' (conj G O) F A)|]. destruct R as (s & R). exact (V _ _ R E A).
Qed.
End TwoThere.

(** ** HTTP/3 *)
Section Three.
Import HFH3Control HFXH3Free HFXH3Units HFXH3Plays HFXH3End HXMade3 TRConn3 TRUnits3 TRDesyncThree TRJust TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Msg FSH3Use FSH3Done FSH3Entry.
Variables (q : rule) (p : policy) (v : side -> level) (r : timing).
Definition http3 : delivery := Delivery (config * list wev) (config * list cev) (fun e => (fst e, conn (snd e))) (fun e => exists s, WRun (snd e) s)
  (fun k => Conf v r (fst k) (snd k)) (fun k => Asks p (snd k) /\ Shaped p (snd k) /\ Answers q p (snd k)) (fun _ => True)
  (fun e => Timely (inner (snd e)) /\ Own_stream (inner (snd e))) (fun e => By_stream (snd e))
  (fun k => D_message (deeds3 (snd k)) \/ D_state (deeds3 (snd k)) \/ D_unsourced (Took3 (snd k)) (Unsent3 (snd k))) (fun e => Astray (snd e)) (fun e => Desync_plus (snd e)).
Theorem h3_quiet k : v_conf http3 k -> (~ v_wire http3 k <-> Unmet (snd k)).
Proof. intros C. pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). pose proof (unmet_exact _ _ R Sd). cbn [http3 v_wire]. tauto. Qed.
Lemma h3_laws : (forall e, v_run http3 e -> v_conf http3 (v_of http3 e) -> (v_viol http3 e <-> v_wire http3 (v_of http3 e) \/ v_stray http3 e)) /\
  forall e, v_run http3 e -> v_conf http3 (v_of http3 e) -> v_source http3 e -> v_use http3 e -> ~ v_stray http3 e.
Proof.
  split; [intros [g t] (s & W) _; cbn [http3 v_of v_viol v_wire v_stray fst snd]; rewrite (desync_is _ _ W); tauto|]. intros [g t] (s & W) _ [G O] B. exact (timely_fine _ _ W G O B).
Qed.
End Three.
Section ThreeThere.
Import HFH3Control HFXH3Free HFXH3Units HFXH3Plays HFXH3End HXMade3 TRConn3 TRUnits3 TRDesyncThree TRJust TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Msg FSH3Use FSH3Done FSH3Entry.
Theorem h3_delivers q v r : Delivers (http3 q base3 v r).
Proof.
  destruct (h3_laws q base3 v r) as [L1 L2]. constructor; [exact L1|intros e R C _; exact (L2 e R C)|]. pose proof (there_is v r : v_conf (http3 q base3 v r) (plain, full_)) as C. pose proof (conf_sound _ _ _ _ C) as Sd.
  assert (Q : ~ v_wire (http3 q base3 v r) (plain, full_)) by (apply h3_quiet; [exact C|]; destruct (there_is v r) as ((s & R) & _); exact (out_unmet _ _ R Sd full_out)).
  assert (W : forall t, goes_w t = true -> conn t = full_ -> (v_of (http3 q base3 v r) (plain, t) = (plain, full_) /\ v_run (http3 q base3 v r) (plain, t) /\ v_conf (http3 q base3 v r) (v_of (http3 q base3 v r) (plain, t)) /\ (Grounded (inner t) -> Timely (inner t)) /\ (v_viol (http3 q base3 v r) (plain, t) <-> Astray t))).
  { intros t G E. pose proof (goes_run _ G) as R. assert (Ek : v_of (http3 q base3 v r) (plain, t) = (plain, full_)) by exact (f_equal (pair plain) E). assert (C' : v_conf (http3 q base3 v r) (v_of (http3 q base3 v r) (plain, t))) by (rewrite Ek; exact C).
    split; [exact Ek|]. split; [exact R|]. split; [exact C'|]. split; [destruct R as (s & R); apply (grounded_timely _ _ R); unfold conn in *; rewrite E; exact Sd|]. rewrite (L1 (plain, t) R C'), Ek. cbn [v_stray http3 snd]. tauto. }
  destruct (W right_ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (E1 & R1 & C1 & T1 & V1). destruct (W wrong_source ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (E2 & R2 & C2 & T2 & V2). destruct (W wrong_use ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (E3 & R3 & C3 & T3 & V3).
  exists (plain, full_). split; [exact C|]. split; [split; [exact full_asks|split; [exact full_shaped|apply full_answers]]|]. split; [exact I|]. split; [exact Q|]. split; [|split].
  - exists (plain, right_). specialize (T1 ltac:(apply grounded_ok; vm_compute; reflexivity)). assert (B : By_stream right_) by (apply by_streamb_ok; vm_compute; reflexivity). assert (O : Own_stream (inner right_)) by (apply own_streamb_ok; vm_compute; reflexivity).
    split; [exact E1|]. split; [exact R1|]. split; [exact (conj T1 O)|]. split; [exact B|]. rewrite V1. exact (L2 (plain, right_) R1 C1 (conj T1 O) B).
  - exists (plain, wrong_source). assert (B : By_stream wrong_source) by (apply by_streamb_ok; vm_compute; reflexivity). assert (A : Astray wrong_source) by (apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]).
    split; [exact E2|]. split; [exact R2|]. split; [intros S; exact (L2 (plain, wrong_source) R2 C2 S B A)|]. split; [exact B|]. now apply V2.
  - exists (plain, wrong_use). specialize (T3 ltac:(apply grounded_ok; vm_compute; reflexivity)). assert (O : Own_stream (inner wrong_use)) by (apply own_streamb_ok; vm_compute; reflexivity). assert (A : Astray wrong_use) by (apply (astray_at _ 0 0 4); [vm_compute; tauto|vm_compute; reflexivity]).
    split; [exact E3|]. split; [exact R3|]. split; [exact (conj T3 O)|]. split; [intros B; exact (L2 (plain, wrong_use) R3 C3 (conj T3 O) B A)|]. now apply V3.
Qed.
Theorem h3_open q v r : exists k, v_conf (http3 q base3 v r) k /\ v_msgs (http3 q base3 v r) k /\ v_wire (http3 q base3 v r) k.
Proof.
  exists (plain, len_cut). pose proof (len_conf v r len_cut (or_introl eq_refl)) as C. split; [exact C|]. split; [exact (len_messages q _ (or_introl eq_refl))|]. left. exact (proj1 (len_soon v r len_cut (or_introl eq_refl))).
Qed.
End ThreeThere.
