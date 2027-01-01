(** * FS-III-B, FS59 and FS60: the three versions under SD 2.2

    SD 2.2 is the formal definition (docs/sd2-2.md).  [FSThree] has what the
    three versions hand over; its instances [http1], [http2], [http3] are
    for SD 2.1.  Here are those for SD 2.2.  The executions, the rules and
    what the two ends have to show stay as they are, but for the time of a
    source on HTTP/3.

    HTTP/3, on [FSH3Entry.MessageConf21], which is a domain of executions
    and has no definition of a desync in it:
    - [sound_way], [out_then], [out_good]: SD 2.2 takes a connection with
      [TRDesyncPair.Good3].  Two ends that read alike give all of it but
      [TRExact3.Done_then]; with [FSH3Done.Read_out] they give that too;
    - [final3_exact]: no desync if and only if nothing is
      [FSJoinGap.Astray_open] and the declarations are [TRJust.Unmet];
      [final3_verdict]: with [Read_out] a desync is [Astray_open];
    - [out_closed]: with [Read_out] no end is open; [final3_safe]: so what
      the two ends have to show gives neither a desync nor an open end;
    - [final3_old]: SD 2.1 has a desync where SD 2.2 has or where something
      is [FSJoinGap.Ahead]; [timely_ahead]: nothing is, if every response
      is made once its message is begun.

    [FullMessageConf22]: the formal entry, with the duty to complete
    (HSD-H3-G5) in it; [full22_verdict], [full22_safe]: the last two with no
    further premise on the connection.

    The three in one shape, each with the verdict of SD 2.2:
    - [h1_three], [h2_three], [h3_three]: for each version one connection
      with three registrations of source and use: both right, the source
      alone wrong, the use alone wrong.  They are judged by SD 2.2 itself;
    - [http1f], [h1_final]; [http2], [h2_final]; [http3f], [h3_final]:
      [FSThree.Delivers], so [FSThree.safe_from] holds.  [h1_side],
      [h2_side], [h3_side]: the verdict is the one of [FSFinalNine];
    - [h1_blind], [h2_blind], [h3_blind]: no property of the connection is
      there exactly when SD 2.2 has no desync.  This is over the domain of
      conforming executions, in which the source and the use may be
      registered in any way.  It is not said of one implementation, nor
      when more is known of one, nor that an RFC allows a wrong source or a
      wrong use;
    - [h1_safe], [h2_safe], [h3_safe]: with nothing left open.  Only
      HTTP/1.1 needs a premise of its own for it.

    Through an intermediary:
    - [relay_rest]: where no connection has a desync, a desync is of the
      intermediary: what it took is for a request that it was not sent for,
      or it took it too early.  The rules of an intermediary are FS-S9.

    Which executions of [FullMessageConf22] a server that is independent and
    always keeps the rules can have: [FSH3Duty].  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec TRCommon TRDesync TRUnits TRRelay TRTalk TRLink TRLinks FSThree.
From FvHttp Require HFConn HSDInterp HFHpack HFH2Fields HFServerConn HFClientConn HFXRun HFXInst QARead QABound TRHop TRMade1 TRMade2 TRSides FSInterp FSUse FSLocal HSDH1 HSIdle HSRefuse TRSettled HSDSd21 TRLinkOld FSEnd FSEnd21 FSCand FSCandSide FSCandState FSJoinState FSFinal FSFinalNine HFH2Control FSH2Local FSH2Conf.
From FvHttp Require Import HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFQpackDecode HFXH3Free HFXH3Life HFXH3Units HFXH3Plays HFXH3End HXMade3 TRConn3 TRExact3 TRUnits3 TRDesyncThree TRDesyncPair TRJust TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Msg FSH3Use FSJoinGap FSH3Side FSH3Done FSH3Resp FSH3Entry FSH3Full.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** HTTP/3: the connections that SD 2.2 takes *)
Theorem sound_way c : (forall w, Sound3 w (xs c)) -> One_way c.
Proof.
  intros Sd w s s' fs fs' f f' j I I' E. destruct (Sd (opposite w)) as [[_ H] _]. rewrite opposite_twice in H. apply in_split in I as (a & b & I). apply in_split in I' as (a' & b' & I').
  destruct (H _ _ _ _ _ _ I) as (txt & blk & N). destruct (H _ _ _ _ _ _ I') as (txt' & blk' & N'). rewrite <- E, N in N'. now injection N'.
Qed.
Theorem out_then c s : CRun c s -> (forall w, Sound3 w (xs c)) -> Read_out c -> Done_then c.
Proof.
  intros R Sd O w i c1 c2 E. destruct (O _ _ _ _ E) as [F A]. destruct (Sd (opposite w)) as [[P _] _]. specialize (P i). rewrite opposite_twice in P.
  rewrite (fin_said _ _ _ _ _ _ R E F), A in P. apply (f_equal (@List.length _)) in P. rewrite length_firstn in P. rewrite E, xs_app, heard_app, length_app in P. change (xs (CDone w i :: c2)) with (xs c2) in P.
  destruct (heard w i (xs c2)); [reflexivity|cbn [List.length] in P; lia].
Qed.
Theorem sound_good c : (forall w, Sound3 w (xs c)) -> Done_then c -> Good3 c.
Proof. intros Sd D. split; [exact (sound_way _ Sd)|]. split; [exact D|]. intros w i x. exact (proj2 (Sd w) i x). Qed.
Theorem out_good c s : CRun c s -> (forall w, Sound3 w (xs c)) -> Read_out c -> Good3 c.
Proof. intros R Sd O. exact (sound_good _ Sd (out_then _ _ R Sd O)). Qed.

(** ** HTTP/3: the verdict *)
Section Verdict.
Variables (q : FSH3Msg.rule) (p : policy) (v : side -> level) (r : timing) (cfg : config) (t : list wev).
Hypothesis C : MessageConf21 q p v r cfg t.
Lemma final3_is : Done_then (conn t) -> (Desync_on (side3o t) <-> D_message (deeds3 (conn t)) \/ D_state (deeds3 (conn t)) \/ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) \/ Astray_open t).
Proof. intros D. destruct C as (C0 & _). pose proof (conf21_sound _ _ _ _ C0) as Sd. destruct C0 as ((s & W) & _). exact (desync3o _ _ W (sound_good _ Sd D)). Qed.
Theorem final3_exact : Done_then (conn t) -> (~ Desync_on (side3o t) <-> ~ Astray_open t /\ Unmet (conn t)).
Proof. intros D. exact (proj1 (msg_next _ _ _ _ _ _ _ _ C (final3_is D))). Qed.
Lemma out_then21 : Read_out (conn t) -> Done_then (conn t).
Proof. intros O. destruct C as (C0 & _). pose proof (conf21_sound _ _ _ _ C0) as Sd. destruct C0 as ((s & W) & _). exact (out_then _ _ (wrun_c _ _ W) Sd O). Qed.
Theorem final3_verdict : Read_out (conn t) -> (Desync_on (side3o t) <-> Astray_open t).
Proof. intros O. exact (proj2 (msg_next _ _ _ _ _ _ _ _ C (final3_is (out_then21 O))) O). Qed.
(** SD 2.1, for what was shown of it. *)
Theorem final3_old : Done_then (conn t) -> (Desync_plus t <-> Desync_on (side3o t) \/ Ahead t).
Proof. intros D. rewrite (final3_is D). destruct C as (((s & W) & _) & _). rewrite (desync_is _ _ W), (astray_split _ _ W). tauto. Qed.
End Verdict.
Theorem timely_ahead t : Timely (inner t) -> ~ Ahead t.
Proof. intros T (i & p & n & k & m0 & _ & _ & (m3 & E & _) & _ & N). exact (N (T _ _ _ E)). Qed.

(** ** HTTP/3: no end is open *)
Theorem out_closed t s : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> Read_out (conn t) -> ~ FSJoinState.Open_end (TRSides.side3 t).
Proof.
  intros W Sd O (l & a & z & _ & G & _ & N & _). apply N. clear N. cbn [TRSides.side3 s_deeds] in *. destruct G as [_ G]. split; [exact I|]. pose proof (wrun_c _ _ W) as R. set (c := conn t) in *.
  assert (K : forall up i t1 t2 d k f z0 la, is_req i -> c = t1 ++ t2 -> Decodes (opposite (wr up)) i (xs c) d -> nth_error (msgs up false 0 (place 0 0 d (heard (opposite (wr up)) i (xs t1)))) k = Some (f, z0, la, true) -> deeds3 c (Put (i, up) f z0 Over)).
  { intros up i t1 t2 d k f z0 la Rq E D N. destruct (read3_said _ _ R Sd up i false t1 t2 d k _ _ _ _ E ltac:(discriminate) D N) as (z' & h' & N' & _ & Q). specialize (Q eq_refl). subst z'.
    assert (Hl : true = negb la) by exact (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N). pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N') as Hl'. rewrite <- Hl in Hl'. subst h'. exact (T_put _ _ _ _ _ _ _ Rq (nth_error_In _ _ N')). }
  inversion G as [| | | | | | |up i t1 t2 d f z0 la h Rq E D I Lz|up i t1 t2 d f z0 la h Rq E D I Lz| |]; subst.
  - apply In_nth_error in I as (k & N). exact (K _ _ _ _ _ _ _ _ _ Rq E D N).
  - destruct la.
    + destruct (whole_late _ _ _ _ _ _ _ _ _ R Sd E D I) as (_ & z' & I' & _ & Q). destruct (O _ _ _ _ E) as [F A]. assert (Ew : opposite (rdr up) = wr up) by apply opposite_twice. rewrite Ew in F, A. rewrite (Q (eq_trans (fin_said _ _ _ _ _ _ R E F) A)).
      apply In_nth_error in I' as (k & N). refine (T_fin _ up i _ _ true true Rq _ (nth_error_In _ _ (ended3' _ _ _ _ _ _ N))). rewrite E, xs_app. apply in_or_app. now left.
    + apply In_nth_error in I as (k & N). apply ended3 in N as [_ N]. exact (K _ _ _ _ _ _ _ _ _ Rq E D N).
Qed.
Theorem final3_safe q p v r cfg t : MessageConf21 q p v r cfg t -> Read_out (conn t) -> Timely_open (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Proof.
  intros C O G S B. split; [rewrite (final3_verdict _ _ _ _ _ _ C O); destruct C as (((s & W) & _) & _); exact (there_fine _ _ W G S B)|].
  destruct C as (C & _). pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (out_closed _ _ W Sd O).
Qed.

(** The formal entry.  The domain is that of [FSH3Full]: it is of the
    connection, and has no definition of a desync in it. *)
Definition FullMessageConf22 (q : FSH3Msg.rule) (p : policy) v r cfg (t : list wev) : Prop := FullMessageConf21 q p v r cfg t.
Theorem full22_verdict q p v r cfg t : FullMessageConf22 q p v r cfg t -> (Desync_on (side3o t) <-> Astray_open t).
Proof. intros [C O]. exact (final3_verdict _ _ _ _ _ _ C O). Qed.
Theorem full22_safe q p v r cfg t : FullMessageConf22 q p v r cfg t -> Timely_open (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Proof. intros [C O]. exact (final3_safe _ _ _ _ _ _ C O). Qed.

(** ** The same shape *)
Lemma in_one {A} {a b c : A} : In a [a; b; c]. Proof. now left. Qed.
Lemma in_two {A} {a b c : A} : In b [a; b; c]. Proof. right. now left. Qed.
Lemma in_three {A} {a b c : A} : In c [a; b; c]. Proof. right. right. now left. Qed.

(** *** HTTP/1.1 *)
Section One.
Import HFServerConn HFClientConn HFConn HFXRun HFXInst QARead QABound TRSettled TRMade1 TRLinkOld HSDInterp HSDH1 HSIdle HSRefuse HSDSd21 FSInterp FSUse FSEnd FSEnd21 FSCand FSCandSide FSCandState.
Variables (Ls Lc : lvl) (si : sreading) (ci : creading).
Local Abbreviation V1 := (http1 Ls Lc si ci).
Definition http1f : delivery := Delivery (v_ex V1) (v_conn V1) (v_of V1) (v_run V1) (v_conf V1) (v_msgs V1) (v_alike V1) (v_source V1) (v_use V1)
  (fun k => Desync (cand_deeds (std (snd (fst k))) (fst (fst k)) (snd (fst k)) (snd k))) (v_stray V1) (fun e => Desync22 (std (snd (fst e))) (fst (fst e)) (snd (fst e)) (snd e)).
Lemma h1f_laws : (forall e, v_run http1f e -> v_conf http1f (v_of http1f e) -> (v_viol http1f e <-> v_wire http1f (v_of http1f e) \/ v_stray http1f e)) /\
  forall e, v_run http1f e -> v_conf http1f (v_of http1f e) -> v_alike http1f (v_of http1f e) -> v_source http1f e -> v_use http1f e -> ~ v_stray http1f e.
Proof.
  split; [|exact (d_own _ (h1_delivers Ls Lc si ci))].
  intros [[c d] rt] (b & R) _. cbn [http1f http1 v_of v_stray v_viol v_wire fst snd] in *. rewrite (desync22_is (std d) c d rt). unfold effective21. rewrite (stray_astray _ _ _ _ R). reflexivity.
Qed.
(** One connection: a request, a HEAD request, and a response to each. *)
Theorem h1_three : let Bad t := Desync22 (std origin_late) cl_should origin_late t in
  Conf Ls Lc si ci cl_should origin_late head8z /\ alike1 head8z /\ ~ Desync (cand_deeds (std origin_late) cl_should origin_late head8z) /\ ~ Edge head8z /\
  (forall s j, s < 2 -> j < 2 -> TRMade1.conn (zt s j) = head8z /\ (exists b, RRun (std origin_late) cl_should origin_late (zt s j) b)) /\
  (Made_in_turn (zt 0 0) /\ Used_as_filed (zt 0 0) /\ ~ Bad (zt 0 0)) /\
  (~ Made_in_turn (zt 1 0) /\ Used_as_filed (zt 1 0) /\ Bad (zt 1 0)) /\
  (Made_in_turn (zt 0 1) /\ ~ Used_as_filed (zt 0 1) /\ Bad (zt 0 1)).
Proof.
  intros Bad. assert (Z0 : 0 < 2) by lia. assert (Z1 : 1 < 2) by lia.
  pose proof (s21_counted _ _ _ _ (zt_run _ _ Z0 Z0)) as Ct. rewrite zt_conn in Ct. specialize (Ct z_zrule z_h1). unfold Counted_alike in Ct. rewrite zt_conn in Ct.
  pose proof (s21_rest _ _ _ _ (zt_run _ _ Z0 Z0)) as Rs. rewrite zt_conn in Rs. specialize (Rs z_zrule z_h1).
  assert (Ne : ~ Desync (cand_deeds (std origin_late) cl_should origin_late head8z) /\ ~ Edge head8z).
  { split; intros X; apply Rs; apply (frozen_split by_request _ _ (same_line21 (std origin_late) cl_should origin_late head8z) (run_within _ _ _ _ _ (proj2 (run_std _ _ _ _) (conf_run _ _ _ _ _ _ _ (z_conf Ls Lc si ci))))); [now left|now right]. }
  assert (Is : forall s j, s < 2 -> j < 2 -> (Bad (zt s j) <-> s <> j)).
  { intros s j A B. rewrite <- (zt_is _ _ A B). pose proof (old_new _ _ _ (solid_std _) _ _ (zt_run _ _ A B)) as Q. rewrite zt_conn in Q. unfold Bad. tauto. }
  assert (No : forall s j, s < 2 -> j < 2 -> s <> j -> ~ (Made_in_turn (zt s j) /\ Used_as_filed (zt s j))).
  { intros s j A B N (M & U). assert (Ec : TRMade1.conn (zt s j) = head8z) by apply zt_conn. assert (Rn : v_run http1f (cl_should, origin_late, zt s j)) by (eexists; exact (zt_run _ _ A B)).
    assert (Cf : v_conf http1f (v_of http1f (cl_should, origin_late, zt s j))) by (cbn [http1f http1 v_conf v_of fst snd]; rewrite Ec; apply z_conf).
    pose proof (proj2 (Is _ _ A B) N) as X. apply (proj1 h1f_laws _ Rn Cf) in X as [X|X].
    - cbn [http1f http1 v_wire v_of fst snd] in X. rewrite Ec in X. exact (proj1 Ne X).
    - refine (proj2 h1f_laws _ Rn Cf _ M U X). cbn [http1f http1 v_alike v_of fst snd]. rewrite Ec. exact Ct. }
  split; [apply z_conf|]. split; [exact Ct|]. split; [exact (proj1 Ne)|]. split; [exact (proj2 Ne)|]. split; [intros s j A B; split; [apply zt_conn|eexists; exact (zt_run _ _ A B)]|]. split; [|split].
  - split; [exact (zt_turn 0)|]. split; [exact (zt_filed 0)|]. intros X. exact (proj1 (Is _ _ Z0 Z0) X eq_refl).
  - split; [intros M; exact (No _ _ Z1 Z0 ltac:(discriminate) (conj M (zt_filed 1)))|]. split; [exact (zt_filed 1)|]. apply Is; [exact Z1|exact Z0|discriminate].
  - split; [exact (zt_turn 1)|]. split; [intros U; exact (No _ _ Z0 Z1 ltac:(discriminate) (conj (zt_turn 1) U))|]. apply Is; [exact Z0|exact Z1|discriminate].
Qed.
Theorem h1_final : Delivers http1f.
Proof.
  constructor; [exact (proj1 h1f_laws)|exact (proj2 h1f_laws)|]. destruct h1_three as (C & Ct & Q & _ & R & (M0 & U0 & X0) & (M1 & U1 & X1) & (M2 & U2 & X2)). assert (Z0 : 0 < 2) by lia. assert (Z1 : 1 < 2) by lia.
  exists (cl_should, origin_late, head8z). split; [exact C|]. split; [exact I|]. split; [exact Ct|]. split; [exact Q|]. split; [|split].
  - exists (cl_should, origin_late, zt 0 0). destruct (R _ _ Z0 Z0) as [E Rn]. split; [exact (f_equal (pair (cl_should, origin_late)) E)|]. auto.
  - exists (cl_should, origin_late, zt 1 0). destruct (R _ _ Z1 Z0) as [E Rn]. split; [exact (f_equal (pair (cl_should, origin_late)) E)|]. auto.
  - exists (cl_should, origin_late, zt 0 1). destruct (R _ _ Z0 Z1) as [E Rn]. split; [exact (f_equal (pair (cl_should, origin_late)) E)|]. auto.
Qed.
(** [conn_blind], in the words of HTTP/1.1. *)
Theorem h1_blind : ~ exists P : ccfg -> scfg -> list xev -> Prop, forall c d t, (exists b, RRun (std d) c d t b) -> Conf Ls Lc si ci c d (TRMade1.conn t) -> (P c d (TRMade1.conn t) <-> ~ Desync22 (std d) c d t).
Proof. intros (P & H). apply (conn_blind _ h1_final). exists (fun k => P (fst (fst k)) (snd (fst k)) (snd k)). intros [[c d] t] R C _. exact (H c d t R C). Qed.
Theorem h1_side e : v_viol http1f e <-> Desync_on (FSFinalNine.sideF_of (std (snd (fst e))) (fst (fst e)) (snd (fst e)) Http1 (snd e)). Proof. reflexivity. Qed.
Theorem h1_safe e : v_run http1f e -> v_conf http1f (v_of http1f e) -> ~ v_wire http1f (v_of http1f e) -> v_alike http1f (v_of http1f e) -> v_source http1f e -> v_use http1f e -> ~ Unsettled (TRMade1.conn (snd e)) ->
  Safe (std (snd (fst e))) (fst (fst e)) (snd (fst e)) (snd e).
Proof. intros R C W A S U O. split; [exact (safe_from _ h1_final e R C W A S U)|exact O]. Qed.
End One.

(** *** HTTP/2: the definition is the same, and its witnesses are shown for
    the verdict that [FSFinalNine] has for it *)
Section Two.
Import HFH2Control HFXH2Unit HFXH2Free TRFreeTwo TRFreeRun TRMade2 TRMade2Ex TRUnits2 FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp FSH2Entry.
Variables (v : endpoint -> level) (r : endpoint -> reading_of).
Local Abbreviation V2 := (http2 HFH2Fields.base v r).
Local Abbreviation lims := (fun _ : endpoint => HFXH2Ex.lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Theorem h2_side c rd cc sc e : v_viol (http2 c v r) e <-> Desync_on (FSFinalNine.sideF_of rd cc sc Http2 (snd e)). Proof. reflexivity. Qed.
Theorem h2_safe c e : v_run (http2 c v r) e -> v_conf (http2 c v r) (v_of (http2 c v r) e) -> v_source (http2 c v r) e -> v_use (http2 c v r) e -> ~ v_viol (http2 c v r) e /\ ~ FSJoinState.Open_end (TRSides.side2 (snd e)).
Proof.
  intros R C S U. destruct (h2_laws c v r) as [L1 L2]. split; [|exact (FSJoinState.same_closed2 _ (conf_consistent _ _ _ _ _ C))].
  intros X. apply (L1 e R C) in X as [X|X]; [exact (h2_quiet _ _ _ _ C X)|exact (L2 e R C S U X)].
Qed.
(** One connection: two requests, and their responses in the other order. *)
Lemma conf_quiet pol limit t : Conf v r pol limit t -> ~ Desync_u (wire_deeds t) (Took2 t) (Unsent2 t).
Proof. intros C. exact (h2_quiet HFH2Fields.base v r ((pol, limit), t) C). Qed.
Lemma two_on t : In t [right_; wrong_source; wrong_use] -> conn t = pair_c /\ exists s, RRun t s.
Proof. intros [<-|[<-|[<-|[]]]]; (split; [vm_compute; reflexivity|apply goes_run; vm_compute; reflexivity]). Qed.
Lemma two_is rd cc sc t : conn t = pair_c -> (exists s, RRun t s) -> (Desync_on (FSFinalNine.sideF_of rd cc sc Http2 t) <-> Astray t) /\ (Grounded2 t -> Own_source t -> By_filing t -> ~ Astray t).
Proof.
  intros E R. destruct (h2_laws HFH2Fields.base v r) as [L1 L2]. assert (C : v_conf V2 (v_of V2 ((lims, tops), t))) by (cbn [v_of http2 fst snd]; rewrite E; exact (crossing_conf v r)).
  split; [|intros G O F; exact (L2 ((lims, tops), t) R C (conj G O) F)]. refine (iff_trans (L1 ((lims, tops), t) R C) _). pose proof (h2_quiet _ _ _ _ C) as Q. cbn [v_stray http2 snd]. tauto.
Qed.
Lemma source_strays : Astray wrong_source. Proof. apply (astray_at _ 24 3 3); [vm_compute; tauto|vm_compute; reflexivity]. Qed.
Lemma use_strays : Astray wrong_use. Proof. apply (astray_at _ 24 1 3); [vm_compute; tauto|vm_compute; reflexivity]. Qed.
Theorem h2_three rd cc sc : let Bad t := Desync_on (FSFinalNine.sideF_of rd cc sc Http2 t) in
  Conf v r lims tops pair_c /\ FSH2Msg.Asks HFH2Fields.base pair_c /\ FSH2Msg.Answers HFH2Fields.base pair_c /\ ~ Desync_u (wire_deeds pair_c) (Took2 pair_c) (Unsent2 pair_c) /\
  (forall t, In t [right_; wrong_source; wrong_use] -> conn t = pair_c /\ exists s, RRun t s) /\
  (Grounded2 right_ /\ Own_source right_ /\ By_filing right_ /\ ~ Bad right_) /\
  (~ Own_source wrong_source /\ By_filing wrong_source /\ Bad wrong_source) /\
  (Grounded2 wrong_use /\ Own_source wrong_use /\ ~ By_filing wrong_use /\ Bad wrong_use).
Proof.
  intros Bad. split; [exact (crossing_conf v r)|]. split; [exact asks_pair|]. split; [exact answers_pair|]. split; [exact (conf_quiet _ _ _ (crossing_conf v r))|]. split; [exact two_on|].
  assert (Is : forall t, In t [right_; wrong_source; wrong_use] -> (Bad t <-> Astray t) /\ (Grounded2 t -> Own_source t -> By_filing t -> ~ Astray t)) by (intros t I; destruct (two_on t I) as [E R]; exact (two_is rd cc sc t E R)).
  destruct (Is right_ in_one) as [B1 N1]. destruct (Is wrong_source in_two) as [B2 N2]. destruct (Is wrong_use in_three) as [B3 N3]. clearbody Bad. clear Is.
  assert (G1 : Grounded2 right_) by (apply grounded_ok; vm_compute; reflexivity). assert (G2 : Grounded2 wrong_source) by (apply grounded_ok; vm_compute; reflexivity). assert (G3 : Grounded2 wrong_use) by (apply grounded_ok; vm_compute; reflexivity).
  assert (O1 : Own_source right_) by (apply ownb_ok; vm_compute; reflexivity). assert (O3 : Own_source wrong_use) by (apply ownb_ok; vm_compute; reflexivity). assert (F1 : By_filing right_) by (apply filedb_ok; vm_compute; reflexivity). assert (F2 : By_filing wrong_source) by (apply filedb_ok; vm_compute; reflexivity).
  pose proof source_strays as A2. pose proof use_strays as A3.
  split; [|split].
  - split; [exact G1|]. split; [exact O1|]. split; [exact F1|]. intros X. exact (N1 G1 O1 F1 (proj1 B1 X)).
  - split; [intros O; exact (N2 G2 O F2 A2)|]. split; [exact F2|]. exact (proj2 B2 A2).
  - split; [exact G3|]. split; [exact O3|]. split; [intros F; exact (N3 G3 O3 F A3)|]. exact (proj2 B3 A3).
Qed.
Lemma bad2 rd cc sc g t : Desync_on (FSFinalNine.sideF_of rd cc sc Http2 t) <-> v_viol V2 (g, t). Proof. reflexivity. Qed.
Lemma of2 g t : conn t = pair_c -> v_of V2 (g, t) = (g, pair_c). Proof. intros E. cbn [v_of http2 fst snd]. now rewrite E. Qed.
Lemma source2 g t : v_source V2 (g, t) <-> Grounded2 t /\ Own_source t. Proof. reflexivity. Qed.
Theorem h2_final : Delivers V2.
Proof.
  destruct (h2_laws HFH2Fields.base v r) as [L1 L2]. constructor; [exact L1|intros e R C _; exact (L2 e R C)|]. set (d := HSRefuse.origin_late). set (c := HSIdle.cl_should).
  destruct (h2_three (QARead.std d) c d) as (C & A & W & _ & On & (G1 & O1 & F1 & X1) & (O2 & F2 & X2) & (G3 & O3 & F3 & X3)). set (g := (lims, tops)).
  destruct (On right_ in_one) as [E1 R1]. destruct (On wrong_source in_two) as [E2 R2]. destruct (On wrong_use in_three) as [E3 R3].
  exists (g, pair_c). split; [exact C|]. split; [exact (conj A W)|]. split; [exact I|]. split; [exact (h2_quiet _ _ _ (g, pair_c) C)|]. split; [|split].
  - exists (g, right_). split; [exact (of2 g _ E1)|]. split; [exact R1|]. split; [exact (proj2 (source2 g _) (conj G1 O1))|]. split; [exact F1|]. intros X. exact (X1 (proj2 (bad2 (QARead.std d) c d g right_) X)).
  - exists (g, wrong_source). split; [exact (of2 g _ E2)|]. split; [exact R2|]. split; [intros X; exact (O2 (proj2 (proj1 (source2 g _) X)))|]. split; [exact F2|]. exact (proj1 (bad2 (QARead.std d) c d g wrong_source) X2).
  - exists (g, wrong_use). split; [exact (of2 g _ E3)|]. split; [exact R3|]. split; [exact (proj2 (source2 g _) (conj G3 O3))|]. split; [exact F3|]. exact (proj1 (bad2 (QARead.std d) c d g wrong_use) X3).
Qed.
Theorem h2_blind rd cc sc : ~ exists P : (endpoint -> HFHpack.policy) -> (endpoint -> Z) -> list iev -> Prop, forall pol limit t, MessageConf21 HFH2Fields.base v r pol limit t -> (P pol limit (conn t) <-> ~ Desync_on (FSFinalNine.sideF_of rd cc sc Http2 t)).
Proof. intros (P & H). apply (conn_blind _ h2_final). exists (fun k => P (fst (fst k)) (snd (fst k)) (snd k)). intros [[pol limit] t] R C M. exact (H pol limit t (conj (conj R C) M)). Qed.
End Two.

(** *** HTTP/3 *)
Section Three.
Variables (q : FSH3Msg.rule) (p : policy) (v : side -> level) (r : timing).
Local Abbreviation V3 := (http3 q p v r).
(** The duty to complete is a part of conforming. *)
Definition http3f : delivery := Delivery (v_ex V3) (v_conn V3) (v_of V3) (v_run V3) (fun k => v_conf V3 k /\ Read_out (snd k)) (v_msgs V3) (v_alike V3)
  (fun e => Timely_open (inner (snd e)) /\ Own_stream (inner (snd e))) (v_use V3) (v_wire V3) (fun e => Astray_open (snd e)) (fun e => Desync_on (side3o (snd e))).
Lemma h3f_is e : v_run http3f e /\ v_conf http3f (v_of http3f e) /\ v_msgs http3f (v_of http3f e) <-> FullMessageConf22 q p v r (fst e) (snd e).
Proof. destruct e as [g t]. unfold FullMessageConf22, FullMessageConf21, MessageConf21, Conf21. cbn [http3f http3 v_run v_conf v_of v_msgs fst snd]. tauto. Qed.
Theorem h3f_quiet k : v_conf http3f k -> ~ v_wire http3f k.
Proof. intros [C O]. pose proof (conf_sound _ _ _ _ C) as Sd. pose proof C as ((s & R) & _). exact (proj2 (h3_quiet q p v r k C) (out_unmet _ _ R Sd O)). Qed.
Lemma h3f_laws : (forall e, v_run http3f e -> v_conf http3f (v_of http3f e) -> (v_viol http3f e <-> v_wire http3f (v_of http3f e) \/ v_stray http3f e)) /\
  forall e, v_run http3f e -> v_source http3f e -> v_use http3f e -> ~ v_stray http3f e.
Proof.
  split.
  - intros [g t] (s & W) [C O]. cbn [http3f http3 v_of v_viol v_wire v_stray v_conf fst snd] in *. pose proof (conf_sound _ _ _ _ C) as Sd. rewrite (desync3o _ _ W (out_good _ _ (wrun_c _ _ W) Sd O)). tauto.
  - intros [g t] (s & W) [G O] B. exact (there_fine _ _ W G O B).
Qed.
Theorem h3_side rd cc sc e : v_viol http3f e <-> Desync_on (FSFinalNine.sideF_of rd cc sc Http3 (snd e)). Proof. reflexivity. Qed.
Theorem h3_safe e : v_run http3f e -> v_conf http3f (v_of http3f e) -> v_source http3f e -> v_use http3f e -> ~ v_viol http3f e /\ ~ FSJoinState.Open_end (TRSides.side3 (snd e)).
Proof.
  intros R C S U. split.
  - intros X. apply (proj1 h3f_laws e R C) in X as [X|X]; [exact (h3f_quiet _ C X)|exact (proj2 h3f_laws e R S U X)].
  - destruct e as [g t]. destruct R as (s & W), C as [C O]. exact (out_closed _ _ W (conf_sound _ _ _ _ C) O).
Qed.
End Three.
Lemma source_strays3 : Astray wrong_source. Proof. apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]. Qed.
Lemma use_strays3 : Astray wrong_use. Proof. apply (astray_at _ 0 0 4); [vm_compute; tauto|vm_compute; reflexivity]. Qed.
(** One connection: two requests and their responses, each declared whole
    when its half is over and read. *)
Theorem h3_three q v r : let Bad t := Desync_on (side3o t) in
  (forall t, In t [right_; wrong_source; wrong_use] -> conn t = full_ /\ FullMessageConf22 q base3 v r plain t /\ Timely_open (inner t)) /\
  (Own_stream (inner right_) /\ By_stream right_ /\ ~ Bad right_) /\
  (~ Own_stream (inner wrong_source) /\ By_stream wrong_source /\ Bad wrong_source) /\
  (Own_stream (inner wrong_use) /\ ~ By_stream wrong_use /\ Bad wrong_use).
Proof.
  intros Bad.
  assert (X : forall t, In t [right_; wrong_source; wrong_use] -> conn t = full_ /\ FullMessageConf22 q base3 v r plain t /\ Timely_open (inner t) /\ (Bad t <-> Astray t) /\ (Own_stream (inner t) -> By_stream t -> ~ Bad t)).
  { intros t I. assert (B : goes_w t = true /\ groundb [] (inner t) = true /\ conn t = full_) by (destruct I as [<-|[<-|[<-|[]]]]; vm_compute; auto). destruct B as (G & B & E).
    assert (M : MessageConf21 q base3 v r plain t) by exact (msg_on q t v r G E). assert (O : Read_out (conn t)) by (rewrite E; exact full_out). pose proof (conf21_sound _ _ _ _ (proj1 M)) as Sd. destruct (goes_run _ G) as (s & W).
    assert (T : Timely (inner t)) by exact (grounded_timely _ _ W Sd (grounded_ok _ B)). assert (F : FullMessageConf22 q base3 v r plain t) by (split; assumption).
    split; [exact E|]. split; [exact F|]. split; [exact (timely_opens _ T)|]. split; [|intros S U; exact (proj1 (full22_safe _ _ _ _ _ _ F (timely_opens _ T) S U))].
    unfold Bad. rewrite (full22_verdict _ _ _ _ _ _ F), (astray_split _ _ W). pose proof (timely_ahead _ T). tauto. }
  destruct (X right_ in_one) as (_ & _ & _ & _ & N1). destruct (X wrong_source in_two) as (_ & _ & _ & B2 & N2). destruct (X wrong_use in_three) as (_ & _ & _ & B3 & N3).
  assert (O1 : Own_stream (inner right_)) by (apply own_streamb_ok; vm_compute; reflexivity). assert (U1 : By_stream right_) by (apply by_streamb_ok; vm_compute; reflexivity). assert (U2 : By_stream wrong_source) by (apply by_streamb_ok; vm_compute; reflexivity). assert (O3 : Own_stream (inner wrong_use)) by (apply own_streamb_ok; vm_compute; reflexivity).
  pose proof (proj2 B2 source_strays3) as A2. pose proof (proj2 B3 use_strays3) as A3.
  split; [intros t I; destruct (X t I) as (E & F & T & _); auto|]. split; [exact (conj O1 (conj U1 (N1 O1 U1)))|]. split; [split; [intros O; exact (N2 O U2 A2)|exact (conj U2 A2)]|]. split; [exact O3|]. split; [intros U; exact (N3 O3 U A3)|exact A3].
Qed.
Theorem h3_final q v r : Delivers (http3f q base3 v r).
Proof.
  destruct (h3f_laws q base3 v r) as [L1 L2]. constructor; [exact L1|intros e R _ _; exact (L2 e R)|]. destruct (h3_three q v r) as (On & (O1 & U1 & X1) & (O2 & U2 & X2) & (O3 & U3 & X3)).
  assert (K : forall t, In t [right_; wrong_source; wrong_use] -> v_of (http3f q base3 v r) (plain, t) = (plain, full_) /\ v_run (http3f q base3 v r) (plain, t) /\ Timely_open (inner t)).
  { intros t I. destruct (On t I) as (E & F & T). split; [exact (f_equal (pair plain) E)|]. split; [exact (proj1 (proj2 (h3f_is q base3 v r (plain, t)) F))|exact T]. }
  destruct (On right_ in_one) as (E & F & _). destruct (proj2 (h3f_is q base3 v r (plain, right_)) F) as (_ & C & M). destruct (K right_ in_one) as (Ek & R1 & T1). rewrite Ek in C, M. destruct (K wrong_source in_two) as (E2 & R2 & T2). destruct (K wrong_use in_three) as (E3 & R3 & T3).
  exists (plain, full_). split; [exact C|]. split; [exact M|]. split; [exact I|]. split; [exact (h3f_quiet _ _ _ _ _ C)|]. split; [|split].
  - exists (plain, right_). split; [exact Ek|]. split; [exact R1|]. split; [exact (conj T1 O1)|]. split; [exact U1|exact X1].
  - exists (plain, wrong_source). split; [exact E2|]. split; [exact R2|]. split; [intros [_ O]; exact (O2 O)|]. split; [exact U2|exact X2].
  - exists (plain, wrong_use). split; [exact E3|]. split; [exact R3|]. split; [exact (conj T3 O3)|]. split; [exact U3|exact X3].
Qed.
Theorem h3_blind q v r : ~ exists P : config -> list cev -> Prop, forall cfg t, FullMessageConf22 q base3 v r cfg t -> (P cfg (conn t) <-> ~ Desync_on (side3o t)).
Proof. intros (P & H). apply (conn_blind _ (h3_final q v r)). exists (fun k => P (fst k) (snd k)). intros [g t] R C M. exact (H g t (proj1 (h3f_is q base3 v r (g, t)) (conj R (conj C M)))). Qed.

(** ** Through an intermediary *)
Section Pair.
Import QARead QABound HFServerConn HFClientConn FSFinalNine.
Variables (rd ru : QARead.rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg) (vd vu : version).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Theorem relay_rest t : JRun A B t -> Goods A B t -> ~ Desync_on (sideF_of rd cd sd vd (dn A B t)) -> (forall c, ~ Desync_on (sideF_of ru cu su vu (ups A B c t))) ->
  (Final_desync rd ru cd sd cu su vd vu t <-> Misdrawn (sideF_of rd cd sd vd (dn A B t)) (fun c => sideF_of ru cu su vu (ups A B c t)) (snt_ A B t) (drew_ A B t) \/ exists c j, Early_ rd ru cd sd cu su vd vu t c j).
Proof. intros R G Nd Nu. rewrite (final_is rd ru cd sd cu su Sd Su vd vu t R G). split; [intros [X|[(c & X)|X]]; [destruct (Nd X)|destruct (Nu c X)|exact X]|tauto]. Qed.
End Pair.
