(** * SD92, SD95-SD98 (file SDObsH23): the HTTP/2 and HTTP/3 observations on one run

    SD92 (SD-R38).  [h2_joint], [h3_joint]: one run [h] of the chain
    (states oldest first, [SDObsJoint.ReachH]) yields every record at
    once: the input positions of [HReachT]/[J3T], the execution
    positions of [ReachP], and for each log entry, the state its own
    step produced: the entry's input position is the frame (chunk)
    count of that state, its log contents and tags were already there
    and never change, and for HTTP/3 its tags are all the units of its
    stream in the chunks of that state.  [h2_joint_iff], [h3_joint_iff]:
    the run constrains nothing.

    SD95-SD96.  The HTTP/2 observation contract.
    - DATA: [h2_data_bytes]: the DATA content of a stream's input
      after [n] frames is the stripped payloads of the DATA frames of
      that stream that were accepted, in order, at the units
      [dtags fr n s] (frame index, offset); [h2_data_adequate]: these
      units meet [SDObsPos.ObsAdequate]; [h2_commit_data]: so does the
      DATA of every logged commit, at its actual input position.
    - Header fields: [h2_header_nonlocal]: two frame sequences whose
      frames on stream 3 are identical (one HEADERS frame, the single
      byte [0xbe], an HPACK index) give stream 3 different header
      fields: the field came from a HEADERS frame of stream 1, through
      the connection's HPACK dynamic table.  No provenance made of the
      stream's own units can name the bytes of a decoded field; the
      header provenance of HTTP/2 is connection-level, and stays a
      trusted part of the contract.

    SD98.  [h3_stream_bytes]: an observation-preserved property.  It
    names no tag: the bytes of every HTTP/3 commit are the bytes the
    client sent on that stream in the chunks before it, in order.  It
    is proved from [SDObsInst.h3_obs_adequate]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDGeneric SDGenericWF SDGenericH2 SDGenericH2T SDGenericH3 SDObsPos SDObsJoint SDObsInst.
From FvHttp Require H2Msg H2Wire H2State Hpack H3Wire H3Msg QpackH3 Qpack.
Import ListNotations.

(** ** SD92: HTTP/2 *)
Section H2J.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).

  Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Definition hl (X : hj) : nat := length (h_log X).
  Definition hk (X : hj) : nat := length (h_fr X).

  Lemma h2_mono X X' : Stp X X' -> hl X <= hl X'.
  Proof. intros St. unfold hl. destruct St; cbn; rewrite ?length_app; lia. Qed.

  Lemma h2_append X X' : Stp X X' -> exists d, h_log X' = h_log X ++ d /\ length d = hl X' - hl X.
  Proof.
    intros St. unfold hl. destruct St; cbn.
    - eexists. split; [reflexivity|]. rewrite length_app. lia.
    - exists []. rewrite app_nil_r. split; [reflexivity|]. cbn. lia.
  Qed.

  Theorem h2_joint_iff S : HReach p r limit early hostv buffering part hp ch wb mr2 S <-> exists h, ReachH _ (hinit hp) Stp S h.
  Proof.
    rewrite <- reachh_iff. split.
    - induction 1; [constructor|eapply RS; eassumption].
    - induction 1; [constructor|eapply HRS; eassumption].
  Qed.

  Theorem h2_joint S h : ReachH _ (hinit hp) Stp S h ->
    HReachT p r limit early hostv buffering part hp ch wb mr2 S (ghost _ (hinit hp) hl _ hk h S) /\
    ReachP _ (hinit hp) Stp hl S (length h) (posof _ hl h S) /\
    forall i q, nth_error (posof _ hl h S) i = Some q ->
      nth_error (ghost _ (hinit hp) hl _ hk h S) i = Some (hk (stateat _ (hinit hp) h S (fst q))) /\
      hl (stateat _ (hinit hp) h S (pred (fst q))) <= i < hl (stateat _ (hinit hp) h S (fst q)) /\
      nth_error (h_log S) i = nth_error (h_log (stateat _ (hinit hp) h S (fst q))) i.
  Proof.
    intros H. split; [|split; [exact (reachh_reachp _ _ _ _ S h H)|]].
    - induction H as [|X X' h H IH St]; [constructor|].
      rewrite (ghost_snoc _ (hinit hp) Stp hl eq_refl h2_mono _ hk X X' h H St). exact (HTS _ _ _ _ _ _ _ _ _ _ _ X X' _ IH St).
    - intros i q E. split; [exact (ghost_nth _ _ _ _ hk S h i q E)|].
      destruct (fixed_at _ (hinit hp) Stp hl eq_refl h2_mono _ h_log eq_refl h2_append S h H i q E) as (A1 & _ & A3 & A4). auto.
  Qed.
End H2J.

(** ** SD92: HTTP/3, on the run of the tag-carrying execution *)
Record g3 := G3 { g_s : j3; g_evs : list chunk; g_ks : list nat; g_rt : nat -> list (nat * nat); g_lt : list (list (nat * nat)) }.

Section H3J.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).

  Abbreviation H3SL_ := (H3SL lim early reject mp qpf sget promised hostv buffering part).
  Abbreviation J3T_ := (J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0).

  Inductive J3TS : g3 -> g3 -> Prop :=
  | GF X t' nw ev : H3SL_ (j_h3 (g_s X)) ev t' nw -> s_fclosed _ _ _ (j_s2 (g_s X)) = false ->
      J3TS X (G3 (J3 t' (write_all (j_s2 (g_s X)) nw)) (g_evs X ++ ev_list ev)
                 (g_ks X ++ repeat (length (g_evs X ++ ev_list ev)) (length (t_log t') - length (t_log (j_h3 (g_s X)))))
                 (rt_step (g_rt X) (length (g_evs X)) ev)
                 (g_lt X ++ map (fun e => g_rt X (fst (fst e))) (skipn (length (t_log (j_h3 (g_s X)))) (t_log t'))))
  | GB X e s2' : back_ev e -> CompTrace.Step byte qwrite request wb qw_ok_ws_rt mr2 (j_s2 (g_s X)) e s2' ->
      J3TS X (G3 (J3 (j_h3 (g_s X)) s2') (g_evs X) (g_ks X) (g_rt X) (g_lt X)).

  Definition g3init : g3 := G3 (j3init t0) [] [] (fun _ => []) [].
  Definition gl (X : g3) : nat := length (t_log (j_h3 (g_s X))).
  Definition glog (X : g3) := t_log (j_h3 (g_s X)).

  Theorem j3ts_iff S evs ks rt lt : J3T_ S evs ks rt lt <-> Reach0 _ g3init J3TS (G3 S evs ks rt lt).
  Proof.
    split.
    - induction 1 as [|S t' nw ev evs ks rt lt K IH L Fc|S e s2' evs ks rt lt K IH Be S2]; [constructor| |].
      + eapply RS; [exact IH|]. exact (GF (G3 S evs ks rt lt) t' nw ev L Fc).
      + eapply RS; [exact IH|]. exact (GB (G3 S evs ks rt lt) e s2' Be S2).
    - intros H. change (J3T_ (g_s (G3 S evs ks rt lt)) (g_evs (G3 S evs ks rt lt)) (g_ks (G3 S evs ks rt lt))
                          (g_rt (G3 S evs ks rt lt)) (g_lt (G3 S evs ks rt lt))).
      induction H as [|X X' _ IH St]; [constructor|].
      destruct St as [X t' nw ev L Fc|X e s2' Be S2]; cbn [g_s g_evs g_ks g_rt g_lt].
      + destruct X. eapply TF; eassumption.
      + destruct X. eapply TB; eassumption.
  Qed.

  Theorem h3_joint_iff S : J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S <->
    exists X h, g_s X = S /\ ReachH _ g3init J3TS X h.
  Proof.
    rewrite j3t_iff. split.
    - intros (evs & ks & rt & lt & K). apply j3ts_iff, reachh_iff in K as (h & H). exists (G3 S evs ks rt lt), h. auto.
    - intros ([S' evs ks rt lt] & h & E & H). cbn in E. subst S'. exists evs, ks, rt, lt. apply j3ts_iff, reachh_iff. eauto.
  Qed.

  Lemma h3sl_log t ev t' nw : H3SL_ t ev t' nw -> exists d, t_log t' = t_log t ++ d.
  Proof.
    destruct 1 as [|t t' nw Hs _]; [exists []; rewrite app_nil_r; reflexivity|].
    destruct Hs; cbn; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity].
  Qed.

  Lemma g3_mono X X' : J3TS X X' -> gl X <= gl X'.
  Proof.
    unfold gl. destruct 1 as [X t' nw ev L _|]; cbn; [|lia].
    destruct (h3sl_log _ _ _ _ L) as (d & ->). rewrite length_app. lia.
  Qed.

  Lemma g3_append_log X X' : J3TS X X' -> exists d, glog X' = glog X ++ d /\ length d = gl X' - gl X.
  Proof.
    unfold glog, gl. destruct 1 as [X t' nw ev L _|]; cbn.
    - destruct (h3sl_log _ _ _ _ L) as (d & ->). exists d. split; [reflexivity|]. rewrite length_app. lia.
    - exists []. rewrite app_nil_r. split; [reflexivity|]. cbn. lia.
  Qed.

  Lemma g3_append_lt X X' : J3TS X X' -> exists d, g_lt X' = g_lt X ++ d /\ length d = gl X' - gl X.
  Proof.
    unfold gl. destruct 1 as [X t' nw ev L _|]; cbn.
    - eexists. split; [reflexivity|]. rewrite length_map, length_skipn. reflexivity.
    - exists []. rewrite app_nil_r. split; [reflexivity|]. cbn. lia.
  Qed.

  Lemma g3_ks X X' : J3TS X X' -> g_ks X' = g_ks X ++ repeat (length (g_evs X')) (gl X' - gl X).
  Proof. unfold gl. destruct 1; cbn; [reflexivity|]. rewrite Nat.sub_diag, app_nil_r. reflexivity. Qed.

  Lemma g3_evs_prefix X h : ReachH _ g3init J3TS X h -> forall j, j <= length h ->
    firstn (length (g_evs (stateat _ g3init h X j))) (g_evs X) = g_evs (stateat _ g3init h X j).
  Proof.
    induction 1 as [|X X' h H IH St]; intros j Lj.
    - cbn in Lj. replace j with 0 by lia. reflexivity.
    - rewrite length_app in Lj. cbn in Lj. destruct (Nat.eq_dec j (S (length h))) as [->|N].
      + rewrite stateat_new. apply firstn_all.
      + rewrite stateat_snoc by lia. rewrite <- (IH j) at 2 by lia.
        assert (Pe : exists d, g_evs X' = g_evs X ++ d) by (destruct St; cbn; eexists; [reflexivity|rewrite app_nil_r; reflexivity]).
        destruct Pe as (d & ->). pose proof (IH j ltac:(lia)) as E.
        assert (Lt : length (g_evs (stateat _ g3init h X j)) <= length (g_evs X))
          by (rewrite <- E, length_firstn; lia).
        rewrite firstn_app. replace (length (g_evs (stateat _ g3init h X j)) - length (g_evs X)) with 0 by lia.
        rewrite firstn_O, app_nil_r. reflexivity.
  Qed.

  Abbreviation St3 h X j := (stateat _ g3init h X j).

  Theorem h3_joint X h : ReachH _ g3init J3TS X h ->
    J3T_ (g_s X) (g_evs X) (g_ks X) (g_rt X) (g_lt X) /\
    ReachP _ g3init J3TS gl X (length h) (posof _ gl h X) /\
    g_ks X = ghost _ g3init gl _ (fun Y => length (g_evs Y)) h X /\
    forall i q, nth_error (posof _ gl h X) i = Some q ->
      gl (St3 h X (pred (fst q))) <= i < gl (St3 h X (fst q)) /\
      nth_error (g_ks X) i = Some (length (g_evs (St3 h X (fst q)))) /\
      firstn (length (g_evs (St3 h X (fst q)))) (g_evs X) = g_evs (St3 h X (fst q)) /\
      nth_error (glog X) i = nth_error (glog (St3 h X (fst q))) i /\
      nth_error (g_lt X) i = nth_error (g_lt (St3 h X (fst q))) i /\
      forall s c x, nth_error (glog X) i = Some (s, c, x) ->
        nth_error (g_lt X) i = Some (alltags (g_evs (St3 h X (fst q))) s).
  Proof.
    intros H.
    assert (K : J3T_ (g_s X) (g_evs X) (g_ks X) (g_rt X) (g_lt X))
      by (destruct X; apply j3ts_iff, reachh_iff; eauto).
    assert (Ek : g_ks X = ghost _ g3init gl _ (fun Y => length (g_evs Y)) h X)
      by exact (ghost_eq _ g3init J3TS gl eq_refl g3_mono _ g_ks _ eq_refl g3_ks X h H).
    split; [exact K|]. split; [exact (reachh_reachp _ _ _ _ X h H)|]. split; [exact Ek|].
    intros i q E. pose proof (posof_props _ g3init J3TS gl eq_refl g3_mono X h H) as (_ & R).
    pose proof (R q (nth_error_In _ _ E)) as Rq.
    destruct (fixed_at _ g3init J3TS gl eq_refl g3_mono _ glog eq_refl g3_append_log X h H i q E) as (A1 & _ & A3 & A4).
    destruct (fixed_at _ g3init J3TS gl eq_refl g3_mono _ g_lt eq_refl g3_append_lt X h H i q E) as (_ & _ & _ & B4).
    assert (Ki : nth_error (g_ks X) i = Some (length (g_evs (St3 h X (fst q)))))
      by (rewrite Ek; exact (ghost_nth _ _ _ _ _ X h i q E)).
    assert (Pf : firstn (length (g_evs (St3 h X (fst q)))) (g_evs X) = g_evs (St3 h X (fst q)))
      by (apply g3_evs_prefix; [exact H|lia]).
    split; [auto|]. split; [exact Ki|]. split; [exact Pf|]. split; [exact A4|]. split; [exact B4|].
    intros s c x El. destruct (j3t_alltags lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 _ _ _ _ _ K)
      as (_ & _ & _ & Lg).
    destruct (Lg i s c x El) as (tg & k & Et & Ek' & _ & ->). rewrite Ki in Ek'. injection Ek' as <-. rewrite Pf in Et. exact Et.
  Qed.

  (** ** SD98: an observation-preserved property *)
  Definition sbytes (evs : list chunk) (s : nat) : bytes := flat_map (fun c => if Nat.eqb (fst c) s then snd c else []) evs.

  Lemma alltags_bytes evs s : map (ubyte evs) (alltags evs s) = sbytes evs s.
  Proof.
    induction evs as [|[sid d] evs IH] using rev_ind; [reflexivity|].
    rewrite alltags_snoc, map_app, ubyte_ext by (intros u Hu; exact (proj1 (alltags_lt _ _ _ Hu))).
    rewrite IH. unfold sbytes. rewrite flat_map_app. cbn. rewrite app_nil_r. f_equal.
    destruct (Nat.eqb sid s); [apply ubyte_tags|reflexivity].
  Qed.

  Theorem h3_stream_bytes S evs ks rt lt : J3T_ S evs ks rt lt ->
    forall i s c x, nth_error (t_log (j_h3 S)) i = Some (s, c, x) ->
      exists k, nth_error ks i = Some k /\ k <= length evs /\ x = sbytes (firstn k evs) s.
  Proof.
    intros K i s c x E.
    destruct (h3_obs_adequate lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt K i s c x E)
      as (tg & k & _ & Ek & Pa & Co & _).
    destruct (j3t_alltags lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt K) as (_ & _ & _ & Lg).
    destruct (Lg i s c x E) as (_ & k' & _ & Ek' & Lk & _). rewrite Ek in Ek'. injection Ek' as <-.
    exists k. split; [exact Ek|]. split; [exact Lk|].
    unfold Participates in Pa. unfold Covers in Co. subst tg. rewrite <- Pa, <- alltags_bytes.
    rewrite <- (firstn_skipn k evs) at 1. apply ubyte_ext. intros u Hu. exact (proj1 (alltags_lt _ _ _ Hu)).
  Qed.
End H3J.

(** ** SD95-SD96: HTTP/2 DATA *)
Definition dpay (f : H2Wire.frame) : bytes :=
  match H2Wire.strip_pad false (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_PADDED) (H2Wire.f_payload f) with
  | Some d => d | None => [] end.

Definition dsel (s : nat) (e : H2Wire.frame * bool) : bool :=
  Nat.eqb (H2Wire.f_type (fst e)) H2Wire.FT_DATA && Nat.eqb (H2Wire.f_sid (fst e)) s && snd e.

Definition dtags (fr : frs) (n s : nat) : list (nat * nat) :=
  flat_map (fun k => match nth_error fr k with Some e => if dsel s e then tags k (dpay (fst e)) else [] | None => [] end)
    (seq 0 n).

Definition dval (fr : frs) (u : nat * nat) : option byte :=
  match nth_error fr (fst u) with Some e => nth_error (dpay (fst e)) (snd u) | None => None end.

Lemma keep_data I I' sid s : i_data (keep_blk I I' sid s) = i_data (I s).
Proof. unfold keep_blk, upd_in. destruct (Nat.eqb_spec s sid) as [->|]; reflexivity. Qed.

Lemma close_data hp hst I s blk eh hst' I' : close_blk hp hst I s blk eh = Some (hst', I') ->
  forall s', i_data (I' s') = i_data (I s').
Proof.
  unfold close_blk. intros E s'. destruct eh.
  - destruct (Hpack.hdecode_st hp hst blk) as [[fs h1]|]; [|discriminate E]. injection E as _ <-.
    unfold upd_in. destruct (Nat.eqb_spec s' s) as [->|]; [|reflexivity]. destruct (i_fs (I s)); reflexivity.
  - injection E as _ <-. unfold upd_in. destruct (Nat.eqb_spec s' s) as [->|]; reflexivity.
Qed.

Lemma ngx_data hp st e st' s : ngx_step hp st e = Some st' ->
  i_data (snd st' s) = i_data (snd st s) ++ (if dsel s e then [dpay (fst e)] else []).
Proof.
  destruct st as [hst I], e as [f ok], st' as [hst' I']. unfold ngx_step, in_frame, dsel. cbn [fst snd].
  destruct (in_frame0 hp hst I f) as [[h1 I1]|] eqn:E0; [|discriminate]. intros E. injection E as _ <-.
  assert (Pres : (forall s', i_data (I1 s') = i_data (I s')) ->
                 i_data ((if ok then I1 else keep_blk I I1 (H2Wire.f_sid f)) s) = i_data (I s)).
  { intros P. destruct ok; [apply P|apply keep_data]. }
  unfold in_frame0 in E0.
  destruct (Nat.eqb_spec (H2Wire.f_type f) H2Wire.FT_HEADERS) as [Th|Th].
  - rewrite Th. cbn. rewrite app_nil_r. apply Pres.
    destruct (H2Wire.strip_headers false (H2Wire.f_flags f) (H2Wire.f_payload f)); [|discriminate E0].
    exact (close_data _ _ _ _ _ _ _ _ E0).
  - destruct (Nat.eqb_spec (H2Wire.f_type f) H2Wire.FT_CONTINUATION) as [Tc|Tc].
    + rewrite Tc. cbn. rewrite app_nil_r. apply Pres. exact (close_data _ _ _ _ _ _ _ _ E0).
    + destruct (Nat.eqb_spec (H2Wire.f_type f) H2Wire.FT_DATA) as [Td|Td].
      * unfold dpay. destruct (H2Wire.strip_pad false (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_PADDED) (H2Wire.f_payload f))
          as [d|]; [|discriminate E0]. injection E0 as _ <-. cbn.
        destruct ok; cbn; [|rewrite andb_false_r, app_nil_r; apply keep_data].
        unfold upd_in. destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [->|Ns].
        -- rewrite Nat.eqb_refl. reflexivity.
        -- destruct (Nat.eqb_spec (H2Wire.f_sid f) s); [congruence|]. rewrite app_nil_r. reflexivity.
      * replace (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA) with false by (symmetry; apply Nat.eqb_neq; exact Td).
        cbn. rewrite app_nil_r. apply Pres. injection E0 as _ <-. reflexivity.
Qed.

Lemma dtags_S fr n s : dtags fr (S n) s =
  dtags fr n s ++ match nth_error fr n with Some e => if dsel s e then tags n (dpay (fst e)) else [] | None => [] end.
Proof. unfold dtags. rewrite seq_S, flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma dtags_lt fr n s u : In u (dtags fr n s) -> fst u < n.
Proof.
  unfold dtags. intros H. apply in_flat_map in H as (k & Ik & Hu). apply in_seq in Ik.
  destruct (nth_error fr k) as [e|]; [|destruct Hu]. destruct (dsel s e); [|destruct Hu].
  unfold tags in Hu. apply in_map_iff in Hu as (o & <- & _). cbn. lia.
Qed.

Lemma dtags_nodup fr n s : NoDup (dtags fr n s).
Proof.
  induction n as [|n IH]; [constructor|]. rewrite dtags_S. apply NoDup_app; [exact IH| |].
  - destruct (nth_error fr n) as [e|]; [|constructor]. destruct (dsel s e); [|constructor].
    unfold tags. apply (NoDup_map_inv snd). rewrite map_map. cbn. rewrite map_id. apply seq_NoDup.
  - intros u Hu Hu'. pose proof (dtags_lt _ _ _ _ Hu) as L.
    destruct (nth_error fr n) as [e|]; [|destruct Hu']. destruct (dsel s e); [|destruct Hu'].
    unfold tags in Hu'. apply in_map_iff in Hu' as (o & <- & _). cbn in L. lia.
Qed.

Lemma map_nth_error_seq' {T} (d : list T) : map (fun o => nth_error d o) (seq 0 (length d)) = map Some d.
Proof. induction d as [|a d IH]; [reflexivity|]. cbn [length seq map nth_error]. f_equal. rewrite <- seq_shift, map_map. exact IH. Qed.

Lemma dval_tags fr n e : nth_error fr n = Some e -> map (dval fr) (tags n (dpay (fst e))) = map Some (dpay (fst e)).
Proof.
  intros E. unfold tags, dval. rewrite map_map. cbn [fst snd]. rewrite E.
  generalize (dpay (fst e)) as d. intros d. apply map_nth_error_seq'.
Qed.

Theorem h2_data_bytes hp fr n s I : inp (in0 hp) (ngx_step hp) snd fr n = Some I ->
  map (dval fr) (dtags fr n s) = map Some (concat (i_data (I s))).
Proof.
  revert I. induction n as [|n IH]; intros I Ei.
  - cbn in Ei. injection Ei as <-. reflexivity.
  - rewrite dtags_S, map_app. unfold inp in Ei.
    destruct (nth_error fr n) as [e|] eqn:En.
    + rewrite (firstn_snoc _ _ _ En), run_snoc in Ei.
      destruct (run (ngx_step hp) (in0 hp) (firstn n fr)) as [st|] eqn:Er; [|discriminate Ei].
      destruct (ngx_step hp st e) as [st'|] eqn:Es; [|discriminate Ei]. injection Ei as <-.
      rewrite (IH (snd st)) by (unfold inp; rewrite Er; reflexivity).
      rewrite (ngx_data hp st e st' s Es), concat_app, map_app. f_equal.
      destruct (dsel s e); [|reflexivity]. cbn. rewrite app_nil_r. exact (dval_tags fr n e En).
    + rewrite app_nil_r. apply IH. unfold inp.
      assert (Ln : length fr <= n) by (apply nth_error_None; exact En).
      rewrite firstn_all2 in Ei by lia. rewrite firstn_all2 by lia. exact Ei.
Qed.

Theorem h2_data_adequate hp fr n s I : inp (in0 hp) (ngx_step hp) snd fr n = Some I ->
  ObsAdequate _ _ (dval fr) (dtags fr n s) (map Some (concat (i_data (I s)))) (dtags fr n s).
Proof. intros E. split; [exact (h2_data_bytes hp fr n s I E)|]. split; [reflexivity|apply dtags_nodup]. Qed.

Theorem h2_commit_data p r limit early hostv buffering part hp ch wb mr2 S ks :
  HReachT p r limit early hostv buffering part hp ch wb mr2 S ks ->
  forall i s x, nth_error (h_log S) i = Some (s, x) ->
    exists k, nth_error ks i = Some k /\ k <= length (h_fr S) /\
      ObsAdequate _ _ (dval (h_fr S)) (dtags (h_fr S) k s) (map Some (concat (i_data x))) (dtags (h_fr S) k s).
Proof.
  intros K i s x E. destruct (hreach_timed p r limit early hostv buffering part hp ch wb mr2 S ks K) as (_ & T).
  destruct (T i s x E) as (k & hst & I & Ek & Lk & Er & ->). exists k. split; [exact Ek|]. split; [exact Lk|].
  apply (h2_data_adequate hp). unfold inp. rewrite ngx_run, Er. reflexivity.
Qed.

(** ** SD95: HTTP/2 header fields are not stream-local *)
Definition hf (sid : nat) (pl : bytes) : H2Wire.frame * bool := (H2Wire.mkFrame H2Wire.FT_HEADERS 4 sid pl, true).
Definition frh (v : byte) : frs := [hf 1 [Byte.x40; Byte.x01; Byte.x61; Byte.x01; v]; hf 3 [Byte.xbe]].

Theorem h2_header_nonlocal :
  filter (fun e => Nat.eqb (H2Wire.f_sid (fst e)) 3) (frh Byte.x62) =
    filter (fun e => Nat.eqb (H2Wire.f_sid (fst e)) 3) (frh Byte.x63) /\
  option_map (fun I => i_fs (I 3)) (inp (in0 Hpack.p_std) (ngx_step Hpack.p_std) snd (frh Byte.x62) 2) =
    Some (Some [([Byte.x61], [Byte.x62])]) /\
  option_map (fun I => i_fs (I 3)) (inp (in0 Hpack.p_std) (ngx_step Hpack.p_std) snd (frh Byte.x63) 2) =
    Some (Some [([Byte.x61], [Byte.x63])]).
Proof. split; [reflexivity|]. split; vm_compute; reflexivity. Qed.
