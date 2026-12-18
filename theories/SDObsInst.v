(** * SD82-SD88: observation audit of the HTTP/2 and HTTP/3 instances

    SD82 (SD-R34).  [h3_w] makes a writer message for every stream that
    sent a chunk, even an empty one ([h3_w_not_nonempty]).  [h3_wn]
    keeps the streams that sent at least one byte: it meets
    [NonEmptyW] and [DisjointW] ([h3_wn_wf]), integrity carries over to
    it from [h3_w] for nonempty reader messages ([si_wn]), and the
    nginx HTTP/3 chain meets the whole [CarrierWF] with it
    ([h3_carrier_wf]).  Three sets: streams seen ([sids3]), streams with
    units ([sids3n]), streams committed ([t_cm]).

    SD83 (SD-R36).  All front-end commits are distinct, not only those
    the back end has read: [h2_front_commits_nodup],
    [h3_front_commits_nodup], from [CrossId.h2_downgrade_id] and
    [CrossId.h3x_downgrade_id], with no [rt_ok].

    SD84 (SD-R35).  [h2_exec_positions], [h3_exec_positions]: the
    execution positions of [SDObsPos.ReachP] for both chains: one per
    log entry, pairwise distinct.

    SD87.  [h2_data_covered]: every DATA frame that nginx accepted on a
    stream before a commit is in the reader's footprint for that
    stream.  With [SDGenericH2T.enter_undercount], the HTTP/2
    footprint is exact for DATA and may miss HEADERS/CONTINUATION
    fragments that leave the stream input as it was.

    SD88 (SD-R37).  [j3t_alltags]: the tags of a stream are exactly the
    units of the chunks labelled with it, in arrival order
    ([alltags]); a commit's tags are those of the chunks before it.
    [alltags_nodup]: no unit twice.  [h3_obs_adequate]: every commit
    meets [SDObsPos.ObsAdequate]: its tags are the bytes it parsed, all
    the units of its stream that arrived before it, in order, none
    twice. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  DownOrder CrossId NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDGeneric SDGenericWF SDGenericH2 SDGenericH3 SDObsPos.
From FvHttp Require H2Msg H2Wire H2State Hpack H3Wire H3Msg QpackH3 Qpack.
Import ListNotations.

(** ** SD83 *)
Theorem h2_front_commits_nodup p r limit early hostv buffering part hp ch wb mr2 S :
  HReach p r limit early hostv buffering part hp ch wb mr2 S -> NoDup (h_cm S).
Proof.
  intros H. destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _).
  destruct (h2_downgrade_id p r limit early 0 _ _ _ _ _ _ (h2f_h2 _ _ _ _ _ _ _ _ _ _ _ _ Hf)) as [Inj _].
  apply (NoDup_nth (h_cm S) 0). intros i j Li Lj E. exact (Inj i j Li Lj E).
Qed.

Theorem h3_front_commits_nodup lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S :
  J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S -> NoDup (t_cm (j_h3 S)).
Proof.
  intros H. destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _). unfold H3XFs in Hf.
  destruct (h3x_downgrade_id lim early reject mp qpf sget promised 0 _ _ _ _ _ _ _ (h3xf_h3x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf))
    as [Inj _].
  apply (NoDup_nth (t_cm (j_h3 S)) 0). intros i j Li Lj E. exact (Inj i j Li Lj E).
Qed.

(** ** SD84 *)
Theorem h2_exec_positions p r limit early hostv buffering part hp ch wb mr2 S :
  HReach p r limit early hostv buffering part hp ch wb mr2 S ->
  exists n ps, ReachP _ (hinit hp) (HStep p r limit early hostv buffering part hp ch wb mr2) (fun X => length (h_log X)) S n ps /\
    length ps = length (h_log S) /\ NoDup ps.
Proof.
  intros H. assert (R : Reach0 _ (hinit hp) (HStep p r limit early hostv buffering part hp ch wb mr2) S)
    by (induction H; [constructor|eapply RS; eassumption]).
  apply (reachp_iff _ _ _ (fun X => length (h_log X))) in R as (n & ps & P). exists n, ps. split; [exact P|].
  assert (M : forall X X', HStep p r limit early hostv buffering part hp ch wb mr2 X X' -> length (h_log X) <= length (h_log X')).
  { intros X X' St. destruct St; cbn; rewrite ?length_app; lia. }
  destruct (reachp_pos _ (hinit hp) _ (fun X => length (h_log X)) eq_refl M S n ps P) as (L & N & _). auto.
Qed.

Theorem h3_exec_positions lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S :
  J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S ->
  exists n ps, ReachP _ (j3init t0) (J3Step lim early reject mp qpf sget promised hostv buffering part wb mr2)
                 (fun X => length (t_log (j_h3 X))) S n ps /\
    length ps = length (t_log (j_h3 S)) /\ NoDup ps.
Proof.
  intros H. assert (R : Reach0 _ (j3init t0) (J3Step lim early reject mp qpf sget promised hostv buffering part wb mr2) S)
    by (induction H; [constructor|eapply RS; eassumption]).
  apply (reachp_iff _ _ _ (fun X => length (t_log (j_h3 X)))) in R as (n & ps & P). exists n, ps. split; [exact P|].
  assert (M : forall X X', J3Step lim early reject mp qpf sget promised hostv buffering part wb mr2 X X' ->
                length (t_log (j_h3 X)) <= length (t_log (j_h3 X'))).
  { intros X X' St. destruct St as [X t' nw Hs _|X e s2' _ _]; cbn; [|lia].
    destruct Hs; cbn; rewrite ?length_app; lia. }
  destruct (reachp_pos _ (j3init t0) _ (fun X => length (t_log (j_h3 X))) eq_refl M S n ps P) as (L & N & _). auto.
Qed.

(** ** SD87 *)
Lemma run_app {St} (step : St -> H2Wire.frame * bool -> option St) st l1 l2 :
  run step st (l1 ++ l2) = match run step st l1 with Some st' => run step st' l2 | None => None end.
Proof.
  revert st. induction l1 as [|a l1 IH]; intros st; [reflexivity|]. cbn. destruct (step st a); [apply IH|reflexivity].
Qed.

Theorem h2_data_covered hp fr n I k f :
  inp (in0 hp) (ngx_step hp) snd fr n = Some I -> k < n -> nth_error fr k = Some (f, true) ->
  H2Wire.f_type f = H2Wire.FT_DATA -> RFoot (in0 hp) (ngx_step hp) snd fr n (H2Wire.f_sid f) (SDGenericH2.HFrame k).
Proof.
  intros Ei Lk Ef Ty. cbn. split; [exact Lk|].
  unfold inp in Ei. destruct (run (ngx_step hp) (in0 hp) (firstn n fr)) as [stn|] eqn:En; [|discriminate Ei].
  assert (Pre : firstn n fr = firstn (S k) fr ++ skipn (S k) (firstn n fr)).
  { rewrite <- (firstn_skipn (S k) (firstn n fr)) at 1. rewrite firstn_firstn. f_equal. f_equal. lia. }
  rewrite Pre, run_app in En. rewrite (firstn_snoc _ _ _ Ef), (run_snoc _ (ngx_step hp)) in En.
  destruct (run (ngx_step hp) (in0 hp) (firstn k fr)) as [st0|] eqn:E0; [|discriminate En].
  destruct (ngx_step hp st0 (f, true)) as [st1|] eqn:E1; [|discriminate En].
  exists (snd st0), (snd st1). unfold inp. rewrite E0. split; [reflexivity|].
  rewrite (firstn_snoc _ _ _ Ef), (run_snoc _ (ngx_step hp)), E0, E1. split; [reflexivity|].
  destruct st0 as [hst I0]. unfold ngx_step, in_frame, in_frame0 in E1. cbn in E1. rewrite Ty in E1. cbn in E1.
  destruct (H2Wire.strip_pad false (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_PADDED) (H2Wire.f_payload f)) as [d|];
    [|discriminate E1].
  injection E1 as <-. cbn. unfold upd_in. rewrite Nat.eqb_refl. intros E.
  apply (f_equal (fun y => length (i_data y))) in E. cbn in E. rewrite length_app in E. cbn in E. lia.
Qed.

(** ** SD82 *)
Definition sids3n (evs : list chunk) : list nat :=
  nodup Nat.eq_dec (map fst (filter (fun c => negb (Nat.eqb (length (snd c)) 0)) evs)).

Definition h3_wn (evs : list chunk) : list (wmsg qu) := map (fun s => WM s (QStream s) (WFoot3 evs s)) (sids3n evs).

Theorem h3_w_not_nonempty : ~ NonEmptyW (h3_w [(0, [])]).
Proof.
  intros H. destruct (H (WM 0 (QStream 0) (WFoot3 [(0, [])] 0)) (or_introl eq_refl)) as ([|k o] & F); [destruct F|].
  destruct F as (d & E & L). destruct k as [|[]]; cbn in E; try discriminate E. injection E as <-. cbn in L. lia.
Qed.

Lemma in_h3_wn evs w : In w (h3_wn evs) -> exists s, In s (sids3n evs) /\ w = WM s (QStream s) (WFoot3 evs s).
Proof. unfold h3_wn. intros H. apply in_map_iff in H as (s & <- & I). eauto. Qed.

Theorem h3_wn_wf evs : NonEmptyW (h3_wn evs) /\ DisjointW (h3_wn evs).
Proof.
  split.
  - intros w Hw. apply in_h3_wn in Hw as (s & I & ->). unfold sids3n in I. apply nodup_In, in_map_iff in I as ([s0 d] & Es & If).
    cbn in Es. subst s0. apply filter_In in If as [If Ne]. cbn in Ne. apply In_nth_error in If as (k & Ek).
    destruct d as [|b d]; [discriminate Ne|]. exists (QUnit k 0). exists (b :: d). split; [exact Ek|cbn; lia].
  - intros w w' u Hw Hw' F F'. apply in_h3_wn in Hw as (s & _ & ->). apply in_h3_wn in Hw' as (s' & _ & ->).
    destruct u as [|k o]; [destruct F|]. destruct F as (d & E & _). destruct F' as (d' & E' & _). congruence.
Qed.

Theorem si_wn evs M : StructIntegrity (h3_w evs) M -> NonEmptyR M -> StructIntegrity (h3_wn evs) M.
Proof.
  intros H Ne m Hm. destruct (H m Hm) as (w & Iw & E & F). apply in_h3_w in Iw as (s & _ & ->).
  destruct (Ne m Hm) as (u & Hu). pose proof (F u Hu) as Fu. destruct u as [|k o]; [destruct Fu|].
  destruct Fu as (d & Ed & Lo).
  exists (WM s (QStream s) (WFoot3 evs s)). split; [|split; [exact E|exact F]].
  unfold h3_wn. apply in_map_iff. exists s. split; [reflexivity|]. unfold sids3n. apply nodup_In, in_map_iff.
  exists (s, d). split; [reflexivity|]. apply filter_In. split; [exact (nth_error_In _ _ Ed)|].
  cbn. destruct (Nat.eqb_spec (length d) 0); [lia|reflexivity].
Qed.

Section H3Obs.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).

  Abbreviation J3T_ := (J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0).

  Lemma h3_tags_nonempty S evs ks rt lt : J3T_ S evs ks rt lt ->
    forall c, In c (combine (t_cm (j_h3 S)) lt) -> snd c <> [].
  Proof.
    intros K. destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K) as (_ & _ & _ & _ & Lg).
    pose proof (proj2 (j3t_iff _ _ _ _ _ _ _ _ _ _ _ _ _ S) (ex_intro _ evs (ex_intro _ ks (ex_intro _ rt (ex_intro _ lt K))))) as HR.
    destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S HR) as (Hf & _). unfold H3XFs in Hf.
    destruct (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as [Hm Fl].
    intros [s tg] Ic. apply In_nth_error in Ic as (i & Ei). apply nth_error_combine in Ei as [Es Et].
    rewrite <- Hm, nth_error_map in Es. destruct (nth_error (t_log (j_h3 S)) i) as [[[s0 c] x]|] eqn:El; [|discriminate Es].
    destruct (Lg i s0 c x El) as (tg' & k & Et' & _ & _ & Eb & _). rewrite Et in Et'. injection Et' as <-.
    destruct (forall2_nth_l' _ _ _ i _ Fl El) as (w & Fw). unfold ent_fwd in Fw. cbn in Fw.
    destruct Fw as (mm & hs & chunked & Ef & _). cbn. intros ->. cbn in Eb. subst x. exact (h3_front_nil _ _ Ef).
  Qed.

  Theorem h3_carrier_wf S evs ks rt lt : J3T_ S evs ks rt lt ->
    CarrierWF (h3_wn evs) (h3_r (combine (t_cm (j_h3 S)) lt)) /\
    StructIntegrity (h3_wn evs) (h3_r (combine (t_cm (j_h3 S)) lt)).
  Proof.
    intros K. assert (Ne : NonEmptyR (h3_r (combine (t_cm (j_h3 S)) lt))).
    { intros m Hm. unfold h3_r in Hm. apply in_map_iff in Hm as ([s tg] & <- & Ic).
      pose proof (h3_tags_nonempty S evs ks rt lt K _ Ic) as N. cbn in N |- *.
      destruct tg as [|[k o] tg]; [contradiction|]. exists (QUnit k o). left. reflexivity. }
    destruct (h3_wn_wf evs) as [Nw Dw].
    split; [split; [exact Nw|split; [exact Dw|exact Ne]]|].
    apply si_wn; [exact (h3_chain_si _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K)|exact Ne].
  Qed.

  (** ** SD88 *)
  Definition alltags (evs : list chunk) (s : nat) : list (nat * nat) :=
    flat_map (fun p => if Nat.eqb (fst (snd p)) s then tags (fst p) (snd (snd p)) else []) (combine (seq 0 (length evs)) evs).

  Lemma combine_app' {A B} (l1 l2 : list A) (m1 m2 : list B) : length l1 = length m1 ->
    combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
  Proof.
    revert m1. induction l1 as [|a l1 IH]; intros [|b m1] E; cbn in *; try discriminate; [reflexivity|].
    rewrite IH by lia. reflexivity.
  Qed.

  Lemma alltags_snoc evs sid d s :
    alltags (evs ++ [(sid, d)]) s = alltags evs s ++ (if Nat.eqb sid s then tags (length evs) d else []).
  Proof.
    unfold alltags. rewrite length_app, seq_app. cbn [length]. rewrite combine_app' by (rewrite length_seq; reflexivity).
    rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma alltags_lt evs s u : In u (alltags evs s) -> fst u < length evs /\ Labelled evs s u.
  Proof.
    unfold alltags. intros H. apply in_flat_map in H as ([k [s' d]] & Ic & Hu). cbn in Hu.
    destruct (Nat.eqb_spec s' s) as [->|]; [|destruct Hu].
    unfold tags in Hu. apply in_map_iff in Hu as (o & <- & Io). apply in_seq in Io.
    apply In_nth_error in Ic as (i & Ei). pose proof Ei as Ei'. apply nth_error_combine in Ei as [Es Ee].
    rewrite nth_error_seq in Es. destruct (Nat.ltb_spec i (length evs)) as [Li|]; [|discriminate Es].
    injection Es as <-. cbn. split; [lia|]. exists d. cbn. split; [exact Ee|lia].
  Qed.

  Lemma alltags_nodup evs s : NoDup (alltags evs s).
  Proof.
    induction evs as [|[sid d] evs IH] using rev_ind; [constructor|]. rewrite alltags_snoc. apply NoDup_app; [exact IH| |].
    - destruct (Nat.eqb sid s); [|constructor]. unfold tags. apply (NoDup_map_inv snd). rewrite map_map. cbn. rewrite map_id. apply seq_NoDup.
    - intros u Hu Hu'. destruct (Nat.eqb sid s); [|destruct Hu'].
      unfold tags in Hu'. apply in_map_iff in Hu' as (o & <- & _). destruct (alltags_lt _ _ _ Hu) as [L _]. simpl in L. exact (Nat.lt_irrefl _ L).
  Qed.

  Theorem j3t_alltags S evs ks rt lt : J3T_ S evs ks rt lt ->
    (forall s, rt s = alltags evs s) /\ length lt = length (t_log (j_h3 S)) /\ length ks = length (t_log (j_h3 S)) /\
    forall i s c x, nth_error (t_log (j_h3 S)) i = Some (s, c, x) ->
      exists tg k, nth_error lt i = Some tg /\ nth_error ks i = Some k /\ k <= length evs /\ tg = alltags (firstn k evs) s.
  Proof.
    induction 1 as [|S t' nw ev evs ks rt lt K IH L Fc|S e s2' evs ks rt lt K IH Be S2].
    - split; [intros s; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros [|i] s c x E; discriminate E.
    - destruct IH as (Ea & Ll & Lk & Lg). cbn [j_h3] in *.
      destruct L as [t sid d fin H1 H2 H3|t t' nw Hs Er].
      + cbn [t_log ev_list rt_step]. rewrite Nat.sub_diag, skipn_all. cbn [map repeat]. rewrite !app_nil_r.
        split; [|split; [exact Ll|split; [exact Lk|]]].
        * intros s. rewrite alltags_snoc, <- Ea. unfold rupd. destruct (Nat.eqb_spec s sid) as [->|Ne];
            [rewrite Nat.eqb_refl; reflexivity|].
          destruct (Nat.eqb_spec sid s); [congruence|]. rewrite app_nil_r. reflexivity.
        * intros i s c x E. destruct (Lg i s c x E) as (tg & k & Et & Ek & Lk' & ->).
          exists (alltags (firstn k evs) s), k. split; [exact Et|]. split; [exact Ek|]. split; [rewrite length_app; lia|].
          rewrite firstn_app, (proj2 (Nat.sub_0_le k (length evs)) Lk'), firstn_O, app_nil_r. reflexivity.
      + cbn [ev_list rt_step]. rewrite app_nil_r.
        inversion Hs as [t1 sid d fin _ _ _ | t1 sid _ _ | t1 e' c' _ | t1 sid w Io Nc Ok Fw]; subst t' t1; cbn [t_log t_rb] in *.
        all: try (rewrite Nat.sub_diag, skipn_all; cbn [map repeat]; rewrite !app_nil_r;
                  split; [exact Ea|]; split; [exact Ll|]; split; [exact Lk|exact Lg]).
        assert (Sk : skipn (length (t_log t)) (t_log t ++ [(sid, t_c t, t_rb t sid)]) = [(sid, t_c t, t_rb t sid)])
          by (rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
        assert (Dl : length (t_log t ++ [(sid, t_c t, t_rb t sid)]) - length (t_log t) = 1) by (rewrite length_app; cbn; lia).
        rewrite Sk, Dl. cbn [map repeat].
        split; [exact Ea|]. split; [rewrite !length_app, Ll; reflexivity|]. split; [rewrite !length_app, Lk; reflexivity|].
        intros i s c x E. destruct (Nat.lt_ge_cases i (length (t_log t))) as [Li|Li].
        * rewrite nth_error_app1 in E by exact Li. destruct (Lg i s c x E) as (tg & k & Et & Ek & Rest).
          exists tg, k. split; [rewrite nth_error_app1 by lia; exact Et|]. split; [rewrite nth_error_app1 by lia; exact Ek|]. exact Rest.
        * rewrite nth_error_app2 in E by exact Li.
          destruct (i - length (t_log t)) as [|n] eqn:Ei; [|destruct n; discriminate E]. cbn in E. injection E as <- <- <-.
          exists (rt sid), (length evs). split; [rewrite nth_error_app2 by lia; rewrite Ll, Ei; reflexivity|].
          split; [rewrite nth_error_app2 by lia; rewrite Lk, Ei; reflexivity|]. split; [lia|].
          rewrite firstn_all. apply Ea.
    - cbn [j_h3]. exact IH.
  Qed.

  Theorem h3_obs_adequate S evs ks rt lt : J3T_ S evs ks rt lt ->
    forall i s c x, nth_error (t_log (j_h3 S)) i = Some (s, c, x) ->
      exists tg k, nth_error lt i = Some tg /\ nth_error ks i = Some k /\
        ObsAdequate _ _ (ubyte evs) tg x (alltags (firstn k evs) s).
  Proof.
    intros K i s c x E. destruct (j3t_alltags S evs ks rt lt K) as (_ & _ & _ & Lg).
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K) as (_ & _ & _ & _ & Lg').
    destruct (Lg i s c x E) as (tg & k & Et & Ek & _ & Ea). destruct (Lg' i s c x E) as (tg' & k' & Et' & _ & _ & Eb & _).
    rewrite Et in Et'. injection Et' as <-.
    exists tg, k. split; [exact Et|]. split; [exact Ek|]. split; [exact Eb|]. split; [exact Ea|apply alltags_nodup].
  Qed.
End H3Obs.
