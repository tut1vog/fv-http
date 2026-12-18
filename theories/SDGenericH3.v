(** * SD74-SD79: HTTP/3 as an instance of [SDGeneric.StructIntegrity]

    SD74 carrier.  In [H3Chain] the client's request stream arrives as
    STREAM chunks [(sid, d)] (an [H3S] [SFrame] step), which nginx
    appends to that stream's receive buffer [t_rb]; a commit logs the
    stream id, the QPACK state and the whole buffer, which nginx then
    parses ([H3Wire.h3_front]).  Units [qu]: a logical stream anchor
    [QStream s] and [QUnit k o], the o-th byte of the k-th chunk of the
    run.  Identities: connection (one per run), QUIC stream ([sid]),
    chunk (its index), position (byte [o] of chunk [k]), request event
    (one request per client-initiated bidirectional stream, [w_id] =
    [sid]).

    SD75-SD76 projections and commit times, from a ghost-instrumented
    execution [J3T] ([j3t_iff]: it constrains nothing):
    - writer ([h3_w]): the bytes of the chunks the client labelled [s];
    - reader ([h3_r]): a provenance tag list [rt s] kept beside nginx's
      buffer and updated at the same step as [t_rb] (the buffer update
      [upd (t_rb t) sid _] of [SFrame]); at a commit the tags of the
      committed stream are logged ([lt]), with the number of chunks read
      so far ([ks]).
    [j3t_inv] (projection adequacy): the bytes the tags name are exactly
    nginx's buffer ([map (ubyte evs) (rt s) = t_rb s]), so a commit's
    tags name exactly the bytes it parsed, in order, all from chunks
    labelled with its stream and read before the commit.  Unlike the
    HTTP/2 instance this is message provenance, not a state-change
    footprint.

    SD78 [h3_chain_si]: every ghost-instrumented reachable state
    satisfies [StructIntegrity] with the commits [combine t_cm lt].

    SD79 [h3_reach_witness]: [H3Run]'s concrete run (stream 4 committed
    before stream 0) is an execution-level witness with two commits;
    [h3_misroute_violates]: a reader-level witness that a commit whose
    bytes come from two streams violates integrity. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  DownOrder NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain H3Run SDGeneric SDGenericWF.
From FvHttp Require H2Msg H3Wire H3Msg QpackH3 Qpack ReqFwdSp.
Import ListNotations.

Inductive qu := QStream (s : nat) | QUnit (k o : nat).

Definition chunk := (nat * bytes)%type.

Definition WFoot3 (evs : list chunk) (s : nat) (u : qu) : Prop :=
  match u with QUnit k o => exists d, nth_error evs k = Some (s, d) /\ o < length d | QStream _ => False end.

Definition sids3 (evs : list chunk) : list nat := nodup Nat.eq_dec (map fst evs).

Definition h3_w (evs : list chunk) : list (wmsg qu) := map (fun s => WM s (QStream s) (WFoot3 evs s)) (sids3 evs).

Definition h3_r (cms : list (nat * list (nat * nat))) : list (rmsg qu) :=
  map (fun c => RM (QStream (fst c)) (fun u => match u with QUnit k o => In (k, o) (snd c) | QStream _ => False end)) cms.

Definition ubyte (evs : list chunk) (u : nat * nat) : byte := nth (snd u) (snd (nth (fst u) evs (0, []))) Byte.x00.

Definition tags (k : nat) (d : bytes) : list (nat * nat) := map (fun o => (k, o)) (seq 0 (length d)).

Definition rupd (rt : nat -> list (nat * nat)) (sid : nat) (v : list (nat * nat)) : nat -> list (nat * nat) :=
  fun s => if Nat.eqb s sid then v else rt s.

Lemma in_h3_w evs w : In w (h3_w evs) -> exists s, In s (sids3 evs) /\ w = WM s (QStream s) (WFoot3 evs s).
Proof. unfold h3_w. intros H. apply in_map_iff in H as (s & <- & I). eauto. Qed.

Theorem h3_w_ids evs : DisjointW (h3_w evs) /\ UniqueEventId (h3_w evs) /\ UniqueAnchor (h3_w evs) /\ UniqueOccurrence (h3_w evs).
Proof.
  split; [|split; [|split]].
  - intros w w' u Hw Hw' F F'. apply in_h3_w in Hw as (s & _ & ->). apply in_h3_w in Hw' as (s' & _ & ->).
    destruct u as [|k o]; [destruct F|]. destruct F as (d & E & _). destruct F' as (d' & E' & _). congruence.
  - intros w w' Hw Hw' E. apply in_h3_w in Hw as (s & _ & ->). apply in_h3_w in Hw' as (s' & _ & ->). cbn in E. subst. reflexivity.
  - intros w w' Hw Hw' E. apply in_h3_w in Hw as (s & _ & ->). apply in_h3_w in Hw' as (s' & _ & ->).
    cbn in E. injection E as ->. reflexivity.
  - apply (NoDup_map_inv (w_id qu)). unfold h3_w. rewrite map_map. cbn. rewrite map_id. apply NoDup_nodup.
Qed.

Lemma map_nth_seq (d : bytes) : map (fun o => nth o d Byte.x00) (seq 0 (length d)) = d.
Proof.
  induction d as [|a d IH]; [reflexivity|]. cbn [length seq map]. rewrite <- seq_shift, map_map. cbn. f_equal. exact IH.
Qed.

Lemma ubyte_tags evs sid d : map (ubyte (evs ++ [(sid, d)])) (tags (length evs) d) = d.
Proof.
  unfold tags, ubyte. rewrite map_map. cbn.
  rewrite app_nth2 by lia. rewrite Nat.sub_diag. cbn. apply map_nth_seq.
Qed.

Lemma ubyte_ext evs e l : (forall u, In u l -> fst u < length evs) -> map (ubyte (evs ++ e)) l = map (ubyte evs) l.
Proof. intros H. apply map_ext_in. intros u Hu. unfold ubyte. rewrite app_nth1 by exact (H u Hu). reflexivity. Qed.

Lemma h3_front_nil reject m : H3Wire.h3_front reject true [] <> H3Wire.NOk m.
Proof. vm_compute. discriminate. Qed.

Section H3Inst.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).

  Abbreviation H3S_ := (H3S lim early reject mp qpf sget promised hostv buffering part).

  (** [H3S] with the chunk it reads, if any. *)
  Inductive H3SL : h3st -> option chunk -> h3st -> list qwrite -> Prop :=
  | LFrame t sid (d : bytes) (fin : bool) : sid mod 4 = 0 -> sid / 4 < lim -> ~ In sid (t_sk t) ->
      H3SL t (Some (sid, d))
        (H3St (Nat.max (t_n t) (S (sid / 4))) (t_sk t ++ (if fin then [sid] else [])) (t_dr t) (t_cm t) (t_c t)
              (upd (t_rb t) sid (t_rb t sid ++ d)) (t_log t) (t_ws t)) []
  | LOther t t' nw : H3S_ t t' nw -> t_rb t' = t_rb t -> H3SL t None t' nw.

  Lemma h3sl_h3s t ev t' nw : H3SL t ev t' nw -> H3S_ t t' nw.
  Proof. destruct 1; [eapply SFrame; eassumption|assumption]. Qed.

  Lemma h3s_h3sl t t' nw : H3S_ t t' nw -> exists ev, H3SL t ev t' nw.
  Proof.
    destruct 1.
    - eexists. eapply LFrame; eassumption.
    - eexists. eapply LOther; [eapply SAll; eassumption|reflexivity].
    - eexists. eapply LOther; [eapply SQpack; eassumption|reflexivity].
    - eexists. eapply LOther; [eapply SCommit; eassumption|reflexivity].
  Qed.

  Definition ev_list (ev : option chunk) : list chunk := match ev with Some c => [c] | None => [] end.

  Definition rt_step (rt : nat -> list (nat * nat)) (n : nat) (ev : option chunk) : nat -> list (nat * nat) :=
    match ev with Some (sid, d) => rupd rt sid (rt sid ++ tags n d) | None => rt end.

  Inductive J3T : j3 -> list chunk -> list nat -> (nat -> list (nat * nat)) -> list (list (nat * nat)) -> Prop :=
  | T0 : J3T (j3init t0) [] [] (fun _ => []) []
  | TF S t' nw ev evs ks rt lt : J3T S evs ks rt lt -> H3SL (j_h3 S) ev t' nw -> s_fclosed _ _ _ (j_s2 S) = false ->
      J3T (J3 t' (write_all (j_s2 S) nw)) (evs ++ ev_list ev)
        (ks ++ repeat (length (evs ++ ev_list ev)) (length (t_log t') - length (t_log (j_h3 S))))
        (rt_step rt (length evs) ev)
        (lt ++ map (fun e => rt (fst (fst e))) (skipn (length (t_log (j_h3 S))) (t_log t')))
  | TB S e s2' evs ks rt lt : J3T S evs ks rt lt -> back_ev e ->
      CompTrace.Step byte qwrite request wb qw_ok_ws_rt mr2 (j_s2 S) e s2' -> J3T (J3 (j_h3 S) s2') evs ks rt lt.

  Abbreviation Reach3 := (J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0).

  Theorem j3t_iff S : Reach3 S <-> exists evs ks rt lt, J3T S evs ks rt lt.
  Proof.
    split.
    - induction 1 as [|S S' _ (evs & ks & rt & lt & K) St]; [do 4 eexists; constructor|].
      destruct St as [S t' nw Hs Fc|S e s2' Be S2].
      + destruct (h3s_h3sl _ _ _ Hs) as (ev & L). do 4 eexists. eapply TF; eassumption.
      + do 4 eexists. eapply TB; eassumption.
    - intros (evs & ks & rt & lt & K). induction K as [|S t' nw ev evs ks rt lt K IH L Fc|S e s2' evs ks rt lt K IH Be S2].
      + constructor.
      + eapply J3RS; [exact IH|]. eapply J3Front; [exact (h3sl_h3s _ _ _ _ L)|exact Fc].
      + eapply J3RS; [exact IH|]. eapply J3Back; eassumption.
  Qed.

  Definition Labelled (evs : list chunk) (s : nat) (u : nat * nat) : Prop :=
    exists d, nth_error evs (fst u) = Some (s, d) /\ snd u < length d.

  Lemma labelled_lt evs s u : Labelled evs s u -> fst u < length evs.
  Proof. intros (d & E & _). apply nth_error_Some. congruence. Qed.

  Lemma labelled_ext evs e s u : Labelled evs s u -> Labelled (evs ++ e) s u.
  Proof. intros (d & E & L). exists d. split; [|exact L]. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.

  Theorem j3t_inv S evs ks rt lt : J3T S evs ks rt lt ->
    (forall s, map (ubyte evs) (rt s) = t_rb (j_h3 S) s) /\
    (forall s u, In u (rt s) -> Labelled evs s u) /\
    length lt = length (t_log (j_h3 S)) /\ length ks = length (t_log (j_h3 S)) /\
    forall i s c x, nth_error (t_log (j_h3 S)) i = Some (s, c, x) ->
      exists tg k, nth_error lt i = Some tg /\ nth_error ks i = Some k /\ k <= length evs /\
        map (ubyte evs) tg = x /\ forall u, In u tg -> fst u < k /\ Labelled evs s u.
  Proof.
    induction 1 as [|S t' nw ev evs ks rt lt K IH L Fc|S e s2' evs ks rt lt K IH Be S2].
    - split; [intros s; reflexivity|]. split; [intros s u []|]. split; [reflexivity|]. split; [reflexivity|].
      intros [|i] s c x E; discriminate E.
    - destruct IH as (Lb & Lab & Ll & Lk & Lg). cbn [j_h3] in *.
      assert (Ext : forall l, (forall u, In u l -> fst u < length evs) -> map (ubyte (evs ++ ev_list ev)) l = map (ubyte evs) l)
        by (intros l H; apply ubyte_ext, H).
      destruct L as [t sid d fin H1 H2 H3|t t' nw Hs Er].
      + (* a chunk: the buffer and the tags of [sid] grow; no commit *)
        cbn [t_rb t_log ev_list rt_step]. rewrite Nat.sub_diag, skipn_all. cbn [map repeat]. rewrite !app_nil_r.
        split; [|split; [|split; [exact Ll|split; [exact Lk|]]]].
        * intros s. unfold rupd, upd. destruct (Nat.eqb_spec s sid) as [->|Ne].
          -- rewrite map_app, Ext by (intros u Hu; exact (labelled_lt _ _ _ (Lab sid u Hu))). rewrite Lb, ubyte_tags. reflexivity.
          -- rewrite Ext by (intros u Hu; exact (labelled_lt _ _ _ (Lab s u Hu))). apply Lb.
        * intros s u. unfold rupd. destruct (Nat.eqb_spec s sid) as [->|Ne].
          -- intros Hu. apply in_app_or in Hu as [Hu|Hu]; [apply labelled_ext, Lab, Hu|].
             unfold tags in Hu. apply in_map_iff in Hu as (o & <- & Io). apply in_seq in Io.
             exists d. cbn. split; [rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity|lia].
          -- intros Hu. apply labelled_ext, Lab, Hu.
        * intros i s c x E. destruct (Lg i s c x E) as (tg & k & Et & Ek & Lk' & Eb & Ht).
          exists tg, k. split; [exact Et|]. split; [exact Ek|]. split; [rewrite length_app; lia|].
          split; [rewrite Ext by (intros u Hu; destruct (Ht u Hu) as [Lu _]; lia); exact Eb|].
          intros u Hu. destruct (Ht u Hu) as [Lu Lu']. split; [exact Lu|apply labelled_ext, Lu'].
      + cbn [ev_list rt_step]. rewrite app_nil_r. rewrite Er.
        inversion Hs as [t1 sid d fin _ _ _ | t1 sid _ _ | t1 e' c' _ | t1 sid w Io Nc Ok Fw]; subst t' t1; cbn [t_log t_rb] in *.
        all: try (rewrite Nat.sub_diag, skipn_all; cbn [map repeat]; rewrite !app_nil_r;
                  split; [exact Lb|]; split; [exact Lab|]; split; [exact Ll|]; split; [exact Lk|exact Lg]).
        (* a commit *)
        assert (Sk : skipn (length (t_log t)) (t_log t ++ [(sid, t_c t, t_rb t sid)]) = [(sid, t_c t, t_rb t sid)])
          by (rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
        assert (Dl : length (t_log t ++ [(sid, t_c t, t_rb t sid)]) - length (t_log t) = 1) by (rewrite length_app; cbn; lia).
        rewrite Sk, Dl. cbn [map repeat].
        split; [exact Lb|]. split; [exact Lab|].
        split; [rewrite !length_app, Ll; reflexivity|]. split; [rewrite !length_app, Lk; reflexivity|].
        intros i s c x E. destruct (Nat.lt_ge_cases i (length (t_log t))) as [Li|Li].
        * rewrite nth_error_app1 in E by exact Li. destruct (Lg i s c x E) as (tg & k & Et & Ek & Rest).
          exists tg, k. split; [rewrite nth_error_app1 by lia; exact Et|]. split; [rewrite nth_error_app1 by lia; exact Ek|]. exact Rest.
        * rewrite nth_error_app2 in E by exact Li.
          destruct (i - length (t_log t)) as [|n] eqn:Ei; [|destruct n; discriminate E]. cbn in E. injection E as <- <- <-.
          exists (rt sid), (length evs). split; [rewrite nth_error_app2 by lia; rewrite Ll, Ei; reflexivity|].
          split; [rewrite nth_error_app2 by lia; rewrite Lk, Ei; reflexivity|]. split; [lia|].
          split; [apply Lb|]. intros u Hu. split; [exact (labelled_lt _ _ _ (Lab sid u Hu))|exact (Lab sid u Hu)].
    - cbn [j_h3]. exact IH.
  Qed.

  Lemma nth_error_combine {A B} (l1 : list A) (l2 : list B) i a b :
    nth_error (combine l1 l2) i = Some (a, b) -> nth_error l1 i = Some a /\ nth_error l2 i = Some b.
  Proof.
    revert l2 i. induction l1 as [|x l1 IH]; intros [|y l2] [|i] E; cbn in *; try discriminate.
    - injection E as -> ->. auto.
    - exact (IH l2 i E).
  Qed.

  Lemma forall2_nth_l' {A B} (P : A -> B -> Prop) l1 l2 i a : Forall2 P l1 l2 -> nth_error l1 i = Some a ->
    exists b, P a b.
  Proof.
    intros F. revert i. induction F as [|x y l1 l2 Pxy _ IH]; intros [|i] E; cbn in E; try discriminate.
    - injection E as <-. eauto.
    - exact (IH i E).
  Qed.

  (** SD78 *)
  Theorem h3_chain_si S evs ks rt lt : J3T S evs ks rt lt ->
    StructIntegrity (h3_w evs) (h3_r (combine (t_cm (j_h3 S)) lt)).
  Proof.
    intros K. destruct (j3t_inv S evs ks rt lt K) as (_ & _ & _ & _ & Lg).
    pose proof (proj2 (j3t_iff S) (ex_intro _ evs (ex_intro _ ks (ex_intro _ rt (ex_intro _ lt K))))) as HR.
    destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S HR) as (Hf & _). unfold H3XFs in Hf.
    destruct (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as [Hm Fl].
    intros m Hm'. unfold h3_r in Hm'. apply in_map_iff in Hm' as ([s tg] & <- & Ic). cbn.
    apply In_nth_error in Ic as (i & Ei). apply nth_error_combine in Ei as [Es Et].
    rewrite <- Hm, nth_error_map in Es. destruct (nth_error (t_log (j_h3 S)) i) as [[[s0 c] x]|] eqn:El; [|discriminate Es].
    injection Es as Es. unfold ent_sid in Es. cbn in Es. subst s0.
    destruct (Lg i s c x El) as (tg' & k & Et' & _ & _ & Eb & Ht). rewrite Et in Et'. injection Et' as <-.
    destruct (forall2_nth_l' _ _ _ i _ Fl El) as (w & Fw). unfold ent_fwd in Fw. cbn in Fw.
    destruct Fw as (mm & hs & chunked & Ef & _).
    destruct tg as [|u0 tg0]; [cbn in Eb; subst x; exact (False_ind _ (h3_front_nil _ _ Ef))|].
    destruct (Ht u0 (or_introl eq_refl)) as [_ (d0 & E0 & _)].
    exists (WM s (QStream s) (WFoot3 evs s)). split.
    - unfold h3_w. apply in_map_iff. exists s. split; [reflexivity|]. unfold sids3. apply nodup_In, in_map_iff.
      exists (s, d0). split; [reflexivity|exact (nth_error_In _ _ E0)].
    - split; [reflexivity|]. intros [|k' o] Hu; [destruct Hu|]. destruct (Ht (k', o) Hu) as [_ Lb]. exact Lb.
  Qed.
End H3Inst.

(** SD79: an execution-level witness, [H3Run]'s run. *)
Theorem h3_reach_witness :
  exists S evs ks rt lt,
    J3T 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp (spec_full_mr strict)
      QpackH3.ex_t0 S evs ks rt lt /\
    t_cm (j_h3 S) = [4; 0] /\ length lt = 2 /\ StructIntegrity (h3_w evs) (h3_r (combine (t_cm (j_h3 S)) lt)).
Proof.
  destruct chain_h3_witness as (S & H & O & _). unfold j3observe in O. injection O as _ _ Ecm _ _ _.
  apply j3t_iff in H as (evs & ks & rt & lt & K). exists S, evs, ks, rt, lt. split; [exact K|]. split; [exact Ecm|].
  split; [|exact (h3_chain_si _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K)].
  destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ S evs ks rt lt K) as (_ & _ & Ll & _).
  pose proof (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S (proj2 (j3t_iff _ _ _ _ _ _ _ _ _ _ _ _ _ S) (ex_intro _ evs (ex_intro _ ks (ex_intro _ rt (ex_intro _ lt K)))))) as (Hf & _).
  unfold H3XFs in Hf. destruct (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as [Hm _].
  rewrite Ll, <- (length_map ent_sid), Hm, Ecm. reflexivity.
Qed.

(** SD79: a reader-level witness: a commit of stream 0 whose bytes come
    from a chunk of stream 4. *)
Theorem h3_misroute_violates :
  ~ StructIntegrity (h3_w [(0, [Byte.x61]); (4, [Byte.x62])]) (h3_r [(0, [(0, 0); (1, 0)])]).
Proof.
  intros H. destruct (H _ (or_introl eq_refl)) as (w & Iw & E & F). apply in_h3_w in Iw as (s & _ & ->).
  cbn in E. injection E as <-. destruct (F (QUnit 1 0) (or_intror (or_introl eq_refl))) as (d & Ed & _).
  discriminate Ed.
Qed.
