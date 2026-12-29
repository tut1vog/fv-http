(** * QA-II-A, QA18 (file QAKeep): what holds whatever the rule for
      reading requests is

    Every theorem here is of [QARead.Run r c d] with [r] any rule at all,
    so none can come from how a server divides the requests.  These are
    the facts of the connection that a difference in reading leaves:

    - the octets: [state_outs], [state_ins] (what was written, and what
      came in, are the events'), [ins_begin] (what came in is the
      beginning of what was written), [octet_origin] (every octet that
      came in was brought by one event, written before that by one event,
      and is of one message, generated before it was written);
      [over_there] (what an end goes over had come in);
    - what each end goes over: [server_chain], [client_chain]: the spans
      follow one another with nothing left out, so that no octet is in
      two of them ([span_once]);
    - who is who: [begun_num], [takes_num] (a request and an entry are
      known by their numbers), [gens_place], [gens_key], [gens_alone]
      (a response by its group and its place in it), [mades_lie] (the
      messages of one way lie one after another);
    - what came first: [answer_after], [early_after] (a response is given
      to an entry that was made, or to a request whose header section was
      read);
    - the rules of what was not replaced: [run_client] (the client is one
      of HF's, so all of [HFClientConn] holds as it is), [other_step] and
      [one_final] (one final response at most to an exchange).

    That the two ends agree on where a request ends is not among them, and
    [QADiffer] has the executions in which they do not. *)
From Stdlib Require Import List Bool Arith Lia FinFun.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops QAFinal QARead.
Import ListNotations.
Set Default Goal Selector "!".
Section Any.
Variables (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation run := (Run r c d).

(** ** Steps and runs *)
Lemma run_last t e b : run (t ++ [e]) b -> exists b0, run t b0 /\ Step r c d b0 e b.
Proof. intros R. inversion R as [E|t0 b0 e0 b1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma run_at t1 e t2 b : run (t1 ++ e :: t2) b -> exists b0 b1, run t1 b0 /\ Step r c d b0 e b1.
Proof.
  revert b. induction t2 as [|x t2 IH] using rev_ind; intros b R.
  - destruct (run_last _ _ _ R) as (b0 & R0 & S). eauto.
  - rewrite app_comm_cons, app_assoc in R. destruct (run_last _ _ _ R) as (b0 & R0 & _). exact (IH _ R0).
Qed.
(** The client is HF's client, and so is every step of the server that
    reads no request. *)
Theorem run_client t b : run t b -> KRun c cfresh (fst b).
Proof.
  induction 1 as [|t [k s] e b' _ IH (O & -> & Fa)]; [apply KR_here|]. unfold Asks, xapply in *. cbn [fst snd] in *. destruct (server_ev e) eqn:E.
  - rewrite (kapply_server _ _ E). exact IH.
  - exact (KR_step _ _ _ _ IH (kevent_step _ _ _ _ (proj1 O) Fa)).
Qed.
Theorem other_step b e b' : asks e = false -> Step r c d b e b' -> JStep c d b b'.
Proof. intros A S. exact (xstep_jstep _ _ _ _ _ (proj1 (other_same _ _ _ _ _ _ A) S)). Qed.

(** ** The octets *)
Theorem state_outs w t b : run t b -> s_side w b = outs w t.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & _)]; [destruct w; reflexivity|]. unfold outs in *. rewrite snoc_flat, <- IH. destruct w, e; cbn; rewrite ?app_nil_r; reflexivity. Qed.
Theorem state_ins w t b : run t b -> r_side w b = ins w t.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & _)]; [destruct w; reflexivity|]. unfold ins in *. rewrite snoc_flat, <- IH. destruct w, e; cbn; rewrite ?app_nil_r; reflexivity. Qed.
Lemma both_begin t b : run t b -> Begins (s_all (snd b)) (c_out (fst b)) /\ Begins (c_all (fst b)) (s_out (snd b)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & B) (O & -> & _)]; [split; exists []; reflexivity|]. unfold Asks, xapply in *. cbn [fst snd] in *. destruct (server_ev e) eqn:E; destruct O as (_ & O & _).
  - rewrite (kapply_server _ _ E). split; [exact O|]. destruct e; try discriminate E; cbn [sapply s_out]; try exact B. exact (begins_more _ _ _ B).
  - rewrite (sapply_client _ _ E). split; [|exact O]. destruct e; try discriminate E; cbn [kapply with_mode c_out]; try exact A. exact (begins_more _ _ _ A).
Qed.
Theorem ins_begin w t b : run t b -> Begins (ins w t) (outs w t).
Proof. intros R. rewrite <- (state_outs w _ _ R), <- (state_ins w _ _ R). destruct (both_begin _ _ R). destruct w; assumption. Qed.

(** The messages one after another: read off what each event says of the
    state it is in ([HFXRun.xfacts]); no rule of either end is used. *)
Lemma mades_one w t e : mades w (t ++ [e]) = mades w t ++ made w e.
Proof. unfold mades. apply snoc_flat. Qed.
Theorem mades_lie w t b : run t b -> Tiles 0 (mades w t) /\ texts (mades w t) = outs w t ++ to_go w b.
Proof.
  intros R. rewrite <- (state_outs w _ _ R). induction R as [|t [k s] e b' R (T & X) (_ & -> & Fa)]; [destruct w; split; [exact I|reflexivity|exact I|reflexivity]|].
  rewrite mades_one, tiles_app, texts_app, X. cbn [Nat.add]. unfold xapply. cbn [fst snd] in *.
  assert (An : forall i gs, Answers s i gs -> Tiles (length (s_out s ++ s_left s)) (map IRsp gs) /\ texts (map IRsp gs) = text_of gs /\ s_left s = []).
  { intros i gs (L & -> & E & en & _ & C). rewrite L, app_nil_r. split; [rewrite E; apply tiles_insts|]. split; [|reflexivity]. unfold texts, text_of. rewrite map_map. reflexivity. }
  destruct w; cbn [s_side to_go fst snd] in *; destruct e; cbn [made ev_gens ev_begun map kapply sapply with_mode s_out s_left c_out c_left Tiles];
    try (split; [split; [exact T|exact I]|unfold texts; cbn; apply app_nil_r]); cbn [xfacts fst snd] in Fa.
  - destruct (An _ _ Fa) as (A & B & C). rewrite B, C, app_nil_r. rewrite C, app_nil_r in A. auto.
  - destruct (An _ _ Fa) as (A & B & C). rewrite B, C, app_nil_r. rewrite C, app_nil_r in A. auto.
  - destruct Fa as (L & _ & _ & _ & A & _). rewrite L, app_nil_r. split; [split; [exact T|]; split; [exact A|exact I]|]. unfold texts. cbn. rewrite app_nil_r. reflexivity.
  - destruct Fa as (u & L). rewrite L, skipn_cut by reflexivity. split; [split; [exact T|exact I]|]. unfold texts. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
  - destruct Fa as (_ & A & L & _). rewrite L, app_nil_r. split; [split; [exact T|]; split; [exact A|exact I]|]. unfold texts. cbn. rewrite app_nil_r. reflexivity.
  - destruct Fa as (u & L). rewrite L, skipn_cut by reflexivity. split; [split; [exact T|exact I]|]. unfold texts. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.
(** Every octet that came in: the event that brought it, the write before
    it, the message before that, and there is no other message of it. *)
Theorem octet_origin w t b p v : run t b -> nth_error (ins w t) p = Some v ->
  exists t1 e t2 ta e' tb m, t = t1 ++ e :: t2 /\ Brings w t1 e p /\ t1 = ta ++ e' :: tb /\ Puts w ta e' p /\ Generated w ta m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v /\
    forall m', Generated w t m' -> Of m' p -> m' = m.
Proof.
  intros R N. destruct (octet_event _ _ _ _ N) as (t1 & e & t2 & E & Br & Nv). subst t.
  destruct (run_at _ _ _ _ R) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1. pose proof (ins_begin w _ _ R1) as Bg.
  assert (Q : put w e = []) by (destruct w, e; cbn in Br |- *; try reflexivity; lia).
  assert (N1 : nth_error (ins w (t1 ++ [e])) p = Some v).
  { unfold ins. rewrite snoc_flat, nth_error_app2 by lia. exact Nv. }
  pose proof (begins_nth _ _ _ _ Bg N1) as No. unfold outs in No. rewrite snoc_flat, Q, app_nil_r in No.
  destruct (octet_event _ _ _ _ No) as (ta & e' & tb & E & Pu & Nw). subst t1. destruct (run_at _ _ _ _ R0) as (b2 & b3 & R2 & _). destruct (mades_lie w _ _ R2) as (T & X).
  assert (Mn : made w e' = []) by (destruct w, e'; cbn in Pu |- *; try reflexivity; lia).
  assert (R3 : exists b4, run (ta ++ [e']) b4) by (destruct (run_at _ _ _ _ R0) as (b4 & b5 & R4 & S4); exists b5; exact (Run_step _ _ _ _ _ _ _ R4 S4)). destruct R3 as (b4 & R3).
  destruct (mades_lie w _ _ R3) as (T3 & X3). rewrite mades_one, Mn, app_nil_r in T3, X3. unfold outs in X3. rewrite snoc_flat in X3.
  assert (Lp : p < length (flat_map (put w) ta ++ put w e')) by (rewrite length_app; lia).
  destruct (tile_at _ _ p T3) as (m & Im & O & Nm); [rewrite X3, length_app; lia|].
  exists (ta ++ e' :: tb), e, t2, ta, e', tb, m. split; [reflexivity|]. split; [exact Br|]. split; [reflexivity|]. split; [exact Pu|]. split; [exact Im|]. split; [exact O|]. split.
  - rewrite Nm, X3, Nat.sub_0_r. rewrite (nth_error_app1 _ (to_go w b4) Lp). rewrite nth_error_app2 by lia. exact Nw.
  - intros m' I' O'. destruct (mades_lie w _ _ R) as (T' & _). refine (tile_one _ _ _ _ _ T' I' _ O' O). unfold mades. rewrite <- app_assoc, flat_map_app. apply in_or_app. left. exact Im.
Qed.

(** ** What each end goes over *)
Fixpoint Chain (a : nat) (l : list (nat * nat)) (z : nat) : Prop := match l with [] => a = z | (x, y) :: l' => x = a /\ x <= y /\ Chain y l' z end.
Lemma chain_app a l l' z : Chain a (l ++ l') z <-> exists m, Chain a l m /\ Chain m l' z.
Proof.
  revert a. induction l as [|[x y] l IH]; intros a; cbn [app Chain]; [split; [intros H; exists a; auto|intros (m & -> & H); exact H]|]. rewrite IH. split.
  - intros (A & B & m & C & D). exists m. auto.
  - intros (m & (A & B & C) & D). eauto.
Qed.
Lemma chain_up a l z : Chain a l z -> a <= z /\ forall x y, In (x, y) l -> a <= x /\ x <= y /\ y <= z.
Proof.
  revert a. induction l as [|[x y] l IH]; intros a H; cbn in H; [subst; split; [lia|intros x y []]|]. destruct H as (-> & L & H). destruct (IH _ H) as (A & B). split; [lia|].
  intros x' y' [E|I0]; [injection E as <- <-; lia|]. pose proof (B _ _ I0). lia.
Qed.
Lemma in_kept t b : run t b -> length (s_in (snd b)) <= length (s_all (snd b)) /\ length (c_in (fst b)) <= length (c_all (fst b)).
Proof. induction 1 as [|t [k s] e b' _ (A & B) (_ & -> & _)]; [split; apply Nat.le_refl|]. destruct e; cbn in *; rewrite ?length_app, ?length_skipn; lia. Qed.
Theorem server_chain t b : run t b -> Chain 0 (overs ToServer t) (spos (snd b)).
Proof.
  induction 1 as [|t [k s] e b' R IH (_ & -> & Fa)]; [reflexivity|]. pose proof (proj1 (in_kept _ _ R)) as L. unfold overs in *. rewrite snoc_flat. apply chain_app. exists (spos s). split; [exact IH|].
  destruct e; cbn [over xfacts sapply xapply fst snd Chain] in *; unfold spos in *; cbn [s_all s_in fst snd] in *; rewrite ?length_app, ?length_skipn; try lia; try reflexivity.
Qed.
Theorem client_chain t b : run t b -> Chain 0 (overs ToClient t) (kpos (fst b)).
Proof.
  induction 1 as [|t [k s] e b' R IH (_ & -> & Fa)]; [reflexivity|]. pose proof (proj2 (in_kept _ _ R)) as L. unfold overs in *. rewrite snoc_flat. apply chain_app. exists (kpos k). split; [exact IH|].
  destruct e; cbn [over xfacts kapply with_mode xapply fst snd Chain] in *; unfold kpos in *; cbn [c_all c_in fst snd] in *; rewrite ?length_app, ?length_skipn; try lia; try reflexivity.
Qed.
Definition stands w (b : cconn * sconn) : nat := match w with ToClient => kpos (fst b) | ToServer => spos (snd b) end.
Corollary span_chain w t b : run t b -> Chain 0 (overs w t) (stands w b).
Proof. destruct w; [apply client_chain|apply server_chain]. Qed.
Theorem over_there w t b x y : run t b -> In (x, y) (overs w t) -> x <= y <= length (ins w t).
Proof.
  intros R I0. destruct (chain_up _ _ _ (span_chain w _ _ R)) as (_ & H). pose proof (H _ _ I0) as Z. rewrite <- (state_ins w _ _ R).
  destruct w; cbn [stands r_side] in *; unfold spos, kpos in *; lia.
Qed.
(** Two spans of one end have no octet in common. *)
Theorem span_once w t b i j x y x' y' p : run t b -> nth_error (overs w t) i = Some (x, y) -> nth_error (overs w t) j = Some (x', y') -> x <= p < y -> x' <= p < y' -> i = j.
Proof.
  intros R. pose proof (span_chain w _ _ R) as C. revert C. generalize 0 at 1. generalize (stands w b), (overs w t). clear. intros z l. revert i j.
  induction l as [|[u v] l IH]; intros i j a C N N' H H'; [destruct i; discriminate N|]. destruct C as (-> & L & C). destruct (chain_up _ _ _ C) as (_ & U).
  destruct i as [|i], j as [|j]; cbn [nth_error] in *; [reflexivity|..].
  - injection N as <- <-. pose proof (U _ _ (nth_error_In _ _ N')). lia.
  - injection N' as <- <-. pose proof (U _ _ (nth_error_In _ _ N)). lia.
  - f_equal. exact (IH _ _ _ C N N' H H').
Qed.

(** ** Who is who *)
Theorem begun_num t b : run t b -> map qi_req (begun t) = c_sent (fst b) /\ map qi_num (begun t) = seq 0 (length (begun t)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & B) (_ & -> & Fa)]; [split; reflexivity|]. unfold begun in *. rewrite flat_snoc, !map_app, A, B, length_app. cbn [fst snd] in *.
  destruct e; cbn [ev_begun map length kapply with_mode xapply fst c_sent]; rewrite ?app_nil_r, ?Nat.add_0_r; try (split; reflexivity). cbn [xfacts fst snd] in Fa. destruct Fa as (-> & _).
  split; [reflexivity|]. rewrite Nat.add_1_r, seq_S, <- A, length_map. reflexivity.
Qed.
Theorem takes_num t b : run t b -> map tk_entry (takes t) = s_log (snd b) /\ map tk_num (takes t) = seq 0 (length (takes t)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & B) (_ & -> & Fa)]; [split; reflexivity|]. unfold takes in *. rewrite flat_snoc, !map_app, A, B, length_app. cbn [fst snd] in *.
  destruct e; cbn [ev_takes map length sapply xapply snd s_log]; rewrite ?app_nil_r, ?Nat.add_0_r; try (split; reflexivity). cbn [xfacts fst snd] in Fa. destruct Fa as (-> & _).
  split; [reflexivity|]. rewrite Nat.add_1_r, seq_S, <- A, length_map. reflexivity.
Qed.
Lemma insts_in i o a ws us g : In g (insts i o a ws us) -> ri_group g = i /\ exists n, ri_ord g = o + n /\ nth_error ws n = Some (ri_rsp g).
Proof.
  revert o a us. induction ws as [|w ws IH]; intros o a [|u us] I0; try contradiction I0. destruct I0 as [<-|I0].
  - split; [reflexivity|]. exists 0. cbn. auto.
  - destruct (IH _ _ _ I0) as (A & n & B & N). split; [exact A|]. exists (S n). split; [lia|exact N].
Qed.
(** Where a response stands among the groups of answers. *)
Lemma said_done t b : run t b -> length (s_said (snd b)) = s_done (snd b).
Proof. induction 1 as [|t [k s] e b' _ IH (_ & -> & _)]; [reflexivity|]. destruct e; cbn in *; rewrite ?length_app; cbn; lia. Qed.
Theorem gens_place t b g : run t b -> In g (gens t) -> exists ws, nth_error (vgroups (snd b)) (ri_group g) = Some ws /\ nth_error ws (ri_ord g) = Some (ri_rsp g).
Proof.
  intros R. induction R as [|t [k s] e b' R IH (_ & -> & Fa)]; intros I0; [destruct I0|]. pose proof (said_done _ _ R) as Ln. unfold gens in *. rewrite flat_snoc in I0. unfold xapply. cbn [fst snd] in *.
  assert (K : forall pre' : list (response * bytes), (s_pre s <> [] -> pre' <> [] /\ exists l, map fst pre' = map fst (s_pre s) ++ l) -> forall ws, nth_error (vgroups s) (ri_group g) = Some ws -> nth_error ws (ri_ord g) = Some (ri_rsp g) ->
    exists ws', nth_error (s_said s ++ match pre' with [] => [] | _ => [map fst pre'] end) (ri_group g) = Some ws' /\ nth_error ws' (ri_ord g) = Some (ri_rsp g)).
  { intros pre' P ws N No. unfold vgroups in N. destruct (Nat.lt_ge_cases (ri_group g) (length (s_said s))) as [L|L].
    - rewrite nth_error_app1 in N |- * by exact L. eauto.
    - rewrite nth_error_app2 in N |- * by exact L. destruct (s_pre s) as [|x p] eqn:Ep; [destruct (ri_group g - length (s_said s)); discriminate N|]. destruct (P ltac:(discriminate)) as (Ne & l & E).
      destruct pre' as [|y p']; [contradiction|]. destruct (ri_group g - length (s_said s)) as [|[|n]]; try discriminate N. injection N as <-. eexists. split; [reflexivity|].
      rewrite E, nth_error_app1; [exact No|]. apply nth_error_Some. intros Z. discriminate (eq_trans (eq_sym No) Z). }
  assert (A : forall i gs b0, Answers s i gs -> In g (flat_map ev_gens t ++ gs) -> vgroups b0 = s_said s ++ [map fst (s_pre s) ++ news gs] ->
    exists ws, nth_error (vgroups b0) (ri_group g) = Some ws /\ nth_error ws (ri_ord g) = Some (ri_rsp g)).
  { intros i gs b0 (_ & -> & E & _) J V. rewrite V. apply in_app_or in J as [J|J].
    - destruct (IH J) as (ws & N & No). unfold vgroups in N. destruct (Nat.lt_ge_cases (ri_group g) (length (s_said s))) as [L|L].
      + rewrite nth_error_app1 in N |- * by exact L. eauto.
      + rewrite nth_error_app2 in N |- * by exact L. destruct (s_pre s) as [|x p] eqn:Ep; [destruct (ri_group g - length (s_said s)); discriminate N|].
        destruct (ri_group g - length (s_said s)) as [|[|n]]; try discriminate N. injection N as <-. eexists. split; [reflexivity|]. rewrite nth_error_app1; [exact No|]. apply nth_error_Some. intros Z. discriminate (eq_trans (eq_sym No) Z).
    - rewrite E in J. apply insts_in in J as (Eg & n & Eo & N). rewrite Eg, <- Ln, nth_error_app2, Nat.sub_diag by lia. eexists. split; [reflexivity|]. rewrite Eo, nth_error_app2 by (rewrite length_map; lia).
      rewrite length_map, Nat.add_comm, Nat.add_sub. exact N. }
  destruct e; cbn [ev_gens sapply] in *; rewrite ?app_nil_r in I0; try (destruct (IH I0) as (ws & N & No); exists ws; split; [exact N|exact No]; fail).
  - apply (A _ _ _ Fa I0). unfold vgroups. cbn. apply app_nil_r.
  - apply (A _ _ _ Fa I0). unfold vgroups. cbn. apply app_nil_r.
  - unfold vgroups. cbn [s_said s_pre]. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & G1 & _ & G2 & _). apply in_app_or in I0 as [I0|[<-|[]]].
    + destruct (IH I0) as (ws & N & No). refine (K (s_pre s ++ [_]) _ _ N No). intros _. split; [destruct (s_pre s); discriminate|]. rewrite map_app. eauto.
    + rewrite G1, <- Ln, nth_error_app2, Nat.sub_diag by lia. exists (map fst (s_pre s ++ [(ri_rsp g0, ri_text g0)])).
      split; [destruct (s_pre s); reflexivity|]. rewrite map_app, G2, nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; lia). reflexivity.
Qed.
(** No two responses have the same group and place, nor begin at the
    same octet. *)
Lemma cut_some m ws us : Cut m ws us -> Forall (fun u => u <> []) us.
Proof. apply cut_full. Qed.
Theorem gens_text t b g : run t b -> In g (gens t) -> ri_text g <> [].
Proof.
  induction 1 as [|t [k s] e b' _ IH (_ & -> & Fa)]; intros I0; [destruct I0|]. unfold gens in *. rewrite flat_snoc in I0. apply in_app_or in I0 as [I0|I0]; [exact (IH I0)|].
  assert (A : forall i gs, Answers s i gs -> In g gs -> ri_text g <> []).
  { intros i gs (_ & _ & _ & en & _ & C) J. apply cut_full in C. rewrite Forall_forall in C. apply C. apply in_map. exact J. }
  destruct e; cbn [ev_gens] in I0; try contradiction I0; try exact (A _ _ Fa I0). destruct I0 as [<-|[]]. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & _ & _ & _ & _ & q & _ & C). apply cut_full in C. inversion C; assumption.
Qed.
Theorem gens_alone t b g g' : run t b -> In g (gens t) -> In g' (gens t) -> ri_at g = ri_at g' -> g = g'.
Proof.
  intros R I1 I2 E. destruct (mades_lie ToClient _ _ R) as (T & _). assert (Up : forall x, In x (gens t) -> In (IRsp x) (mades ToClient t)).
  { intros x J. unfold gens in J. apply in_flat_map in J as (e & Ie & J). apply in_flat_map. exists e. split; [exact Ie|]. apply in_map. exact J. }
  pose proof (gens_text _ _ _ R I1) as N1. pose proof (gens_text _ _ _ R I2) as N2.
  assert (X : IRsp g = IRsp g').
  { apply (tile_one 0 (mades ToClient t) (IRsp g) (IRsp g') (ri_at g) T (Up _ I1) (Up _ I2)); unfold Of, mi_end; cbn; [destruct (ri_text g)|destruct (ri_text g')]; cbn; try congruence; lia. }
  injection X. auto.
Qed.
Definition key (g : rinst) := (ri_group g, ri_ord g).
Lemma insts_keys i o a ws us : length ws = length us -> map key (insts i o a ws us) = map (pair i) (seq o (length ws)).
Proof. revert o a us. induction ws as [|w ws IH]; intros o a [|u us] L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. cbn in L. lia. Qed.
Theorem gens_key t b : run t b -> NoDup (map key (gens t)).
Proof.
  intros R. induction R as [|t [k s] e b' R IH (_ & -> & Fa)]; [constructor|]. unfold gens in *. rewrite flat_snoc, map_app. pose proof (said_done _ _ R) as Ln. cbn [fst snd] in *.
  assert (Low : forall g, In g (gens t) -> ri_group g < s_done s \/ ri_group g = s_done s /\ ri_ord g < length (s_pre s)).
  { intros g J. destruct (gens_place _ _ _ R J) as (ws & N & No). cbn [snd] in N. unfold vgroups in N. destruct (Nat.lt_ge_cases (ri_group g) (length (s_said s))) as [L|L]; [lia|right].
    rewrite nth_error_app2 in N by exact L. destruct (s_pre s) as [|x p] eqn:Ep; [destruct (ri_group g - length (s_said s)); discriminate N|]. destruct (ri_group g - length (s_said s)) as [|[|n]] eqn:En; try discriminate N. injection N as <-.
    split; [lia|]. assert (Z : ri_ord g < length (map fst (x :: p))) by (apply nth_error_Some; intros Z; discriminate (eq_trans (eq_sym No) Z)). rewrite length_map in Z. exact Z. }
  assert (A : forall ks, NoDup ks -> (forall y, In y ks -> fst y = s_done s /\ length (s_pre s) <= snd y) -> NoDup (map key (flat_map ev_gens t) ++ ks)).
  { intros ks Nk H. apply NoDup_app; [exact IH|exact Nk|]. intros y I1 I2. apply in_map_iff in I1 as (g & <- & J). destruct (H _ I2) as (E1 & E2). cbn in E1, E2. destruct (Low _ J); lia. }
  assert (B : forall i gs, Answers s i gs -> NoDup (map key (flat_map ev_gens t) ++ map key gs)).
  { intros i gs (_ & -> & E & en & _ & C). rewrite E, (insts_keys _ _ _ _ _ (cut_len _ _ _ C)). apply A.
    - apply Injective_map_NoDup; [intros x y Z; congruence|apply seq_NoDup].
    - intros y J. apply in_map_iff in J as (n & <- & J). apply in_seq in J. cbn. lia. }
  destruct e; cbn [ev_gens map]; rewrite ?app_nil_r; try exact IH; try exact (B _ _ Fa). cbn [xfacts fst snd] in Fa. destruct Fa as (_ & G1 & _ & G2 & _). apply A; [constructor; [intros []|constructor]|]. intros y [<-|[]]. cbn. lia.
Qed.

(** ** What came first *)
Theorem answer_after t1 e t2 b i gs : run (t1 ++ e :: t2) b -> (exists cl, e = XsAnswer i gs cl) \/ e = XsSwitch i gs -> exists x, In x (takes t1) /\ tk_num x = i.
Proof.
  intros R H. destruct (run_at _ _ _ _ R) as (b0 & b1 & R0 & (_ & _ & Fa)). assert (A : Answers (snd b0) i gs) by (destruct H as [(cl & ->)| ->]; exact Fa).
  destruct A as (_ & -> & _ & en & N & _). destruct (takes_num _ _ R0) as (E & Nu). rewrite <- E, nth_error_map in N. destruct (nth_error (takes t1) (s_done (snd b0))) as [x|] eqn:X; [|discriminate N].
  exists x. split; [exact (nth_error_In _ _ X)|]. assert (L : s_done (snd b0) < length (takes t1)) by (apply nth_error_Some; congruence).
  pose proof (map_nth_error tk_num _ _ X) as Y. rewrite Nu, (nth_error_nth' _ 0), seq_nth in Y by (rewrite ?length_seq; exact L). injection Y as Y. exact (eq_sym Y).
Qed.
Lemma awaited t b q : run t b -> s_mode (snd b) = Bodying q -> In (XsHead (length (s_log (snd b))) q) t.
Proof.
  induction 1 as [|t [k s] e b' R IH (O & -> & Fa)]; intros M; [discriminate M|]. apply in_or_app. unfold Asks, SAsks in O. unfold xapply in *. cbn [fst snd] in *.
  destruct e; cbn [server_ev asks sapply s_mode s_log Reads xfacts fst snd] in *; try (left; exact (IH M)); try discriminate M.
  - exfalso. destruct O as ((_ & N & _) & _). exact (N _ M).
  - right. injection M as ->. destruct Fa as (-> & _). left. reflexivity.
  - exfalso. destruct O as ((_ & N & _) & _). exact (N _ M).
  - left. destruct cl; [discriminate M|exact (IH M)].
  - left. destruct cl; [discriminate M|exact (IH M)].
Qed.
Theorem early_after t1 g cl t2 b : run (t1 ++ XsEarly g cl :: t2) b -> exists q, In (XsHead (ri_group g) q) t1.
Proof.
  intros R. destruct (run_at _ _ _ _ R) as (b0 & b1 & R0 & (_ & _ & Fa)). cbn [xfacts] in Fa. destruct Fa as (_ & -> & -> & _ & _ & q & M & _). exists q. exact (awaited _ _ _ R0 M).
Qed.

(** ** One final response at most *)
Lemma groups_last t b : run t b -> last_only (map fst (s_pre (snd b))) /\ Forall last_only (s_said (snd b)).
Proof.
  induction 1 as [|t [k s] e b' R (P & F) (O & -> & Fa)]; [split; [intros [|n] w N; discriminate N|constructor]|]. unfold Asks, SAsks in O. unfold xapply. cbn [fst snd] in *.
  assert (Z : last_only (@nil response)) by (intros [|n] w N; discriminate N).
  destruct e; cbn [server_ev asks sapply s_pre s_said SOccurs] in *; try (split; assumption).
  - split; [exact Z|]. apply Forall_app. split; [exact F|]. constructor; [|constructor]. destruct O as ((_ & _ & a & k0 & _ & Rp & _) & _). exact (replied_last _ _ _ _ Rp).
  - split; [exact Z|]. apply Forall_app. split; [exact F|]. constructor; [|constructor]. destruct O as ((_ & _ & a & _ & _ & Rp & _) & _). exact (replied_last _ _ _ _ Rp).
  - split; [|exact F]. destruct O as ((_ & _ & _ & Pf & _) & _). rewrite map_app. intros n w N Fi. destruct (Nat.lt_ge_cases n (length (map fst (s_pre s)))) as [L|L].
    + rewrite nth_error_app1, nth_error_map in N by exact L. destruct (nth_error (s_pre s) n) as [x|] eqn:X; [|discriminate N]. injection N as <-.
      assert (T : pre_final (s_pre s) = true) by (apply existsb_exists; exists x; split; [exact (nth_error_In _ _ X)|rewrite Fi; reflexivity]). congruence.
    + assert (n < length (map fst (s_pre s) ++ map fst [(ri_rsp g, ri_text g)])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. lia.
Qed.
Theorem one_final t b g g' : run t b -> In g (gens t) -> In g' (gens t) -> ri_group g = ri_group g' -> interim (rsp_status (ri_rsp g)) = false -> interim (rsp_status (ri_rsp g')) = false -> g = g'.
Proof.
  intros R I1 I2 E F F'. destruct (gens_place _ _ _ R I1) as (ws & N & No). destruct (gens_place _ _ _ R I2) as (ws' & N' & No'). rewrite <- E, N in N'. injection N' as <-.
  destruct (groups_last _ _ R) as (P & Q). assert (L : last_only ws).
  { apply nth_error_In in N. unfold vgroups in N. apply in_app_or in N as [N|N]; [rewrite Forall_forall in Q; exact (Q _ N)|]. destruct (s_pre (snd b)); [destruct N|]. destruct N as [<-|[]]. exact P. }
  pose proof (L _ _ No F). pose proof (L _ _ No' F'). pose proof (gens_key _ _ R) as Nk.
  assert (X : key g = key g') by (unfold key; f_equal; lia). clear -Nk I1 I2 X. induction (gens t) as [|x l IH]; [destruct I1|]. cbn in Nk. inversion Nk as [|y l0 Nx Nl]; subst.
  destruct I1 as [->|I1], I2 as [->|I2]; [reflexivity|exfalso; apply Nx; rewrite X; now apply in_map|exfalso; apply Nx; rewrite <- X; now apply in_map|auto].
Qed.
End Any.
