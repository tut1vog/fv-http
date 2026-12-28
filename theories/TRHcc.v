(** * SD-TR-I: HCC-X v0.1 and the v0.2 candidate, measured by it (TR10)

    All three speak of the same executions: those of [RTAbort]'s system at
    the desk, as [RTAbortObs.observed_cut] shows them to HCC-X.  v0.1 is
    the frozen one.  v0.2 is the candidate's two-hop layer, [UV02.QTSafe],
    [QTViol] and [QTGap] of pull request 872, written out here from the
    parts that are on main ([V2Safe], [V2Viol], [V2Gap]).

    Sound:
    - [v01_safe_ok], [v01_safe_settled]: for any gateway, right or wrong,
      whose own answers are final responses, v0.1's Safe implies [OK] and
      [Settled]; [v01_safe_sound]: so it implies Safe here, over all
      executions that look alike to HCC-X;
    - [assoc_not_ok]: a conflict of the association kind implies that the
      execution is not [OK];
    - [v2_same]: on these observations v0.2's two hops give v0.1's
      verdicts, so the same holds of them.

    Not complete:
    - [assoc_exactly]: v0.1 finds a misdelivery if and only if the answer was
      written to the end;
    - [half_told]: two reachable executions with one and the same
      observation, both settled, both a gap for v0.1 and v0.2; in one each
      client stream began with its own answer, in the other with the
      other's.  [no_reading]: so no predicate on this observation is right
      about [OK];
    - [gaps_closed]: v0.1's four gaps for good, and v0.2's, on executions
      that are safe by what the client and the gateway know.

    [begun_decides]: with one more table, the source of each answer that has
    begun, the observation does decide [OK].  [row_implied]: one row of the
    source table that both versions ask for follows from the rest, when the
    gateway uses each response once.

    Compared are the association conflicts and Safe.  Conflicts of one hop
    and of conversion are outside of what [TRMach] judges; on right
    gateways v0.1 has none ([RTAbortObs.abort_consistent]). *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  XOne XOneView XOneH1B XOneH2 XOneDec XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTGen RTProxy RTHops RTRight RTAbort RTAbortObs RTAbortEx RTSettled RTOver RTOverEx TRObs TRMach TRRun TRSettle TRSource TREx.
From FvHttp Require RTCutEx RTRightEx XRun UCand UCand2 RefH2Duo RTEx.
Import ListNotations.
Local Abbreviation L := HFH2State.Local.
Local Abbreviation R := HFH2State.Remote.
Local Abbreviation post := RTRightEx.post.
Local Abbreviation one := RTRightEx.one.
Local Abbreviation core_of s := (x_core (k_x s)).
Local Abbreviation up_of_ s := (g_up (y_g (x_core (k_x s)))).
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).
Definition hcc_view (e : exe) : two (@obs view1) hobs := seen (snd e).

(** The two-hop layer of the v0.2 candidate. *)
Definition V2Safe (o : two (@obs view1) hobs) := UCand2.TWFV J21 o /\ ~ UCand2.TConflictV J21 o /\ UCand.TCompleteR J21 o.
Definition V2Viol (o : two (@obs view1) hobs) := UCand2.TWFV J21 o /\ UCand2.TConflictV J21 o.
Definition V2Gap (o : two (@obs view1) hobs) := UCand2.TWFV J21 o /\ ~ UCand2.TConflictV J21 o /\ ~ UCand.TCompleteR J21 o.

(** Each exchange has one final answer: the gateway's own are final. *)
Definition Finals (x : cut) : Prop := forall i fs b, answer_of x i = Some (fs, b) -> XRun.interim_fs fs = false.

Lemma cut_rel t x i b : In (i, Relayed b) (provenance_cut t x) -> In (i, Relayed b) (provenance t (x_core x)).
Proof. intros I. now apply cut_relayed in I. Qed.
Lemma half_said y i : project i (half R (gw_seen y)) = g_said y i.
Proof. unfold gw_seen. now rewrite turned_half. Qed.
Lemma half_read y i : project i (half L (gw_seen y)) = g_read y i.
Proof. unfold gw_seen. now rewrite mirror_half. Qed.
Lemma said_there y i : g_said y i <> [] -> exists e, In (i, e) (half R (gw_seen y)).
Proof. rewrite <- half_said. intros N. destruct (project i _) as [|e z] eqn:P; [now destruct N|]. exact (project_in _ _ _ _ P). Qed.
Lemma done_said y i : done_on (gw_seen y) R i = true -> g_said y i <> [].
Proof. unfold done_on. rewrite half_said. intros D Z. rewrite Z in D. discriminate D. Qed.
Lemma hop_told o y : o = hopA_cut y -> pcomp (PA J21) o -> forall d, told (cl_seen y) d = true /\ told (gw_seen y) d = true.
Proof. intros -> [Ev _] d. destruct Ev as (_ & [Q1 Q2] & [R1 R2] & _). destruct d; split; assumption. Qed.

Lemma written_done y v i : In v (swrites (gw_srv y)) -> wi v = (i, 0) -> done_on (gw_seen y) R i = true.
Proof.
  intros I E. destruct (rw_id _ _ _ I) as (z & _ & _ & Ez & N). rewrite E in Ez, N. cbn [fst snd] in Ez, N. subst z.
  change (XH2.srsp (wholes (gw_seen y)) i) with (project i (half R (wholes (gw_seen y)))) in N. rewrite wholes_on in N. destruct (done_on (gw_seen y) R i); [reflexivity|discriminate N].
Qed.
Lemma origin_num jobs t y n b : Reach jobs t y -> origin_of t y n = Some b -> b = (0, n) /\ n < length (c_got (g_up (y_g y))).
Proof.
  intros X O. pose proof O as O1. unfold origin_of, read_at in O1. destruct (find _ (gots t)) as [[m sp]|] eqn:Fd; [|discriminate O1]. apply find_some in Fd as [I E]. apply Nat.eqb_eq in E. cbn in E. subst m.
  apply (in_map fst) in I. rewrite (proj1 (fa_gots _ _ (proj1 (exec_facts _ _ _ X)))) in I. apply in_seq in I. cbn in I. destruct (nth_error (c_got (g_up (y_g y))) n) as [[j r]|] eqn:N; [|apply nth_error_None in N; lia].
  rewrite (proj1 (source_found _ _ _ _ _ _ X N)) in O. injection O as <-. split; [reflexivity|lia].
Qed.
Definition pair_dec (a b : nat * nat) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Section Any.
Variables (jobs : list job) (p : list commit) (s : desk).
Hypothesis W : Walk jobs p s.
Local Abbreviation t := (k_t s).
Local Abbreviation u := (k_u s).
Local Abbreviation x := (k_x s).
Local Abbreviation y := (x_core x).
Local Abbreviation k := (g_up (y_g y)).
Let A : At jobs s := walk_at _ _ _ W.
Let Rn : Run jobs t u x := desk_run _ _ A.
Let X : Reach jobs t y := run_reach _ _ _ _ Rn.
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let Ak : Asked jobs y := run_asked _ _ _ _ Rn.

Lemma ok_wrong : OK p <-> ~ Wrong s.
Proof. pose proof (walk_exactly _ _ _ W) as E. rewrite (misdelivered_iff _ _ _ X) in E. unfold Wrong. destruct (ok_dec p) as [K|N]; tauto. Qed.

(** ** Conflicts *)
Theorem assoc_exactly : Assoc J21 (seen s) <-> exists i n, mispaired t i n /\ done_on (gw_seen y) R i = true.
Proof.
  split; [|intros (i & n & M & D); exact (wrong_shows _ _ _ _ _ _ Rn M D)].
  intros (Fc & v & b & r & kA & kB & I & Kv & P & J & S & Kr & N). pose proof (cut_rel _ _ _ _ P) as P0.
  destruct (source_relay _ _ _ _ _ X P0 (gate_write _ _ I)) as (i & n & Rl & E1 & E2 & -> & Ln). exists i, n. split.
  - split; [exact Rl|]. intros Q. apply N. destruct (read_row _ _ _ _ X J) as (n' & K1 & K2 & _). rewrite S in K2. injection K2 as <-. rewrite Kr in K1. injection K1 as ->. rewrite Kv in E2. injection E2 as ->. exact Q.
  - destruct (rw_id _ _ _ I) as (z & Iz & Kz & Ez & _). exact (written_done _ _ _ I E1).
Qed.
Lemma wrong_not_ok i n : mispaired t i n -> g_said y i <> [] -> ~ OK p.
Proof. intros M S K. apply ok_wrong in K. apply K. exists i, n. auto. Qed.
(** Every conflict of the association kind is a misdelivery. *)
Theorem assoc_not_ok : KAssoc J21 (seen s) -> ~ OK p.
Proof.
  intros [Z|[Z|[Z|[Z|Z]]]].
  - apply assoc_exactly in Z as (i & n & M & D). exact (wrong_not_ok i n M (done_said _ _ D)).
  - destruct (no_unrelayed _ _ _ X). destruct Z as (Rc & v & b & I & J & Kz). split; [exact Rc|]. exists v, b. split; [exact I|]. split; [exact (cut_rel _ _ _ _ J)|exact Kz].
  - destruct (no_dangling _ _ _ X Z).
  - destruct (no_orphan _ _ _ X Z).
  - destruct Z as (v & v' & b & I & I' & N & P & P'). pose proof (cut_rel _ _ _ _ P) as Q1. pose proof (cut_rel _ _ _ _ P') as Q2. clear P P'. rename Q1 into P, Q2 into P'.
    destruct (source_relay _ _ _ _ _ X P (gate_write _ _ I)) as (i & n & Rl & E & _ & -> & _). destruct (source_relay _ _ _ _ _ X P' (gate_write _ _ I')) as (i' & n' & Rl' & E' & _ & [= <-] & _).
    pose proof (done_said _ _ (written_done _ _ _ I E)) as S. pose proof (done_said _ _ (written_done _ _ _ I' E')) as S'.
    destruct (in_dec pair_dec (i, n) (fwd_pairs t)) as [Q|Q]; [|exact (wrong_not_ok i n (conj Rl Q) S)].
    apply (wrong_not_ok i' n); [|exact S']. split; [exact Rl'|]. intros Q'. apply N. rewrite E, E'. now rewrite (fwd_pair_once _ _ _ _ _ _ X Q Q').
Qed.

(** ** Safe *)
Lemma safe_ok_by : pcomp (PA J21) (ta (seen s)) -> ~ Assoc J21 (seen s) -> OK p.
Proof.
  intros Pa N. apply ok_wrong. intros (i & n & M & S). apply N. apply assoc_exactly. exists i, n. split; [exact M|]. destruct (said_there _ _ S) as (e & I). exact (told_whole _ _ _ _ (proj2 (hop_told _ _ eq_refl Pa R)) I).
Qed.
Theorem v01_safe_ok : TSafe J21 (seen s) -> OK p.
Proof. intros (_ & N & Pa & _). apply (safe_ok_by Pa). intros Z. apply N. unfold TConflict. tauto. Qed.

Hypothesis Fin : Finals x.
Theorem ends_any : Ends jobs (answer_of x) y.
Proof.
  pose proof (run_held _ _ _ _ Rn) as H.
  assert (Qr : forall i, RefH2Duo.ended (g_said y i) = true -> RefH2Duo.ended (g_read y i) = true /\ exists fs b, answer_of x i = Some (fs, b) /\ RefH2Duo.full fs b (g_said y i) /\ XRun.interim_fs fs = false).
  { intros i E. destruct (hd_answer _ _ _ H i) as [N|(fs & b & An & D & S)]; [rewrite N in E; discriminate E|]. split; [exact D|]. exists fs, b. split; [exact An|]. split; [exact (RefH2Duo.script_ended _ _ _ S E)|exact (Fin _ _ _ An)]. }
  constructor; unfold done_on; intros i; rewrite ?half_said, ?half_read.
  - intros E. change (project i (half L (cl_seen y))) with (c_said y i) in *. destruct (hd_job _ _ _ H i) as [N|(j & I & _ & S)]; [rewrite N in E; discriminate E|]. exists j. split; [exact I|exact (RefH2Duo.script_ended _ _ _ S E)].
  - intros E. destruct (read_full _ _ _ _ H E) as (j & I & _ & Fu & S). change (project i (half L (cl_seen y))) with (c_said y i). rewrite S. eauto.
  - exact (Qr i).
  - intros E. change (project i (half L (cl_seen y))) with (c_said y i). change (project i (half R (cl_seen y))) with (c_read y i) in *. destruct (hd_answers _ _ _ H i) as [_ (z & Z)].
    assert (Es : RefH2Duo.ended (g_said y i) = true) by (rewrite Z, RefH2Duo.ended_app, E; reflexivity). split; [exact Es|]. destruct (Qr i Es) as (D & fs & b & An & Fu & Nt). destruct (read_full _ _ _ _ H D) as (_ & _ & _ & _ & S). split; [now rewrite S|].
    exists fs, b. split; [exact An|]. split; [|exact Nt]. destruct (hd_answer _ _ _ H i) as [N|(fs' & b' & An' & _ & Sc)]; [rewrite N in Es; discriminate Es|]. rewrite An in An'. injection An' as <- <-. rewrite Z in Sc. exact (RefH2Duo.script_ended _ _ _ (RefH2Duo.script_prefix _ _ _ _ Sc) E).
Qed.
Lemma whole_there l d i e : ~ in_progress l d -> In (i, e) (half d l) -> done_on l d i = true.
Proof. intros N I. destruct (done_on l d i) eqn:D; [reflexivity|]. exfalso. apply N. exists i, e. auto. Qed.
Lemma disposed_used : (forall v, In v (r (rsp (ob J21 (seen s)))) -> finalB J21 (rv v) = true -> Disposed J21 (seen s) v) ->
  forall n, n < length (c_got k) -> In n (uses t) \/ In n (dropped u).
Proof.
  intros Dp n I. destruct (read_there _ _ A n I) as (v & Iv & Kv & Sv & Fv). destruct (Dp v Iv Fv _ Sv) as [(z & Iz & Pz)|[Q|(Q & _)]].
  - left. pose proof (cut_rel _ _ _ _ Pz) as Pz0. destruct (source_relay _ _ _ _ _ X Pz0 (gate_write _ _ Iz)) as (i & m & Rl & _ & _ & E & _). injection E as <-. apply uses_in. eauto.
  - left. unfold fates_cut in Q. cbn [observed_cut fd] in Q. apply in_app_or in Q as [Q|Q].
    + unfold fates in Q. apply in_flat_map in Q as (e & Ie & Q). destruct e as [| | | | | |i m]; try (now destruct Q). destruct (origin_of t y m) as [b|] eqn:O; [|destruct Q]. destruct Q as [Q|[]]. injection Q as ->. destruct (origin_num _ _ _ _ _ X O) as [E _]. injection E as <-. apply uses_in. eauto.
    + apply in_flat_map in Q as (q & _ & Q). destruct (origin_of _ _ _); [|destruct Q]. destruct Q as [Q|[]]. discriminate Q.
  - unfold fates_cut in Q. cbn [observed_cut fd] in Q. apply in_app_or in Q as [Q|Q].
    + unfold fates in Q. apply in_flat_map in Q as (e & Ie & Q). destruct e as [| | | | | |i m]; try (now destruct Q). destruct (origin_of t y m); [|destruct Q]. destruct Q as [Q|[]]. discriminate Q.
    + apply in_flat_map in Q as ([i m] & Iq & Q). cbn [snd] in Q. destruct (origin_of t y m) as [b|] eqn:O; [|destruct Q]. destruct Q as [Q|[]]. injection Q as ->. destruct (origin_num _ _ _ _ _ X O) as [E _]. injection E as <-.
      unfold unsent in Iq. apply filter_In in Iq as [Iq _]. apply in_app_or in Iq as [Iq|Iq]; apply in_flat_map in Iq as (e & Ie & Iq).
      * destruct e as [| | | |i' m'| |]; try (now destruct Iq). destruct Iq as [Iq|[]]. injection Iq as -> ->. left. apply uses_in. eauto.
      * destruct e as [|i' m']; [destruct Iq|]. destruct Iq as [Iq|[]]. injection Iq as -> ->. right. apply dropped_in. eauto.
Qed.
(** Complete in v0.1's sense, for any gateway: nothing is owed. *)
Theorem complete_settled : TComplete J21 (seen s) -> Settled s.
Proof.
  intros (Pa & Pb & _ & _ & _ & K & _ & Dp). pose proof ends_any as En.
  assert (Fa : forall i fs b, answer_of x i = Some (fs, b) -> done_on (gw_seen y) R i = true -> vfull1 (fnview fs b [])).
  { intros i fs b S D. destruct Pa as [Ev _]. destruct Ev as (_ & _ & _ & _ & _ & _ & _ & _ & [Fr _]). apply (Fr (Wr (i, 0) (Some i) (fnview fs b []))). apply (a_wr _ _ _ En). exists i, fs, b. auto. }
  destruct (proj1 (hop_a_exact jobs _ y En Fa) Pa) as [Wh C1 A1 G1 _]. destruct (proj1 (hop_b_exact jobs t x X Ak) Pb) as [B1 _]. destruct (log_le _ _ _ X) as (Ll1 & Ll2 & Ll3).
  constructor.
  - intros i e I. exact (C1 i (whole_there _ _ _ _ (proj1 (Wh L)) I)).
  - intros i e I. exact (has_frame _ _ _ (A1 i (whole_there _ _ _ _ (proj1 (Wh L)) I))).
  - intros i e I. exact (G1 i (whole_there _ _ _ _ (proj2 (Wh L)) I)).
  - destruct (x_end x) eqn:E; [now left|right]. destruct (Nat.lt_ge_cases (length (c_got k)) (length (c_sent k))) as [J|J]; [|lia]. destruct (B1 _ J) as [Z|Z]; [lia|discriminate Z].
  - intros i D. destruct (K i (proj2 (a_rkeys _ _ _ En i) D)) as [Q|(v & I & Kv & _)]; [now left|right; left]. apply (a_wr _ _ _ En) in I as (i' & fs & b & S & _ & ->). injection Kv as ->. congruence.
  - exact (disposed_used Dp).
Qed.
Theorem v01_safe_settled : TSafe J21 (seen s) -> Settled s.
Proof. intros (_ & _ & C). exact (complete_settled C). Qed.

(** ** The v0.2 candidate *)
Lemma complete_same : UCand.TCompleteR J21 (seen s) <-> TComplete J21 (seen s).
Proof.
  split; intros (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8); refine (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj _ (conj B7 B8)))))));
    [|intros kA K; exact (match B6 kA K with or_introl Z => or_introl Z | or_intror Z => or_intror (or_introl Z) end)].
  intros kA K. destruct (B6 kA K) as [Z|[Z|Z]]; [exact (or_introl Z)|exact (or_intror Z)|exfalso]. clear B1 B2 B3 B4 B5 B6 B7 B8.
  pose proof ends_any as En. pose proof (proj1 (a_rkeys _ _ _ En kA) K) as K0. clear K. rename K0 into K. destruct Z as ([Z|Z] & _).
  - change (lookup (closing (given_up (gw_seen y)) (ccq (wholes (gw_seen y)) (ones (wholes (gw_seen y))))) kA = Some Aborted) in Z. rewrite (ask_shut _ _ _ (kept_g _ _ _ En) _ K) in Z. discriminate Z.
  - change (lookup (closing (given_up (cl_seen y)) (ccq (wholes (cl_seen y)) (ones (wholes (cl_seen y))))) kA = Some Aborted) in Z. rewrite (ask_shut _ _ _ (kept_c _ _ _ En) _ (proj1 (en_gw_asks _ _ _ En _ K))) in Z. discriminate Z.
Qed.
Lemma none_unread : ~ Unrelayed J21 (seen s) /\ ~ Dangling J21 (seen s).
Proof.
  split; [|intros Z; exact (no_dangling _ _ _ X Z)]. intros (Rc & v & b & I & J & Kz). apply (no_unrelayed _ _ _ X). split; [exact Rc|]. exists v, b. split; [exact I|]. split; [exact (cut_rel _ _ _ _ J)|exact Kz].
Qed.
Theorem v2_same : (V2Safe (seen s) <-> TSafe J21 (seen s)) /\ (V2Viol (seen s) <-> TViol J21 (seen s)) /\ (V2Gap (seen s) <-> TGap J21 (seen s)).
Proof.
  destruct none_unread as [N1 N2]. pose proof complete_same as C. assert (Q : UCand2.TConflictV J21 (seen s) <-> TConflict J21 (seen s)) by (split; [exact (UCand2.conflictV_conflict J21 _)|exact (UCand2.conflict_V J21 _ N1 N2)]).
  unfold V2Safe, V2Viol, V2Gap, TSafe, TViol, TGap, UCand2.TWFV. rewrite C, Q. tauto.
Qed.
End Any.

(** ** Over all executions that look alike *)
Definition FDom (jobs : list job) (e : exe) : Prop := Dom jobs e /\ Finals (k_x (snd e)).
Theorem v01_safe_sound jobs o : Some_ (FDom jobs) hcc_view o -> TSafe J21 o -> Safe (FDom jobs) ok st hcc_view o.
Proof.
  intros S T. apply (safe_maximal (FDom jobs) ok st hcc_view (TSafe J21)); [|exact S|exact T]. intros [p s] [[W _] Fi] Z. split; [exact (v01_safe_ok _ _ _ W Z)|exact (v01_safe_settled _ _ _ W Fi Z)].
Qed.
Theorem v01_assoc_sound jobs o : Some_ (FDom jobs) hcc_view o -> TWF J21 o /\ KAssoc J21 o -> Viol (FDom jobs) ok hcc_view o.
Proof.
  intros S T. apply (viol_maximal (FDom jobs) ok hcc_view (fun o => TWF J21 o /\ KAssoc J21 o)); [|exact S|exact T]. intros [p s] [[W _] _] [_ Z]. exact (assoc_not_ok _ _ _ W Z).
Qed.
Theorem v2_safe_sound jobs o : Some_ (FDom jobs) hcc_view o -> V2Safe o -> Safe (FDom jobs) ok st hcc_view o.
Proof. intros (e & D & <-) T. pose proof D as [[W _] Fi]. exact (v01_safe_sound jobs _ (ex_intro _ e (conj D eq_refl)) (proj1 (proj1 (v2_same _ _ _ W Fi)) T)). Qed.

(** ** What this observation cannot show *)
Definition final_answers (x : cut) : bool := forallb (fun p => negb (XRun.interim_fs (fst (snd p)))) (g_ans (y_g (x_core x)) ++ x_fail x).
Lemma final_answers_ok x : final_answers x = true -> Finals x.
Proof.
  unfold final_answers. rewrite forallb_forall. intros H i fs b E. apply negb_true_iff. unfold answer_of, failed, slot in E.
  destruct (find _ (g_ans _)) as [[j a]|] eqn:Fd.
  - injection E as ->. apply find_some in Fd as [I _]. exact (H _ (in_or_app _ _ _ (or_introl I))).
  - destruct (find _ (x_fail x)) as [[j a]|] eqn:Fe; [|discriminate E]. cbn in E. injection E as ->. apply find_some in Fe as [I _]. exact (H _ (in_or_app _ _ _ (or_intror I))).
Qed.
Definition view_at jobs ps ls := option_map (fun s => seen s) (end_of jobs ps ls).
Lemma view_at_end jobs ps ls s : end_of jobs ps ls = Some s -> view_at jobs ps ls = Some (seen s).
Proof. unfold view_at. intros ->. reflexivity. Qed.
Lemma half_view : view_at RTEx.twice half_right [] = view_at RTEx.twice half_wrong [].
Proof. vm_compute. reflexivity. Qed.
Definition right_run jobs ps ls : bool := match end_of jobs ps ls with Some s => correct_cut (k_t s) (k_u s) (k_x s) && final_answers (k_x s) | None => false end.
Definition all_final jobs ps ls : bool := match end_of jobs ps ls with Some s => final_answers (k_x s) | None => false end.
Definition gap_run jobs ps ls f : bool := right_run jobs ps ls && match end_of jobs ps ls with Some s => overb s && holds jobs s f | None => false end.
(** An execution of a right gateway with one of [RTOver]'s four reasons. *)
Lemma old_gap jobs ps ls f : gap_run jobs ps ls f = true -> labels jobs ps ls = Some (true, true) ->
  exists p s, end_of jobs ps ls = Some s /\ FDom jobs (p, s) /\ ok (p, s) /\ st (p, s) /\ TGap J21 (seen s) /\ V2Gap (seen s).
Proof.
  intros H Lb. destruct (labels_ok _ _ _ _ _ Lb) as (s & E & p & D & K & S). exists p, s. unfold gap_run, right_run in H. rewrite E in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] [H3 H4]].
  pose proof (final_answers_ok _ H2) as Fi. assert (G : TGap J21 (seen s)).
  { apply (over_gap jobs s (end_at _ _ _ _ E) (RTCutEx.right_desk _ H1) (overb_ok _ H3)). apply holds_iff in H4. unfold Reason. destruct f; cbn [RTOverEx.Holds] in H4; tauto. }
  split; [exact E|]. split; [exact (conj D Fi)|]. split; [now apply K|]. split; [now apply S|]. split; [exact G|]. exact (proj2 (proj2 (proj2 (v2_same _ _ _ (proj1 D) Fi))) G).
Qed.
Lemma gap_runs : gap_run post cancel_half [] FCut = true /\ gap_run one cancel_reading [] FCut = true /\ gap_run one cancel_unsent [1] FUnserved = true /\ gap_run one closed_untaken [] FUntaken = true /\ gap_run RTEx.twice half_right [] FCut = true.
Proof. split; [|split; [|split; [|split]]]; vm_cast_no_check (eq_refl true). Qed.
Definition GapsClosed jobs ps ls : Prop := exists p s, end_of jobs ps ls = Some s /\ FDom jobs (p, s) /\ TGap J21 (seen s) /\ V2Gap (seen s) /\ Safe (Dom jobs) ok st near_exe (near_exe (p, s)).
Theorem gaps_closed : GapsClosed post cancel_half [] /\ GapsClosed one cancel_reading [] /\ GapsClosed one cancel_unsent [1] /\ GapsClosed one closed_untaken [].
Proof.
  destruct old_gaps as (A & B & C & D).
  assert (G : forall jobs ps ls f, gap_run jobs ps ls f = true -> labels jobs ps ls = Some (true, true) -> GapsClosed jobs ps ls).
  { intros jobs ps ls f H Lb. destruct (old_gap _ _ _ _ H Lb) as (p & s & E & Dm & K & S & G1 & G2). exists p, s. do 4 (split; [assumption|]). apply (near_safe _ _ (proj1 Dm)). auto. }
  destruct gap_runs as (A' & B' & C' & D' & _). split; [exact (G _ _ _ _ A' A)|]. split; [exact (G _ _ _ _ B' B)|]. split; [exact (G _ _ _ _ C' C)|exact (G _ _ _ _ D' D)].
Qed.
Lemma half_final : all_final RTEx.twice half_wrong [] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem half_told : exists e f, FDom RTEx.twice e /\ FDom RTEx.twice f /\ hcc_view e = hcc_view f /\ ok e /\ st e /\ ~ ok f /\ st f /\ TGap J21 (hcc_view f) /\ V2Gap (hcc_view f).
Proof.
  destruct half_wrong_label as (A & B & _). destruct (old_gap RTEx.twice half_right [] FCut (proj2 (proj2 (proj2 (proj2 gap_runs)))) A) as (p & s & E & D & K & S & G1 & G2).
  destruct (labels_ok _ _ _ _ _ B) as (s' & E' & p' & D' & K' & S'). exists (p, s), (p', s'). pose proof (some_same _ _ (eq_trans (eq_sym (view_at_end _ _ _ _ E)) (eq_trans half_view (view_at_end _ _ _ _ E')))) as Q.
  assert (Fi : Finals (k_x s')). { apply final_answers_ok. pose proof half_final as Z. unfold all_final in Z. now rewrite E' in Z. }
  unfold hcc_view. cbn [snd]. rewrite <- Q. split; [exact D|]. split; [exact (conj D' Fi)|]. split; [reflexivity|]. split; [exact K|]. split; [exact S|]. split; [intros Z; apply K' in Z; discriminate Z|]. split; [now apply S'|auto].
Qed.
(** So no judge of this observation is right about [OK], v0.1, v0.2 or
    another; and the reference verdict on it is a gap. *)
Theorem no_reading : (~ exists J, forall e, FDom RTEx.twice e -> (J (hcc_view e) <-> ok e)) /\ exists o, Gap (FDom RTEx.twice) ok st hcc_view o.
Proof.
  destruct half_told as (e & f & D & D' & Q & K & S & N & _). split; [exact (blind_no_judge _ _ _ e f D D' Q K N)|exists (hcc_view e); exact (blind_pair _ _ _ _ e f D D' Q K S N)].
Qed.
(** What the client and the gateway know does show it. *)
Theorem half_seen : exists p s, end_of RTEx.twice half_wrong [] = Some s /\ Dom RTEx.twice (p, s) /\ Viol (Dom RTEx.twice) ok near_exe (near_exe (p, s)).
Proof. exact (near_wrong_end _ _ _ _ (proj1 (proj2 half_wrong_label))). Qed.

(** *** Which of the runs v0.1 finds *)
Definition assocb (s : desk) : bool := existsb (fun e => match e with ERelay i n => negb (RTRightEx.paired_in (k_t s) i n) && done_on (gw_seen (core_of s)) R i | _ => false end) (k_t s).
Lemma assocb_ok jobs p s : Walk jobs p s -> (assocb s = true <-> Assoc J21 (seen s)).
Proof.
  intros W. rewrite (assoc_exactly _ _ _ W). unfold assocb. rewrite existsb_exists. split.
  - intros (e & I & H). destruct e as [| | | |i n| |]; try discriminate H. apply andb_true_iff in H as [H D]. exists i, n. split; [split; [exact I|]|exact D]. intros P. rewrite (RTRightEx.paired_in_yes _ _ _ P) in H. discriminate H.
  - intros (i & n & [I N] & D). exists (ERelay i n). split; [exact I|]. rewrite D, andb_true_r. apply negb_true_iff. destruct (RTRightEx.paired_in _ i n) eqn:P; [|reflexivity]. destruct N. exact (RTRightEx.paired_in_ok _ _ _ P).
Qed.
Definition found jobs ps := option_map assocb (end_of jobs ps []).
Definition Verdict (ps : list plan) (b : bool) : Prop := exists p s, end_of RTEx.twice ps [] = Some s /\ Dom RTEx.twice (p, s) /\ ~ ok (p, s) /\ (Assoc J21 (seen s) <-> b = true).
Lemma verdict_by ps b c : labels RTEx.twice ps [] = Some (false, c) -> found RTEx.twice ps = Some b -> Verdict ps b.
Proof.
  intros Lb H. destruct (labels_ok _ _ _ _ _ Lb) as (s & E & p & D & K & _). exists p, s. split; [exact E|]. split; [exact D|]. split; [intros Z; apply K in Z; discriminate Z|]. unfold found in H. rewrite E in H. cbn [option_map] in H. injection H as <-.
  split; intros Z; now apply (assocb_ok _ _ _ (proj1 D)).
Qed.
Lemma found_all : found RTEx.twice crossed_two = Some true /\ found RTEx.twice doubled_two = Some true /\ found RTEx.twice misrouted = Some true /\ found RTEx.twice begun_wrong = Some false /\ found RTEx.twice half_wrong = Some false.
Proof. split; [|split; [|split; [|split]]]; match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end. Qed.
(** Five wrong executions: an association conflict in the first three, none
    in the two whose wrong answers were never written to the end. *)
Theorem wrong_runs : Verdict crossed_two true /\ Verdict doubled_two true /\ Verdict misrouted true /\ Verdict begun_wrong false /\ Verdict half_wrong false.
Proof.
  destruct found_all as (F1 & F2 & F3 & F4 & F5). destruct two_labels as (_ & L1 & L2). destruct half_wrong_label as (_ & L5 & L4).
  split; [exact (verdict_by _ _ _ L1 F1)|]. split; [exact (verdict_by _ _ _ L2 F2)|]. split; [exact (verdict_by _ _ _ misrouted_wrong F3)|]. split; [exact (verdict_by _ _ _ L4 F4)|exact (verdict_by _ _ _ L5 F5)].
Qed.

(** ** A source record that HCC-X asks for and that the rest implies *)
Definition iid_eqb (a b : iid) : bool := (fst a =? fst b) && (snd a =? snd b).
(** The observation without the source of the answer on stream k; [c] is
    what it then says of the completeness of its sources. *)
Definition without (k : nat) (c : bool) (o : two (@obs view1) hobs) : two (@obs view1) hobs :=
  Two (ta o) (tb o) (fq o) (fqc o) (fo o) (filter (fun q => negb (iid_eqb (fst q) (k, 0))) (fr o)) c (fx o) (fd o).
Theorem row_asked jobs p s k c : Walk jobs p s -> done_on (gw_seen (core_of s)) R k = true -> ~ TComplete J21 (without k c (seen s)) /\ ~ UCand.TCompleteR J21 (without k c (seen s)).
Proof.
  intros W D. destruct (answer_row _ _ _ _ _ (desk_run _ _ (walk_at _ _ _ W)) D) as (v & Iv & Wv).
  assert (N : ~ exists z, In (wi v, z) (fr (without k c (seen s)))).
  { intros (z & I). unfold without in I. cbn [fr] in I. apply filter_In in I as [_ I]. cbn [fst] in I. rewrite Wv in I. unfold iid_eqb in I. cbn [fst snd] in I. rewrite !Nat.eqb_refl in I. discriminate I. }
  split; intros (_ & _ & _ & _ & Q & _); exact (N (Q v Iv)).
Qed.
Definition clean_run jobs ps ls : bool := right_run jobs ps ls && match end_of jobs ps ls with Some s => overb s && nilb (facts jobs s) | None => false end.
Lemma right_two_clean : clean_run RTEx.twice right_two [] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition told3 : bool := match end_of RTEx.twice right_two [] with Some s => done_on (gw_seen (core_of s)) R 3 | None => false end.
Lemma right_two_told : told3 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(** Of the two answers in [right_two], the source of the second need not be
    shown when the gateway uses each response once; v0.1 and v0.2, which
    call the execution safe, no longer do without it. *)
Theorem row_implied : exists e, ODom RTEx.twice e /\ end_of RTEx.twice right_two [] = Some (snd e) /\ TSafe J21 (hcc_view e) /\ V2Safe (hcc_view e) /\
  (forall c, ~ TSafe J21 (without 3 c (hcc_view e)) /\ ~ V2Safe (without 3 c (hcc_view e))) /\ Safe (ODom RTEx.twice) ok st (Hidden (only 3)) (Hidden (only 3) e).
Proof.
  destruct one_hidden_safe as ([p s] & O & E & Sf). exists (p, s). cbn [snd] in E. split; [exact O|]. split; [exact E|]. pose proof (odom_dom _ _ O) as [W _]. cbn [fst snd] in W.
  pose proof right_two_clean as H. unfold clean_run, right_run in H. rewrite E in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] [H3 H4]].
  assert (T : TSafe J21 (seen s)).
  { apply (over_safe RTEx.twice s (walk_at _ _ _ W) (RTCutEx.right_desk _ H1) (overb_ok _ H3)). intros Z. apply reason_facts in Z as (f & Z). apply holds_iff in Z.
    assert (I : In f (facts RTEx.twice s)) by (apply filter_In; split; [destruct f; cbn; auto|exact Z]). destruct (facts RTEx.twice s); [destruct I|discriminate H4]. }
  split; [exact T|]. split; [exact (proj2 (proj1 (v2_same _ _ _ W (final_answers_ok _ H2))) T)|]. split; [|exact Sf].
  assert (D : done_on (gw_seen (core_of s)) R 3 = true). { pose proof right_two_told as Q. unfold told3 in Q. now rewrite E in Q. }
  intros c. destruct (row_asked _ _ _ 3 c W D) as [N1 N2]. split; intros (_ & _ & K); [exact (N1 K)|exact (N2 K)].
Qed.

(** ** One more table would do *)
Definition begun (s : desk) : list (nat * nat) := filter (fun q => negb (nilb (g_said (core_of s) (fst q)))) (flat_map (fun e => match e with ERelay i n => [(i, n)] | _ => [] end) (k_t s)).
(** With the source of each answer that has begun, whole or not, the
    observation decides [OK]: each of them has to be a forwarded pair. *)
Theorem begun_decides jobs e : Dom jobs e -> (ok e <-> forall q, In q (begun (snd e)) -> In q (fq (hcc_view e))).
Proof.
  intros D. rewrite (ok_iff _ _ D). destruct e as [p s]. cbn [snd]. change (fq (hcc_view (p, s))) with (fwd_pairs (k_t s)). unfold begun. split.
  - intros N [i n] I. apply filter_In in I as [I S]. cbn [fst] in S. apply nilb_no in S. apply in_flat_map in I as (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as -> ->.
    destruct (in_dec pair_dec (i, n) (fwd_pairs (k_t s))) as [Q|Q]; [exact Q|]. destruct N. exists i, n. split; [split; [exact I|exact Q]|exact S].
  - intros H (i & n & [I N] & S). apply N. apply H. apply filter_In. split; [|now apply nilb_no]. apply in_flat_map. exists (ERelay i n). split; [exact I|now left].
Qed.
