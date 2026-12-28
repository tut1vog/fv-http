(** * SD-TR-II: responses begun, and requests under way, in HCC-X's new observation (TR13 to TR17)

    [UObsD.obsD_of] adds to v0.2's observation: every answer that has begun,
    with the response it was made from (V-16); for every stream that the
    client began, whether it is over at each end (V-17); the requests that
    the gateway gave up, and those whose answer it has decided.

    [DMis]: an answer that has begun was made from a response that was read
    for another request.  [mis_exactly]: in the first round's domain that is
    the case if and only if the execution is not [TRMach.OK], the answer
    written to the end or not, reset or not.

    [DDone]: every stream is over; no request upstream waits; every request
    was sent on, answered or given up; every response was used or dropped.
    [done_settled]: then the execution is [Settled], whatever the gateway
    chose.  [settled_done]: the converse, for a right gateway.  (A wrong
    one may use up a response on a stream that it has written nothing on.)

    [new_right]: so a judge that says Safe only if there is no [DMis] and
    [DDone] holds is right about [OK] and [Settled].  Neither mentions a
    message read whole by its reader, nor a request that the origin has not
    read: what v0.2 asks beyond [Settled] is not needed for this.

    [regression], [regression_more]: the verdicts on RT's and SD-TR's runs. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn XOne XOneView XOneH1B XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTGen RTHops RTRight RTProxy RTAbort RTAbortObs RTAbortEx RTSettled RTCutEx RTOver RTOverEx TRObs TRMach TRRun TRSettle TRSource TREx TRHcc.
From FvHttp Require RTEx RTRightEx RefH2 RefH2Duo RefH2Safe UBegun UV02T UObsD.
Import ListNotations.
Import (notations) RTSys.
Local Abbreviation L := HFH2State.Local.
Local Abbreviation R := HFH2State.Remote.
Local Abbreviation J := UV02T.J21q.
Local Abbreviation cut := UObsD.od_cut.
Local Abbreviation length := List.length.
Definition new_view (e : exe) : UObsD.obsD := UObsD.obsD_of (snd e).

(** ** Conditions on the observation *)
Local Abbreviation DMis := UObsD.DMis.
Local Abbreviation DDone := UObsD.DDone.

(** ** Misdelivery *)
Lemma relay_row jobs t x i n : Reach jobs t (x_core x) -> (In (ERelay i n) t <-> exists b, UBegun.bsrc_of t x i = UBegun.BRelay n b).
Proof.
  intros X. pose proof (fa_once _ _ (proj1 (exec_facts _ _ _ X))) as O. unfold UBegun.bsrc_of. split.
  - intros I. rewrite (settled_once _ O i _ I eq_refl). eauto.
  - intros (b & E). destruct (find (settled_by i) t) as [e|] eqn:Fd; [|destruct (failed x i); discriminate E]. apply find_some in Fd as [I S].
    destruct e as [| | | |k m|k|k m]; try discriminate S; cbn [settled_by] in S; [|discriminate E|discriminate E]. apply Nat.eqb_eq in S. subst k. injection E as -> _. exact I.
Qed.
Lemma begun_row s r : In r (UObsD.od_begun (UObsD.obsD_of s)) -> g_said (x_core (k_x s)) (UBegun.b_stream r) <> [] /\ UBegun.b_src r = UBegun.bsrc_of (k_t s) (k_x s) (UBegun.b_stream r).
Proof. intros I. destruct (UBegun.row_said _ _ _ _ I) as (A & B & C). split; [now rewrite <- A|exact C]. Qed.
Theorem mis_wrong jobs s : At jobs s -> (DMis (UObsD.obsD_of s) <-> Wrong s).
Proof.
  intros A. pose proof (run_reach _ _ _ _ (desk_run _ _ A)) as X. split.
  - intros (r & n & b & I & E & N). destruct (begun_row _ _ I) as [S Q]. exists (UBegun.b_stream r), n. split; [|exact S]. split; [|exact N]. apply (relay_row _ _ _ _ _ X). exists b. congruence.
  - intros (i & n & [I N] & S). apply (relay_row _ _ _ _ _ X) in I as (b & E). pose proof (proj2 (UObsD.begunD_all s i) S) as K. apply in_map_iff in K as (r & <- & K). exists r, n, b. split; [exact K|]. split; [|exact N]. now rewrite (proj2 (begun_row _ _ K)).
Qed.
Theorem mis_exactly jobs e : Dom jobs e -> (~ ok e <-> DMis (new_view e)).
Proof.
  intros D. pose proof (mis_wrong jobs (snd e) (walk_at _ _ _ (proj1 D))) as M. destruct D as [W _]. pose proof (walk_exactly _ _ _ W) as K. rewrite (misdelivered_iff _ _ _ (walk_reach _ _ _ W)) in K. unfold new_view, ok, Wrong in *. rewrite M. exact K.
Qed.

(** ** Nothing owed *)
(** The gateway reads on a stream only heads and content that the client
    wrote there. *)
Definition plain_wire (l : wire) : Prop := forall i e, In (i, Piece e) l -> RefH2Safe.event_of e <> [].
Definition plain_read (y : core) : Prop := forall i e, In (i, e) (half R (w_seen (g_watch y))) -> RefH2Safe.event_of e <> [].
Lemma next_plain h b es n e : next_unit h b es n = Some e -> RefH2Safe.event_of e <> [].
Proof. unfold next_unit. destruct es; [intros [= <-]; discriminate|]. destruct (_ || _); [discriminate|]. intros [= <-]. discriminate. Qed.
Lemma run_plain jobs t u x : Run jobs t u x -> plain_wire (x_up x) /\ plain_read (x_core x).
Proof.
  induction 1 as [x B|t u x a x' es ns Rn [H1 H2] A].
  - unfold begin in B. destruct (start jobs) as [y|] eqn:S; [|discriminate]. injection B as <-. unfold start in S. destruct (mux_client jobs) as [c|]; [|discriminate]. destruct gate_link as [k|] eqn:G; [|discriminate]. injection S as <-. vm_compute in G. injection G as <-.
    split; intros i e I; destruct I.
  - assert (Say : forall os z x0, c_does x os z (x_down x) = Some (x0, es, ns) -> plain_wire z -> plain_wire (x_up x0) /\ plain_read (x_core x0)).
    { intros os z x0 E Z. unfold c_does in E. destruct (noted _ _ _); [|discriminate]. injection E as <- _ _. split; [exact Z|exact H2]. }
    assert (Gs : forall os up dn x0, g_does x os up dn = Some (x0, es, ns) -> plain_wire up -> (forall i e, In (i, e) (half R os) -> RefH2Safe.event_of e <> []) -> plain_wire (x_up x0) /\ plain_read (x_core x0)).
    { intros os up dn x0 E Z Q. unfold g_does in E. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection E as <- _ _. split; [exact Z|]. unfold plain_read. cbn [x_core]. change (g_watch (put_g (x_core x) w)) with w.
      unfold noted in N. destruct (takes_ _ _ _); [|discriminate]. injection N as <-. cbn [w_seen]. intros i e I. unfold half in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [exact (H2 i e I)|exact (Q i e I)]. }
    destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A.
    + destruct (allowed x m) eqn:U; [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- _ _. destruct (upward_h2 _ _ _ _ (allowed_up _ _ U) S) as [_ Eg]. split; [exact H1|]. unfold plain_read, g_watch, watch_of in *. cbn [on_core x_core]. now rewrite Eg.
    + destruct (job_of jobs i) as [j|]; [|discriminate]. destruct (job_ok j); [|discriminate]. destruct (next_unit _ _ _ _) as [e|] eqn:Nx; [|discriminate]. apply (Say _ _ _ A). intros k f I. apply in_app_or in I as [I|[I|[]]]; [exact (H1 k f I)|]. injection I as _ <-. exact (next_plain _ _ _ _ _ Nx).
    + apply (Say _ _ _ A). intros k f I. apply in_app_or in I as [I|[I|[]]]; [exact (H1 k f I)|discriminate I].
    + destruct (x_down x) as [|[i u'] l]; [discriminate|]. unfold c_does in A. destruct (noted _ _ _); [|discriminate]. injection A as <- _ _. split; [exact H1|exact H2].
    + destruct (whole _ i) as [v|]; [|discriminate]. destruct (answer_of x i) as [[fs b]|]; [|discriminate]. destruct (next_unit _ _ _ _) as [e|]; [|discriminate]. apply (Gs _ _ _ _ A H1). intros k f I. destruct I.
    + apply (Gs _ _ _ _ A H1). intros k f I. destruct I.
    + destruct (x_up x) as [|[i u'] l] eqn:D; [discriminate|]. apply (Gs _ _ _ _ A); [intros k f I; exact (H1 k f (or_intror I))|]. intros k f I. destruct u' as [e|]; cbn [reads_] in I; [destruct (member _ _)|destruct (shut _ _)]; try (now destruct I). destruct I as [I|[]]. injection I as _ <-. exact (H1 i e (or_introl eq_refl)).
    + destruct (x_shut x); [discriminate|]. injection A as <- _ _. split; assumption.
    + destruct (_ && _); [|discriminate]. injection A as <- _ _. split; assumption.
    + destruct (whole _ i) as [[fs b]|]; [|discriminate]. destruct (answer_of x i); [discriminate|]. destruct (_ && _); [|discriminate]. injection A as <- _ _. split; assumption.
    + destruct (answer_of x i); [discriminate|]. destruct (fetched _ n); [|discriminate]. injection A as <- _ _. split; assumption.
Qed.
Lemma projects l i e : In (i, e) l -> RefH2Safe.event_of e <> [] -> project i l <> [].
Proof.
  intros I N Z. destruct (RefH2Safe.event_of e) as [|f z] eqn:E; [now destruct N|]. assert (Q : In f (project i l)) by (unfold project; apply in_flat_map; exists (i, e); split; [exact I|]; unfold for_stream; cbn [fst snd]; rewrite Nat.eqb_refl; destruct e as [[]| |]; cbn in E |- *; try discriminate E; injection E as <- <-; now left).
  rewrite Z in Q. destruct Q.
Qed.
Lemma client_sent jobs s i e : At jobs s -> In (i, e) (half L (gw_seen (x_core (k_x s)))) -> exists e', In (i, e') (half L (cl_seen (x_core (k_x s)))).
Proof.
  intros A I. pose proof (desk_run _ _ A) as Rn. destruct (hd_asks _ _ _ (run_held _ _ _ _ Rn) i) as [_ (z & Z)]. rewrite <- half_read in Z. change (c_said (x_core (k_x s)) i) with (project i (half L (cl_seen (x_core (k_x s))))) in Z.
  destruct (project i (half L (cl_seen (x_core (k_x s))))) as [|e' q] eqn:P; [|exact (project_in _ _ _ _ P)]. exfalso. symmetry in Z. apply app_eq_nil in Z as [Z _].
  refine (projects _ _ _ I _ Z). apply (proj2 (run_plain _ _ _ _ Rn) i e). unfold gw_seen in I. rewrite mirror_half in I. exact I.
Qed.
Theorem done_settled jobs e : FDom jobs e -> DDone (new_view e) -> st e.
Proof.
  destruct e as [p s]. intros [[W _] Fi] [T1 T2 T3 T4]. unfold new_view, st in *. cbn [fst snd] in *. pose proof (walk_at _ _ _ W) as A. pose proof (walk_reach _ _ _ W) as X. pose proof (ends_any _ _ _ W Fi) as En.
  destruct (proj1 (UObsD.startedD_settled s) T1) as (C1 & C2 & C3). constructor.
  - exact C1.
  - exact C2.
  - intros i e I. destruct (client_sent _ _ _ _ A I) as (e' & I'). exact (C3 i e' I').
  - destruct T2 as [Z|Z]; [now left|right]. apply Nat.le_antisymm; [exact (Nat.le_trans _ _ _ (proj2 (proj2 (log_le _ _ _ X))) (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (proj1 (proj2 (log_le _ _ _ X)))) (proj1 (log_le _ _ _ X))))|].
    exact (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (eq_sym (on_length _ _ _ (RTHops.sent_on _ _ _ X)))) (Nat.le_trans _ _ _ Z (Nat.eq_le_incl _ _ (on_length _ _ _ (got_on _ _ _ X))))).
  - intros i D. destruct (T3 i (proj2 (a_rkeys _ _ _ En i) D)) as [Q|[Q|Q]]; [now left|right; right; exact Q|right; left; exact (proj2 (proj1 (UObsD.decided_iff s i) Q))].
  - exact (disposed_used _ _ _ W T4).
Qed.
Theorem settled_done jobs e : FDom jobs e -> RightDesk (snd e) -> st e -> DDone (new_view e).
Proof.
  destruct e as [p s]. intros [[W _] Fi] C St. unfold new_view, st in *. cbn [fst snd] in *. pose proof (walk_at _ _ _ W) as A. pose proof (desk_run _ _ A) as Rn. pose proof (walk_reach _ _ _ W) as X. pose proof (ends_any _ _ _ W Fi) as En.
  pose proof (desk_correct _ _ A C) as Ca. pose proof (proj1 (exec_facts _ _ _ X)) as F. pose proof St as [S1 S2 S3 S4 S5 S6]. constructor.
  - exact (UObsD.settled_flags s St).
  - destruct S4 as [Z|Z]; [now left|right]. exact (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (on_length _ _ _ (RTHops.sent_on _ _ _ X))) (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (eq_sym Z)) (Nat.eq_le_incl _ _ (eq_sym (on_length _ _ _ (got_on _ _ _ X)))))).
  - intros i I. apply (a_rkeys _ _ _ En) in I. destruct (S5 i I) as [Q|[Q|Q]]; [now left|right; right|right; left; exact Q]. apply UObsD.decided_iff. split; [|exact Q]. destruct (has_frame _ _ _ I) as (e & I'). exact (client_sent _ _ _ _ A I').
  - intros v I _. change (In v (r (rsp (xone (hopB (k_t s) (x_core (k_x s))))))) in I. destruct (read_row _ _ _ _ X I) as (n & Kx & Sx & Ln).
    assert (Un : (exists i, In (i, n) (unsent (k_t s) (k_u s) (x_core (k_x s)))) -> Disposed J (cut (UObsD.obsD_of s)) v) by (intros (i & K); exact (unsent_disposed _ _ _ _ _ _ _ Rn Ca K I Sx)).
    assert (Cu : forall i, In (i, n) (fwd_pairs (k_t s)) -> done_on (gw_seen (x_core (k_x s))) R i = false -> cut_off (x_core (k_x s)) i = true).
    { intros i K D. unfold cut_off. rewrite D, andb_true_r. destruct (has_frame _ _ _ (gate_asked _ _ _ _ _ _ Rn K)) as (e & I'). pose proof (S3 i e I') as Z. unfold closed_at in Z. rewrite D, andb_false_r, orb_false_r in Z. exact Z. }
    destruct (S6 n Ln) as [U|U].
    + apply uses_in in U as (i & [Rl|Rp]).
      * pose proof (use_pair _ C _ _ (or_introl Rl)) as K. destruct (done_on (gw_seen (x_core (k_x s))) R i) eqn:D.
        -- intros b E. rewrite Sx in E. injection E as <-. left. destruct (en_gw_answers _ _ _ En _ D) as (_ & fs & bd & S & _). assert (Iw : In (Wr (i, 0) (Some i) (fnview fs bd [])) (w (rsp (hopA_cut (x_core (k_x s)))))) by (apply (a_wr _ _ _ En); exists i, fs, bd; auto).
           eexists. split; [exact Iw|]. cbn [wi]. destruct (write_known _ _ A C _ Iw) as (i' & fs' & b' & c & _ & _ & E & P & Q). injection E as <- _ _. cbn [wi] in P. unfold source_cut, src_of in Q.
           rewrite (settled_once _ (fa_once _ _ F) i _ Rl eq_refl) in Q. pose proof (fa_true _ _ F _ Rl) as (q & r0 & ? & Fe & _). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & _). rewrite (proj1 (source_found _ _ _ _ _ _ X G)) in Q. injection Q as <-. exact P.
        -- apply Un. exists i. apply filter_In. split; [|exact (Cu _ K D)]. apply in_or_app. left. apply in_flat_map. eexists. split; [exact Rl|now left].
      * intros b E. rewrite Sx in E. injection E as <-. right. left. cbn [UObsD.obsD_of cut observed_cut fd]. unfold fates_cut. apply in_or_app. left. unfold fates. apply in_flat_map. eexists. split; [exact Rp|]. cbn beta iota.
        pose proof (fa_true _ _ F _ Rp) as (q & r0 & ? & Fe & _). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & _). rewrite (proj1 (source_found _ _ _ _ _ _ X G)). now left.
    + apply dropped_in in U as (i & Nd). apply Un. exists i. apply filter_In. split; [|exact (Cu _ (proj1 (ca_drops _ _ _ Ca _ _ Nd)) (dropped_unsaid _ _ A _ _ Nd))]. apply in_or_app. right. apply in_flat_map. eexists. split; [exact Nd|now left].
Qed.

(** ** What a judge may conclude (TR15, TR16) *)
Theorem new_right jobs o : Some_ (FDom jobs) new_view o ->
  (~ DMis o -> DDone o -> Safe (FDom jobs) ok st new_view o) /\ (DMis o -> Viol (FDom jobs) ok new_view o).
Proof.
  intros S. split.
  - intros N T. split; [exact S|]. intros e [D E]. subst o. split; [|exact (done_settled jobs e D T)]. destruct (ok_dec (fst e)) as [K|K]; [exact K|]. destruct N. exact (proj1 (mis_exactly _ _ (proj1 D)) K).
  - intros M. split; [exact S|]. intros e [D E]. subst o. exact (proj2 (mis_exactly _ _ (proj1 D)) M).
Qed.
(** For a right gateway nothing is left to chance: safe if and only if
    settled. *)
Theorem new_exactly jobs e : FDom jobs e -> RightDesk (snd e) -> ~ DMis (new_view e) /\ (DDone (new_view e) <-> st e).
Proof.
  intros D C. split; [|split; [exact (done_settled jobs e D)|exact (settled_done jobs e D C)]].
  intros M. pose proof (walk_at _ _ _ (proj1 (proj1 D))) as A. apply (mis_wrong jobs (snd e) A) in M as (i & n & [I N] & _). exact (N (cp_relay _ _ (rd_choices _ C) _ _ I)).
Qed.

(** ** The runs (TR14) *)
Definition misb (o : UObsD.obsD) : bool := existsb (fun r => match UBegun.b_src r with UBegun.BRelay n _ => negb (existsb (fun q => (fst q =? UBegun.b_stream r) && (snd q =? n)) (fq (cut o))) | _ => false end) (UObsD.od_begun o).
Lemma misb_ok o : misb o = true <-> DMis o.
Proof.
  unfold misb, DMis. rewrite existsb_exists. split.
  - intros (r & I & E). destruct (UBegun.b_src r) as [n b| | | |] eqn:S; try discriminate E. exists r, n, b. split; [exact I|]. split; [exact S|]. intros Q. apply negb_true_iff in E. apply Bool.not_true_iff_false in E. apply E. apply existsb_exists. exists (UBegun.b_stream r, n). split; [exact Q|]. cbn. now rewrite !Nat.eqb_refl.
  - intros (r & n & b & I & S & N). exists r. split; [exact I|]. rewrite S. apply negb_true_iff. apply Bool.not_true_iff_false. intros E. apply existsb_exists in E as ([a c] & Q & E). cbn in E. apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst a c. exact (N Q).
Qed.
Definition fateb (o : UObsD.obsD) (v : @rrec hv) : bool :=
  match rs v with None => true | Some b =>
    existsb (fun y => existsb (fun q => iid_eqb (fst q) (wi y) && match snd q with Relayed c => iid_eqb c b | Local => false end) (fr (cut o))) (w (rsp (ta (cut o)))) ||
    existsb (fun q => iid_eqb (fst q) b && match snd q with Replaced => true | Abandoned => false end) (fd (cut o)) ||
    (existsb (fun q => iid_eqb (fst q) b && match snd q with Abandoned => true | Replaced => false end) (fd (cut o)) &&
     existsb (fun q => match rk v with Some k => snd q =? k | None => false end && match lookup (sr (ta (cut o))) (fst q), lookup (cr (ta (cut o))) (fst q) with Some Aborted, _ | _, Some Aborted => true | _, _ => false end) (fq (cut o))) end.
Definition doneb (o : UObsD.obsD) : bool :=
  forallb UObsD.all_flags (UObsD.od_started o) && (hclose (tb (cut o)) || (length (bw (hq (tb (cut o)))) <=? length (br (hr (tb (cut o)))))) &&
  forallb (fun i => existsb (fun q => fst q =? i) (fq (cut o)) || held i (UObsD.od_left o) || held i (UObsD.od_decided o)) (rkeys (rqs (ta (cut o)))) &&
  forallb (fateb o) (r (rsp (ob J (cut o)))).
Lemma held_in i l : held i l = true -> In i l.
Proof. unfold held. intros E. apply existsb_exists in E as (j & I & E). apply Nat.eqb_eq in E. now subst j. Qed.
Lemma iid_is a b : iid_eqb a b = true -> a = b.
Proof. unfold iid_eqb. destruct a, b. cbn [fst snd]. rewrite andb_true_iff, !Nat.eqb_eq. intros [-> ->]. reflexivity. Qed.
Lemma doneb_ok o : doneb o = true -> DDone o.
Proof.
  unfold doneb. rewrite !andb_true_iff, !forallb_forall. intros [[[H1 H2] H3] H4]. constructor.
  - exact H1.
  - apply orb_true_iff in H2 as [Z|Z]; [now left|right; now apply Nat.leb_le].
  - intros i I. apply H3 in I. rewrite !orb_true_iff in I. destruct I as [[I|I]|I]; [left|right; left; exact (held_in _ _ I)|right; right; exact (held_in _ _ I)].
    apply existsb_exists in I as ([j n] & Q & E). apply Nat.eqb_eq in E. cbn in E. subst j. eauto.
  - intros v I _ b E. apply H4 in I. unfold fateb in I. rewrite E in I. rewrite !orb_true_iff in I. destruct I as [[I|I]|I].
    + left. apply existsb_exists in I as (y & Iy & I). apply existsb_exists in I as ([a c] & Iq & I). cbn [fst snd] in I. apply andb_true_iff in I as [I1 I2]. apply iid_is in I1 as ->. destruct c as [c|]; [|discriminate I2]. apply iid_is in I2 as ->. exists y. split; [exact Iy|exact Iq].
    + right. left. apply existsb_exists in I as ([a c] & Iq & I). cbn [fst snd] in I. apply andb_true_iff in I as [I1 I2]. apply iid_is in I1 as ->. destruct c; [exact Iq|discriminate I2].
    + right. right. apply andb_true_iff in I as [I K]. split.
      * apply existsb_exists in I as ([a c] & Iq & I). cbn [fst snd] in I. apply andb_true_iff in I as [I1 I2]. apply iid_is in I1 as ->. destruct c; [discriminate I2|exact Iq].
      * apply existsb_exists in K as ([kA kB] & Iq & K). cbn [fst snd] in K. apply andb_true_iff in K as [K1 K2]. destruct (rk v) as [k|] eqn:Ek; [|discriminate K1]. apply Nat.eqb_eq in K1. subst kB. exists kA, k. split; [reflexivity|]. split; [exact Iq|].
        change (sr (oa J (cut o))) with (sr (ta (cut o))). change (cr (oa J (cut o))) with (cr (ta (cut o))).
        destruct (lookup (sr (ta (cut o))) kA) as [[]|]; destruct (lookup (cr (ta (cut o))) kA) as [[]|]; try discriminate K2; auto.
Qed.
Definition new_at jobs ps ls := match end_of jobs ps ls with Some s => let o := UObsD.obsD_of s in Some (misb o, doneb o) | None => None end.
Local Abbreviation one := RTRightEx.one.
Local Abbreviation post := RTRightEx.post.
Inductive verdict := VSafe | VViol | VGap.
Definition judged (o : UObsD.obsD) : verdict := if misb o then VViol else if doneb o then VSafe else VGap.
(** The run ends in an execution of the domain with this verdict, and the
    verdict is the right one over all executions that look the same. *)
Definition Judged jobs ps ls (v : verdict) : Prop := exists e, end_of jobs ps ls = Some (snd e) /\ FDom jobs e /\ judged (new_view e) = v /\
  match v with VSafe => Safe (FDom jobs) ok st new_view (new_view e) | VViol => Viol (FDom jobs) ok new_view (new_view e) | VGap => ok e /\ ~ st e end.
Definition judge_run jobs ps ls : option (verdict * bool) := match end_of jobs ps ls with Some s => Some (judged (UObsD.obsD_of s), final_answers (k_x s)) | None => None end.
Lemma judged_by jobs ps ls v a b : labels jobs ps ls = Some (a, b) -> judge_run jobs ps ls = Some (v, true) -> (v = VGap -> b = false) -> Judged jobs ps ls v.
Proof.
  intros Lb R G. destruct (labels_ok _ _ _ _ _ Lb) as (s & E & p & D & K & S). unfold judge_run in R. rewrite E in R. injection R as V F. exists (p, s). assert (Fd : FDom jobs (p, s)) by exact (conj D (final_answers_ok _ F)).
  split; [exact E|]. split; [exact Fd|]. split; [exact V|]. pose proof (new_right jobs (new_view (p, s)) (ex_intro _ (p, s) (actual _ _ _ Fd))) as [Rs Rv].
  unfold judged in V. change (UObsD.obsD_of s) with (new_view (p, s)) in V. destruct (misb (new_view (p, s))) eqn:M.
  - subst v. apply Rv. now apply misb_ok.
  - assert (N : ~ DMis (new_view (p, s))) by (intros Z; apply misb_ok in Z; congruence). destruct (doneb (new_view (p, s))) eqn:Dn; subst v.
    + exact (Rs N (doneb_ok _ Dn)).
    + split; [|intros Z; apply S in Z; rewrite (G eq_refl) in Z; discriminate Z]. destruct (ok_dec p) as [Q|Q]; [exact Q|]. destruct N. exact (proj1 (mis_exactly _ _ D) Q).
Qed.
Definition right_begun := two_up ++ [relay 1 0; relay 3 1] ++ heads.      (* right, not finished *)
Definition crossed_unsent := two_up ++ [relay 3 0; relay 1 1] ++ all_reset. (* chosen wrongly, nothing delivered *)
(** V-16's and V-17's runs. *)
Theorem regression :
  Judged RTEx.twice half_right [] VSafe /\ Judged RTEx.twice half_wrong [] VViol /\ Judged RTEx.twice begun_wrong [] VViol /\
  Judged RTEx.twice right_begun [] VGap /\ Judged RTEx.twice crossed_unsent [] VSafe /\
  Judged post cancel_half [] VSafe /\ Judged post (firstn 5 cancel_half) [] VGap /\ Judged one cancel_unsent [1] VSafe /\ Judged one cancel_unsent [] VGap /\
  Judged one cancel_reading [] VSafe /\ Judged one closed_untaken [] VSafe.
Proof.
  repeat match goal with |- _ /\ _ => split end.
  all: eapply judged_by; [vm_compute; reflexivity|vm_compute; reflexivity|intros Z; first [discriminate Z|reflexivity]].
Qed.
(** The other runs with resets, a close or a wrong choice. *)
Theorem regression_more :
  Judged RTEx.twice right_two [] VSafe /\ Judged RTEx.twice crossed_two [] VViol /\ Judged RTEx.twice doubled_two [] VViol /\ Judged RTEx.twice misrouted [] VViol /\
  Judged one cancel_sent [] VSafe /\ Judged one cancel_settled [] VSafe /\ Judged one cancel_late [] VSafe /\ Judged one closed_early [] VSafe /\ Judged one closed_reset [] VSafe /\ Judged one closed_half [] VSafe.
Proof.
  repeat match goal with |- _ /\ _ => split end.
  all: eapply judged_by; [vm_compute; reflexivity|vm_compute; reflexivity|intros Z; first [discriminate Z|reflexivity]].
Qed.
