(** * SD-II-VI, F302 (file UTargetRT2): V-C10 in RT, [two_slashes] Safe

    A candidate hop-A protocol [x1p2]: [XTwo.x1p] with [vfull1] replaced
    by [UTargetRT.vfull2], which also accepts a request view of an OPTIONS
    target that v0.1 calls unsupported but that has an identity whose
    path is not "/" ([UTargetRT.vfull2_sound]: exactly the identities
    V-C10 makes).  [J21v := jd x1p2 h1p p1 v1of]; validity and conflict
    are [XTwoEx.J21]'s, unchanged (no conflict is relaxed).

    - [hop_a_complete2], [right_complete2], [right_safe2]: RT's layer 2
      ([RTRight.right_complete]) with [RTRight.known_targets] replaced by
      "every job's view is [vfull2]" ([Known2]); the proof is RT's with
      that one premise changed;
    - [known_known2]: [known_targets] gives [Known2] for jobs RT accepts;
    - [two_slashes_safe]: RT's [two_slashes_gap], a Gap under v0.1, is
      Safe under [J21v]: F291 / F302. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFClientConn HFServerConn HFConn RefClient RefServer HFH2AuditSession XOne XOneView XOneH1B XOneH2 XTwo XTwoEx HFH2AuditSession RefH2Watch RefH2Run RTSys RTObs RTGen RTConv RTProxy RTWay RTHops.
From FvHttp Require HFTargetUri HFH2State HFH2Control HFH2Frames RefH2 RefH2Duo RefH2Safe RefH2Pair RefH2Notes RefAim HFResource HFTranslateTarget XOneH13 XOneH1Ex SNTarget.
Import ListNotations String.StringSyntax.
Local Abbreviation U := HFUri.B.
Local Abbreviation content_of := RefH2Safe.content_of.
Local Abbreviation length := List.length.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation project := HFH2Frames.project.
Local Abbreviation Client := HFH2Control.Client.
Local Abbreviation Server := HFH2Control.Server.

From FvHttp Require RTRightEx UTarget UTargetRT HFOrigin.
From FvHttp Require Import RTRight.

Definition vfull2 := UTargetRT.vfull2.
Definition x1p2 : proto (@obs view1) view1 := Proto (fun o => o) WF (Conflict vok1 final1) (Complete vfull2 final1).
Definition J21v := jd x1p2 h1p p1 v1of.
Definition Known2 (jobs : list job) : Prop := forall j, In j jobs -> vfull2 (qv j).

Section Over2.
Variables (jobs : list job) (t : list event) (y : core).
Hypothesis X : Exec jobs t y.
Hypothesis C : CorrectProxy t y.
Local Abbreviation seen := (observed_as t y).
Local Abbreviation up := (g_up (y_g y)).
Local Abbreviation lg := (gw_seen y).
Local Abbreviation lc := (cl_seen y).
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let Ak : Asked jobs y := exec_asked _ _ _ X C.
Hypothesis E : CompleteExec t y.
Hypothesis K2 : Known2 jobs.
Let all_job := RTRight.all_job jobs t y X C E.
Let client_frame := RTRight.client_frame jobs t y X C.
Let gate_frame := RTRight.gate_frame jobs t y X C.
Let answered := RTRight.answered jobs t y X E.
Let write_source := RTRight.write_source jobs t y X C.
Let prov_in := RTRight.prov_in t y.
Let prov_length := RTRight.prov_length jobs t y X C.
Let slot_event := RTRight.slot_event jobs t y X.
Let answer_there := RTRight.answer_there jobs t y X C E.
Let read_origin := RTRight.read_origin jobs t y X.

Theorem hop_a_complete2 : Complete vfull2 final1 (hopA y).
Proof.
  destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. pose proof (RefH2Pair.ps_still _ _ _ _ _ _ _ _ (ho_client _ _ _ _ H)) as T.
  assert (Cc : covers lc (ones (wholes lc)) = true).
  { apply (k_covers jobs _ _ (kept_c _ _ _ En)). intros i e d I. exact (proj1 (all_job i (client_frame i e d I))). }
  assert (Cg : covers lg (ones (wholes lg)) = true).
  { apply (k_covers jobs _ _ (kept_g _ _ _ En)). intros i e d I. apply (all_job i). unfold gw_seen in I. destruct d; [rewrite mirror_half in I|rewrite turned_half in I]; exact (gate_frame _ _ _ I). }
  assert (Nc : forall d, told lc d = true).
  { intros d. unfold told. rewrite Cc. apply forallb_forall. intros [i e] I. cbn [fst]. destruct (all_job i (client_frame i e d I)) as (D1 & D2 & _). destruct d; assumption. }
  assert (Ng : forall d, told lg d = true).
  { intros d. unfold told. rewrite Cg. apply forallb_forall. intros [i e] I. cbn [fst]. assert (J : exists j, In (i, j) (asks jobs)) by (unfold gw_seen in I; destruct d; [rewrite mirror_half in I|rewrite turned_half in I]; exact (gate_frame _ _ _ I)).
    destruct (all_job i J) as (_ & _ & D1 & D2). destruct d; assumption. }
  assert (Fq : forall i j, In (i, j) (asks jobs) -> vfull2 (qv j)).
  { intros i j I. destruct (RefH2Safe.numbered_in _ _ _ _ I) as (Ij & _). exact (K2 _ Ij). }
  assert (Fr : forall i fs b, settled (y_g y) i = Some (fs, b) -> done_on lg HFH2State.Local i = true -> vfull2 (fnview fs b [])).
  { intros i fs b Si D. destruct (en_gw_asks _ _ _ En _ D) as (_ & j & Ij & _). destruct (asked_job _ _ _ _ _ _ _ _ T Ij) as (J & _). destruct (RefH2Duo.job_facts _ J) as (m & M & _).
    destruct (tr_fit _ _ _ _ _ _ T _ _ _ _ _ Si Ij M) as (r & -> & _). unfold vfull2, UTargetRT.vfull2, fnview. cbn [vm vrole vt vf vc vtr]. repeat split; discriminate. }
  split.
  - split; [split; discriminate|]. split; [split; [exact (Nc _)|exact (Ng _)]|]. split; [split; [exact (Ng _)|exact (Nc _)]|].
    split; [intros v I; apply (a_rq _ _ _ En) in I as (? & ? & ? & _ & _ & ->); discriminate|]. split; [intros v I; apply (a_rr _ _ _ En) in I as (? & ? & ? & ? & _ & _ & ->); discriminate|].
    split; [|split; [|split; split]].
    + intros v b I. apply (a_rq _ _ _ En) in I as (n & i & j & Ij & D & ->). intros [= <-]. apply in_map_iff. exists (Wr (i, 0) (Some i) (qv j)). split; [reflexivity|]. apply (a_wq _ _ _ En). exists i, j. split; [exact Ij|]. split; [apply (all_job i); eauto|reflexivity].
    + intros v b I. apply (a_rr _ _ _ En) in I as (n & i & fs & bd & Si & D & ->). intros [= <-]. apply in_map_iff. exists (Wr (i, 0) (Some i) (fnview fs bd [])). split; [reflexivity|]. apply (a_wr _ _ _ En). exists i, fs, bd. split; [exact Si|]. split; [exact (proj1 (en_cl_answers _ _ _ En _ D))|reflexivity].
    + intros v I. apply (a_wq _ _ _ En) in I as (i & j & Ij & _ & ->). exact (Fq _ _ Ij).
    + intros v I. apply (a_rq _ _ _ En) in I as (n & i & j & Ij & _ & ->). exact (Fq _ _ Ij).
    + intros v I. apply (a_wr _ _ _ En) in I as (i & fs & bd & Si & D & ->). exact (Fr _ _ _ Si (proj1 (en_gw_answers _ _ _ En _ D))).
    + intros v I. apply (a_rr _ _ _ En) in I as (n & i & fs & bd & Si & D & ->). exact (Fr _ _ _ Si (proj1 (en_gw_answers _ _ _ En _ (proj1 (en_cl_answers _ _ _ En _ D))))).
  - assert (Kj : forall i, In i (wkeys (rqs (hopA y))) -> exists j, In (i, j) (asks jobs)).
    { intros i I. apply (a_wkeys _ _ _ En) in I. destruct (en_cl_asks _ _ _ En _ I) as (j & Ij & _). eauto. }
    split; [|split; [|split; [|split; [|split]]]].
    + intros i I. exists Ended. split; [|reflexivity]. apply (k_ccq _ _ _ (kept_c _ _ _ En)). exact (proj1 (all_job i (Kj i I))).
    + intros i I. exists Ended. split; [|reflexivity]. apply (k_ccr _ _ _ (kept_c _ _ _ En)). exact (proj1 (proj2 (all_job i (Kj i I)))).
    + intros i I. left. destruct (all_job i (Kj i I)) as (_ & _ & G1 & G2). split; [now apply (a_rkeys _ _ _ En)|]. split; intros i' [<-|[]]; exists Ended; (split; [|reflexivity]).
      * exact (k_ccq _ _ _ (kept_g _ _ _ En) _ G1).
      * exact (proj2 (k_ccr _ _ _ (kept_g _ _ _ En) _) G2).
    + intros v I. left. apply (a_wq _ _ _ En) in I as (i & j & Ij & _ & ->). destruct (all_job i (ex_intro _ j Ij)) as (_ & _ & G1 & _). destruct (a_rq_in _ _ _ En _ _ Ij G1) as (n & I). eexists. split; [exact I|reflexivity].
    + intros v I. left. apply (a_wr _ _ _ En) in I as (i & fs & bd & Si & D & ->). destruct (en_gw_answers _ _ _ En _ D) as (G1 & _). destruct (en_gw_asks _ _ _ En _ G1) as (_ & j & Ij & _). destruct (all_job i (ex_intro _ j Ij)) as (_ & G2 & _). destruct (a_rr_in _ _ _ En _ _ _ Si G2) as (n & I). eexists. split; [exact I|reflexivity].
    + intros i I. apply (k_ccr _ _ _ (kept_c _ _ _ En)) in I. destruct (en_cl_answers _ _ _ En _ I) as (_ & _ & fs & bd & Si & _ & Nt). destruct (a_rr_in _ _ _ En _ _ _ Si I) as (n & I'). eexists. split; [exact I'|]. split; [reflexivity|]. reflexivity.
Qed.

Theorem right_complete2 : TComplete J21v seen.
Proof.
  destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En.
  split; [exact hop_a_complete2|]. split; [exact (hop_b_complete _ _ _ X Ak answered)|].
  split; [|split; [|split; [|split; [|split]]]].
  - apply Nat.eqb_eq. rewrite <- (length_map snd), pairs_fwds, (proj1 (fa_fwds _ _ F)). apply length_seq.
  - apply Nat.eqb_eq. exact prov_length.
  - intros v I. destruct (write_source _ I) as (i & s & W & S). exists s. exact (prov_in _ _ _ I W S).
  - intros i I. apply (a_rkeys _ _ _ En) in I. destruct (en_gw_asks _ _ _ En _ I) as (_ & j & Ij & Fu).
    assert (W : whole (y_g y) i <> None).
    { rewrite gw_q in Fu. unfold whole, asked. rewrite (RefH2Duo.full_ended _ _ _ Fu). destruct (full_heads _ _ _ Fu) as [-> _]. discriminate. }
    apply (ce_settled _ _ E) in W. destruct (slot (y_g y) i) as [a|] eqn:S; [|now destruct W]. destruct (slot_event _ _ S) as (e & Ie & Z & Fd). destruct e as [| | | |i' n|i'|i' n]; try discriminate Z; injection Z as ->.
    + left. exists n. exact (cp_relay _ _ C _ _ Ie).
    + right. pose proof (fa_true _ _ F _ Ie) as (fs & bd & st & _ & _ & S'). pose proof (answer_there _ _ _ Ij S') as A. eexists. split; [exact A|]. split; [reflexivity|]. split; [|reflexivity]. apply (prov_in _ i); [exact A|reflexivity|]. unfold src_of. now rewrite Fd.
    + left. exists n. exact (cp_replace _ _ C _ _ Ie).
  - intros (i & n & x & v & I & Ix & Kx & Iv & Kv & N & _). exact (N (asked_same _ _ _ X Ak _ En _ _ _ _ I Ix Kx Iv Kv)).
  - intros x I _ b Sx. pose proof I as I0. destruct (read_row _ _ _ _ X I) as (n & Kx & Sx' & L). rewrite Sx in Sx'. injection Sx' as ->.
    destruct (fwd_pair_of _ _ _ n X) as (i & Fw); [rewrite <- answered; exact L|]. destruct (ce_used _ _ E _ _ Fw) as (k & [R|R]).
    + left. destruct (relayed_as _ _ _ X C Ak _ _ R) as (Fk & q & r & a & Fe & _ & S & _). destruct (sent_on_as _ _ _ X Ak _ _ Fk) as (j & _ & _ & Ij & _). pose proof (answer_there _ _ _ Ij S) as A. eexists. split; [exact A|]. apply (prov_in _ k); [exact A|reflexivity|].
      unfold src_of. rewrite (settled_once _ (fa_once _ _ F) k _ R eq_refl), (read_origin _ _ _ Fe). reflexivity.
    + right. left. pose proof (fa_true _ _ F _ R) as (q & r & st & Fe & _). cbn [fd observed_as]. unfold fates. apply in_flat_map. eexists. split; [exact R|]. cbn beta iota. rewrite (read_origin _ _ _ Fe). now left.
Qed.
End Over2.

Theorem right_safe2 jobs t y : Known2 jobs -> Exec jobs t y -> CorrectProxy t y -> CompleteExec t y -> TSafe J21v (observed_as t y).
Proof.
  intros K X C E. destruct (RTRight.right_consistent _ _ _ X C) as [W N]. split; [exact W|]. split; [exact N|]. exact (right_complete2 _ _ _ X C E K).
Qed.

Theorem two_slashes_safe : RTRightEx.outcome RTRightEx.slashed RTRightEx.two_slashes (fun t y => CorrectProxy t y /\ CompleteExec t y /\ TSafe J21v (observed_as t y)).
Proof.
  apply (RTRightEx.outcome_of _ _ _ _ (fun t y => RTRightEx.correct t y && RTRightEx.over t y)); [vm_compute; reflexivity|]. intros t y G X H. apply andb_true_iff in H as [H1 H2]. apply RTRightEx.correct_ok in H1. apply RTRightEx.over_ok in H2.
  split; [exact H1|]. split; [exact H2|]. apply (right_safe2 RTRightEx.slashed); [|exact X|exact H1|exact H2].
  intros j [<-|[]]. apply UTargetRT.fullb2_ok. vm_compute. reflexivity.
Qed.

(** Where v0.1 already sees every job's target, so does [J21v]. *)
Theorem known_known2 jobs : known_targets jobs -> (forall j, In j jobs -> job_ok j = true) -> Known2 jobs.
Proof. intros K J [[[m a] p] b] I. apply UTargetRT.vfull1_2. exact (job_full jobs m a p b K I (J _ I)). Qed.

(** The same execution is still a Gap under [XTwoEx.J21]. *)
Theorem two_slashes_both : RTRightEx.outcome RTRightEx.slashed RTRightEx.two_slashes (fun t y => TGap J21 (observed_as t y) /\ TSafe J21v (observed_as t y)).
Proof.
  destruct RTRightEx.two_slashes_gap as (t & y & G & X & _ & _ & Gp). destruct two_slashes_safe as (t' & y' & G' & _ & _ & _ & S).
  rewrite G in G'. injection G' as <- <-. exists t, y. split; [exact G|split; [exact X|split; [exact Gp|exact S]]].
Qed.
