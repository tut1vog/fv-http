(** * MT-F13-MT-F15, MT55, MT56, MT59 (file MTBaseline): fixed HTTP baselines, their reach, and what SD sees of them

    MT-F13.  [MTHttpCrit.CommitOK Rq] is a template: the relation [Rq]
    between a committed request and a received write decides what is
    checked.  Three fixed baselines, each with its normative source:
    - [CountIntegrity] ([Rq_count], always true): the back end commits no
      more requests than it received writes ([count_iff]);
    - [CommitCorrespondence] ([Rq_view]): the i-th committed request has
      the method, target and content of the i-th write, the view of
      [ReqFwd.faithful] (what the front end read and forwarded);
    - [SemanticIntegrity] ([Rq_sem]): the i-th committed request is the
      i-th written request up to [SpRun.req_sim] (field values up to SP
      runs), the relation of [CompTrace.Inv] for RFC back ends
      ([SpFull.spec_full_tr_sp]).
    [Rq_hap] ([HapFull.R_hap]) is HAProxy's own relation (it may drop
    fields), between [Rq_sem] and [Rq_view].  [sem_view], [hap_view],
    [view_count], [commit_mono]: the implications;
    [count_not_view], [view_not_sem]: both are strict, on reachable runs.
    None of [Rq_count], [Rq_view], [Rq_sem], [Rq_hap] mentions an SD, DA,
    PES or P3 definition ([scripts/mt-indep.py]).

    MT-F14.  [MTHttpCrit.commit_nonvacuous] is non-vacuity of the family
    (two readers).  Here, for one fixed model: [HasCommit] (a reachable
    run with a commit), [GoodCommit] (one that satisfies the baseline),
    [BadRun] (a reachable run that violates it).
    - [spec_sem_all], [hap_sem_all]: on a faithful, stable reader every
      reachable run satisfies its relation, so [BadRun] is empty
      ([faithful_no_bad]); [spec_good_commit] (RFC profile [strict]) and
      [hap_good_commit] (HAProxy's parser, the run of
      [MTHttpBuf.buf_hap_exec]) give a run that commits a request and
      satisfies [SemanticIntegrity] (resp. HAProxy's relation).
    - [fixed_nontrivial]: a synthetic eager reader [mre] has, in one
      model, a satisfying commit run and a run violating even
      [CountIntegrity].

    MT-F15, five properties on one run: commit count, ordered
    correspondence, request semantics (the baselines above), boundary
    integrity ([HopSI] of the carrier [MTSDCarrier.alphaX]) and
    attribution uniqueness ([Exclusive]).  [classification]:
    [SemanticIntegrity] does not give [HopSI] ([MTSDCarrier.reader_hidden],
    run [xb]); [HopSI] with [SemanticIntegrity] does not give [Exclusive]
    (run [xd]); [SDsafe] does not give [CommitCorrespondence] (run [xc]);
    [SDsafe] gives [CountIntegrity] ([sdsafe_count], from [sd_count]:
    [HopSI] and [Exclusive] inject reader messages into writer messages).
    The baselines are not changed to agree with SD.

    MT55 [wf_transfer]: well-formedness carried from any reachable run to
    its carrier (writes in the class, increasing ends, well-anchored
    writer messages, record lengths).  MT56: [count_transport]: the count
    baseline is a property of the SD carrier; [view_not_on_carrier]: the
    correspondence baseline is not (two reachable runs, equal carrier,
    different verdicts); it is on the observation
    ([MTHttpCrit.buf_commit_sufficient]).  MT59 [h1_instance]: the chain
    execution -> observation -> carrier on HTTP bytes with the RFC
    reader, its non-empty domain and the direction proved.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpRun SpFull ChainRun PCHapImpl
  FwdSer HapFull HapTrace SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDH1 SDMsg SDContract SDTransChain
  INVCore INVEvent PCCore PCComp MTSufficiency MTHttp MTHttpCompose MTHttpBuf MTHttpHap MTHttpCrit MTSDCarrier.
Import ListNotations.

(** ** MT-F13: three fixed baselines *)
Definition Rq_count : request -> qwrite -> Prop := fun _ _ => True.
Definition Rq_view : request -> qwrite -> Prop :=
  fun q w => req_method q = qw_m w /\ req_target q = qw_t w /\ req_body q = qw_body w.
Definition Rq_sem : request -> qwrite -> Prop := fun q w => req_sim q (qw_full w).
Definition Rq_hap : request -> qwrite -> Prop := fun q w => R_hap q (qw_full w).

Definition CountIntegrity mr (x : HRun (bufC mr)) : Prop := CommitOK Rq_count mr x.
Definition CommitCorrespondence mr (x : HRun (bufC mr)) : Prop := CommitOK Rq_view mr x.
Definition SemanticIntegrity mr (x : HRun (bufC mr)) : Prop := CommitOK Rq_sem mr x.

Theorem commit_mono (Rq Rq' : request -> qwrite -> Prop) mr x :
  (forall q w, Rq q w -> Rq' q w) -> CommitOK Rq mr x -> CommitOK Rq' mr x.
Proof. intros I (ws1 & ws2 & E & F). exists ws1, ws2. split; [exact E|]. exact (Forall2_impl _ I F). Qed.

Lemma sem_view q w : Rq_sem q w -> Rq_view q w.
Proof. intros (A & B & _ & _ & C & _). split; [exact A|]. split; [exact B|exact C]. Qed.

Lemma hap_view q w : Rq_hap q w -> Rq_view q w.
Proof. intros (A & B & _ & C & _). split; [exact A|]. split; [exact B|exact C]. Qed.

Lemma view_count q w : Rq_view q w -> Rq_count q w.
Proof. intros _. exact Logic.I. Qed.

Lemma forall2_true {X Y} (l1 : list X) (l2 : list Y) : length l1 = length l2 -> Forall2 (fun _ _ => True) l1 l2.
Proof. revert l2. induction l1 as [|a l1 IH]; intros [|b l2] L; cbn in L; try discriminate; constructor; auto. Qed.

Theorem count_iff mr x : CountIntegrity mr x <-> length (b_got (snd x)) <= length (writes (fst x)).
Proof.
  unfold CountIntegrity, CommitOK, GotPrefix. split.
  - intros (ws1 & ws2 & E & F). rewrite E, length_app, (Forall2_length F). lia.
  - intros L. exists (firstn (length (b_got (snd x))) (writes (fst x))), (skipn (length (b_got (snd x))) (writes (fst x))).
    split; [symmetry; apply firstn_skipn|]. apply forall2_true. rewrite length_firstn. lia.
Qed.

Theorem baseline_chain mr x :
  (SemanticIntegrity mr x -> CommitCorrespondence mr x) /\ (CommitOK Rq_hap mr x -> CommitCorrespondence mr x) /\
  (CommitCorrespondence mr x -> CountIntegrity mr x).
Proof.
  split; [apply commit_mono, sem_view|]. split; [apply commit_mono, hap_view|apply commit_mono, view_count].
Qed.

(** ** Runs with one write *)
Definition accq (q : request) (b : bst) (r : bytes) : bst :=
  BS (b_pend b) (b_dlv b) (skipn (length (b_buf b) - length r) (b_buf b)) (b_got b ++ [q]) false.
Definition dlv (b : bst) (d : nat) : bst :=
  BS (skipn (d - b_dlv b) (b_pend b)) d (b_buf b ++ firstn (d - b_dlv b) (b_pend b)) (b_got b) (b_closed b).

Lemma step_dlv mr b d : b_dlv b <= d -> d <= b_dlv b + length (b_pend b) -> BBStep mr b (BDlv d) (dlv b d).
Proof. exact (BBDlv mr b d). Qed.

Lemma step_acc mr b q r : b_closed b = false -> mr (b_buf b) = MAcc q r false ->
  BBStep mr b (BRead (b_got b ++ [q]) false) (accq q b r).
Proof. exact (BBAcc mr b q r false). Qed.

Definition e2 : bst := dlv c1 nB.

Lemma reach_e2 mr : HReachR (bufC mr) ([(binit, BRecv w_post, c1); (c1, BDlv nB, e2)], e2).
Proof.
  pose proof (hr_step mr _ _ _ _ (hr_init mr) (BBRecv mr binit w_post qw_ok_post)) as R1.
  exact (hr_step mr _ _ _ _ R1 (step_dlv mr c1 nB ltac:(apply Nat.leb_le; vm_compute; reflexivity)
    ltac:(apply Nat.leb_le; vm_compute; reflexivity))).
Qed.

(** A run that commits [q] from the bytes of one [w_post]. *)
Definition x1 (mr : rdr) (q : request) : HRun (bufC mr) :=
  ([(binit, BRecv w_post, c1); (c1, BDlv nB, e2); (e2, BRead [q] false, accq q e2 [])], accq q e2 []).

Lemma reach_x1 mr q : mr (b_buf e2) = MAcc q [] false -> HReachR (bufC mr) (x1 mr q).
Proof. intros M. exact (hr_step mr _ _ _ _ (reach_e2 mr) (step_acc mr e2 q [] eq_refl M)). Qed.

(** One-shot readers on [nB] bytes. *)
Definition mr1 (q : request) : rdr := fun x => if Nat.eqb (length x) nB then MAcc q [] false else MMore.

Lemma mr1_e2 q : mr1 q (b_buf e2) = MAcc q [] false.
Proof. unfold mr1. replace (Nat.eqb (length (b_buf e2)) nB) with true by (vm_compute; reflexivity). reflexivity. Qed.

Lemma alphaX_x1 q : alphaX (cons_end (mr1 q)) (x1 (mr1 q) q) = Hop [WM 0 0 (iv 0 50)] [RM 0 (iv 0 50)].
Proof. vm_compute. reflexivity. Qed.

Lemma safe1 : SDsafe (Hop [WM 0 0 (iv 0 50)] [RM 0 (iv 0 50)]).
Proof.
  split.
  - intros m [<-|[]]. exists (WM 0 0 (iv 0 50)). split; [left; reflexivity|apply owns_refl].
  - intros [|[|j]] [|[|k]] a b' Ea Eb _; cbn in *; try discriminate; reflexivity.
Qed.

(** A request with an empty method, and one with the view of [w_post] at version 1.0. *)
Definition qv : request := mkRequest (qw_m w_post) (qw_t w_post) (1, 0) [] (qw_body w_post) [].

Lemma got_x1 mr q : b_got (snd (x1 mr q)) = [q].
Proof. reflexivity. Qed.
Lemma writes_x1 mr q : writes (fst (x1 mr q)) = [w_post].
Proof. reflexivity. Qed.

Lemma commit_one Rq mr q : Rq q w_post -> CommitOK Rq mr (x1 mr q).
Proof. intros H. exists [w_post], []. split; [reflexivity|]. repeat constructor. exact H. Qed.

Lemma not_commit_one Rq mr q : ~ Rq q w_post -> ~ CommitOK Rq mr (x1 mr q).
Proof.
  intros N (ws1 & ws2 & E & F). rewrite got_x1, writes_x1 in *. inversion F as [|? w ? l Hq _ E1]; subst.
  cbn in E. injection E as Ew _. subst w. exact (N Hq).
Qed.

Theorem count_not_view : exists mr x, HReachR (bufC mr) x /\ CountIntegrity mr x /\ ~ CommitCorrespondence mr x.
Proof.
  exists (mr1 q0), (x1 (mr1 q0) q0). split; [exact (reach_x1 _ _ (mr1_e2 q0))|].
  split; [apply commit_one; exact Logic.I|]. apply not_commit_one. intros (E & _). revert E. vm_compute. discriminate.
Qed.

Theorem view_not_sem : exists mr x, HReachR (bufC mr) x /\ CommitCorrespondence mr x /\ ~ SemanticIntegrity mr x.
Proof.
  exists (mr1 qv), (x1 (mr1 qv) qv). split; [exact (reach_x1 _ _ (mr1_e2 qv))|].
  split; [apply commit_one; split; [reflexivity|split; reflexivity]|]. apply not_commit_one.
  intros (_ & _ & E & _). discriminate E.
Qed.

(** ** MT-F14: non-triviality in one fixed model *)
Definition HasCommit mr : Prop := exists x, HReachR (bufC mr) x /\ b_got (snd x) <> [].
Definition GoodCommit Rq mr : Prop := exists x, HReachR (bufC mr) x /\ b_got (snd x) <> [] /\ CommitOK Rq mr x.
Definition BadRun Rq mr : Prop := exists x, HReachR (bufC mr) x /\ ~ CommitOK Rq mr x.

Lemma good_has Rq mr : GoodCommit Rq mr -> HasCommit mr.
Proof. intros (x & R & N & _). exists x. auto. Qed.

Theorem faithful_no_bad R mr : faithful_tr qw_bytes_sp qw_full R qw_ok mr -> accept_stable mr ->
  ~ BadRun (fun q w => R q (qw_full w)) mr.
Proof. intros Hf Hs (x & Rx & N). exact (N (faithful_commit R mr Hf Hs x Rx)). Qed.

Theorem spec_sem_all q x : HReachR (bufC (spec_full_mr q)) x -> SemanticIntegrity (spec_full_mr q) x.
Proof. exact (faithful_commit req_sim (spec_full_mr q) (spec_full_tr_sp q) (spec_full_stable q) x). Qed.

Theorem hap_sem_all x : HReachR (bufC hap_full_mr) x -> CommitOK Rq_hap hap_full_mr x.
Proof. exact (faithful_commit R_hap hap_full_mr hap_full_tr_sp hap_full_stable x). Qed.

Lemma accept_e2 (mr : rdr) : (exists q, mr (b_buf e2) = MAcc q [] false) -> exists q, HReachR (bufC mr) (x1 mr q).
Proof. intros (q & M). exists q. exact (reach_x1 mr q M). Qed.

Lemma spec_e2 : exists q, spec_full_mr strict (b_buf e2) = MAcc q [] false.
Proof.
  destruct (spec_full_mr strict (b_buf e2)) as [q r c| |] eqn:M; pose proof M as M'; vm_compute in M'; try discriminate M'.
  injection M' as _ Er Ec. subst r c. exists q. reflexivity.
Qed.

Lemma hap_e2 : exists q, hap_full_mr (b_buf e2) = MAcc q [] false.
Proof.
  destruct (hap_full_mr (b_buf e2)) as [q r c| |] eqn:M; pose proof M as M'; vm_compute in M'; try discriminate M'.
  injection M' as _ Er Ec. subst r c. exists q. reflexivity.
Qed.

Theorem spec_good_commit : GoodCommit Rq_sem (spec_full_mr strict) /\ ~ BadRun Rq_sem (spec_full_mr strict).
Proof.
  split; [|exact (faithful_no_bad req_sim _ (spec_full_tr_sp strict) (spec_full_stable strict))].
  destruct spec_e2 as (q & M). exists (x1 _ q). split; [exact (reach_x1 _ q M)|]. split; [discriminate|].
  exact (spec_sem_all strict _ (reach_x1 _ q M)).
Qed.

Theorem hap_good_commit : GoodCommit Rq_hap hap_full_mr /\ ~ BadRun Rq_hap hap_full_mr.
Proof.
  split; [|exact (faithful_no_bad R_hap _ hap_full_tr_sp hap_full_stable)].
  destruct hap_e2 as (q & M). exists (x1 _ q). split; [exact (reach_x1 _ q M)|]. split; [discriminate|].
  exact (hap_sem_all _ (reach_x1 _ q M)).
Qed.

(** The run of [MTHttpBuf.buf_hap_exec] commits, and satisfies HAProxy's relation. *)
Lemma bb_got mr b e b' : BBStep mr b e b' -> length (b_got b) <= length (b_got b') /\ forall g c, e = BRead g c -> g = b_got b'.
Proof.
  destruct 1; cbn [b_got]; (split; [rewrite ?length_app; cbn; lia|intros g c' E; try discriminate E; injection E as <- _; reflexivity]).
Qed.

Lemma read_le mr h b : HReach bst bev (fun b => b = binit) (hstepE (bufC mr)) h b ->
  forall g c, In (BRead g c) (evs h) -> length g <= length (b_got b).
Proof.
  induction 1 as [b Ib|h b e b' R IH (St & _)]; [intros g c []|].
  intros g c I. destruct (bb_got mr b e b' St) as (L & G).
  unfold evs in I. rewrite map_app in I. apply in_app_or in I as [I|[E|[]]].
  - pose proof (IH g c I). lia.
  - rewrite (G g c E). lia.
Qed.

Theorem hap_exec_commit : exists x, HReachR (bufC hap_full_mr) x /\ AloneTr (bufC hap_full_mr) (hbeta (bufC hap_full_mr) x) /\
  b_got (snd x) <> [] /\ CommitOK Rq_hap hap_full_mr x.
Proof.
  destruct buf_hap_exec as (t0 & A & K & _). pose proof A as A'. apply hbeta_img in A' as (x & Rx & E).
  apply existsb_exists in K as (e & Ie & Ke). destruct e as [w|d|g c|]; try discriminate Ke.
  apply Nat.eqb_eq in Ke. rewrite <- E, hbeta_buf in Ie. destruct x as [h b].
  pose proof (read_le _ h b Rx g c Ie) as L. exists (h, b). split; [exact Rx|]. split; [rewrite E; exact A|].
  split; [intros N; cbn in N; rewrite N in L; cbn in L; lia|exact (hap_sem_all _ Rx)].
Qed.

(** A synthetic eager reader: it commits on any byte. *)
Definition mre : rdr := fun x => match x with [] => MMore | _ => MAcc qp [] false end.

Definition g2 : bst := dlv c1 1.
Definition g3 : bst := accq qp g2 [].
Definition g4 : bst := dlv g3 nB.
Definition g5 : bst := accq qp g4 [].
Definition xe : HRun (bufC mre) :=
  ([(binit, BRecv w_post, c1); (c1, BDlv 1, g2); (g2, BRead [qp] false, g3); (g3, BDlv nB, g4); (g4, BRead [qp; qp] false, g5)], g5).

Lemma reach_xe : HReachR (bufC mre) xe.
Proof.
  pose proof (hr_step mre _ _ _ _ (hr_init mre) (BBRecv mre binit w_post qw_ok_post)) as R1.
  pose proof (hr_step mre _ _ _ _ R1 (step_dlv mre c1 1 ltac:(apply Nat.leb_le; vm_compute; reflexivity)
    ltac:(apply Nat.leb_le; vm_compute; reflexivity))) as R2.
  pose proof (hr_step mre _ _ _ _ R2 (step_acc mre g2 qp [] eq_refl ltac:(vm_compute; reflexivity))) as R3.
  pose proof (hr_step mre _ _ _ _ R3 (step_dlv mre g3 nB ltac:(apply Nat.leb_le; vm_compute; reflexivity)
    ltac:(apply Nat.leb_le; vm_compute; reflexivity))) as R4.
  exact (hr_step mre _ _ _ _ R4 (step_acc mre g4 qp [] eq_refl ltac:(vm_compute; reflexivity))).
Qed.

Theorem fixed_nontrivial : GoodCommit Rq_sem mre /\ BadRun Rq_count mre /\ BadRun Rq_sem mre.
Proof.
  assert (Me : mre (b_buf e2) = MAcc qp [] false) by (vm_compute; reflexivity).
  assert (Bc : ~ CountIntegrity mre xe) by (rewrite count_iff; cbn; lia).
  split; [exists (x1 mre qp); split; [exact (reach_x1 _ _ Me)|split; [discriminate|apply commit_one, req_sim_refl]]|].
  split; [exists xe; split; [exact reach_xe|exact Bc]|].
  exists xe. split; [exact reach_xe|]. intros S. apply Bc. exact (commit_mono _ _ _ _ (fun q w H => view_count q w (sem_view q w H)) S).
Qed.

(** ** MT-F15: five properties, and where SD stands *)
Theorem sd_count {U} (H : hop U) : HopSI H -> Exclusive (hr H) -> length (hr H) <= length (hw H).
Proof.
  intros S X. rewrite <- (length_map (r_anchor U) (hr H)), <- (length_map (w_anchor U) (hw H)).
  apply NoDup_incl_length.
  - apply NoDup_nth_error. intros i j Li E. rewrite length_map in Li. rewrite !nth_error_map in E.
    destruct (nth_error (hr H) i) as [a|] eqn:Ei; [|apply nth_error_None in Ei; lia].
    destruct (nth_error (hr H) j) as [b|] eqn:Ej; [|discriminate E]. cbn in E. injection E as E. exact (X i j a b Ei Ej E).
  - intros u Hu. apply in_map_iff in Hu as (m & <- & Im). destruct (S m Im) as (w & Iw & (Ea & _)).
    apply in_map_iff. exists w. split; [symmetry; exact Ea|exact Iw].
Qed.

Lemma len_hr mr me (x : HRun (bufC mr)) : HReachR (bufC mr) x -> length (hr (alphaX me x)) = length (b_got (snd x)).
Proof.
  destruct x as [h b]. intros R. unfold alphaX, h1_r. cbn [hr fst snd]. rewrite length_map, length_seq.
  exact (proj2 (rec_len mr h b R) me).
Qed.

Lemma len_hw mr me (x : HRun (bufC mr)) : length (hw (alphaX me x)) = length (writes (fst x)).
Proof. unfold alphaX, h1_w, wends. cbn [hw]. rewrite length_map, length_seq, length_ends'. reflexivity. Qed.

(** MT56: the count baseline is a property of the carrier. *)
Theorem count_transport mr me x : HReachR (bufC mr) x ->
  (CountIntegrity mr x <-> length (hr (alphaX me x)) <= length (hw (alphaX me x))).
Proof. intros R. rewrite count_iff, (len_hr mr me x R), len_hw. reflexivity. Qed.

Theorem sdsafe_count mr me x : HReachR (bufC mr) x -> SDsafe (alphaX me x) -> CountIntegrity mr x.
Proof. intros R (S & X). apply (count_transport mr me x R). exact (sd_count _ S X). Qed.

(** A reader that reads nothing, twice. *)
Definition mrd : rdr := fun x => if Nat.eqb (length x) (nB + nB) then MAcc qp x false else MMore.
Definition d4 : bst := acc c3 (b_buf c3).
Definition d5 : bst := acc d4 (b_buf d4).
Definition xd : HRun (bufC mrd) := (h3 ++ [(c3, BRead [qp] false, d4); (d4, BRead [qp; qp] false, d5)], d5).

Lemma reach_xd : HReachR (bufC mrd) xd.
Proof.
  pose proof (hr_step mrd _ _ _ _ (reach3 mrd) (BBAcc mrd c3 qp (b_buf c3) false eq_refl ltac:(vm_compute; reflexivity))) as R4.
  pose proof (hr_step mrd _ _ _ _ R4 (BBAcc mrd d4 qp (b_buf d4) false eq_refl ltac:(vm_compute; reflexivity))) as R5.
  unfold xd. rewrite <- app_assoc in R5. exact R5.
Qed.

Lemma alphaX_xd : alphaX (cons_end mrd) xd = Hop [WM 0 0 (iv 0 50); WM 1 50 (iv 50 100)] [RM 0 (iv 0 0); RM 0 (iv 0 0)].
Proof. vm_compute. reflexivity. Qed.

Definition xc : HRun (bufC (mr1 q0)) := x1 (mr1 q0) q0.

Theorem classification :
  (forall mr x, SemanticIntegrity mr x -> CommitCorrespondence mr x) /\
  (forall mr x, CommitCorrespondence mr x -> CountIntegrity mr x) /\
  (forall mr me x, HReachR (bufC mr) x -> SDsafe (alphaX me x) -> CountIntegrity mr x) /\
  (HReachR (bufC mrb) xb /\ SemanticIntegrity mrb xb /\ ~ HopSI (alphaX (cons_end mrb) xb)) /\
  (HReachR (bufC mrd) xd /\ SemanticIntegrity mrd xd /\ HopSI (alphaX (cons_end mrd) xd) /\
     ~ Exclusive (hr (alphaX (cons_end mrd) xd))) /\
  (HReachR (bufC (mr1 q0)) xc /\ SDsafe (alphaX (cons_end (mr1 q0)) xc) /\ CountIntegrity (mr1 q0) xc /\
     ~ CommitCorrespondence (mr1 q0) xc).
Proof.
  split; [intros mr x; apply (baseline_chain mr x)|]. split; [intros mr x; apply (baseline_chain mr x)|].
  split; [exact sdsafe_count|].
  split; [destruct reader_hidden as (_ & Rb & _ & _ & Nb & _ & Cb); split; [exact Rb|split; [exact Cb|exact Nb]]|].
  split.
  - split; [exact reach_xd|]. split; [exact (commit_two mrd xd eq_refl eq_refl)|]. rewrite alphaX_xd. split.
    + intros m [<-|[<-|[]]]; exists (WM 0 0 (iv 0 50)); (split; [left; reflexivity|split; [reflexivity|intros u (A & B); lia]]).
    + intros X. specialize (X 0 1 _ _ eq_refl eq_refl eq_refl). discriminate X.
  - pose proof (reach_x1 _ _ (mr1_e2 q0)) as R. split; [exact R|]. split; [unfold xc; rewrite alphaX_x1; exact safe1|].
    destruct count_not_view as (_ & _ & _ & _ & _). split; [apply commit_one; exact Logic.I|].
    apply not_commit_one. intros (E & _). revert E. vm_compute. discriminate.
Qed.

(** MT-F22: the converse of [sdsafe_count] fails on the buffered back end:
    a reachable run satisfies semantic integrity, hence count integrity,
    while its carrier violates [HopSI], hence is not [SDsafe]. *)
Theorem count_not_sdsafe :
  (HReachR (bufC mrb) xb /\ CountIntegrity mrb xb /\ ~ SDsafe (alphaX (cons_end mrb) xb)) /\
  ~ (forall mr x, HReachR (bufC mr) x -> CountIntegrity mr x -> SDsafe (alphaX (cons_end mr) x)).
Proof.
  destruct classification as (SV & VC & _ & (R & S & N) & _).
  assert (C : CountIntegrity mrb xb) by exact (VC _ _ (SV _ _ S)).
  split; [split; [exact R|split; [exact C|intros (H & _); exact (N H)]]|].
  intros H. exact (N (proj1 (H mrb xb R C))).
Qed.

(** MT56: the correspondence baseline is not a property of the carrier. *)
Theorem view_not_on_carrier :
  HReachR (bufC (mr1 qp)) (x1 (mr1 qp) qp) /\ HReachR (bufC (mr1 q0)) xc /\
  alphaX (cons_end (mr1 qp)) (x1 (mr1 qp) qp) = alphaX (cons_end (mr1 q0)) xc /\
  CommitCorrespondence (mr1 qp) (x1 (mr1 qp) qp) /\ ~ CommitCorrespondence (mr1 q0) xc /\
  ~ exists Phi : hop nat -> Prop,
      (forall x, HReachR (bufC (mr1 qp)) x -> (CommitCorrespondence (mr1 qp) x <-> Phi (alphaX (cons_end (mr1 qp)) x))) /\
      (forall x, HReachR (bufC (mr1 q0)) x -> (CommitCorrespondence (mr1 q0) x <-> Phi (alphaX (cons_end (mr1 q0)) x))).
Proof.
  pose proof (reach_x1 _ _ (mr1_e2 qp)) as Ra. pose proof (reach_x1 _ _ (mr1_e2 q0)) as Rc.
  assert (Ec : alphaX (cons_end (mr1 qp)) (x1 (mr1 qp) qp) = alphaX (cons_end (mr1 q0)) xc) by (unfold xc; rewrite !alphaX_x1; reflexivity).
  assert (Va : CommitCorrespondence (mr1 qp) (x1 (mr1 qp) qp)) by (apply commit_one; split; [reflexivity|split; reflexivity]).
  assert (Nc : ~ CommitCorrespondence (mr1 q0) xc) by (apply not_commit_one; intros (E & _); revert E; vm_compute; discriminate).
  split; [exact Ra|]. split; [exact Rc|]. split; [exact Ec|]. split; [exact Va|]. split; [exact Nc|].
  intros (Phi & A & B). apply Nc, (B xc Rc). rewrite <- Ec. apply (A _ Ra). exact Va.
Qed.

(** ** MT55: well-formedness carried to the carrier *)
Lemma writes_ok mr h b : HReach bst bev (fun b => b = binit) (hstepE (bufC mr)) h b -> Forall qw_ok (writes h).
Proof.
  induction 1 as [b Ib|h b e b' R IH (St & _)]; [constructor|].
  rewrite writes_snoc. apply Forall_app. split; [exact IH|]. destruct St; cbn [recv_of]; [constructor; [assumption|constructor]|constructor..].
Qed.

Lemma h1w_anchored cs : Incr cs -> WellAnchored _ (h1_w cs).
Proof.
  intros I w w' Iw Iw' E. unfold h1_w in Iw, Iw'. apply in_map_iff in Iw as (i & <- & Li), Iw' as (j & <- & Lj).
  apply in_seq in Li, Lj. cbn in E. destruct (Nat.lt_trichotomy i j) as [L|[->|L]]; [|reflexivity|].
  - pose proof (I i ltac:(lia)). pose proof (incr_mono cs I i j L ltac:(lia)). lia.
  - pose proof (I j ltac:(lia)). pose proof (incr_mono cs I j i L ltac:(lia)). lia.
Qed.

Theorem wf_transfer mr me x : HReachR (bufC mr) x ->
  Forall qw_ok (writes (fst x)) /\ Incr (wends (writes (fst x))) /\ WellAnchored _ (hw (alphaX me x)) /\
  length (hr (alphaX me x)) = length (b_got (snd x)) /\ length (hw (alphaX me x)) = length (writes (fst x)) /\
  pos (snd x) <= b_dlv (snd x).
Proof.
  destruct x as [h b]. intros R. pose proof (writes_ok mr h b R) as F.
  pose proof (ends_incr _ _ qw_bytes_sp qw_ok _ (fun w _ => qw_bytes_sp_ne w) F) as I.
  split; [exact F|]. split; [exact I|]. split; [exact (h1w_anchored _ I)|].
  split; [exact (len_hr mr me (h, b) R)|]. split; [exact (len_hw mr me (h, b))|]. unfold pos. lia.
Qed.

(** ** MT59: the restricted HTTP/1.1 instance, RFC reader *)
Theorem h1_instance : exists q,
  HReachR (bufC (spec_full_mr strict)) (x1 (spec_full_mr strict) q) /\ b_got (snd (x1 (spec_full_mr strict) q)) = [q] /\
  SemanticIntegrity (spec_full_mr strict) (x1 (spec_full_mr strict) q) /\
  alphaX (cons_end (spec_full_mr strict)) (x1 (spec_full_mr strict) q) = Hop [WM 0 0 (iv 0 50)] [RM 0 (iv 0 50)] /\
  alphaX (cons_end (spec_full_mr strict)) (x1 (spec_full_mr strict) q) = alphaO (hbeta (bufC (spec_full_mr strict)) (x1 (spec_full_mr strict) q)) /\
  SDsafe (alphaX (cons_end (spec_full_mr strict)) (x1 (spec_full_mr strict) q)).
Proof.
  destruct spec_e2 as (q & M). pose proof (reach_x1 _ q M) as R.
  assert (E : alphaX (cons_end (spec_full_mr strict)) (x1 (spec_full_mr strict) q) = Hop [WM 0 0 (iv 0 50)] [RM 0 (iv 0 50)]).
  { vm_compute. reflexivity. }
  exists q. split; [exact R|]. split; [reflexivity|]. split; [exact (spec_sem_all strict _ R)|].
  split; [exact E|]. split; [rewrite E; vm_compute; reflexivity|]. rewrite E. exact safe1.
Qed.

From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** MT-F17: HAProxy's relation and request semantics are incomparable

    Both give [Rq_view] ([sem_view], [hap_view]); neither gives the
    other.  [req_sim] compares field values up to SP runs, [R_hap]
    compares the values of kept fields exactly and ignores trailers. *)
Definition wsp : qwrite := mkQw FwdSer.hex (b2 "GET") (b2 "/") [(b2 "Host", b2 "a  b")] QLen [].
Definition qsp : request := mkRequest (b2 "GET") (b2 "/") (1, 1) [(b2 "Host", b2 "a b")] [] (qtr QLen).
Definition qtl : request := mkRequest (b2 "GET") (b2 "/") (1, 1) [(b2 "Host", b2 "a  b")] [] [(b2 "x", b2 "y")].

Theorem sem_hap_incomparable : (Rq_sem qsp wsp /\ ~ Rq_hap qsp wsp) /\ (Rq_hap qtl wsp /\ ~ Rq_sem qtl wsp).
Proof.
  split; split.
  - unfold Rq_sem, req_sim. cbn [qw_full req_method req_target req_version req_fields req_body req_trailers qw_m qw_t qw_fs qw_body qw_fr].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; [split; [reflexivity|vm_compute; reflexivity]|constructor]|].
    split; [reflexivity|apply fs_sim_refl].
  - intros (_ & _ & _ & _ & H & _). vm_compute in H. discriminate H.
  - unfold Rq_hap, R_hap. cbn [qw_full req_method req_target req_version req_fields req_body qw_m qw_t qw_fs qw_body].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros nm _. reflexivity.
  - intros (_ & _ & _ & _ & _ & H). vm_compute in H. inversion H.
Qed.
