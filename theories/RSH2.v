(** The closed system of the two HTTP/2 programs, seen by HCC-X v0.1.

    The books are read off what each program has seen of the message frames
    itself ([seen_of]), stream by stream; the client's keep to the streams
    it has asked on, the server's to those it was asked on.  The theorems
    are those of [RSH3]: in every run, cut off or not, nothing is in
    conflict ([h2_agrees]), the verdict depends on [Through] alone
    ([h2_verdict]), a run in which every job was answered fulfils the
    candidate ([h2_fulfils]), any other verdict is a gap ([h2_open]), and
    the instance a reader has is at the same place of the connection the
    writer's ([h2_grounded]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFH2Frames HFH2Message HFH2Control HFH2State HFH2AuditSession RefH2Message RefH2Watch RefH2App RefH2Run RefH2Safe RefH2Conform RefH2Notes RefH2Way RefH2Duo RefH2Rest RefH2Pair RefH2Origin RefH2Closed
  XOne XOneView RSLedger RSRows.
From FvHttp Require RefH2 XRun HFUri.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Set Default Goal Selector "!".
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation closed := RefH2Pair.closed.

(** ** The books *)
Definition gone m := match m_phase m with Live => false | _ => true end.
(** The streams on which a message has begun. *)
Definition talked (U : list (nat * unit_event)) := filter (fun i => match h2heads (project i U) with [] => false | _ => true end) (nodup Nat.eq_dec (map fst U)).
Definition asked_line m i es := Line i (asked_msgs i (h2heads es) (body es) (ended_ (far (gone m) (ended es)))) (far (gone m) (ended es)).
Definition answered_line m i es := Line i (answered_msgs i (h2heads es) (body es) (ended_ (far (gone m) (ended es)))) (far (gone m) (ended es)).
Definition client_book m := let U := half Local (seen_of m) in
  Book (map (fun i => asked_line m i (project i U)) (talked U)) (map (fun i => answered_line m i (project i (half Remote (seen_of m)))) (talked U)).
Definition server_book m := let U := half Remote (seen_of m) in
  Book (map (fun i => answered_line m i (project i (half Local (seen_of m)))) (talked U)) (map (fun i => asked_line m i (project i U)) (talked U)).
Definition h2_seen c s := observed (client_book c) (server_book s).

Lemma in_talked U i : In i (talked U) <-> h2heads (project i U) <> [].
Proof.
  unfold talked. rewrite filter_In, nodup_In. split; [intros [_ H] E; now rewrite E in H|]. intros H. split; [|now destruct (h2heads _)].
  induction U as [|[k e] U IH]; [now destruct H|]. destruct (Nat.eq_dec k i) as [->|N]; [now left|right]. apply IH. change ((k,e) :: U) with ([(k,e)] ++ U) in H. rewrite project_app, project_one, (proj2 (Nat.eqb_neq i k)) in H by congruence. exact H.
Qed.
Lemma heads_app a b : h2heads (a ++ b) = h2heads a ++ h2heads b. Proof. apply flat_map_app. Qed.
Lemma no_heads cs : h2heads (map (Chunk false) cs) = []. Proof. induction cs as [|c cs IH]; [reflexivity|exact IH]. Qed.
Lemma script_heads h a es : Script h a es -> es = [] \/ h2heads es = [h] /\ (ended es = true -> body es = a).
Proof.
  intros S. pose proof (script_ended _ _ _ S) as F. destruct S as [->|[(cs & m & -> & _)|[[_ ->]|(cs & d & -> & _)]]]; [now left|right..].
  - split; [cbn; f_equal; apply no_heads|]. intros E. exact (proj2 (full_says _ _ _ (F E))).
  - split; [reflexivity|]. intros E. exact (proj2 (full_says _ _ _ (F E))).
  - split; [change (h :: h2heads (map (Chunk false) cs ++ [Chunk true d]) = [h]); now rewrite heads_app, no_heads|]. intros E. exact (proj2 (full_says _ _ _ (F E))).
Qed.
Lemma script_talks h a es : Script h a es -> es <> [] -> h2heads es <> [].
Proof. intros S N. destruct (script_heads _ _ _ S) as [E|[E _]]; [contradiction|]. rewrite E. discriminate. Qed.
Lemma ended_more a b : ended a = true -> ended (a ++ b) = true. Proof. rewrite ended_app. now intros ->. Qed.

Section Closed.
Variables (jobs : list job) (c0 s0 : mux).
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
Let J := jobs_are_fine _ _ Oc.
Definition row_of (p : nat * job) := let r := reply_to (snd p) in Row (fst p) (ask_fields (snd p),content_of (snd p)) (section_of r,rsp_body r).
Definition h2_rows := map row_of (asks jobs).
Lemma rows_apart : NoDup (map r_id h2_rows).
Proof.
  unfold h2_rows. rewrite map_map. cbn [row_of r_id]. generalize 1. generalize jobs. clear. intros l. induction l as [|j l IH]; intros n; cbn [RefH2.numbered map fst]; constructor; [|apply IH].
  intros I. apply in_map_iff in I as ([k x] & E & I). cbn [fst] in E. apply numbered_in in I. lia.
Qed.

(** *** What is on a stream *)
Record streamed c s i j : Prop := {
  sm_asked : Script (ask_fields j) (content_of j) (project i (half Local (seen_of c)));
  sm_heard : exists more, project i (half Local (seen_of c)) = project i (half Remote (seen_of s)) ++ more;
  sm_answered : Script (section_of (reply_to j)) (rsp_body (reply_to j)) (project i (half Local (seen_of s)));
  sm_got : exists more, project i (half Local (seen_of s)) = project i (half Remote (seen_of c)) ++ more;
  sm_cause : project i (half Local (seen_of s)) <> [] -> project i (half Remote (seen_of s)) = project i (half Local (seen_of c)) /\ full (ask_fields j) (content_of j) (project i (half Local (seen_of c))) }.
Lemma closed_streamed cuts t c s : closed cuts c0 s0 t c s -> (forall i j, In (i,j) (asks jobs) -> streamed c s i j) /\ (forall i, In i (talked (half Local (seen_of c))) -> exists j, In (i,j) (asks jobs)).
Proof.
  intros C. destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [Jc _ _ _ _ _ _ _]). pose proof (ps_still _ _ _ _ _ _ _ _ Jc) as D. unfold of_client in D. split.
  - intros i j I. constructor.
    + exact (du_ask _ _ _ _ _ D _ _ I).
    + exact (behind _ _ _ _ _ i (du_up _ _ _ _ _ D)).
    + exact (reply_scripts _ _ _ _ _ _ _ D I).
    + exact (behind _ _ _ _ _ i (du_down _ _ _ _ _ D)).
    + intros N. destruct (reply_state _ _ _ _ _ i D N) as (j' & I' & _ & F & E & _). rewrite <- (numbered_one _ _ _ _ _ I I') in F. auto.
  - intros i T. apply in_talked in T. assert (N : project i (half Local (seen_of c)) <> []) by (intros E; now rewrite E in T).
    assert (X : exists a e b, half Local (seen_of c) = a ++ (i,e) :: b). { clear - N. induction (half Local (seen_of c)) as [|[k e] U IH]; [now destruct N|]. destruct (Nat.eq_dec k i) as [->|K]; [exists [],e,U; reflexivity|].
      change ((k,e) :: U) with ([(k,e)] ++ U) in N. rewrite project_app, project_one, (proj2 (Nat.eqb_neq i k)) in N by congruence. destruct (IH N) as (a & e' & b & E). exists ((k,e) :: a),e',b. cbn. now rewrite <- E. }
    destruct X as (a & e & b & E). exact (proj1 (du_order _ _ _ _ _ D _ _ _ _ E)).
Qed.
Lemma answer_final j : job_ok j = true -> XRun.interim_fs (section_of (reply_to j)) = false.
Proof.
  intros K. destruct (job_facts _ K) as (m & M & _). destruct (reply_facts _ _ M) as [F _]. destruct (ft_code _ _ F) as [L _]. apply final_section; [exact L|].
  pose proof (ft_section _ _ F) as S. unfold section_ok in S. apply andb_true_iff in S as [_ S]. unfold controlled in S. rewrite (proj1 (ft_status _ _ F)) in S. rewrite !andb_true_iff in S. destruct S as [_ S]. apply Nat.leb_le in S. lia.
Qed.
Lemma job_there i j : In (i,j) (asks jobs) -> job_ok j = true /\ In (row_of (i,j)) h2_rows.
Proof. intros I. split; [|exact (in_map row_of _ _ I)]. destruct (numbered_in _ _ _ _ I) as [K _]. pose proof (proj1 J) as A. rewrite forallb_forall in A. exact (A _ K). Qed.

(** *** The table *)
Lemma asked_row m i j es : In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) es -> es <> [] -> Rowed h2_rows ask_view (asked_line m i es) /\ msgs (asked_line m i es) <> [].
Proof.
  intros I S N. destruct (script_heads _ _ _ S) as [E|[E B]]; [contradiction|]. split; [|unfold asked_line; cbn [msgs]; rewrite E; discriminate].
  exists (row_of (i,j)). split; [exact (proj2 (job_there _ _ I))|]. split; [reflexivity|]. apply (asked_holds i). right. split; [exact E|]. intros F. exact (B (far_ended _ _ F)).
Qed.
Lemma answered_row m i j es : In (i,j) (asks jobs) -> Script (section_of (reply_to j)) (rsp_body (reply_to j)) es -> Rowed h2_rows answer_view (answered_line m i es) /\ (es <> [] -> msgs (answered_line m i es) <> []).
Proof.
  intros I S. destruct (job_there _ _ I) as [K R]. pose proof (answer_final _ K) as A. split.
  - exists (row_of (i,j)). split; [exact R|]. split; [reflexivity|]. apply (answered_holds i); [exact A|]. destruct (script_heads _ _ _ S) as [->|[E B]]; [left; split; [reflexivity|intros F; discriminate (far_ended _ _ F)]|]. right. split; [exact E|]. intros F. exact (B (far_ended _ _ F)).
  - intros N. destruct (script_heads _ _ _ S) as [E|[E _]]; [contradiction|]. unfold answered_line. cbn [msgs]. rewrite E. unfold answered_msgs. cbn [rinst]. rewrite A. discriminate.
Qed.
Theorem h2_tabled cuts t c s : closed cuts c0 s0 t c s -> Tabled h2_rows (client_book c) (server_book s).
Proof.
  intros C. destruct (closed_streamed _ _ _ _ C) as [St Own].
  assert (Heard : forall i, In i (talked (half Remote (seen_of s))) -> In i (talked (half Local (seen_of c)))).
  { intros i T. apply in_talked in T. apply in_talked. intros E. apply T. destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [Jc _ _ _ _ _ _ _]). destruct (behind _ _ _ _ _ i (du_up _ _ _ _ _ (ps_still _ _ _ _ _ _ _ _ Jc))) as (y & Y).
    change (project i (half Local (seen_of c)) = project i (half Remote (seen_of s)) ++ y) in Y. rewrite Y, heads_app in E. now apply app_eq_nil in E as [E _]. }
  assert (Kf : forall (f : nat -> line) l, (forall i, key (f i) = i) -> NoDup l -> NoDup (map key (map f l))) by (intros f l K N; rewrite map_map; erewrite map_ext; [|exact K]; now rewrite map_id).
  assert (Nt : forall U, NoDup (talked U)) by (intros U; apply NoDup_filter, NoDup_nodup).
  assert (Talk : forall U i, In i (talked U) -> project i U <> []) by (intros U i T E; apply in_talked in T; now rewrite E in T).
  constructor; cbn [out into client_book server_book].
  - repeat split; apply Kf; auto.
  - intros x X. apply in_map_iff in X as (i & <- & T). destruct (Own i T) as (j & I). exact (asked_row _ _ _ _ I (sm_asked _ _ _ _ (St _ _ I)) (Talk _ _ T)).
  - intros x X. apply in_map_iff in X as (i & <- & T). pose proof (Heard _ T) as T'. destruct (Own i T') as (j & I). destruct (St _ _ I) as [A (more & H) _ _ _]. rewrite H in A.
    destruct (asked_row s _ _ _ I (script_prefix _ _ _ _ A) (Talk _ _ T)) as [R1 R2]. split; [exact R1|]. split; [exact R2|]. eexists. split; [split; [exact (in_map _ _ _ T')|reflexivity]|]. cbn [asked_line stage]. intros E. apply far_yes. rewrite H. exact (ended_more _ _ (far_ended _ _ E)).
  - intros x X. apply in_map_iff in X as (i & <- & T). destruct (Own i (Heard _ T)) as (j & I). split; [exact (proj1 (answered_row _ _ _ _ I (sm_answered _ _ _ _ (St _ _ I))))|]. eexists. split; [exact (in_map _ _ _ T)|reflexivity].
  - intros x X. apply in_map_iff in X as (i & <- & T). destruct (Own i T) as (j & I). destruct (St _ _ I) as [A (m1 & H) An (m2 & G) Ca]. pose proof An as An'. rewrite G in An'. split; [exact (proj1 (answered_row _ _ _ _ I (script_prefix _ _ _ _ An')))|].
    split; [eexists; split; [exact (in_map _ _ _ T)|reflexivity]|]. intros M. assert (Nr : project i (half Remote (seen_of c)) <> []) by (intros E; apply M; unfold answered_line; cbn [msgs]; now rewrite E).
    assert (Ns : project i (half Local (seen_of s)) <> []) by (rewrite G; intros E; now apply app_eq_nil in E as [E _]). destruct (Ca Ns) as [Eq _].
    eexists. split; [split; [apply (in_map (fun i => answered_line s i (project i (half Local (seen_of s))))) with (x := i); apply in_talked; rewrite Eq; now apply in_talked|reflexivity]|].
    split; [exact (proj2 (answered_row _ _ _ _ I An) Ns)|]. cbn [answered_line stage]. intros E. apply far_yes. rewrite G. exact (ended_more _ _ (far_ended _ _ E)).
Qed.

(** *** The verdicts *)
Lemma asks_have r : In r h2_rows -> XRun.lookup (HFUri.B ":method") (fst (r_ask r)) <> None.
Proof. unfold h2_rows. rewrite in_map_iff. intros ([k [[[m a] p] b]] & <- & _). discriminate. Qed.
Lemma answers_have r : In r h2_rows -> XRun.lookup (HFUri.B ":status") (fst (r_answer r)) <> None.
Proof. unfold h2_rows. rewrite in_map_iff. intros ([k j] & <- & _). discriminate. Qed.
Theorem h2_agrees cuts t c s : closed cuts c0 s0 t c s -> Agrees (h2_seen c s).
Proof. intros C. exact (linked_agrees _ _ (tabled_links _ rows_apart _ _ (h2_tabled _ _ _ _ C))). Qed.
Theorem h2_verdict cuts t c s : closed cuts c0 s0 t c s -> (Fulfils (h2_seen c s) <-> Through h2_rows (client_book c) (server_book s)).
Proof. intros C. exact (tabled_verdict _ rows_apart asks_have answers_have _ _ (h2_tabled _ _ _ _ C)). Qed.
Theorem h2_open cuts t c s : closed cuts c0 s0 t c s -> ~ Through h2_rows (client_book c) (server_book s) -> Open_ (h2_seen c s).
Proof.
  intros C N. pose proof (tabled_links _ rows_apart _ _ (h2_tabled _ _ _ _ C)) as L. apply (unsettled_open _ _ L). intros S. apply N, (h2_verdict _ _ _ _ C), (fulfils_settled _ _ L), S.
Qed.
Definition job_method (j : job) := fst (fst (fst j)).
Definition job_path (j : job) := snd (fst j).
Definition narrow_jobs := forall j, In j jobs -> wide_target (job_method j) (job_path j) = false.
Lemma job_named i j : In (i,j) (asks jobs) -> (named (row_of (i,j)) <-> wide_target (job_method j) (job_path j) = false).
Proof.
  intros N. pose proof (proj1 (job_there _ _ N)) as F. destruct j as [[[m a] p] b]. unfold job_ok in F. rewrite !andb_true_iff in F. destruct F as [[[[A _] _] _] _].
  destruct (aimed_target _ _ _ _ _ A (or_intror eq_refl)) as (u & x & T & I & K); try reflexivity. unfold named, row_of. cbn [r_ask fst snd job_method job_path]. split.
  - intros (u' & x' & T' & K' & _). rewrite T in T'. injection T' as <-. rewrite K in K'. now destruct (wide_target m p).
  - intros W. rewrite W in K. eauto.
Qed.
(** What the client has made of its jobs, when each has its answer. *)
Definition all_answered c := map (result_of (k_watch (m_link c))) (asks jobs) = map (fun ij => (fst ij,right_answer (snd ij))) (asks jobs).
Theorem h2_fulfils cuts t c s : closed cuts c0 s0 t c s -> all_answered c -> narrow_jobs -> Fulfils (h2_seen c s).
Proof.
  intros C O Na. apply (h2_verdict _ _ _ _ C). destruct (closed_streamed _ _ _ _ C) as [St Own]. pose proof (closed_holds _ _ _ _ Oc Os _ _ _ C) as H.
  intros x r X R Kr. cbn [out client_book] in X. apply in_map_iff in X as (i & <- & T). destruct (Own i T) as (j & I). cbn [asked_line key stage] in *.
  assert (A : full (section_of (reply_to j)) (rsp_body (reply_to j)) (project i (half Remote (seen_of c))) /\ project i (half Local (seen_of s)) = project i (half Remote (seen_of c)) /\
    full (ask_fields j) (content_of j) (project i (half Remote (seen_of s))) /\ project i (half Remote (seen_of s)) = project i (half Local (seen_of c))).
  { pose proof (proj2 (cl_results _ _ _ _ H _ _ I)) as V. assert (E : snd (result_of (k_watch (m_link c)) (i,j)) = right_answer j).
    { exact (f_equal snd (ext_in_map O _ I)). }
    rewrite E in V. cbn [says_of right_answer] in V. destruct V as (_ & _ & V). exact V. }
  destruct A as (A1 & A2 & A3 & A4). rewrite <- A4, (full_ended _ _ _ A3). split; [reflexivity|]. destruct (job_there _ _ I) as [_ Ir].
  assert (r = row_of (i,j)) as -> by (apply (same_row _ rows_apart); [exact R|exact Ir|exact (eq_sym Kr)]). split; [apply (job_named _ _ I), Na; exact (proj1 (numbered_in _ _ _ _ I))|].
  assert (T' : In i (talked (half Remote (seen_of s)))) by (apply in_talked; rewrite A4; now apply in_talked). cbn [into out server_book client_book].
  eexists _,_,_. split; [split; [exact (in_map _ _ _ T')|reflexivity]|]. split; [cbn; now rewrite (full_ended _ _ _ A3)|].
  split; [split; [apply (in_map (fun i => answered_line s i _)) with (x := i); exact T'|reflexivity]|]. split; [left; cbn; now rewrite A2, (full_ended _ _ _ A1)|].
  split; [split; [apply (in_map (fun i => answered_line c i _)) with (x := i); exact T|reflexivity]|]. left. cbn. now rewrite (full_ended _ _ _ A1).
Qed.
Corollary h2_finished t c s : closed false c0 s0 t c s -> mux_next c = H2Finished -> narrow_jobs -> Fulfils (h2_seen c s).
Proof.
  intros C F Na. apply (h2_fulfils _ _ _ _ C); [|exact Na]. unfold all_answered. destruct jobs as [|j l] eqn:E; [reflexivity|]. rewrite <- E in *.
  pose proof (client_through _ _ _ Oc Os _ _ _ C F ltac:(congruence)) as X. pose proof (closed_holds _ _ _ _ Oc Os _ _ _ C) as H.
  assert (Y : m_phase c = Done /\ m_show c = []). { pose proof (cl_never _ _ _ _ H) as Nv. unfold mux_next in F. destruct (k_left _); [|discriminate]. destruct (m_phase c) eqn:Ph; [discriminate| |now destruct (Nv r)]. destruct (m_show c); [auto|discriminate]. }
  rewrite (cl_shows _ _ _ _ H (proj2 Y) (proj1 Y) ltac:(congruence)) in X. now injection X.
Qed.
Theorem h2_wide_gap cuts t c s i j : closed cuts c0 s0 t c s -> In i (talked (half Local (seen_of c))) -> In (i,j) (asks jobs) -> wide_target (job_method j) (job_path j) = true -> Open_ (h2_seen c s).
Proof.
  intros C T I W. apply (h2_open _ _ _ _ C). intros Th. destruct (Th (asked_line c i (project i (half Local (seen_of c)))) (row_of (i,j))) as (_ & M & _); [exact (in_map _ _ _ T)|exact (proj2 (job_there _ _ I))|reflexivity|]. apply (job_named _ _ I) in M. congruence.
Qed.

(** *** Which message it is *)
(** The instance in the reader's books is among the message heads that the
    writer put on the connection: the same frame of it, by position, with
    the same stream, ordinal and fields. *)
Definition Grounded R W (l : list line) := forall z m, In z l -> In m (msgs z) -> exists h, In h (marks R) /\ In h (marks W) /\ which h = fst m /\ vf (snd m) = Some (regular (snd h)).
Lemma head_marked i f h : forall U n s es, project i U = Head f h :: es -> count_occ Nat.eq_dec s i = 0 -> exists m, In m (marks_at n s U) /\ which m = (i,0) /\ snd m = h.
Proof.
  induction U as [|[k e] U IH]; intros n s es E Z0; [discriminate|]. change ((k,e) :: U) with ([(k,e)] ++ U) in E. rewrite project_app, project_one in E.
  destruct (Nat.eqb_spec i k) as [<-|N].
  - destruct e as [[g|p] fs|g d x|]; cbn [event_of Datatypes.app marks_at] in *; try discriminate; try (exact (IH _ _ _ E Z0)). injection E as -> -> _. eexists. split; [now left|]. unfold which. cbn. now rewrite Z0.
  - cbn [Datatypes.app] in E. destruct e as [[g|p] fs|g d x|]; cbn [marks_at]; try (exact (IH _ _ _ E Z0)). destruct (IH (S n) (k :: s) _ E) as (m & M & X); [cbn; destruct (Nat.eq_dec k i); [congruence|exact Z0]|]. exists m. split; [now right|exact X].
Qed.
Lemma marks_sub R z m : In m (marks R) -> In m (marks (R ++ z)).
Proof. intros I. unfold marks. destruct (marks_more R z 0 []) as [s' ->]. apply in_or_app. now left. Qed.
Lemma script_starts h a es : Script h a es -> es <> [] -> exists f l, es = Head f h :: l.
Proof. intros [->|[(cs & m & -> & _)|[[_ ->]|(cs & d & -> & _)]]] N; [now destruct N|eauto..]. Qed.
Lemma veiled_fields t v : vf (veil t v) = vf v. Proof. unfold veil. destruct t; [reflexivity|]. now destruct (vrole v). Qed.
Theorem h2_grounded cuts t c s : closed cuts c0 s0 t c s -> Grounded (half Remote (seen_of s)) (half Local (seen_of c)) (into (server_book s)) /\ Grounded (half Remote (seen_of c)) (half Local (seen_of s)) (into (client_book c)).
Proof.
  intros C. destruct (closed_streamed _ _ _ _ C) as [St Own]. destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [Jc _ _ _ _ _ _ _]). pose proof (ps_still _ _ _ _ _ _ _ _ Jc) as D. unfold of_client in D.
  destruct (wy_read _ _ _ _ _ (du_up _ _ _ _ _ D)) as (e1 & _ & Up). destruct (wy_read _ _ _ _ _ (du_down _ _ _ _ _ D)) as (e2 & _ & Dn). change (half Local (seen_of c) = half Remote (seen_of s) ++ e1) in Up. change (half Local (seen_of s) = half Remote (seen_of c) ++ e2) in Dn.
  split; intros z m Z M.
  - cbn [into server_book] in Z. apply in_map_iff in Z as (i & <- & T). cbn [asked_line msgs] in M. pose proof T as Tn. apply in_talked in Tn.
    assert (T' : In i (talked (half Local (seen_of c)))) by (apply in_talked; rewrite Up, project_app, heads_app; intros E; apply app_eq_nil in E as [E _]; contradiction).
    destruct (Own i T') as (j & I). destruct (St _ _ I) as [A (more & H) _ _ _]. rewrite H in A. apply script_prefix in A. assert (N : project i (half Remote (seen_of s)) <> []) by (intros E; now rewrite E in Tn).
    destruct (script_starts _ _ _ A N) as (f & l & E). destruct (head_marked _ _ _ _ 0 [] _ E eq_refl) as (h & Ih & Wh & Fh). exists h. split; [exact Ih|]. split; [rewrite Up; exact (marks_sub _ _ _ Ih)|].
    destruct (script_heads _ _ _ A) as [X|[X _]]; [contradiction|]. rewrite X in M. destruct M as [<-|[]]. split; [exact Wh|]. cbn [snd]. now rewrite veiled_fields, Fh.
  - cbn [into client_book] in Z. apply in_map_iff in Z as (i & <- & T). cbn [answered_line msgs] in M. destruct (Own i T) as (j & I). destruct (St _ _ I) as [_ _ A (more & H) _]. rewrite H in A. apply script_prefix in A.
    assert (N : project i (half Remote (seen_of c)) <> []) by (intros E; rewrite E in M; destruct M).
    destruct (script_starts _ _ _ A N) as (f & l & E). destruct (head_marked _ _ _ _ 0 [] _ E eq_refl) as (h & Ih & Wh & Fh). exists h. split; [exact Ih|]. split; [rewrite Dn; exact (marks_sub _ _ _ Ih)|].
    destruct (script_heads _ _ _ A) as [X|[X _]]; [contradiction|]. rewrite X in M. unfold answered_msgs in M. cbn [rinst] in M. rewrite (answer_final _ (proj1 (job_there _ _ I))) in M. destruct M as [<-|[]]. split; [exact Wh|]. cbn [snd]. now rewrite veiled_fields, Fh.
Qed.
End Closed.
