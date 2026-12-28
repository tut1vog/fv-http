(** * RT-II: a right gateway is safe end to end

    [right_consistent]: at every moment of every execution of a right
    gateway ([RTProxy.CorrectProxy]) the observation of both hops is well
    formed and has no conflict of HCC-X.
    [right_complete]: when the execution is over as well
    ([RTProxy.CompleteExec]), the observation is complete.
    [right_safe]: so it is safe.

    The two premises are about the events and the state of the execution
    and mention nothing of HCC-X; the conclusions are HCC-X v0.1's own
    predicates, on the observation that [RTObs] makes.

    One premise more is about the client's jobs ([known_targets]): no
    OPTIONS for a path that starts with two slashes.  HCC-X v0.1 reads
    such a target as one of no known identity; [RTRightEx.two_slashes_gap]
    is a finished execution of a right gateway that is a gap for that
    reason alone.  The premise is a limit of what HCC-X v0.1 can express,
    not a rule for gateways, and it is sufficient: an execution
    without it need not be a gap ([RTOverEx.options_end]; [RTOver.Unnamed]
    is the exact condition). *)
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

(** ** The client's targets *)
Definition known_targets (jobs : list job) := forall m a p b, In (m, a, p, b) jobs -> slashes m p = false.
Lemma job_target m a p b : job_ok (m, a, p, b) = true -> matchb host_value a = true /\ matchb origin_form p = true /\ HFResource.a_host (HFResource.parse_auth a) <> [] /\ bytes_eqb m s_CONNECT = false.
Proof.
  unfold job_ok. cbv zeta. rewrite !andb_true_iff. intros [[[[A _] _] _] _]. unfold RefAim.aimed in A. cbv zeta in A. rewrite !andb_true_iff in A. destruct A as [[[[[[[A1 A2] _] _] A5] _] _] _]. apply negb_true_iff in A2.
  assert (Pt : p = HFTranslateTarget.path_for m (RefAim.web_ref http_s a p)).
  { apply RefAim.is_one_ok in A5. unfold ask_fields in A5. destruct (_ || _); cbn in A5; now injection A5. }
  apply HFResource.http_uri_ok_iff in A1. unfold RefAim.web_ref in *. destruct (cut x3f p) as [pa q] eqn:Cu.
  assert (Pp : p = pa ++ HFUri.pre [x3f] q). { unfold cut in Cu. destruct (split_first x3f p) as [[l z]|] eqn:E; injection Cu as <- <-; [now apply split_first_spec in E|]. symmetry. apply app_nil_r. }
  pose proof A1 as A1'. apply HFResource.http_uri_ok_iff in A1'. unfold HFResource.http_uri_ok in A1'. cbn [u_sch u_auth u_path u_qry orb] in A1'. rewrite !andb_true_iff in A1'. destruct A1' as [[[[[_ B1] B2] B3] B4] B5].
  split; [|split; [|split; [|exact A2]]].
  - apply matchb_spec in B1. apply matchb_spec. unfold authority in B1. inversion B1 as [| |? ? u v M1 M2| | | |]; subst. inversion M1 as [| | |? ? ? M3|? ? ? M3| |]; subst; [|inversion M3; subst; exact M2]. exfalso.
    inversion M3 as [| |? ? u1 v1 _ M5| | | |]; subst. inversion M5; subst. match goal with L : _ <= bnat ?c <= _ |- _ => assert (c = x40) as -> by (apply (f_equal (fun o => match o with Some z => z | None => c end) (eq_trans (eq_sym (Byte.of_to_nat c)) (eq_trans (f_equal Byte.of_nat (Nat.le_antisymm _ _ (proj2 L) (proj1 L))) (Byte.of_to_nat x40))))) end.
    unfold HFResource.parse_auth in B3. rewrite <- app_assoc in B3. cbn [Datatypes.app] in B3. destruct (split_first x40 (u1 ++ x40 :: v)) as [[? ?]|] eqn:E.
    + destruct (HFResource.split_hp _). discriminate B3.
    + clear -E. induction u1 as [|c u1 IH]; cbn [Datatypes.app split_first] in E; [discriminate E|]. destruct (byte_eqb c x40); [discriminate|]. destruct (split_first x40 (u1 ++ x40 :: v)) as [[? ?]|]; [discriminate|auto].
  - apply matchb_spec. apply matchb_spec in B4. assert (N : pa <> []).
    { intros ->. cbn [Datatypes.app] in Pp. unfold HFTranslateTarget.path_for in Pt. rewrite Pp in Pt. destruct (HFTargetUri.server_wide _ _) eqn:Sw; destruct q; vm_compute in Pt; discriminate Pt. }
    rewrite Pp. unfold origin_form. apply MSeq.
    + unfold path_abempty in B4. inversion B4 as [| | | | |a0|a0 u v M1 M2]; subst; [now destruct N|]. exact (MSeq _ _ _ _ M1 M2).
    + destruct q as [q|]; [|apply MAltR; constructor]. cbn [HFUri.pre] in *. apply MAltL. apply (MSeq _ _ [x3f] q); [constructor; lia|]. now apply matchb_spec.
  - intros E. rewrite E in B2. discriminate B2.
Qed.
Lemma job_full jobs m a p b : known_targets jobs -> In (m, a, p, b) jobs -> job_ok (m, a, p, b) = true -> vfull1 (qv (m, a, p, b)).
Proof.
  intros K I J. destruct (job_target _ _ _ _ J) as (A & P & H & C). apply fullb1_ok. unfold qv, rqview, target_of.
  assert (L : XRun.lookup (U ":method") (ask_fields (m, a, p, b)) = Some m /\ XRun.lookup (U ":scheme") (ask_fields (m, a, p, b)) = Some http_s /\ XRun.lookup (U ":path") (ask_fields (m, a, p, b)) = Some p /\ XRun.lookup (U ":authority") (ask_fields (m, a, p, b)) = Some a) by (repeat split).
  destruct L as (-> & -> & -> & ->). change (XRun.cx_of (Some http_s)) with (Some (HFTargetUri.mkIn (Some HFResource.Http) false None)). cbn iota beta. unfold fullb1. cbn [vm vrole vt vf vc vtr is_some andb]. rewrite !andb_true_r.
  apply (origin_ident m p a); auto. exact (K _ _ _ _ I).
Qed.

(** One response instance has one source, whatever says which. *)
Lemma sources_nodup y (f : nat -> option src) : NoDup (map fst (flat_map (fun w => match wi w with (i, 0) => match f i with Some s => [((i, 0), s)] | None => [] end | _ => [] end) (swrites (gw_srv y)))).
Proof.
  assert (N : NoDup (map wi (swrites (gw_srv y)))) by (apply rw_nodup, ks_nodup). revert N. generalize (swrites (gw_srv y)) as l. induction l as [|v l IH]; intros N; [constructor|]. cbn [map flat_map] in *. inversion N as [|? ? N1 N2]; subst. rewrite map_app.
  assert (K : forall x, In x (map fst (flat_map (fun w => match wi w with (i, 0) => match f i with Some s => [((i, 0), s)] | None => [] end | _ => [] end) l)) -> In x (map wi l)).
  { intros x I. apply in_map_iff in I as ([z s] & <- & I). apply in_flat_map in I as (v' & I & J). apply in_map_iff. exists v'. split; [|exact I]. destruct (wi v') as [i [|o]]; [|destruct J]. destruct (f i); [|destruct J]. destruct J as [J|[]]. injection J as <- _. reflexivity. }
  apply NoDup_app; [|exact (IH N2)|].
  - destruct (wi v) as [i [|o]]; [destruct (f i)|]; repeat constructor. intros [].
  - intros x I J. apply N1. apply K in J. destruct (wi v) as [i [|o]]; [destruct (f i)|]; cbn in I; [destruct I as [<-|[]]; exact J|destruct I|destruct I].
Qed.

(** ** What a right gateway sends on is what it read *)
Section Right.
Variables (jobs : list job) (t : list event) (y : core).
Hypothesis X : Reach jobs t y.
Hypothesis C : CorrectProxy t y.
Hypothesis A : Asked jobs y.
(** The answers that the gateway gives, those of the table among them. *)
Variable S : table.
Hypothesis Tab : forall i a, slot (y_g y) i = Some (i, a) -> S i = Some a.
Hypothesis H : Ends jobs S y.
Local Abbreviation seen := (observed_as t y).
Local Abbreviation up := (g_up (y_g y)).
Local Abbreviation lg := (gw_seen y).
Local Abbreviation lc := (cl_seen y).
Let F : Facts t y := proj1 (exec_facts _ _ _ X).

(** A stream sent on as the n-th request upstream: whose it is, and what
    it is upstream. *)
Lemma sent_on_as i n : In (i, n) (fwd_pairs t) -> exists j u q, In (i, j) (asks jobs) /\ job_ok j = true /\ whole (y_g y) i = Some (ask_fields j, content_of j) /\ up_of (ask_fields j) (content_of j) = Some (u, q) /\ nth_error (c_sent up) n = Some q.
Proof.
  intros I. pose proof I as I0. apply fwd_pair_in in I as (a & b & I). apply (fa_true _ _ F) in I. destruct I as (_ & _ & _ & q & _ & _ & N).
  destruct (sent_from _ _ _ X A n q N) as (i' & j & u & I' & R). rewrite (fwd_pair_once _ _ _ _ _ _ X I0 I') in *. exists j, u, q. tauto.
Qed.
Lemma sent_value j q u : up_of (ask_fields j) (content_of j) = Some (u, q) -> fwdq J21 (qv j) (XOneH1Ex.reqv q).
Proof. intros Up. destruct (req_kept _ _ _ _ Up (proj2 (job_solid j))) as [K _]. exists (qv j), (h1req XOneH13.cx1 q). split; [reflexivity|]. split; [reflexivity|exact K]. Qed.
Lemma b_sent v n : In v (w (rqs (xone (hopB t y)))) -> wk v = Some n -> exists q, nth_error (c_sent up) n = Some q /\ wv v = XOneH1Ex.reqv q.
Proof.
  intros I K. apply (way_w _ _ _ _ _ _ (sent_on _ _ _ X)) in I as (m & x & N & ->). injection K as ->. destruct (sent_val _ _ _ X _ _ N) as (q & Q & E). exists q. split; [exact Q|exact E].
Qed.
Lemma b_got v n : In v (r (rsp (xone (hopB t y)))) -> rs v = Some (0, n) -> rk v = Some n /\ exists q w r, nth_error (c_got up) n = Some (n, r) /\ nth_error (c_sent up) n = Some q /\ reply q false = (r, w, CKeep) /\ 200 <= rsp_status r /\ rv v = XOneH1Ex.rspv (Some (req_method q)) r.
Proof.
  intros I K. apply (way_r _ _ _ _ _ _ _ _ (said_on _ _ _ X) (got_on _ _ _ X) (lv_r _ _ (same_places _ _ _ X))) in I as (m & x & N & ->). injection K as ->. split; [reflexivity|].
  destruct (got_val _ _ _ X _ _ N) as (r & Q & E). destruct (got_same _ _ _ X A _ _ _ Q) as (_ & q & w & _ & Sq & _ & Re & St). exists q, w, r. rewrite Sq in E. auto.
Qed.
Lemma relayed_as i n : In (ERelay i n) t -> In (i, n) (fwd_pairs t) /\ exists q r a, fetched up n = Some (q, r) /\ down_of (req_method q) r = Some a /\ slot (y_g y) i = Some (i, a) /\
  nth_error (c_got up) n = Some (n, r) /\ nth_error (c_sent up) n = Some q /\ fwd1 (h1rsp r) (fnview (fst a) (snd a) []).
Proof.
  intros I. split; [exact (cp_relay _ _ C _ _ I)|]. pose proof (fa_true _ _ F _ I) as (q & r & [fs b] & Fe & Dn & Sl). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & Sq & Er & _). cbn [fst snd] in *. subst r'.
  destruct (got_same _ _ _ X A _ _ _ G) as (_ & q' & w & _ & Sq' & _ & Re & _). rewrite Sq in Sq'. injection Sq' as <-.
  assert (Rf : rsp_sim r r) by (unfold rsp_sim; repeat split; apply fs_sim_refl).
  destruct (relay_fit _ _ _ _ _ _ Re Rf Dn) as (_ & _ & Pl). exists q, r, (fs, b). split; [exact Fe|]. split; [exact Dn|]. split; [exact Sl|]. split; [exact G|]. split; [exact Sq|]. exact (proj1 (rsp_kept _ _ _ _ Dn Pl)).
Qed.

Lemma prov_nodup : NoDup (map fst (provenance t y)).
Proof. exact (sources_nodup y (src_of t y)). Qed.
Lemma nodup_fst {T1 T2} (l : list (T1 * T2)) : NoDup (map fst l) -> NoDup l.
Proof. apply NoDup_map_inv. Qed.

(** ** Layer 1: at every moment *)
Theorem agreed_wf : TWF J21 seen.
Proof.
  split; [exact (hop_a_wf _ _ _ H)|]. split; [exact (hop_b_wf _ _ _ X)|]. split; [exact prov_nodup|]. exact (nodup_fst _ (cp_once _ _ C)).
Qed.
Lemma read_value x i j : In x (r (rqs (hopA y))) -> rk x = Some i -> In (i, j) (asks jobs) -> rv x = qv j.
Proof.
  intros I K J. apply (a_rq _ _ _ H) in I as (n & i' & j' & I & _ & ->). injection K as ->. cbn. f_equal. exact (RefH2Safe.numbered_one _ _ _ _ _ I J).
Qed.
Lemma asked_same i n x v : In (i, n) (fwd_pairs t) -> In x (r (rqs (hopA y))) -> rk x = Some i -> In v (w (rqs (xone (hopB t y)))) -> wk v = Some n -> fwdq J21 (rv x) (wv v).
Proof.
  intros I Ix Kx Iv Kv. destruct (sent_on_as _ _ I) as (j & u & q & Ij & _ & _ & Up & Nq). rewrite (read_value _ _ _ Ix Kx Ij). destruct (b_sent _ _ Iv Kv) as (q' & Nq' & ->). rewrite Nq in Nq'. injection Nq' as <-. exact (sent_value _ _ _ Up).
Qed.
Theorem agreed_no_conflict : ~ TConflict J21 seen.
Proof.
  rewrite tconflict_kinds. intros [[Z|Z]|[[Z|Z]|Z]].
  - exact (hop_a_consistent _ _ _ H Z).
  - exact (hop_b_consistent _ _ _ X A Z).
  - destruct Z as (i & n & x & v & I & Ix & Kx & Iv & Kv & N & _). exact (N (asked_same _ _ _ _ I Ix Kx Iv Kv)).
  - destruct Z as (v & b & x & Iv & Ip & Ix & Sx & N). destruct (source_relay _ _ _ _ _ X Ip (gate_write _ _ Iv)) as (i & n & R & Wi & Wk & -> & _).
    destruct (relayed_as _ _ R) as (_ & q & r & a & _ & _ & So & G & Sq & K). destruct (b_got _ _ Ix Sx) as (_ & q' & w & r' & G' & Sq' & _ & _ & Vx). rewrite G in G'. injection G' as <-.
    apply (a_wr _ _ _ H) in Iv as (i' & fs & bd & Sv & _ & ->). injection Wi as ->. rewrite (Tab _ _ So) in Sv. injection Sv as ->. apply N. rewrite Vx. exists (h1rsp r), (fnview fs bd []). split; [reflexivity|]. split; [reflexivity|exact K].
  - exact (paired_no_assoc _ _ _ X (cp_relay _ _ C) Z).
Qed.

End Right.

(** ** Layer 2: when the execution is over *)
Section Over.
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
Hypothesis K : known_targets jobs.
(** The client's exchanges are over because their messages are whole. *)
Lemma all_done i j : In (i, j) (asks jobs) -> done_on lc HFH2State.Local i = true /\ done_on lc HFH2State.Remote i = true.
Proof.
  intros I. destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. pose proof (RefH2Pair.ps_still _ _ _ _ _ _ _ _ (ho_client _ _ _ _ H)) as T.
  assert (Dn : m_phase (y_c y) = Done).
  { pose proof (ce_client _ _ E) as M. unfold mux_next in M. destruct (k_left _); [|discriminate M]. destruct (m_phase (y_c y)) as [| |r] eqn:Ph; [discriminate M|reflexivity|]. destruct (RefH2Pair.ps_never _ _ _ _ _ _ _ _ (ho_client _ _ _ _ H) _ Ph). }
  pose proof (ho_done _ _ _ _ H Dn) as Th. unfold through in Th. rewrite forallb_forall in Th. specialize (Th _ I). cbn [fst] in Th. unfold over_with, disowned in Th. rewrite (tr_open _ _ _ _ _ _ T), andb_false_r, orb_false_r in Th.
  destruct (asked_job _ _ _ _ _ _ _ _ T I) as (_ & [L1 L2] & _). change (HFH2EnvelopeSignals.limit_of None) with 2147483647%Z in Th. rewrite (proj2 (Z.leb_le _ _)) in Th by lia. rewrite orb_false_r in Th. unfold shut in Th.
  rewrite (RefH2Duo.pl_view _ (tr_plain_c _ _ _ _ _ _ T)) in Th. unfold done_on, cl_seen. revert Th. unfold RefH2Duo.st_of. destruct (project i (half HFH2State.Local _)) as [|u z], (project i (half HFH2State.Remote _)) as [|u' z']; try (now intros Th; discriminate Th);
  match goal with |- context [match RefH2Duo.ended ?a with _ => _ end] => destruct (RefH2Duo.ended a) eqn:Ea end; match goal with |- context [match RefH2Duo.ended ?a with _ => _ end] => destruct (RefH2Duo.ended a) eqn:Eb end; intros Th; try discriminate Th; split; auto.
Qed.
Lemma frames_said who i e d : forall os s u, goes who s os = Some u -> In (i, e) (half d os) -> RefH2Safe.event_of e <> [].
Proof.
  induction os as [|o os IH]; intros s u G I; [destruct I|]. cbn [goes] in G. destruct (go who s o) as [v|] eqn:Q; [|discriminate].
  change (o :: os) with ([o] ++ os) in I. unfold half in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [|exact (IH _ _ G I)].
  destruct o as [d' j e'|? ? ?|?|? ? ?]; [|destruct d; destruct I|destruct d; destruct I|destruct d; destruct I]. assert (Ee : (j, e') = (i, e)) by (destruct d, d'; cbn in I; first [destruct I as [I|[]]; exact I|destruct I]). injection Ee as -> ->.
  cbn [go] in Q. destruct (message_op e) as [op|] eqn:M; [|discriminate]. clear -M. destruct e as [[]| |]; cbn in M |- *; discriminate.
Qed.
Lemma project_some i e l : In (i, e) l -> RefH2Safe.event_of e <> [] -> project i l <> [].
Proof. intros I N Z. apply in_split in I as (a & b & ->). rewrite RefH2Duo.project_next in Z. apply app_eq_nil in Z as [_ Z]. now apply app_eq_nil in Z as [Z _]. Qed.
Lemma gate_frame i e d : In (i, e) (half d (w_seen (watch_of (y_g y)))) -> exists j, In (i, j) (asks jobs).
Proof.
  intros I. destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. pose proof (RefH2Pair.ps_still _ _ _ _ _ _ _ _ (ho_client _ _ _ _ H)) as T.
  pose proof (project_some _ _ _ I (frames_said _ _ _ _ _ _ _ (linked_goes _ _ (h2_gate _ _ (exec_h2 _ _ _ X))) I)) as N. destruct d.
  - destruct (answer_state _ _ _ _ _ _ i T N) as (j & _ & _ & Ij & _). eauto.
  - destruct (asked_of _ _ _ _ _ _ i T N) as (j & Ij & _). eauto.
Qed.
Lemma client_frame i e d : In (i, e) (half d (w_seen (k_watch (m_link (y_c y))))) -> exists j, In (i, j) (asks jobs).
Proof.
  intros I. destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. pose proof (RefH2Pair.ps_still _ _ _ _ _ _ _ _ (ho_client _ _ _ _ H)) as T. destruct d.
  - exact (RefH2Safe.cs_mine _ _ (RefH2Safe.we_shape _ _ _ (tr_client _ _ _ _ _ _ T)) i e I).
  - destruct (RefH2Way.wy_read _ _ _ _ _ (tr_down _ _ _ _ _ _ T)) as (ev & _ & Z). apply (gate_frame i e HFH2State.Local). rewrite Z. apply in_or_app. now left.
Qed.
Lemma all_job i : (exists j, In (i, j) (asks jobs)) -> done_on lc HFH2State.Local i = true /\ done_on lc HFH2State.Remote i = true /\ done_on lg HFH2State.Local i = true /\ done_on lg HFH2State.Remote i = true.
Proof.
  intros (j & I). destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. destruct (all_done _ _ I) as [A B]. destruct (en_cl_answers _ _ _ En _ B) as (D & _). destruct (en_gw_answers _ _ _ En _ D) as (G & _). auto.
Qed.
Theorem hop_a_complete : Complete vfull1 final1 (hopA y).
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
  assert (Fq : forall i j, In (i, j) (asks jobs) -> vfull1 (qv j)).
  { intros i j I. destruct (asked_job _ _ _ _ _ _ _ _ T I) as (J & _). destruct j as [[[m a] p] b]. refine (job_full jobs _ _ _ _ K _ J). destruct (RefH2Safe.numbered_in _ _ _ _ I) as (Ij & _). exact Ij. }
  assert (Fr : forall i fs b, settled (y_g y) i = Some (fs, b) -> done_on lg HFH2State.Local i = true -> vfull1 (fnview fs b [])).
  { intros i fs b Si D. destruct (en_gw_asks _ _ _ En _ D) as (_ & j & Ij & _). destruct (asked_job _ _ _ _ _ _ _ _ T Ij) as (J & _). destruct (RefH2Duo.job_facts _ J) as (m & M & _).
    destruct (tr_fit _ _ _ _ _ _ T _ _ _ _ _ Si Ij M) as (r & -> & _). unfold vfull1, fnview. cbn [vm vrole vt vf vc vtr]. repeat split; discriminate. }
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

Lemma answered : length (c_got up) = length (c_sent up).
Proof.
  pose proof (lv_own _ _ (same_places _ _ _ X)) as O. unfold c_owner in O. rewrite (ce_awaits _ _ E) in O. cbn [length] in O. destruct (log_le _ _ _ X) as (A & B & D). lia.
Qed.
Lemma slot_event i a : slot (y_g y) i = Some a -> exists e, In e t /\ settles [e] = [i] /\ find (settled_by i) t = Some e.
Proof.
  intros S. assert (I : In i (settles t)). { rewrite (fa_settles _ _ F). unfold slot in S. apply find_some in S as [I S]. apply Nat.eqb_eq in S. subst i. now apply in_map. }
  pose proof I as I0. unfold settles in I. apply in_flat_map in I as (e & I & J). assert (Z : settles [e] = [i]) by (destruct e; cbn in J |- *; first [destruct J as [->|[]]; reflexivity|destruct J]). exists e. split; [exact I|]. split; [exact Z|]. exact (settled_once _ (fa_once _ _ F) _ _ I Z).
Qed.
Lemma read_origin n q r : fetched up n = Some (q, r) -> origin_of t y n = Some (0, n).
Proof. intros Fe. destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & _). exact (proj1 (source_found _ _ _ _ _ _ X G)). Qed.
Lemma slot_source i a : slot (y_g y) i = Some a -> exists s, src_of t y i = Some s.
Proof.
  intros S. destruct (slot_event _ _ S) as (e & I & Z & Fd). unfold src_of. rewrite Fd. destruct e; try discriminate Z; eauto. pose proof (fa_true _ _ F _ I) as (q & r & ? & Fe & _). rewrite (read_origin _ _ _ Fe). cbn. eauto.
Qed.
Lemma write_source v : In v (swrites (gw_srv y)) -> exists i s, wi v = (i, 0) /\ src_of t y i = Some s.
Proof.
  intros I. destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. apply (a_wr _ _ _ En) in I as (i & fs & b & Si & _ & ->). unfold settled in Si. destruct (slot (y_g y) i) as [a|] eqn:S; [|discriminate Si]. destruct (slot_source _ _ S) as (s & Sr). exists i, s. auto.
Qed.
Lemma prov_in v i s : In v (swrites (gw_srv y)) -> wi v = (i, 0) -> src_of t y i = Some s -> In (wi v, s) (provenance t y).
Proof. intros I W S. unfold provenance. apply in_flat_map. exists v. split; [exact I|]. rewrite W, S. now left. Qed.
Lemma prov_length : length (provenance t y) = length (swrites (gw_srv y)).
Proof.
  unfold provenance. pose proof write_source as W. revert W. generalize (swrites (gw_srv y)) as l. induction l as [|v l IH]; intros W; [reflexivity|]. cbn [flat_map]. destruct (W v (or_introl eq_refl)) as (i & s & -> & ->). exact (f_equal S (IH (fun v' I' => W v' (or_intror I')))).
Qed.
Lemma answer_there i a j : In (i, j) (asks jobs) -> slot (y_g y) i = Some (i, a) -> In (Wr (i, 0) (Some i) (fnview (fst a) (snd a) [])) (swrites (gw_srv y)).
Proof.
  intros Ij S. destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. apply (a_wr _ _ _ En). exists i, (fst a), (snd a). split; [unfold settled; rewrite S; now destruct a|]. split; [apply (all_job i); eauto|reflexivity].
Qed.
Theorem right_complete_here : TComplete J21 seen.
Proof.
  destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En.
  split; [exact hop_a_complete|]. split; [exact (hop_b_complete _ _ _ X Ak answered)|].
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
End Over.

(** ** The main theorems *)
(** Layer 1.  At every moment of every execution of a right gateway, the
    observation is well formed and free of conflict: no violation, and not
    because the observation says nothing. *)
Theorem right_consistent jobs t y : Exec jobs t y -> CorrectProxy t y -> TWF J21 (observed_as t y) /\ ~ TConflict J21 (observed_as t y).
Proof.
  intros X C. destruct (exec_way _ _ _ X C) as (P & Q & H). pose proof (exec_ends _ _ _ _ H) as En. pose proof (exec_asked _ _ _ X C) as A.
  assert (Sl : forall i a, slot (y_g y) i = Some (i, a) -> settled (y_g y) i = Some a) by (intros i a S; unfold settled; now rewrite S).
  split; [exact (agreed_wf _ _ _ X C _ En)|exact (agreed_no_conflict _ _ _ X C A _ Sl En)].
Qed.
(** Layer 2.  Once such an execution is over, nothing is missing either. *)
Theorem right_complete jobs t y : known_targets jobs -> Exec jobs t y -> CorrectProxy t y -> CompleteExec t y -> TComplete J21 (observed_as t y).
Proof. intros K X C E. exact (right_complete_here _ _ _ X C E K). Qed.
Theorem right_safe jobs t y : known_targets jobs -> Exec jobs t y -> CorrectProxy t y -> CompleteExec t y -> TSafe J21 (observed_as t y).
Proof. intros K X C E. destruct (right_consistent _ _ _ X C). split; [assumption|]. split; [assumption|]. exact (right_complete _ _ _ K X C E). Qed.

(** ** Decided, sent, received, consumed
    The events and the observation count a message of the HTTP/1.1 hop
    from the moment it is decided on: [said_up] and [said_o] hold octets
    that may still wait to be sent ([c_left], [s_left]).  Five stages are
    apart in the state: decided (the event), waiting ([c_left]), sent
    ([c_out]), received by the peer ([s_all]) and consumed by it ([ETake],
    [s_all] without [s_in]).  Once no request waits for its response they
    are the same: whatever was decided on, in either direction, was sent,
    received and read as the message it was. *)
Theorem nothing_waits jobs t y : Exec jobs t y -> c_wait (g_up (y_g y)) = [] ->
  let k := g_up (y_g y) in let s := y_o y in
  takes t = fwds t /\ gots t = saids t /\
  c_left k = [] /\ s_all s = c_out k /\ s_in s = [] /\
  s_left s = [] /\ c_all k = s_out s /\ c_in k = [].
Proof.
  intros X W. cbv zeta. destruct (exec_facts _ _ _ X) as [F P]. pose proof (same_places _ _ _ X) as L. pose proof (lv_own _ _ L) as O. unfold c_owner in O. rewrite W in O. cbn [length] in O. destruct (log_le _ _ _ X) as (A & B & D).
  assert (G : forall (a b : list (nat * RTSys.span)) m n, (exists z, b = a ++ z) -> map fst a = seq 0 m -> map fst b = seq 0 n -> n <= m -> a = b).
  { intros a b m n [z ->] E1 E2 I. apply (f_equal (@length _)) in E1, E2. rewrite length_map, length_seq in E1, E2. rewrite length_app in E2. destruct z; [now rewrite app_nil_r|]. cbn in E2. lia. }
  destruct (fa_fwds _ _ F) as [F1 F2]. destruct (fa_takes _ _ F) as [T1 T2]. destruct (fa_saids _ _ F) as [S1 S2]. destruct (fa_gots _ _ F) as [G1 G2].
  assert (Eq : takes t = fwds t) by (apply (G _ _ _ _ (lv_q _ _ L) T1 F1); lia). assert (Er : gots t = saids t) by (apply (G _ _ _ _ (lv_r _ _ L) G1 S1); lia).
  rewrite Eq in T2. rewrite Er in G2. pose proof (chain_same _ _ _ _ F2 T2) as Lq. pose proof (chain_same _ _ _ _ S2 G2) as Lr.
  destruct (conn_ends _ _ _ _ (exec_h1 _ _ _ X)) as (_ & _ & [u Bu] & [v Bv]). destruct (pl_up _ P) as [a Pa]. destruct (pl_o _ P) as [b Pb].
  unfold said_up, said_o in *. pose proof (f_equal (@length _) Bu) as Lu. pose proof (f_equal (@length _) Bv) as Lv. rewrite length_app in Lu, Lv, Lq, Lr.
  assert (N : forall (l : bytes), length l = 0 -> l = []) by (intros [|? ?]; [reflexivity|discriminate]).
  pose proof (f_equal (@length _) Pa) as La. pose proof (f_equal (@length _) Pb) as Lb. rewrite length_app in La, Lb.
  split; [exact Eq|]. split; [exact Er|]. split; [apply N; lia|]. split; [rewrite Bu, (N u) by lia; now rewrite app_nil_r|]. split; [apply N; lia|]. split; [apply N; lia|]. split; [rewrite Bv, (N v) by lia; now rewrite app_nil_r|]. apply N; lia.
Qed.

(** ** A message in progress is not in the record, and the record says so
    [wholes] leaves out the messages that have not come to their end.
    While there is one, at either end of the HTTP/2 connection and in
    either direction, the record of that end and direction is marked
    incomplete, so the verdict is a gap: never safe, and by
    [right_consistent] no violation. *)
Lemma told_whole l d i e : told l d = true -> In (i, e) (half d l) -> done_on l d i = true.
Proof. unfold told, none_partial. rewrite andb_true_iff, forallb_forall. intros [_ H] I. exact (H _ I). Qed.
Definition in_progress (l : list observation) (d : HFH2State.direction) := exists i e, In (i, e) (half d l) /\ done_on l d i = false.
Lemma progress_told l d : in_progress l d -> told l d = false.
Proof. intros (i & e & I & D). destruct (told l d) eqn:T; [|reflexivity]. rewrite (told_whole _ _ _ _ T I) in D. discriminate D. Qed.
Theorem partial_incomplete t y d : in_progress (cl_seen y) d \/ in_progress (gw_seen y) d -> ~ TComplete J21 (observed_as t y).
Proof.
  intros P [[Ev _] _]. destruct Ev as (_ & [Q1 Q2] & [R1 R2] & _).
  change (told (cl_seen y) HFH2State.Local = true) in Q1. change (told (gw_seen y) HFH2State.Local = true) in Q2. change (told (gw_seen y) HFH2State.Remote = true) in R1. change (told (cl_seen y) HFH2State.Remote = true) in R2.
  destruct P as [P|P]; apply progress_told in P; destruct d; congruence.
Qed.
Theorem partial_gap jobs t y d : Exec jobs t y -> CorrectProxy t y -> in_progress (cl_seen y) d \/ in_progress (gw_seen y) d -> TGap J21 (observed_as t y).
Proof. intros X C P. destruct (right_consistent _ _ _ X C) as [W N]. split; [exact W|]. split; [exact N|]. exact (partial_incomplete _ _ _ P). Qed.
(** The gateway acts on whole messages only: what [wholes] leaves out has
    had no effect.  A gateway that streams would break this, and [wholes]
    would hide what it did. *)
Theorem acts_on_whole jobs t y i j a b : Exec jobs t y -> In (EFwd i j a b) t -> done_on (gw_seen y) HFH2State.Local i = true.
Proof.
  intros X I. apply (fa_true _ _ (proj1 (exec_facts _ _ _ X))) in I. destruct I as (_ & fs & bd & q & W & _). unfold done_on, gw_seen. rewrite mirror_half. unfold whole, asked in W. change (RefH2Duo.ended (request_of Server i (w_seen (watch_of (y_g y)))) = true). now destruct (RefH2Duo.ended _).
Qed.
