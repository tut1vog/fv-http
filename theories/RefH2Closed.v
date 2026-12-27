(** What holds of the closed system of the two HTTP/2 programs, and that
    it comes to its end.

    [closed_holds] is for every run, however the octets are cut and
    wherever the connection breaks. [closed_ends] and [closed_done] are
    for the runs in which it does not break: every step costs something
    that cannot go on for ever, and a run that can go no further has
    answered every job. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Conform RefH2Notes RefH2Way RefH2Duo RefH2Rest RefH2Pair RefH2Origin.
From FvHttp Require HFH2Envelope RefH2 XOne Response.
Import ListNotations.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).

(** ** The two logs *)
Lemma carried_start x ps r : carried x ps r -> forall y qs s, carried (x ++ y) qs s -> E.extract 16384 s = E.Incomplete -> exists more, qs = ps ++ more.
Proof.
  induction 1 as [x|x h pl rest ps z X C IH]; intros y qs s D N; [exists qs; reflexivity|].
  pose proof (extract_more _ y _ _ _ X) as X'. inversion D as [z0 E1 E2 E3|? h' pl' rest' ps' ? X2 C2]; subst; [congruence|].
  rewrite X' in X2. injection X2 as <- <- <-. destruct (IH _ _ _ C2 N) as (more & ->). exists more. reflexivity.
Qed.
Lemma logs_agree who x ks y (ls lk : list (E.header * bytes)) z u : prefix who ++ x = y ++ u -> carried x lk [] -> y = prefix who ++ z -> carried z ls ks -> exists more, lk = ls ++ more.
Proof. intros A B -> C. rewrite <- app_assoc in A. apply app_inv_head in A. subst x. exact (carried_start _ _ _ C _ _ _ B eq_refl). Qed.

(** ** What a result says *)
Lemma begun_unreplied h a m es : begun h a es -> replied m es = false.
Proof.
  intros (cs & mo & -> & _ & _). unfold replied, responded. destruct (only _) as [c|]; [|reflexivity]. cbn [closes].
  assert (F : finishes ResponseTrailer (map (Chunk false) cs) = false) by (induction cs as [|d cs IH]; [reflexivity|exact IH]). rewrite F, andb_false_r. reflexivity.
Qed.
Definition right_answer (j : job) := Answered (Response.rsp_status (reply_to j)) (Response.rsp_body (reply_to j)).
Definition says_of (wc ws : watch) (i : nat) (j : job) (r : result) : Prop :=
  match r with
  | Answered _ _ => r = right_answer j /\ view (streams_of wc) i = HFH2Push.Closed /\
      full (section_of (reply_to j)) (Response.rsp_body (reply_to j)) (reply_of Client i (w_seen wc)) /\ reply_of Server i (w_seen ws) = reply_of Client i (w_seen wc) /\
      full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\ request_of Server i (w_seen ws) = request_of Client i (w_seen wc)
  | WasReset => False
  | Unprocessed => request_of Client i (w_seen wc) = [] /\ request_of Server i (w_seen ws) = [] /\ reply_of Server i (w_seen ws) = []
  | Lost => request_of Client i (w_seen wc) <> [] /\ ended (reply_of Client i (w_seen wc)) = false end.
Theorem result_is jobs wc ws P Q i j : Duo jobs wc ws P Q -> In (i,j) (asks jobs) -> fst (result_of wc (i,j)) = i /\ says_of wc ws i j (snd (result_of wc (i,j))).
Proof.
  intros D I. split; [reflexivity|]. destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & _). destruct (job_facts _ J) as (m & M & _). pose proof (du_plain_c _ _ _ _ _ D) as Pl.
  assert (Dn : disowned wc i = false) by (unfold disowned; rewrite (du_open _ _ _ _ _ D); cbn [limit_of]; destruct St; apply negb_false_iff, Z.leb_le; lia).
  assert (Vw : view (streams_of wc) i = st_of (request_of Client i (w_seen wc)) (reply_of Client i (w_seen wc))) by exact (pl_view _ Pl i).
  destruct (behind _ _ _ _ _ i (du_down _ _ _ _ _ D)) as (y & Y). change (reply_of Server i (w_seen ws) = reply_of Client i (w_seen wc) ++ y) in Y.
  destruct (behind _ _ _ _ _ i (du_up _ _ _ _ _ D)) as (x & X). change (request_of Client i (w_seen wc) = request_of Server i (w_seen ws) ++ x) in X.
  pose proof (reply_scripts _ _ _ _ _ _ _ D I) as Sr. pose proof (du_ask _ _ _ _ _ D _ _ I) as Sq. unfold result_of. cbn [fst snd]. rewrite Dn. cbn [orb].
  assert (Rc : request_of Client i (w_seen wc) = [] -> reply_of Server i (w_seen ws) = []).
  { intros Z0. destruct (reply_of Server i (w_seen ws)) eqn:R; [reflexivity|]. exfalso. destruct (reply_state _ _ _ _ _ i D) as (j' & _ & _ & F & _); [now rewrite R|]. rewrite Z0 in F. destruct F as [[_ F]|(? & ? & F & _)]; discriminate. }
  destruct (request_of Client i (w_seen wc)) as [|e l] eqn:Rq.
  - specialize (Rc eq_refl). rewrite Rc in Y. symmetry in Y, X. apply app_eq_nil in Y as [Y _]. apply app_eq_nil in X as [X _].
    assert (So : RefH2Watch.sound Client i (w_seen wc) = false) by (unfold RefH2Watch.sound; rewrite Rq; reflexivity). rewrite So.
    rewrite Y in Vw. cbn [st_of] in Vw. unfold shut, idle. rewrite Vw. cbn [orb snd says_of]. auto.
  - rewrite <- Rq in *. assert (Nq : request_of Client i (w_seen wc) <> []) by (rewrite Rq; discriminate). pose proof (script_head _ _ _ Sq Nq) as Hq.
    assert (Nid : idle (streams_of wc) i = false) by (unfold idle; rewrite Vw; destruct (st_of _ _) eqn:Z0; try reflexivity; apply st_idle in Z0 as [Z0 _]; contradiction).
    assert (So : RefH2Watch.sound Client i (w_seen wc) = replied m (skim (reply_of Client i (w_seen wc)))) by (unfold RefH2Watch.sound; rewrite Hq, M; reflexivity). rewrite So.
    rewrite Y in Sr. pose proof (script_prefix _ _ _ _ Sr) as Sc. destruct Sc as [R0|[Bg|Fu]].
    + rewrite R0. cbn [skim]. change (replied m []) with false. cbn iota. assert (Sh : shut (streams_of wc) i = false) by (unfold shut; rewrite Vw, R0; unfold st_of; destruct (request_of _ _ _); [reflexivity|]; match goal with |- context [if ended ?x then _ else _] => destruct (ended x) end; reflexivity).
      rewrite Sh, Nid. cbn [snd says_of]. split; [exact Nq|]. now rewrite R0.
    + destruct Bg as (cs & mo & Bg). assert (Sk : skim (reply_of Client i (w_seen wc)) = reply_of Client i (w_seen wc)) by (rewrite (proj1 Bg); exact (reply_skim _ _ _ _ M)).
      assert (Bg' : begun (section_of (reply_to j)) (Response.rsp_body (reply_to j)) (reply_of Client i (w_seen wc))) by (exists cs,mo; exact Bg). rewrite Sk, (begun_unreplied _ _ _ _ Bg').
      pose proof (begun_open _ _ _ Bg') as En. assert (Sh : shut (streams_of wc) i = false) by (unfold shut; rewrite Vw; unfold st_of; rewrite En; destruct (request_of _ _ _), (reply_of _ _ _); try reflexivity; match goal with |- context [if ended ?x then _ else _] => destruct (ended x) end; reflexivity).
      rewrite Sh, Nid. cbn [snd says_of]. split; [exact Nq|exact En].
    + destruct (full_replied _ _ _ M Fu) as [Sk Re]. unfold answer_of. rewrite !Sk, Re. cbn [snd says_of]. destruct (full_says _ _ _ Fu) as [Hr Br]. rewrite Hr, Br. destruct (reply_facts _ _ M) as [Ft _]. destruct (ft_status _ _ Ft) as [V1 V2]. rewrite V1. cbn [only]. rewrite V2.
      rewrite (full_stops _ _ _ _ Fu Sr), app_nil_r in Y. assert (Ns : reply_of Server i (w_seen ws) <> []) by (rewrite Y; intros Z0; rewrite Z0 in Fu; destruct Fu as [[_ F]|(? & ? & F & _)]; discriminate).
      destruct (reply_state _ _ _ _ _ i D Ns) as (j' & Ij & _ & F1 & F2 & F3 & _). pose proof (numbered_one _ _ _ _ _ I Ij) as <-. split; [reflexivity|]. split; [|repeat split; assumption].
      rewrite Vw. unfold st_of. rewrite (full_ended _ _ _ F1), (full_ended _ _ _ Fu). destruct (request_of Client i (w_seen wc)); [now destruct Nq|reflexivity].
Qed.

(** ** Every run *)
Record Closed2 jobs t c s : Prop := {
  (** Each side alone keeps what the HF entries ask of it. *)
  cl_client : Http2 (by_side Client t) c;
  cl_server : Http2 (by_side Server t) s;
  (** Neither fails, whatever the cuts. *)
  cl_never : forall r, m_phase c <> Failed r /\ m_phase s <> Failed r;
  (** The audit logs: the frames that one side has heard are, octet by
      octet, the first of those that the other has said. *)
  cl_logs : exists lc ls, Kept Client (judge Client) lc (k_watch (m_link c)) /\ Kept Server (judge Server) ls (k_watch (m_link s)) /\
    H2Conforms Client (wrote (by_side Client t) ++ k_left (m_link c)) (came (by_side Client t)) lc /\
    H2Conforms Server (wrote (by_side Server t) ++ k_left (m_link s)) (came (by_side Server t)) ls /\
    (exists more, side Local lc = side Remote ls ++ more) /\ (exists more, side Local ls = side Remote lc ++ more);
  (** Where the requests and the answers come from. *)
  cl_requests : traced jobs ask_fields content_of (half Local (seen_of c)) (half Remote (seen_of s));
  cl_replies : traced jobs (fun j => section_of (reply_to j)) (fun j => Response.rsp_body (reply_to j)) (half Local (seen_of s)) (half Remote (seen_of c));
  (** An answer is written for the request on its stream, which the server
      has read whole. *)
  cl_cause : forall i, reply_of Server i (seen_of s) <> [] -> exists j, In (i,j) (asks jobs) /\
    full (ask_fields j) (content_of j) (request_of Server i (seen_of s)) /\ request_of Server i (seen_of s) = request_of Client i (seen_of c);
  (** What the client makes of each job, at any time. *)
  cl_results : forall i j, In (i,j) (asks jobs) -> fst (result_of (k_watch (m_link c)) (i,j)) = i /\ says_of (k_watch (m_link c)) (k_watch (m_link s)) i j (snd (result_of (k_watch (m_link c)) (i,j)));
  (** One report. *)
  cl_shows : m_show c = [] -> m_phase c = Done -> jobs <> [] -> shows (by_side Client t) = [map (result_of (k_watch (m_link c))) (asks jobs)] }.
Section Run.
Variables (jobs : list job) (cuts : bool) (c0 s0 : mux).
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
Lemma jobs_are_fine : jobs_fine jobs.
Proof. unfold mux_client in Oc. destruct (_ && _) eqn:G; [|discriminate]. apply andb_true_iff in G as [G N]. apply Z.ltb_lt in N. split; assumption. Qed.
Theorem closed_holds t c s : closed cuts c0 s0 t c s -> Closed2 jobs t c s.
Proof.
  intros C. destruct (closed_joined jobs jobs_are_fine c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [Jc Js Ju Jd _ _ _ _]). destruct (closed_runs _ _ _ _ _ _ C) as [Rc Rs].
  pose proof (open_c _ _ Oc) as Pc. pose proof (open_s _ Os) as Ps. destruct Jc as [[Wc Jbc] D _ Nc _], Js as [[Ws Jbs] _ _ Ns _]. unfold of_client in D.
  pose proof (http2_holds _ _ _ Pc Rc) as Hc. pose proof (http2_holds _ _ _ Ps Rs) as Hs.
  destruct (wy_read _ _ _ _ _ (du_up _ _ _ _ _ D)) as (eu & _ & Eu). destruct (wy_read _ _ _ _ _ (du_down _ _ _ _ _ D)) as (ed & _ & Ed).
  constructor; auto.
  - destruct (c2_log _ _ Hc) as (lc & Kc & Cc), (c2_log _ _ Hs) as (ls & Ks & Cs). rewrite Wc in Kc, Cc. rewrite Ws in Ks, Cs. exists lc,ls. repeat (split; [assumption|]).
    pose proof (he_out _ _ (runs_held _ _ _ Pc Rc)) as Tc. pose proof (he_out _ _ (runs_held _ _ _ Ps Rs)) as Ts.
    destruct (h2_out _ _ _ _ Cc) as (xc & Xc & Yc), (h2_out _ _ _ _ Cs) as (xs & Xs & Ys). rewrite Tc, <- Ju in Xc. rewrite Ts, <- Jd in Xs. split.
    + destruct (h2_in _ _ _ _ Cs) as [->|(z & r & Z1 & Z2)]; [eexists; reflexivity|]. exact (logs_agree Client _ _ _ _ _ _ _ (eq_sym Xc) Yc Z1 Z2).
    + destruct (h2_in _ _ _ _ Cc) as [->|(z & r & Z1 & Z2)]; [eexists; reflexivity|]. exact (logs_agree Server _ _ _ _ _ _ _ (eq_sym Xs) Ys Z1 Z2).
  - apply (traces _ _ _ _ _ eu Eu). intros i N. destruct (project i (half Local (seen_of c))) as [|e l] eqn:Pi; [now destruct N|]. destruct (project_in _ _ _ _ Pi) as (v & Iv).
    destruct (cs_mine _ _ (we_shape _ _ _ (du_client _ _ _ _ _ D)) _ _ Iv) as (j & I). exists j. split; [exact I|]. exact (du_ask _ _ _ _ _ D _ _ I).
  - apply (traces _ _ _ _ _ ed Ed). intros i N. destruct (du_reply _ _ _ _ _ D i N) as (j & I & _ & S). exists j. auto.
  - intros i N. destruct (reply_state _ _ _ _ _ i D N) as (j & I & _ & _ & E & F & _). exists j. auto.
  - intros i j I. exact (result_is _ _ _ _ _ _ _ D I).
  - intros Sh Ph Nj. destruct (shown_once _ _ _ Pc Rc) as [_ S]. cbv zeta in S. rewrite Sh, Ph, Wc, Jbc in S. cbn [unless_none] in S. rewrite app_nil_r in S. rewrite S. cbn [results]. destruct jobs; [now destruct Nj|reflexivity].
Qed.

(** ** It ends *)
Inductive onward : list (endpoint * act) * mux * mux -> list (endpoint * act) * mux * mux -> Prop :=
| O_client t c s a c' : does (cuts = true) (unread Client t) c a c' -> onward (t,c,s) (t ++ [(Client,a)],c',s)
| O_server t c s a s' : does (cuts = true \/ mux_next c = H2Finished /\ unread Server t = []) (unread Server t) s a s' -> onward (t,c,s) (t ++ [(Server,a)],c,s').
Lemma onward_closed t c s t' c' s' : closed cuts c0 s0 t c s -> onward (t,c,s) (t',c',s') -> closed cuts c0 s0 t' c' s'.
Proof. intros C O. inversion O; subst; econstructor; eauto. Qed.
(** No run goes on for ever. *)
Theorem closed_ends t c s : closed cuts c0 s0 t c s -> Acc (fun y x => onward x y) (t,c,s).
Proof.
  intros C. destruct (closed_joined jobs jobs_are_fine c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & H).
  remember (cost jobs c s P Q u d) as n eqn:En. revert t c s P Q u d C H En. induction n as [n IH] using (well_founded_induction lower_wf). intros t c s P Q u d C H ->.
  constructor. intros [[t' c'] s'] O. pose proof (onward_closed _ _ _ _ _ _ C O) as C'. inversion O as [? ? ? a ? X|? ? ? a ? X]; subst.
  - destruct (client_step jobs jobs_are_fine c0 s0 Os _ _ _ _ _ _ _ _ _ _ C H X) as (P' & Q' & u' & d' & H' & L). exact (IH _ L _ _ _ _ _ _ _ C' H' eq_refl).
  - destruct (server_step jobs c0 s0 Oc _ _ _ _ _ _ _ _ _ _ C H X) as (P' & Q' & u' & d' & H' & L). exact (IH _ L _ _ _ _ _ _ _ C' H' eq_refl).
Qed.
Lemma client_idle t c s : closed cuts c0 s0 t c s -> (exists a c', does (cuts = true) (unread Client t) c a c') \/ mux_next c = H2Read /\ unread Client t = [] \/ mux_next c = H2Finished.
Proof.
  intros C. pose proof (cl_never _ _ _ _ (closed_holds _ _ _ C)) as Nv. destruct (mux_next c) as [w| |rs| |r] eqn:N; auto.
  - left. do 2 eexists. apply (D_write _ _ _ w (length w) N); [|lia]. unfold mux_next in N. destruct (k_left (m_link c)); [destruct (m_phase c); try discriminate; destruct (m_show c); discriminate|]. injection N as <-. cbn. lia.
  - destruct (unread Client t) as [|b y] eqn:U; [auto|]. left. do 2 eexists. apply (D_read _ _ _ (b :: y) [] N); [discriminate|now rewrite app_nil_r].
  - left. do 2 eexists. exact (D_show _ _ _ rs N).
  - exfalso. unfold mux_next in N. destruct (k_left (m_link c)); [|discriminate]. destruct (m_phase c) eqn:Ph; try discriminate; destruct (m_show c); try discriminate. now destruct (Nv r0).
Qed.
Lemma server_idle t c s : closed cuts c0 s0 t c s -> (exists a s', does (cuts = true \/ mux_next c = H2Finished /\ unread Server t = []) (unread Server t) s a s') \/ mux_next s = H2Read /\ unread Server t = [] \/ mux_next s = H2Finished.
Proof.
  intros C. pose proof (cl_never _ _ _ _ (closed_holds _ _ _ C)) as Nv. destruct (mux_next s) as [w| |rs| |r] eqn:N; auto.
  - left. do 2 eexists. apply (D_write _ _ _ w (length w) N); [|lia]. unfold mux_next in N. destruct (k_left (m_link s)); [destruct (m_phase s); try discriminate; destruct (m_show s); discriminate|]. injection N as <-. cbn. lia.
  - destruct (unread Server t) as [|b y] eqn:U; [auto|]. left. do 2 eexists. apply (D_read _ _ _ (b :: y) [] N); [discriminate|now rewrite app_nil_r].
  - left. do 2 eexists. exact (D_show _ _ _ rs N).
  - exfalso. unfold mux_next in N. destruct (k_left (m_link s)); [|discriminate]. destruct (m_phase s) eqn:Ph; try discriminate; destruct (m_show s); try discriminate. now destruct (Nv r0).
Qed.
End Run.

(** ** It ends well *)
Definition finished jobs t c s := mux_next c = H2Finished /\ mux_next s = H2Finished /\
  (jobs <> [] -> shows (by_side Client t) = [map (fun ij => (fst ij,right_answer (snd ij))) (asks jobs)]).
Section Whole.
Variables (jobs : list job) (c0 s0 : mux).
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
Lemma no_cut t c s : closed false c0 s0 t c s -> ~ In End (by_side Client t) /\ (In End (by_side Server t) -> mux_next c = H2Finished).
Proof.
  induction 1 as [|t c s a c' C [A B] X|t c s a s' C [A B] X]; [split; intros []|..]; rewrite !side_snoc; cbn [same_end]; rewrite ?app_nil_r.
  - split.
    + intros I. apply in_app_or in I as [I|[I|[]]]; [contradiction|]. subst a. inversion X; subst. discriminate.
    + intros I. specialize (B I). inversion X; subst; congruence.
  - split; [exact A|]. intros I. apply in_app_or in I as [I|[I|[]]]; [auto|]. subst a. inversion X as [| |? [G|[G _]]|]; subst; [discriminate|exact G].
Qed.
(** Whenever the client has finished it has reported, for every job, the
    status and the content of its answer. *)
Theorem client_through t c s : closed false c0 s0 t c s -> mux_next c = H2Finished -> jobs <> [] ->
  shows (by_side Client t) = [map (fun ij => (fst ij,right_answer (snd ij))) (asks jobs)].
Proof.
  intros C Nc Nj. destruct (closed_joined jobs (jobs_are_fine _ _ Oc) c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [Jc Js Ju Jd [zs Rs] [zc Rc] Dc Ds]). destruct (no_cut _ _ _ C) as [N1 _].
  assert (Ec : m_phase c = Done /\ m_show c = []). { unfold mux_next in Nc. destruct (k_left _); [|discriminate]. destruct (m_phase c) eqn:Ph; [discriminate| |now destruct (ps_never _ _ _ _ _ _ _ _ Jc r)]. destruct (m_show c); [auto|discriminate]. }
  destruct Ec as [Ec Sc]. pose proof (closed_holds _ _ _ _ Oc Os _ _ _ C) as H. rewrite (cl_shows _ _ _ _ H Sc Ec Nj). f_equal. apply map_ext_in. intros [i j] I. match goal with |- ?x = _ => assert (R : fst x = i /\ says_of (k_watch (m_link c)) (k_watch (m_link s)) i j (snd x)) by exact (cl_results _ _ _ _ H _ _ I); destruct x as [k r] end. cbn [fst snd] in R |- *. destruct R as [-> R2].
  destruct (Dc Ec) as [X|T]; [contradiction|]. pose proof (ps_still _ _ _ _ _ _ _ _ Jc) as D. unfold of_client in D.
  cbn [through] in T. rewrite forallb_forall in T. specialize (T _ I). unfold over_with in T. cbn [fst] in T. rewrite (du_open _ _ _ _ _ D), andb_false_r, orb_false_r in T.
  destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & _). assert (Dn : disowned (k_watch (m_link c)) i = false) by (unfold disowned; rewrite (du_open _ _ _ _ _ D); cbn [limit_of]; destruct St; apply negb_false_iff, Z.leb_le; lia).
  rewrite Dn, orb_false_r in T. assert (V : view (streams_of (k_watch (m_link c))) i = HFH2Push.Closed) by (unfold shut in T; destruct (view _ i); try discriminate; reflexivity).
  f_equal. pose proof (pl_view _ (du_plain_c _ _ _ _ _ D) i) as Vw. rewrite V in Vw.
  change (project i (half Local (w_seen (k_watch (m_link c))))) with (request_of Client i (w_seen (k_watch (m_link c)))) in Vw. change (project i (half Remote (w_seen (k_watch (m_link c))))) with (reply_of Client i (w_seen (k_watch (m_link c)))) in Vw.
  destruct r as [st b| | |]; cbn [says_of] in R2.
  + exact (proj1 R2).
  + destruct R2.
  + destruct R2 as (R2 & _ & R3). rewrite R2 in Vw. destruct (behind _ _ _ _ _ i (du_down _ _ _ _ _ D)) as (y & Y). change (reply_of Server i (w_seen (k_watch (m_link s))) = reply_of Client i (w_seen (k_watch (m_link c))) ++ y) in Y.
    rewrite R3 in Y. symmetry in Y. apply app_eq_nil in Y as [Y _]. rewrite Y in Vw. discriminate Vw.
  + destruct R2 as [_ R2]. unfold st_of in Vw. rewrite R2 in Vw. destruct (request_of _ _ _), (reply_of _ _ _); try discriminate Vw; match type of Vw with context [if ended ?x then _ else _] => destruct (ended x) end; discriminate Vw.
Qed.
(** A run that can go no further is through: both programs have finished
    in order, and the client has reported, for every job, the status and
    the content of its answer. *)
Theorem closed_done t c s : closed false c0 s0 t c s -> (exists y, onward false (t,c,s) y) \/ finished jobs t c s.
Proof.
  intros C. destruct (client_idle _ _ _ _ Oc Os _ _ _ C) as [(a & c' & X)|Hc]; [left; eexists; econstructor; exact X|].
  destruct (server_idle _ _ _ _ Oc Os _ _ _ C) as [(a & s' & X)|Hs]; [left; eexists; econstructor 2; exact X|].
  destruct (closed_joined jobs (jobs_are_fine _ _ Oc) c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [Jc Js Ju Jd [zs Rs] [zc Rc] Dc Ds]). destruct (closed_runs _ _ _ _ _ _ C) as [Kc Ks]. destruct (no_cut _ _ _ C) as [N1 N2].
  pose proof (open_c _ _ Oc) as Pc. pose proof (open_s _ Os) as Ps.
  destruct Hs as [[Ns Us]|Ns].
  - destruct Hc as [[Nc Uc]|Nc]; [|left; eexists; econstructor 2; apply D_gone; [exact Ns|right; auto]]. exfalso.
    destruct (not_read _ _ _ _ _ _ Ps Ks Jd Rc) as (U1 & V1). destruct (not_read _ _ _ _ _ _ Pc Kc Ju Rs) as (U2 & V2). unfold unread in Uc, Us. cbn [other] in Uc, Us. rewrite Uc in U1. rewrite Us in U2. subst zs zc.
    destruct (idle_reads _ Nc) as [_ Lc]. destruct (idle_reads _ Ns) as [_ Ls]. rewrite Ls in V1. rewrite Lc in V2. cbn in V1, V2. subst u d.
    pose proof (reads_when_quiet _ _ _ Pc Kc Nc) as Qc. pose proof (reads_when_quiet _ _ _ Ps Ks Ns) as Qs.
    pose proof (ps_seat _ _ _ _ _ _ _ _ Jc) as [E1 E2]. pose proof (ps_seat _ _ _ _ _ _ _ _ Js) as [E3 E4]. rewrite E1, E2 in Qc. rewrite E3, E4 in Qs.
    destruct (side_rests Client jobs _ _ (c_hears jobs) _ _ _ _ Jc (fun _ _ => Qc) Nc) as (-> & Oq & _).
    destruct (side_rests Server [] _ _ (s_hears jobs) _ _ _ _ Js (fun _ _ => Qs) Ns) as (-> & Oq' & _).
    pose proof (rest_through _ _ _ (ps_still _ _ _ _ _ _ _ _ Jc) Oq Oq') as T. destruct Qc as (_ & T' & _). congruence.
  - assert (Es : m_phase s = Done). { unfold mux_next in Ns. destruct (k_left _); [|discriminate]. destruct (m_phase s) eqn:Ph; [discriminate|reflexivity|]. now destruct (ps_never _ _ _ _ _ _ _ _ Js r). }
    pose proof (N2 (Ds Es)) as Nc. right. split; [exact Nc|]. split; [exact Ns|]. intros Nj.
    exact (client_through _ _ _ C Nc Nj).
Qed.
(** So every run, wherever it stands, can be brought to that end, and
    comes to it if each side goes on while it can. *)
Theorem closed_completes t c s : closed false c0 s0 t c s -> exists t' c' s', closed false c0 s0 (t ++ t') c' s' /\ finished jobs (t ++ t') c' s'.
Proof.
  intros C. pose proof (closed_ends _ _ _ _ Oc Os _ _ _ C) as A. remember (t,c,s) as x eqn:E. revert t c s C E. induction A as [x _ IH]. intros t c s C ->.
  destruct (closed_done _ _ _ C) as [([[t1 c1] s1] & O)|F]; [|exists [],c,s; rewrite app_nil_r; auto].
  destruct (IH _ O _ _ _ (onward_closed _ _ _ _ _ _ _ _ _ C O) eq_refl) as (t' & c' & s' & C' & F). assert (T : exists z, t1 = t ++ z) by (inversion O; subst; eauto). destruct T as (z & ->).
  exists (z ++ t'),c',s'. rewrite app_assoc. auto.
Qed.
End Whole.
