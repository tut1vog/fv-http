(** The final HTTP/2 entries hold of every run of the HTTP/2 programs,
    whatever the other side sends and however the octets are cut. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2 RefH2Message RefH2Watch RefH2Fault RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Abort.
From FvHttp Require Import H2Enc RefAim.
From FvHttp Require Response RSer H1Ser HFTranslateTarget HFH2Compression HFH2ControlSync HFHpack HFHpackAudit HFHpackLimits HFH2DebtHistory HFH2StartCompletion HFMultiplexPolicy HFLengthPolicy HFOrigin HFResource
  RefEntries SenderRules.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** Everything below speaks of one log [l] of frames, whose octets are
    the octets of the run. *)
Definition exchanged who i os := exists m st rq rp, dealt who i m st rq rp os /\
  judge who rq (body (project i (half (asking who) os))) rp (body (project i (half (replying who) os))) = true /\
  only (field_values (HFUri.B ":method") rq) = Some m.
Record H2Conforms who (out inn : bytes) (l : list packet) : Prop := {
  (** The octets: this side's preface and frames, and what of the
      peer's input was read. *)
  h2_out : exists x, out = prefix who ++ x /\ carried x (side Local l) [];
  h2_in : side Remote l = [] \/ exists x rest, inn = prefix (other who) ++ x /\ carried x (side Remote l) rest;
  (** Every frame, in order, passes the envelope, the field-block and
      compression decoder, the settings exchange and the stream states. *)
  h2_frames : exists w, Kept who (judge who) l w /\
    HFH2Compression.reachable who lim (HFH2Compression.Pair (w_ctl w) (w_in w)) /\
    (exists acts s, HFHpackAudit.sequence lim (sending_side who) HFHpackAudit.start acts s /\ s (sending_side who) = w_out w) /\
    HFH2State.history who blank (streams_of w) /\
    match who with Client => HFH2AuditSession.run open_limits HFH2AuditSession.start (w_seen w) (w_snap w) | Server => True end /\
    (** Field sections this side sent. *)
    (forall i op fs, In (Frame Local i (Fields op fs)) (w_seen w) ->
      exists k, match who,k with Client,Request _ | Server,Response _ => True | _,_ => False end /\ HFH2Fields.send base k fs) /\
    (** A stream that has carried messages and is closed has carried one
        whole exchange, unless the peer has reset it. For a CONNECT that
        the server turns down it is the head and the answer ([dealt]).
        The server's answer is the one its service gives. *)
    (forall i, (exists o, In o (w_seen w) /\ frame_on i o) -> view (streams_of w) i = Closed -> exchanged who i (w_seen w) \/ In (cut_off i) (w_seen w));
  (** Flow control, over the same frames. *)
  h2_flow : exists items, filter framed items = map as_item l /\ HFH2DebtHistory.sender_complies HFH2DebtHistory.fresh items;
  (** Each SETTINGS and PING is answered and the window given back, in
      the order of arrival; [due] is what is still to be said. *)
  h2_answers : exists due, flat_map wanted l = flat_map given l ++ map owing due }.

Lemma kept_whole who l w : Kept who (judge who) l w -> forall i, (exists o, In o (w_seen w) /\ frame_on i o) -> view (streams_of w) i = Closed ->
  exchanged who i (w_seen w) \/ In (cut_off i) (w_seen w).
Proof.
  intros K i F C. destruct (proj2 (kept_over _ _ _ _ K i F) C) as [(a & s & O)|X]; [left|now right].
  pose proof (ov_judged _ _ _ _ _ _ O) as J. apply over_exchange in O as (m & st & rq & rp & D & A & E1 & E2 & L & _). unfold request_of, reply_of in *.
  exists m, st, rq, rp. unfold dealt in *. rewrite E1, E2. split; [exact D|]. split; [exact A|].
  assert (Rq : exists fin z, project i (half (asking who) a) = Head fin rq :: z).
  { destruct D as (_ & [(_ & fin & z & Rq & _)|(_ & _ & fin & z & Rq & _)] & _); eauto. }
  destruct Rq as (fin & z & Rq). rewrite Rq in L. exact L.
Qed.
(** Of every run, also one that has given up. *)
Theorem mux_conforms m0 t m : opened m0 -> runs m0 t m ->
  exists l, Kept (m_who m) (judge (m_who m)) l (k_watch (m_link m)) /\ H2Conforms (m_who m) (wrote t ++ k_left (m_link m)) (came t) l.
Proof.
  intros O R. destruct (runs_held _ _ _ O R) as [[(l & K & S & H)] A B]. exists l. split; [exact K|]. constructor.
  - rewrite A. exact S.
  - rewrite B. destruct (k_magic _); [left; tauto|]. destruct H as (x & X & C). right. eauto.
  - exists (k_watch (m_link m)). split; [exact K|]. split; [exact (kept_settings _ _ _ _ K)|]. split; [exact (kept_table _ _ _ _ K)|].
    split; [exact (kept_streams _ _ _ _ K)|]. split; [destruct (m_who m); [exact (kept_session _ _ _ K)|exact I]|].
    split; [exact (kept_sections _ _ _ _ K)|exact (kept_whole _ _ _ K)].
  - destruct (kept_flow _ _ _ _ K) as (items & X & _ & Y). eauto.
  - eexists. eapply kept_answers; eauto.
Qed.
(** When a program asks for input, all it has to say is written, and no
    answer is outstanding. *)
Theorem mux_prompt m0 t m : opened m0 -> runs m0 t m -> mux_next m = H2Read -> k_left (m_link m) = [] /\ w_due (k_watch (m_link m)) = [] /\ quiet (m_who m) (m_jobs m) (m_link m).
Proof.
  intros O R N. pose proof (reads_when_quiet _ _ _ O R N) as Q. split; [|split; [exact (quiet_due _ _ _ (proj1 Q))|exact Q]].
  unfold mux_next in N. destruct (k_left _); [reflexivity|discriminate].
Qed.

(** ** Compression *)
(** Every field section of either side was read within the bounds of
    [lim] (HF's [accepts]). *)
Theorem blocks_accepted who app l w : Kept who app l w -> forall d i op fs, In (Frame d i (Fields op fs)) (w_seen w) ->
  exists c x r, HFHpackLimits.accepts lim c x r /\ HFHpack.plain r = fs.
Proof.
  induction 1 as [|l w d h pl w' K IH P]; intros d' i op fs I; [destruct I|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & it & os & _ & S & _ & O & E & _). rewrite E in I. apply in_app_or in I as [I|I]; [eauto|].
  assert (It : exists op', it = Some (i,Fields op' fs)).
  { unfold seen_as in O. destruct it as [[j e]|]; [|destruct (match who with Client => _ | Server => _ end); [discriminate|injection O as <-; destruct I]].
    destruct e as [[fin|p] gs|fin x n|]; try discriminate; [injection O as <-; destruct I as [I|[]]; injection I as _ -> _ ->; eauto|injection O as <-; destruct I as [I|[]]; discriminate|].
    exfalso. revert I. repeat match type of O with context [if ?b then _ else _] => destruct b end; try discriminate; try (injection O as <-; intros [I|[]]; discriminate); try (injection O as <-; intros []).
    destruct (parse_notice pl); [|discriminate]. injection O as <-. intros [I|[]]. discriminate. }
  destruct It as [op' ->].
  assert (B : forall ctx part j o last x, HFH2Frames.block (HFHpack.decode lim) ctx j o last x = Advanced c part (Some (i,Fields op' fs)) -> exists c x r, HFHpackLimits.accepts lim c x r /\ HFHpack.plain r = fs).
  { intros ctx part j o last x B. unfold HFH2Frames.block in B. destruct last; [|discriminate]. unfold HFHpack.decode in B. destruct (HFHpack.receive lim ctx x) as [r|] eqn:R; [|discriminate].
    cbn [option_map] in B. injection B as _ _ _ _ B. exists ctx,x,r. split; [split; [exact lim_bounded|exact R]|exact B]. }
  destruct (match d with Local => w_part_out w | Remote => w_part_in w end) as [q|], f as [[|j] o last x|[|j] last x|[|j] fin pad x|j]; cbn [HFH2Frames.step] in S; try discriminate; eauto.
  - destruct (_ =? _); [eauto|discriminate].
  - destruct (unpad _ _ _); discriminate.
Qed.

(** ** What the client sends *)
Definition seen_of m := w_seen (k_watch (m_link m)).
(** Whatever the state of a program, what was exchanged is that of a
    connection between two frames. *)
Lemma runs_known m0 t m : opened m0 -> runs m0 t m -> exists w, well (m_who m) (m_jobs m) w /\ seen_of m = w_seen w /\ w_snap (k_watch (m_link m)) = w_snap w.
Proof.
  intros O R. destruct (m_phase m) eqn:P.
  - exists (k_watch (m_link m)). split; [exact (proj1 (fi_well _ (runs_fit _ _ _ O R) P))|auto].
  - destruct (runs_end _ _ _ O R) as [(k0 & [W _ H])|(_ & _ & _ & W & _)]; [rewrite P; discriminate| |exists (k_watch (m_link m)); auto].
    rewrite P in H. destruct H as [_ [_ _ [A B]]]. exists (k_watch k0). auto.
  - destruct (runs_end _ _ _ O R) as [(k0 & [W _ H])|(_ & X & _)]; [rewrite P; discriminate| |congruence].
    rewrite P in H. destruct H as (_ & _ & _ & [(_ & _ & _ & E)|(_ & [_ _ [A B]])]); exists (k_watch k0); unfold seen_of; [rewrite E|]; auto.
Qed.
Lemma jobs_fit m0 t m : opened m0 -> runs m0 t m -> fit_jobs (m_who m) (m_jobs m).
Proof. intros O R. exact (fi_jobs _ (runs_fit _ _ _ O R)). Qed.
Definition out_of m i := request_of Client i (seen_of m).
(** The frames of a request are the start, or all, of one job. *)
Theorem client_script m0 t m i e : opened m0 -> runs m0 t m -> m_who m = Client -> In (i,e) (half Local (seen_of m)) ->
  exists j, In (i,j) (numbered 1 (m_jobs m)) /\ In j (m_jobs m) /\ head_fields (out_of m i) = ask_fields j /\
    (begun (ask_fields j) (content_of j) (out_of m i) \/ whole (ask_fields j) (content_of j) (out_of m i)).
Proof.
  intros O R C I. destruct (runs_known _ _ _ O R) as (w & W & E & En).
  destruct (runs_held _ _ _ O R) as [[(l & K & _)] _ _]. pose proof (proj1 (kept_over _ _ _ _ K i (ex_intro _ _ (conj (half_in _ _ _ _ I) (ex_intro _ Local (ex_intro _ e eq_refl)))))) as V. unfold streams_of in V. rewrite En in V.
  unfold out_of. rewrite C, E in *. pose proof (we_shape _ _ _ W) as Sh. cbn iota in Sh.
  destruct (cs_mine _ _ Sh _ _ I) as [j J]. exists j. split; [exact J|]. split; [exact (proj1 (numbered_in _ _ _ _ J))|].
  assert (N : request_of Client i (w_seen w) <> []).
  { exact (cs_said _ _ Sh _ _ J V). }
  destruct (cs_script _ _ Sh _ _ J) as [X|X]; [contradiction|]. split; [|exact X].
  destruct X as [(cs & more & -> & _)|[[_ ->]|(cs & d & -> & _)]]; reflexivity.
Qed.
(** It is a request for its job's target, as HF projects it. *)
Theorem client_targets m0 t m i e : opened m0 -> runs m0 t m -> m_who m = Client -> In (i,e) (half Local (seen_of m)) ->
  exists mt a p b, In (mt,a,p,b) (m_jobs m) /\ let fs := head_fields (request_of Client i (seen_of m)) in
    HFTranslateTarget.projected HFTranslateTarget.H2 mt (web_ref http_s a p) fs /\ request_origin fs = site http_s a.
Proof.
  intros O R C I. destruct (client_script _ _ _ _ _ O R C I) as ([[[mt a] p] b] & _ & J & H & _). exists mt,a,p,b. split; [exact J|]. cbv zeta. fold (out_of m i). rewrite H.
  destruct (jobs_fit _ _ _ O R C) as [Ok _]. rewrite forallb_forall in Ok. specialize (Ok _ J). unfold job_ok in Ok. cbv zeta in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[[A _] _] _] _].
  destruct (aimed_ok HFTranslateTarget.H2 _ _ _ _ _ A) as (P & Q & _). auto.
Qed.
(** Its Content-Length (RFC 9110 §8.6). *)
Theorem client_length (j : job) : let '(m,a,p,b) := j in
  HFLengthPolicy.ua_length (SenderRules.anticipates_content m = true \/ b <> []) (SenderRules.anticipates_content m = true) b (ask_fields j) False False.
Proof.
  destruct j as [[[m a] p] b]. unfold HFLengthPolicy.ua_length, HFLengthPolicy.exclusive, HFLengthPolicy.optional_count, HFLengthPolicy.has_length,
    HFLengthPolicy.no_transfer, HFLengthPolicy.recommended, HFLengthPolicy.indicates, HFLengthPolicy.length_values.
  assert (V : field_values s_content_length (ask_fields (m,a,p,b)) = (if negb (is_nil b) || SenderRules.anticipates_content m then [H1Ser.dec (length b)] else []) /\
    field_values s_transfer_encoding (ask_fields (m,a,p,b)) = []) by (unfold ask_fields; destruct (_ || _); split; reflexivity).
  destruct V as [-> ->]. split; [reflexivity|]. split; [|split].
  - destruct (_ || _); [right|now left]. exists (H1Ser.dec (length b)). split; [reflexivity|]. exact (H1Ser.dec_ok _).
  - intros X _. left. replace (negb (is_nil b) || SenderRules.anticipates_content m) with true; [discriminate|]. destruct X as [X|X]; [now rewrite X, orb_true_r|now destruct b].
  - intros -> N. left. cbn [is_nil negb orb]. destruct (SenderRules.anticipates_content m); [now destruct N|reflexivity].
Qed.
(** The connection: in the clear, to the origin of any job (RFC 9113
    §3.3). That the origin speaks HTTP/2 is [known] beforehand by the user;
    the program cannot check it, and nothing here provides it. *)
Theorem client_start m0 t m o uri (known : Prop) : opened m0 -> runs m0 t m -> m_who m = Client -> known -> HFOrigin.o_scheme o = HFResource.Http ->
  (exists mt a p b, In (mt,a,p,b) (m_jobs m) /\ HFUri.parse_ref uri = web_ref http_s a p /\ site http_s a = Some o) ->
  HFH2StartCompletion.start uri (Clear known) o.
Proof.
  intros O R C N S (mt & a & p & b & J & U & Q). split; [|split; [exact N|exact S]]. rewrite U.
  destruct (jobs_fit _ _ _ O R C) as [Ok _]. rewrite forallb_forall in Ok. specialize (Ok _ J). unfold job_ok in Ok. cbv zeta in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[[A _] _] _] _].
  destruct (aimed_ok HFTranslateTarget.H2 _ _ _ _ _ A) as (_ & _ & E). exact (eq_trans E Q).
Qed.
(** The octets of the preface.
    HF's [begin_connection] is one example of a start, with an empty
    SETTINGS frame. The client's own preface is another one: it switches
    off server push. So it is judged on its octets, as a server reads them
    (RFC 9113 §3.4). *)
Definition client_settings : list parameter := [(2,0)]%Z.
Lemma said_first m0 t m : opened m0 -> runs m0 t m -> exists u, k_said (m_link m) = prefix (m_who m) ++ octets_of (settings_frame (m_who m)) ++ u.
Proof.
  intros O R. induction R as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N].
  - destruct (opened_as _ O) as [E _]. revert E. unfold mux_open. destruct (say _ _ _ _) as [k|] eqn:S; [|discriminate]. intros E. injection E as E. exists [].
    apply say_fields in S as (_ & S & _). rewrite <- E at 1. cbn [m_link]. rewrite S, app_nil_r. reflexivity.
  - destruct (runs_held _ _ _ O R) as [K _ _]. destruct IH as [u IH]. unfold mux_did. destruct (m_phase m); cbn [m_link m_who]; eauto.
    destruct (k_left (written n (m_link m))); cbn [m_link m_who]; eauto. unfold go_forward. destruct (pump _ _ _ _) as [k' ph] eqn:P.
    destruct (pump_linked _ _ _ _ _ _ (written_linked _ _ n _ K) P) as (_ & _ & v & Q & _). cbn [m_link m_who]. exists (u ++ v). rewrite Q. cbn [written k_said]. now rewrite IH, <- !app_assoc.
  - destruct (runs_held _ _ _ O R) as [K _ _]. destruct IH as [u IH]. unfold mux_did. destruct (m_phase m); eauto. destruct (k_left (m_link m)); eauto. unfold go_forward. destruct (pump _ _ _ _) as [k' ph] eqn:P.
    destruct (pump_linked _ _ _ _ _ _ (came_linked _ _ y _ K) P) as (_ & _ & v & Q & _). cbn [m_link m_who]. exists (u ++ v). rewrite Q. cbn [came_in k_said]. now rewrite IH, <- !app_assoc.
  - unfold mux_did. destruct (m_phase m); eauto. destruct (k_left (m_link m)); eauto.
  - exact IH.
Qed.
Theorem client_preface m0 t m : opened m0 -> runs m0 t m -> m_who m = Client -> let x := wrote t ++ k_left (m_link m) in
  exists rest, x = magic ++ octets_of (settings_frame Client) ++ rest /\ read_preface Client false x = Read client_settings rest /\
    HFH2StartCompletion.recognize false x = Some (client_settings,rest,[HFH2StartCompletion.Recognize Server x;HFH2StartCompletion.Output Server (HFH2StartCompletion.preface Server)]) /\
    exists s, HFH2ControlSync.progress Client HFH2ControlSync.fresh (HFH2ControlSync.Advertise client_settings) [HFH2Control.Settings client_settings] s /\ push (HFH2ControlSync.advertised s) = 0%Z.
Proof.
  intros O R C x. unfold x. rewrite (he_out _ _ (runs_held _ _ _ O R)). destruct (said_first _ _ _ O R) as [u E]. rewrite C in E. rewrite E. exists u.
  assert (P : read_preface Client false (prefix Client ++ octets_of (settings_frame Client) ++ u) = Read client_settings u) by reflexivity.
  split; [reflexivity|]. split; [exact P|]. split; [unfold HFH2StartCompletion.recognize; now rewrite P|].
  eexists. split; [eapply (HFH2ControlSync.Outgoing Client HFH2ControlSync.fresh client_settings); reflexivity|reflexivity].
Qed.
(** The server's is the one of [begin_connection], octet for octet. *)
Theorem server_preface m0 t m : opened m0 -> runs m0 t m -> m_who m = Server -> exists rest, wrote t ++ k_left (m_link m) = HFH2StartCompletion.preface Server ++ rest.
Proof. intros O R C. rewrite (he_out _ _ (runs_held _ _ _ O R)). destruct (said_first _ _ _ O R) as [u E]. rewrite C in E. exists u. exact E. Qed.
Lemma prefaces_differ : octets_of (settings_frame Client) <> HFH2StartCompletion.preface Client /\ magic ++ octets_of (settings_frame Client) <> HFH2StartCompletion.preface Client.
Proof. split; discriminate. Qed.
(** A new stream is opened only while the server allows one more, and
    never after a GOAWAY (RFC 9113 §§5.1.2, 6.8). *)
Theorem client_opens w ij f : client_piece w ij = Some f -> view (streams_of w) (fst ij) = Idle ->
  open_allowed (received (w_snap w)) /\ may_start (peer (HFH2ControlSync.effective (w_ctl w))) (count_for Client (streams_of w)).
Proof.
  destruct ij as [i [[[m a] p] b]]. cbn [fst client_piece]. intros E V. rewrite V in E. unfold may_open in E. unfold open_allowed, may_start.
  destruct (received _); [discriminate|]. destruct (HFH2ControlSync.received _); [|discriminate]. cbn [andb] in E. destruct (concurrent _) as [n|]; [|auto]. destruct (_ <? n)%Z eqn:L; [|discriminate]. apply Z.ltb_lt in L. auto.
Qed.

(** ** What the client reports *)
Definition told (ij : nat * job) (r : nat * result) (w : watch) : Prop :=
  let i := fst ij in let os := w_seen w in fst r = i /\
  match snd r with
  | Answered st c =>
      (exists rp, HFH2Message.response base (let '(m,_,_,_) := snd ij in m) st rp (reply_of Client i os)) /\ body (reply_of Client i os) = c /\
      (view (streams_of w) i = Closed -> In (cut_off i) os \/
        body (request_of Client i os) = content_of (snd ij) /\
        exists prefix ex rest s rq rp, os = prefix ++ ex ++ rest /\ HFH2AuditSession.session_exchange open_limits base prefix i (let '(m,_,_,_) := snd ij in m) st rq rp ex s)
  | WasReset => In (cut_off i) os
  | Unprocessed => (limit_of (received (w_snap w)) < Z.of_nat i)%Z \/ request_of Client i os = []
  | Lost => (Z.of_nat i <= limit_of (received (w_snap w)))%Z /\ view (streams_of w) i <> Idle /\ view (streams_of w) i <> Closed end.
Lemma result_told jobs l v w : Kept Client (judge Client) l v -> w_seen v = w_seen w -> w_snap v = w_snap w -> well Client jobs w -> forall ij, In ij (numbered 1 jobs) -> told ij (result_of w ij) w.
Proof.
  intros K Es En W [i j] I. pose proof (we_shape _ _ _ W) as Sh. cbn iota in Sh. unfold told, result_of. cbn [fst snd]. split; [reflexivity|].
  assert (Over : view (streams_of w) i = Closed -> (exists a s, over Client (judge Client) i (w_seen w) a s) \/ In (cut_off i) (w_seen w)).
  { intros V.
    assert (N : request_of Client i (w_seen w) <> []) by (apply (cs_said _ _ Sh _ _ I); rewrite V; discriminate).
    destruct (request_of Client i (w_seen w)) as [|e r] eqn:Q; [now destruct N|]. apply project_in in Q as (u & Q). apply half_in in Q.
    pose proof (kept_over _ _ _ _ K i) as Z0. unfold streams_of in *. rewrite Es, En in Z0. apply (fun X => proj2 (Z0 X) V). eexists. split; [exact Q|]. do 2 eexists. reflexivity. }
  assert (Mt : request_of Client i (w_seen w) <> [] -> only (field_values (HFUri.B ":method") (head_fields (request_of Client i (w_seen w)))) = Some (let '(m,_,_,_) := j in m)).
  { intros N. destruct (cs_head _ _ Sh _ _ I) as [X|(f & r & ->)]; [contradiction|]. cbn [head_fields]. rewrite (proj1 (asked_method j)). reflexivity. }
  destruct (RefH2Watch.sound Client i (w_seen w)) eqn:S.
  - assert (N : request_of Client i (w_seen w) <> []) by (intros X; unfold RefH2Watch.sound in S; rewrite X in S; discriminate).
    unfold RefH2Watch.sound in S. rewrite (Mt N) in S. unfold answer_of in *. destruct (replied_ok _ _ S) as (c & rp & Q & Rs & _). rewrite Q, skim_body.
    split; [eauto|]. split; [reflexivity|]. intros V. destruct (Over V) as [(a & s & O)|X]; [right|now left].
    pose proof (ov_prefix _ _ _ _ _ _ O) as (z & E & _). destruct (over_exchange _ _ _ _ _ _ O) as (? & ? & ? & ? & _ & _ & E1 & E2 & _).
    destruct (over_session _ _ _ _ _ O) as (pre & ex & m' & st' & rq & rp' & E3 & X & [L1 (d & L2 & L3)]).
    rewrite <- E1, (Mt N) in L1. injection L1 as <-. unfold answer_of in L2. rewrite <- E2, Q in L2. injection L2 as <-. rewrite <- L3 in X.
    split; [|exists pre,ex,z,s,rq,rp'; split; [rewrite E, E3, <- app_assoc; reflexivity|exact X]].
    destruct (cs_script _ _ Sh _ _ I) as [Y|[(cs & more & Y & _)|[[Y1 Y2]|(cs & d' & Y & B)]]]; [contradiction| | |].
    + exfalso. pose proof (ov_judged _ _ _ _ _ _ O) as J. unfold judged in J. rewrite <- E1, (Mt N), Y in J. rewrite !andb_true_iff in J. destruct J as [[J _] _].
      unfold taken in J. rewrite orb_false_r in J. cbn [requested] in J. rewrite !andb_true_iff in J. destruct J as [[_ J] _]. revert J. clear. induction cs as [|c cs IH]; [discriminate|exact IH].
    + now rewrite Y1, Y2.
    + rewrite Y, B. change (body (map (Chunk false) cs ++ [Chunk true d']) = concat cs ++ d'). rewrite body_app, body_chunks. cbn [body flat_map content]. now rewrite app_nil_r.
  - destruct (shut (streams_of w) i) eqn:V.
    + assert (V' : view (streams_of w) i = Closed) by (unfold shut in V; now destruct (view (streams_of w) i)). destruct (Over V') as [(a & s & O)|X]; [exfalso|exact X].
      pose proof (over_exchange _ _ _ _ _ _ O) as (_ & _ & _ & _ & _ & _ & E1 & E2 & _). pose proof (ov_judged _ _ _ _ _ _ O) as J. unfold judged in J.
      unfold RefH2Watch.sound, answer_of in *. rewrite E1, E2 in S. destruct (only (field_values (HFUri.B ":method") (head_fields (request_of Client i a)))); [|discriminate J]. rewrite !andb_true_iff in J. destruct J as [[_ J] _]. cbn iota in S. congruence.
    + destruct (disowned w i) eqn:Ds; cbn [orb].
      * left. unfold disowned in Ds. apply negb_true_iff, Z.leb_gt in Ds. exact Ds.
      * destruct (idle (streams_of w) i) eqn:Id.
        -- right. apply (we_silent _ _ _ W i Local). unfold idle in Id. now destruct (view (streams_of w) i).
        -- unfold disowned in Ds. apply negb_false_iff, Z.leb_le in Ds. split; [exact Ds|]. unfold idle, shut in *. split; intros X; rewrite X in *; discriminate.
Qed.
Lemma result_same w v ij : w_seen w = w_seen v -> w_snap w = w_snap v -> result_of w ij = result_of v ij.
Proof. intros A B. unfold result_of, disowned, streams_of. now rewrite A, B. Qed.
Definition shows (t : list act) := flat_map (fun a => match a with Show rs => [rs] | _ => [] end) t.
Definition unless_none (rs : list (nat * result)) := match rs with [] => [] | _ => [rs] end.
(** What is to be shown is what came of the requests, and it is shown
    once, whether the connection ends in order or has failed. *)
Lemma shown_once m0 t m : opened m0 -> runs m0 t m -> let rs := results (m_who m) (m_jobs m) (k_watch (m_link m)) in
  (m_show m = [] \/ m_show m = rs) /\ shows t ++ unless_none (m_show m) = match m_phase m with Live => [] | _ => unless_none rs end.
Proof.
  intros O R. cbv zeta. induction R as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N].
  - destruct (opened_as _ O) as [E _]. unfold mux_open in E. destruct (say _ _ _ _); [|discriminate]. injection E as E. rewrite <- E. cbn. auto.
  - assert (F : forall k, m_phase m = Live -> (m_show (go_forward m k) = [] \/ m_show (go_forward m k) = results (m_who m) (m_jobs m) (k_watch (m_link (go_forward m k)))) /\
      shows (t ++ [Out (firstn n w)]) ++ unless_none (m_show (go_forward m k)) = match m_phase (go_forward m k) with Live => [] | _ => unless_none (results (m_who m) (m_jobs m) (k_watch (m_link (go_forward m k)))) end).
    { intros k P. rewrite P in IH. destruct IH as [_ IH]. apply app_eq_nil in IH as [IH _]. unfold shows in *. rewrite flat_map_app, IH. unfold go_forward. destruct (pump _ _ _ _) as [k' ph]. cbn. destruct ph; auto. }
    unfold mux_did. destruct (m_phase m) eqn:P.
    + destruct (k_left (written n (m_link m))); [|cbn [m_show m_phase m_who m_jobs m_link]; unfold shows in *; rewrite flat_map_app; cbn [flat_map Datatypes.app]; rewrite app_nil_r; exact IH].
      specialize (F (written n (m_link m)) eq_refl). revert F. unfold go_forward. destruct (pump _ _ _ _) as [k' ph]. auto.
    + cbn [m_show m_phase m_who m_jobs m_link]. unfold shows in *. rewrite flat_map_app. cbn [flat_map Datatypes.app]. rewrite app_nil_r. exact IH.
    + cbn [m_show m_phase m_who m_jobs m_link]. unfold shows in *. rewrite flat_map_app. cbn [flat_map Datatypes.app]. rewrite app_nil_r. exact IH.
  - assert (E : m_phase m = Live /\ k_left (m_link m) = []) by (unfold mux_next in N; destruct (k_left (m_link m)), (m_phase m); try discriminate; auto; destruct (m_show m); discriminate).
    destruct E as [P Lf]. rewrite P in IH. destruct IH as [_ IH]. apply app_eq_nil in IH as [IH _]. unfold mux_did. rewrite P, Lf. unfold shows in *. rewrite flat_map_app, IH.
    unfold go_forward. destruct (pump _ _ _ _) as [k' ph]. cbn. destruct ph; auto.
  - assert (E : m_phase m = Live /\ k_left (m_link m) = []) by (unfold mux_next in N; destruct (k_left (m_link m)), (m_phase m); try discriminate; auto; destruct (m_show m); discriminate).
    destruct E as [P Lf]. rewrite P in IH. destruct IH as [_ IH]. apply app_eq_nil in IH as [IH _]. unfold mux_did. rewrite P, Lf. unfold shows in *. rewrite flat_map_app, IH. cbn. auto.
  - assert (E : m_phase m <> Live /\ m_show m = rs /\ rs <> []) by (unfold mux_next in N; destruct (k_left (m_link m)); [|discriminate]; destruct (m_phase m); try discriminate; destruct (m_show m); try discriminate; injection N as <-; repeat split; discriminate).
    destruct E as (P & S & Nn). cbn [mux_shown m_show m_phase m_who m_jobs m_link]. split; [now left|]. destruct IH as [_ IH]. rewrite <- IH, S. unfold shows. rewrite flat_map_app. cbn. rewrite app_nil_r. now destruct rs.
Qed.
Lemma all_told m0 t m : opened m0 -> runs m0 t m -> m_who m = Client ->
  Forall2 (fun ij r => told ij r (k_watch (m_link m))) (numbered 1 (m_jobs m)) (map (result_of (k_watch (m_link m))) (numbered 1 (m_jobs m))).
Proof.
  intros O R C.
  destruct (runs_held _ _ _ O R) as [[(lg & K & _)] _ _]. destruct (runs_known _ _ _ O R) as (w & W & E1 & E2). rewrite C in *.
  assert (H : forall ij, In ij (numbered 1 (m_jobs m)) -> told ij (result_of (k_watch (m_link m)) ij) (k_watch (m_link m))).
  { intros ij I. unfold seen_of in E1. rewrite (result_same _ _ ij E1 E2). pose proof (result_told _ _ _ _ K E1 E2 W ij I) as T1. unfold told, streams_of in *. rewrite E1, E2. exact T1. }
  revert H. generalize (numbered 1 (m_jobs m)). intros js. induction js as [|x xs IH]; intros H; constructor; [apply H; now left|apply IH; intros; apply H; now right].
Qed.
(** Before the client stops it has shown one report. *)
Theorem mux_closes m0 t m : opened m0 -> runs m0 t m -> m_who m = Client -> mux_next m = H2Finished \/ (exists r, mux_next m = H2Broken r) -> m_jobs m <> [] ->
  exists rs, shows t = [rs] /\ Forall2 (fun ij r => told ij r (k_watch (m_link m))) (numbered 1 (m_jobs m)) rs.
Proof.
  intros O R C N J. destruct (shown_once _ _ _ O R) as [_ S].
  assert (E : m_phase m <> Live /\ m_show m = []).
  { unfold mux_next in N. destruct (k_left _); [|destruct N as [N|[r N]]; discriminate N]. destruct (m_phase m), (m_show m); destruct N as [N|[r' N]]; try discriminate N; split; (reflexivity || discriminate). }
  destruct E as [P E]. rewrite E in S. cbn [unless_none] in S. rewrite app_nil_r in S. exists (map (result_of (k_watch (m_link m))) (numbered 1 (m_jobs m))). split; [|exact (all_told _ _ _ O R C)].
  rewrite S. unfold results. rewrite C. destruct (m_jobs m) as [|x l]; [now destruct J|]. destruct (m_phase m); [now destruct P|reflexivity..].
Qed.
Theorem mux_reports m0 t m rs : opened m0 -> runs m0 t m -> mux_next m = H2Report rs ->
  m_who m = Client /\ Forall2 (fun ij r => told ij r (k_watch (m_link m))) (numbered 1 (m_jobs m)) rs.
Proof.
  intros O R N.
  assert (G : m_show m = [] \/ m_show m = results (m_who m) (m_jobs m) (k_watch (m_link m))).
  { apply (shown_once _ _ _ O) in R as [R _]. exact R. }
  unfold mux_next in N. destruct (k_left _); [|discriminate N].
  assert (T : m_show m = rs /\ rs <> []) by (destruct (m_phase m); try discriminate N; destruct (m_show m); try discriminate N; injection N as <-; split; (reflexivity || discriminate)).
  destruct T as [T Nn]. rewrite T in G. destruct G as [G|G]; [contradiction|]. unfold results in G. destruct (m_who m) eqn:C; [|contradiction]. split; [reflexivity|]. rewrite G.
  exact (all_told _ _ _ O R C).
Qed.

(** ** What the server answers *)
(** Each exchange that was not cut off is one of the HTTP/1.1 origin
    server on the request that the section stands for: target, admission,
    conditions and processing are those proved there. A lawful CONNECT is
    not served, and gets an error (RFC 9113 §8.5). *)
Definition answered_right i os := exists m st rq rp,
  (HFH2Message.exchange base [] i m st rq rp (half Remote os) (half Local os) \/
   fresh [] i /\ turned_down m rq (project i (half Remote os)) /\ HFH2Message.response base m st rp (project i (half Local os))) /\
  (m = s_CONNECT -> 400 <= st < 500) /\
  let b := body (project i (half Remote os)) in let r := decide rq b in
  rp = section_of r /\ body (project i (half Local os)) = Response.rsp_body r /\ RefEntries.entry_duties (as_request rq b) r.
Theorem server_answers i os : exchanged Server i os -> answered_right i os.
Proof.
  intros (m & st & rq & rp & (F & Q & R) & J & L). exists m,st,rq,rp. cbn [asking replying judge] in *.
  assert (M : field_values (HFUri.B ":method") rq = [m]) by (destruct (field_values _ rq) as [|v [|]]; try discriminate; now injection L as ->).
  split; [destruct Q as [Q|[_ Q]]; [left; exact (conj F (conj Q R))|right; auto]|]. cbv zeta. destruct (origin_said _ _ _ _ J) as [A B].
  split; [|split; [exact A|split; [exact B|exact (origin_duties _ _ m M)]]].
  intros ->. assert (Cn : is_connect rq = true) by (unfold is_connect, the; rewrite M; now apply bytes_eqb_eq).
  pose proof (connect_refused rq (body (project i (half Remote os))) Cn) as St.
  destruct (decided _ (body (project i (half Remote os))) _ M) as (Ft & _). destruct (ft_status _ _ Ft) as [S1 S2]. rewrite <- A in S1.
  destruct R as (V & _). destruct (status_required _ _ _ V) as (c & S3 & _ & S4 & _). assert (S5 : [FvHttp.RSer.st_bytes (Response.rsp_status (decide rq (body (project i (half Remote os)))))] = [c]) by (rewrite <- S1; exact S3). injection S5 as <-. rewrite S2 in S4. subst st. exact St.
Qed.
(** When the program waits for input, every request that has come whole,
    and every CONNECT whose head has come, has its final response begun:
    none waits for data of a tunnel or for another stream. *)
Theorem server_prompt m0 t m i : opened m0 -> runs m0 t m -> m_who m = Server -> mux_next m = H2Read -> let w := k_watch (m_link m) in
  live_out (view (streams_of w) i) -> ripe w i -> skim (reply_of Server i (w_seen w)) <> [].
Proof.
  intros O R C N w Lo Rp E. pose proof (reads_when_quiet _ _ _ O R N) as [Q _]. fold w in Q. rewrite C in Q.
  pose proof (runs_fit _ _ _ O R) as F. assert (P : m_phase m = Live) by (unfold mux_next in N; destruct (k_left _); [|discriminate]; destruct (m_phase m); [reflexivity|destruct (m_show m); discriminate..]).
  destruct (fi_well _ F P) as [W _]. fold w in W. unfold next_out in Q. destruct (w_due w); [|discriminate].
  assert (I : In i (rev (seen (streams_of w)))) by (apply in_rev; rewrite rev_involutive; apply (we_seen _ _ _ W); destruct Lo as [-> | ->]; discriminate).
  assert (H : forall l, first_of (server_piece w) l = None -> In i l -> server_piece w i = None).
  { induction l as [|x l IH]; [intros _ []|]. cbn [first_of]. destruct (server_piece w x) eqn:X; [discriminate|]. intros H [<-|J]; auto. }
  specialize (H _ Q I). unfold server_piece in H.
  assert (A : answer_piece w i = None) by (destruct Rp as [V|Cn]; [now rewrite V in H|rewrite Cn in H; destruct Lo as [V|V]; now rewrite V in H]).
  unfold answer_piece in A. rewrite E in A. discriminate.
Qed.

(** ** Persistence *)
(** The advice of RFC 9113 §9.1 is about a connection in good order, and
    [managed] is its plan there: the client ends it only when no request is
    waiting for anything, the server never while the other side is there.
    A connection that has [Failed] is not kept; it has no plan here, and
    what holds of its end is [ended]: one ground, the GOAWAY, and nothing
    after it. *)
Definition managed m := match m_phase m with Live => Some HFMultiplexPolicy.Keep | Done => Some HFMultiplexPolicy.End | Failed _ => None end.
Theorem persistence m0 t m : opened m0 -> runs m0 t m -> forall plan, managed m = Some plan ->
  match m_who m with
  | Client => HFMultiplexPolicy.client_advice (exists ij, In ij (numbered 1 (m_jobs m)) /\ over_with (k_watch (m_link m)) (fst ij) = false) (In End t) plan
  | Server => HFMultiplexPolicy.server_advice (In End t) (In End t) plan end.
Proof.
  intros O R plan M. assert (H : plan = HFMultiplexPolicy.End -> m_phase m = Done) by (intros ->; unfold managed in M; destruct (m_phase m); auto; discriminate).
  destruct (m_who m) eqn:C; intros P; apply H in P; (destruct (runs_end _ _ _ O R) as [(k0 & [W _ X])|(I & _)]; [rewrite P; discriminate| |auto]); rewrite P in X; destruct X as [Th [_ _ [A B]]]; rewrite C in Th; [left|discriminate].
  intros (ij & I & V). cbn [through] in Th. rewrite forallb_forall in Th. specialize (Th _ I). unfold over_with, disowned, streams_of in *. rewrite B in V. congruence.
Qed.

(** ** Together *)
(** What every run of an HTTP/2 program keeps, at each moment, whether or
    not it has ended. *)
Record Http2 t m : Prop := {
  c2_log : exists l, Kept (m_who m) (judge (m_who m)) l (k_watch (m_link m)) /\ H2Conforms (m_who m) (wrote t ++ k_left (m_link m)) (came t) l;
  c2_blocks : forall d i op fs, In (Frame d i (Fields op fs)) (seen_of m) -> exists c x r, HFHpackLimits.accepts lim c x r /\ HFHpack.plain r = fs;
  (** Nothing of its own stops it, and it waits for input only when all
      it may say has been said. *)
  c2_never : mux_next m <> H2Broken Stuck;
  c2_prompt : mux_next m = H2Read -> k_left (m_link m) = [] /\ w_due (k_watch (m_link m)) = [] /\ quiet (m_who m) (m_jobs m) (m_link m);
  (** The end, with its reason and the GOAWAY. *)
  c2_end : m_phase m <> Live -> ended t m;
  c2_goaway : let who := m_who m in announce (taken_up who (seen_of m)) (taken_up who (seen_of m)) None (Notice (last_seen who (streams_of (k_watch (m_link m)))) 0 []);
  (** Management of a connection that has not failed. *)
  c2_persist : forall plan, managed m = Some plan -> match m_who m with
    | Client => HFMultiplexPolicy.client_advice (exists ij, In ij (numbered 1 (m_jobs m)) /\ over_with (k_watch (m_link m)) (fst ij) = false) (In End t) plan
    | Server => HFMultiplexPolicy.server_advice (In End t) (In End t) plan end;
  c2_server : m_who m = Server -> forall i, (exists o, In o (seen_of m) /\ frame_on i o) -> view (streams_of (k_watch (m_link m))) i = Closed ->
    answered_right i (seen_of m) \/ In (cut_off i) (seen_of m);
  (** Whole requests, and heads of CONNECT, are answered without waiting. *)
  c2_answers : m_who m = Server -> mux_next m = H2Read -> forall i, let w := k_watch (m_link m) in
    live_out (view (streams_of w) i) -> ripe w i -> skim (reply_of Server i (w_seen w)) <> [];
  c2_client : m_who m = Client ->
    (forall i e, In (i,e) (half Local (seen_of m)) -> exists j, In (i,j) (numbered 1 (m_jobs m)) /\ In j (m_jobs m) /\ head_fields (out_of m i) = ask_fields j /\
      (begun (ask_fields j) (content_of j) (out_of m i) \/ whole (ask_fields j) (content_of j) (out_of m i))) /\
    (forall mt a p b, In (mt,a,p,b) (m_jobs m) -> HFLengthPolicy.ua_length (SenderRules.anticipates_content mt = true \/ b <> []) (SenderRules.anticipates_content mt = true) b (ask_fields (mt,a,p,b)) False False) /\
    (forall ij f, client_piece (k_watch (m_link m)) ij = Some f -> view (streams_of (k_watch (m_link m))) (fst ij) = Idle ->
      open_allowed (received (w_snap (k_watch (m_link m)))) /\
      may_start (peer (HFH2ControlSync.effective (w_ctl (k_watch (m_link m))))) (count_for Client (streams_of (k_watch (m_link m))))) /\
    (** One report, with one result for each request in order, before the
        program stops, whether it is through or the connection has failed. *)
    (forall rs, mux_next m = H2Report rs -> Forall2 (fun ij r => told ij r (k_watch (m_link m))) (numbered 1 (m_jobs m)) rs) /\
    (mux_next m = H2Finished \/ (exists r, mux_next m = H2Broken r) -> m_jobs m <> [] ->
      exists rs, shows t = [rs] /\ Forall2 (fun ij r => told ij r (k_watch (m_link m))) (numbered 1 (m_jobs m)) rs) }.
Theorem http2_holds m0 t m : opened m0 -> runs m0 t m -> Http2 t m.
Proof.
  intros O R. destruct (mux_conforms _ _ _ O R) as (l & K & H). constructor.
  - eauto.
  - exact (blocks_accepted _ _ _ _ K).
  - exact (never_stuck _ _ _ O R).
  - exact (mux_prompt _ _ _ O R).
  - exact (runs_end _ _ _ O R).
  - destruct (runs_known _ _ _ O R) as (w & W & E1 & E2). cbv zeta. unfold streams_of. rewrite E1, E2. exact (proj1 (farewell_truthful _ _ _ W)).
  - exact (persistence _ _ _ O R).
  - intros C i F V. rewrite C in K. destruct (kept_whole _ _ _ K i F V) as [X|X]; [left; exact (server_answers _ _ X)|now right].
  - intros C N i w. exact (server_prompt _ _ _ i O R C N).
  - intros C. split; [intros i e; exact (client_script _ _ _ i e O R C)|]. split; [intros mt a p b _; exact (client_length (mt,a,p,b))|].
    split; [exact (client_opens _)|]. split; [intros rs N; exact (proj2 (mux_reports _ _ _ _ O R N))|]. exact (mux_closes _ _ _ O R C).
Qed.
