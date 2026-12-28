(** * RT-III-C: the runs again, by the exact condition, and what a later version must keep

    Each run of [RTAbortEx] is taken to its end at the desk.  That it is
    over, and which of the four facts of [RTOver] holds, is computed from
    the state; the verdict follows from [RTOver.over_gap], not from the
    observation.

    | run | fact | verdict |
    | the eight safe ones ([eight]) | none | safe |
    | [cancel_half], [cancel_reading] | [Cut] | gap |
    | [cancel_unsent], given up | [Unserved] | gap |
    | [closed_untaken] | [Untaken] | gap |
    | [refused_unsent]: the gateway settled on a refusal and could not write it | [Unserved] | gap |
    | [closed_second]: the first of two requests not taken, the second half written | [Untaken] | gap |
    | OPTIONS for //x, refused | [Unnamed] | gap |
    | OPTIONS for //x/y, refused | none | safe |

    [Keeps] is what a version after HCC-X v0.1 is held to, as five
    conditions on its observation and its two predicates.  v0.1 meets them
    ([frozen_keeps]).  A version that does may give another verdict on a
    run of a right gateway only if that run is over and has one of the
    four facts ([may_change]).  Counting cut messages as recorded and
    saying nothing of them does not meet them ([left_out_fails]). *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFUri HFSeq HFServerConn HFClientConn HFH2AuditSession RefH2Watch RefH2Run XOne XOneView XOneH1B XOneH2 XTwo XTwoHF RTSys RTObs RTEx RTGen RTProxy RTHops RTRight RTRightEx RTAbort RTAbortObs RTAbortEx RTStages RTSettled RTCut RTCutEx RTOver.
From FvHttp Require HFH2State HFTargetUri RefH2 RefH2Duo.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation L := HFH2State.Local.
Local Abbreviation R := HFH2State.Remote.
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).

(** ** Computed from the state *)
Definition sent_on (t : list event) i := existsb (fun p => fst p =? i) (fwd_pairs t).
Lemma sent_on_ok t i : sent_on t i = true <-> exists n, In (i, n) (fwd_pairs t).
Proof. unfold sent_on. rewrite existsb_exists. split; [intros ([j n] & I & E); apply Nat.eqb_eq in E; cbn in E; subst j; eauto|intros (n & I); exists (i, n); split; [exact I|apply Nat.eqb_refl]]. Qed.
Definition overb (s : desk) : bool :=
  let y := x_core (k_x s) in let c := cl_seen y in let g := gw_seen y in let k := g_up (y_g y) in
  forallb (fun p => closed_at c (fst p)) (half L c) && forallb (fun p => closed_at g (fst p)) (half L g) &&
  forallb (fun p => negb (done_on c L (fst p)) || existsb (fun q => fst q =? fst p) (half L g)) (half L c) &&
  (x_end (k_x s) || (length (c_got k) =? length (c_sent k))) &&
  forallb (fun p => negb (done_on g L (fst p)) || sent_on (k_t s) (fst p) || match answer_of (k_x s) (fst p) with Some _ => true | None => false end || held (fst p) (k_left s)) (half L g) &&
  forallb (fun n => held n (uses (k_t s)) || held n (dropped (k_u s))) (seq 0 (length (c_got k))).
Lemma overb_ok s : overb s = true -> Over s.
Proof.
  unfold overb. cbv zeta. rewrite !andb_true_iff, !forallb_forall. intros [[[[[H1 H2] H3] H4] H5] H6]. constructor.
  - intros i e I. exact (H1 _ I).
  - intros i e I. exact (H2 _ I).
  - intros i D. destruct (has_frame _ _ _ D) as (e & I). specialize (H3 _ I). cbn [fst] in H3. rewrite D in H3. apply existsb_exists in H3 as ([j e'] & J & E). apply Nat.eqb_eq in E. cbn in E. subst j. eauto.
  - apply orb_true_iff in H4 as [H4|H4]; [now left|right; now apply Nat.eqb_eq].
  - intros i D. destruct (has_frame _ _ _ D) as (e & I). specialize (H5 _ I). cbn [fst] in H5. rewrite D in H5. cbn [negb orb] in H5. rewrite !orb_true_iff in H5. destruct H5 as [[H5|H5]|H5].
    + left. apply existsb_exists in H5 as ([j n] & J & E). apply Nat.eqb_eq in E. cbn in E. subst j. eauto.
    + right. left. destruct (answer_of _ _); [discriminate|discriminate H5].
    + right. right. now apply held_in.
  - intros n I. specialize (H6 n ltac:(apply in_seq; lia)). apply orb_true_iff in H6 as [H6|H6]; apply held_in in H6; auto.
Qed.
Lemma overb_all s : Over s -> overb s = true.
Proof.
  intros [H1 H2 H3 H4 H5 H6]. unfold overb. cbv zeta. rewrite !andb_true_iff, !forallb_forall. repeat split.
  - intros [i e] I. exact (H1 _ _ I).
  - intros [i e] I. exact (H2 _ _ I).
  - intros [i e] I. cbn [fst]. destruct (done_on _ _ i) eqn:D; [|reflexivity]. destruct (H3 _ D) as (e' & J). cbn [negb orb]. apply existsb_exists. exists (i, e'). split; [exact J|apply Nat.eqb_refl].
  - apply orb_true_iff. destruct H4 as [H4|H4]; [now left|right; now apply Nat.eqb_eq].
  - intros [i e] I. cbn [fst]. destruct (done_on _ _ i) eqn:D; [|reflexivity]. cbn [negb orb]. rewrite !orb_true_iff. destruct (H5 _ D) as [Z|[Z|Z]]; [left; left; now apply sent_on_ok|left; right; destruct (answer_of _ _); [reflexivity|now destruct Z]|right; now apply held_in].
  - intros n I. apply in_seq in I. apply orb_true_iff. destruct (H6 n ltac:(lia)) as [Z|Z]; [left|right]; now apply held_in.
Qed.
Lemma over_dec s : {Over s} + {~ Over s}.
Proof. destruct (overb s) eqn:E; [left; exact (overb_ok _ E)|right; intros O; apply overb_all in O; congruence]. Qed.
Inductive fact := FCut | FUnserved | FUntaken | FUnnamed.
Definition Holds (jobs : list job) (s : desk) (f : fact) : Prop := match f with FCut => Cut s | FUnserved => Unserved s | FUntaken => Untaken s | FUnnamed => Unnamed jobs s end.
Definition holds (jobs : list job) (s : desk) (f : fact) : bool :=
  let y := x_core (k_x s) in let c := cl_seen y in let g := gw_seen y in let k := g_up (y_g y) in
  match f with
  | FCut => negb (none_partial c L && none_partial c R && none_partial g L && none_partial g R)
  | FUnserved => existsb (fun p => done_on g L (fst p) && negb (sent_on (k_t s) (fst p)) && negb (done_on g R (fst p))) (half L g)
  | FUntaken => existsb (fun n => (length (s_log (y_o y)) <=? n) && (negb (S n =? length (c_sent k)) || none_left (c_left k))) (seq 0 (length (c_sent k)))
  | FUnnamed => existsb (fun p => done_on c L (fst p) && (let '(m, a, pa, b) := snd p in HFTargetUri.server_wide m (parse_ref pa))) (asks jobs) end.
Lemma partial_iff l d : none_partial l d = false <-> in_progress l d.
Proof.
  split.
  - intros N. destruct (in_progress_dec l d) as [P|P]; [exact P|exfalso]. unfold none_partial in N. rewrite (proj2 (forallb_forall _ _)) in N; [discriminate N|]. intros [i e] I. exact (whole_unless d l i e P I).
  - intros (i & e & I & D). destruct (none_partial l d) eqn:N; [|reflexivity]. unfold none_partial in N. rewrite forallb_forall in N. specialize (N _ I). cbn in N. congruence.
Qed.
Lemma holds_iff jobs s f : holds jobs s f = true <-> Holds jobs s f.
Proof.
  destruct f; cbn [holds Holds]; cbv zeta.
  - rewrite negb_true_iff, !andb_false_iff, !partial_iff. split; [intros [[[P|P]|P]|P]; [exists L|exists R|exists L|exists R]; tauto|intros ([] & [P|P]); tauto].
  - rewrite existsb_exists. split.
    + intros ([i e] & I & Q). cbn [fst] in Q. rewrite !andb_true_iff, !negb_true_iff in Q. destruct Q as [[Q1 Q2] Q3]. exists i. split; [exact Q1|]. split; [|exact Q3]. intros n J. rewrite (proj2 (sent_on_ok _ _)) in Q2; [discriminate Q2|eauto].
    + intros (i & D & N & E). destruct (has_frame _ _ _ D) as (e & I). exists (i, e). split; [exact I|]. cbn [fst]. rewrite D, E. destruct (sent_on (k_t s) i) eqn:Q; [|reflexivity]. apply sent_on_ok in Q as (n & Q). destruct (N n Q).
  - rewrite existsb_exists. split.
    + intros (n & I & Q). apply in_seq in I. apply andb_true_iff in Q as [Q1 Q2]. apply Nat.leb_le in Q1. exists n. split; [lia|]. intros E. rewrite E, Nat.eqb_refl in Q2. exact (none_left_ok _ Q2).
    + intros (n & I & Q). exists n. split; [apply in_seq; lia|]. rewrite (proj2 (Nat.leb_le _ _) (proj1 I)). destruct (Nat.eqb_spec (S n) (length (c_sent (g_up (y_g (x_core (k_x s))))))) as [E|E]; [|reflexivity]. now rewrite (Q E).
  - rewrite existsb_exists. split.
    + intros ([i [[[m a] p] b]] & I & Q). cbn [fst snd] in Q. apply andb_true_iff in Q as [Q1 Q2]. exists i, m, a, p, b. auto.
    + intros (i & m & a & p & b & I & D & W). exists (i, (m, a, p, b)). split; [exact I|]. cbn [fst snd]. now rewrite D, W.
Qed.
Lemma reason_facts jobs s : Reason jobs s <-> exists f, Holds jobs s f.
Proof. split; [intros [Z|[Z|[Z|Z]]]; [exists FCut|exists FUnserved|exists FUntaken|exists FUnnamed]; exact Z|intros ([] & Z); cbn in Z; unfold Reason; tauto]. Qed.

(** ** The runs to their ends *)
(** The schedule [ps], then the streams in [ls] given up. *)
Fixpoint leaves jobs (ls : list nat) (s : desk) : option desk := match ls with [] => Some s | i :: ls => match deed jobs (Leave i) s with Some s' => leaves jobs ls s' | None => None end end.
Definition end_of jobs ps ls := match at_desk jobs ps with Some s => leaves jobs ls s | None => None end.
Lemma leaves_ok jobs ls : forall s s', leaves jobs ls s = Some s' -> Deeds jobs s s'.
Proof. induction ls as [|i ls IH]; intros s s' E; cbn [leaves] in E; [injection E as <-; constructor|]. destruct (deed jobs (Leave i) s) as [z|] eqn:D; [|discriminate]. exact (deeds_trans _ _ _ _ (De_more _ _ _ _ _ (De_here _ _) D) (IH _ _ E)). Qed.
Lemma end_at jobs ps ls s : end_of jobs ps ls = Some s -> At jobs s.
Proof. unfold end_of. destruct (at_desk jobs ps) as [z|] eqn:Z; [|discriminate]. intros E. destruct (at_desk_at _ _ _ Z) as (z0 & O & D). exists z0. split; [exact O|exact (deeds_trans _ _ _ _ D (leaves_ok _ _ _ _ E))]. Qed.
Definition facts jobs s := filter (holds jobs s) [FCut; FUnserved; FUntaken; FUnnamed].
(** The run exists at the desk, its gateway is right, its exchanges are
    over, and exactly the facts [fs] hold. *)
Definition ends_with (r : list job * list plan * list nat) (fs : list fact) : Prop :=
  let '(jobs, ps, ls) := r in exists s, end_of jobs ps ls = Some s /\ At jobs s /\ RightDesk s /\ Over s /\ facts jobs s = fs.
Definition fact_eq (a b : fact) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition ends_check (r : list job * list plan * list nat) (fs : list fact) : bool :=
  let '(jobs, ps, ls) := r in match end_of jobs ps ls with
  | Some s => correct_cut (k_t s) (k_u s) (k_x s) && overb s && if list_eq_dec fact_eq (facts jobs s) fs then true else false | None => false end.
Lemma ends_of r fs : ends_check r fs = true -> ends_with r fs.
Proof.
  destruct r as [[jobs ps] ls]. unfold ends_check, ends_with. destruct (end_of jobs ps ls) as [s|] eqn:E; [|discriminate]. rewrite !andb_true_iff. intros [[H1 H2] H3]. exists s. split; [reflexivity|]. split; [exact (end_at _ _ _ _ E)|]. split; [exact (right_desk _ H1)|]. split; [exact (overb_ok _ H2)|]. destruct (list_eq_dec _ _ _); [assumption|discriminate].
Qed.
(** No fact: safe.  Any fact: a gap, now and after any further deeds. *)
Theorem ends_safe r : ends_with r [] -> let '(jobs, ps, ls) := r in exists s, end_of jobs ps ls = Some s /\ TSafe J21 (seen s).
Proof.
  destruct r as [[jobs ps] ls]. intros (s & E & A & C & O & N). exists s. split; [exact E|]. apply (over_safe _ _ A C O). intros Z. apply reason_facts in Z as (f & Z). apply holds_iff in Z. assert (I : In f (facts jobs s)) by (apply filter_In; split; [destruct f; cbn; auto|exact Z]). rewrite N in I. destruct I.
Qed.
Theorem ends_gap r f fs : ends_with r (f :: fs) -> let '(jobs, ps, ls) := r in exists s, end_of jobs ps ls = Some s /\ Holds jobs s f /\ TGap J21 (seen s) /\ forall s', Deeds jobs s s' -> RightDesk s' -> TGap J21 (seen s').
Proof.
  destruct r as [[jobs ps] ls]. intros (s & E & A & C & O & N). exists s. split; [exact E|]. assert (I : In f (facts jobs s)) by (rewrite N; now left). apply filter_In in I as [_ I]. apply holds_iff in I. split; [exact I|].
  assert (G : TGap J21 (seen s)) by (apply (over_gap _ _ A C O), reason_facts; eauto). split; [exact G|]. intros s' D C'. exact (over_gap_stays _ _ _ A C O G D C').
Qed.
Definition eight : list (list job * list plan * list nat) :=
  [(one, closed_after, []); (twice, closed_between, []); (one, cancel_sent, []); (one, cancel_settled, []); (one, cancel_late, []); (one, closed_early, []); (one, closed_reset, []); (one, closed_half, [])].
Theorem eight_end : Forall (fun r => ends_with r []) eight.
Proof. unfold eight. repeat (apply Forall_cons; [apply ends_of; vm_compute; reflexivity|]). apply Forall_nil. Qed.
Theorem four_end : ends_with (post, cancel_half, []) [FCut] /\ ends_with (one, cancel_reading, []) [FCut] /\ ends_with (one, cancel_unsent, [1]) [FUnserved] /\ ends_with (one, closed_untaken, []) [FUntaken].
Proof. repeat split; apply ends_of; vm_compute; reflexivity. Qed.
(** The gateway settles on a refusal after the close; the client resets
    the stream before any of it is written.  Nobody gave the request up. *)
Definition refused_unsent := closed_after ++ ask 3 ++ [Do (AFail 3 503)] ++ cancel 3.
Theorem refused_unsent_end : ends_with (twice, refused_unsent, []) [FUnserved].
Proof. apply ends_of. vm_compute. reflexivity. Qed.
(** Two requests are sent on, and the origin closes with the first unread
    and the second written in part: [RTAbortObs.untaken_gap] asks that
    nothing is left to write, and does not see the first. *)
Definition closed_second := ask 1 ++ ask 3 ++ forward 1 ++ [Do (AStep (GUpWrite 44))] ++ forward 3 ++ [Do (AStep (GUpWrite 10)); Do AClose; Do ASeeEnd; Do (AFail 1 502); Do (AFail 3 502)] ++ answers 1 ++ answers 3 ++ hears ++ hears.
Theorem closed_second_end : ends_with (twice, closed_second, []) [FUntaken] /\ match at_desk twice closed_second with Some s => c_left (g_up (y_g (x_core (k_x s)))) <> [] | None => False end.
Proof. split; [apply ends_of; vm_compute; reflexivity|vm_compute; discriminate]. Qed.
(** [RTRight.known_targets] leaves out every OPTIONS for //...; only the
    targets that are read as the server as a whole have no identity. *)
Definition options (p : bytes) : list job := [(B "OPTIONS", B "a", p, [])].
Definition refused_options := ask 1 ++ [Do (AStep (GOwn 1 501))] ++ answers 1 ++ hears.
Theorem options_end : ends_with (options (B "//x"), refused_options, []) [FUnnamed] /\ ends_with (options (B "//x/y"), refused_options, []) [] /\ ~ known_targets (options (B "//x/y")).
Proof. split; [apply ends_of; vm_compute; reflexivity|]. split; [apply ends_of; vm_compute; reflexivity|]. intros K. specialize (K _ _ _ _ (or_introl eq_refl)). discriminate K. Qed.
(** Reset, and not given up: the gateway may still send the request on. *)
Theorem unsent_not_over : exists s, at_desk one cancel_unsent = Some s /\ RightDesk s /\ ~ Over s.
Proof.
  assert (H : match at_desk one cancel_unsent with Some s => correct_cut (k_t s) (k_u s) (k_x s) && negb (overb s) | None => false end = true) by (vm_compute; reflexivity).
  destruct (at_desk one cancel_unsent) as [s|]; [|discriminate H]. apply andb_true_iff in H as [H1 H2]. exists s. split; [reflexivity|]. split; [exact (right_desk _ H1)|]. intros O. apply overb_all in O. rewrite O in H2. discriminate H2.
Qed.

(** ** What a later version must keep *)
Record Keeps {O : Type} (obs : desk -> O) (S V : O -> Prop) : Prop := {
  (** No lawful execution is a violation. *)
  ke_lawful : forall jobs s, At jobs s -> RightDesk s -> ~ V (obs s);
  (** What is safe stays safe. *)
  ke_safe : forall jobs s, At jobs s -> RightDesk s -> Over s -> ~ Reason jobs s -> S (obs s);
  (** What may go on is not called finished. *)
  ke_open : forall jobs s, At jobs s -> RightDesk s -> ~ Over s -> ~ S (obs s);
  (** A response written to the wrong stream is a violation, whatever was
      reset, dropped or closed. *)
  ke_wrong : forall jobs s i n, At jobs s -> mispaired (k_t s) i n -> done_on (gw_seen (x_core (k_x s))) R i = true -> V (obs s);
  (** That a message was cut short can be told from the observation. *)
  ke_cut : forall jobs jobs' s s', At jobs s -> At jobs' s' -> RightDesk s -> RightDesk s' -> Cut s -> ~ Cut s' -> obs s <> obs s' }.
Lemma cut_told jobs s : At jobs s -> RightDesk s -> (Cut s <-> ~ (Recorded (rqs (hopA_cut (x_core (k_x s)))) /\ Recorded (rsp (hopA_cut (x_core (k_x s)))))).
Proof.
  intros A C. pose proof (run_ends _ _ _ _ (desk_run _ _ A) (desk_correct _ _ A C)) as En. rewrite <- a_told. split.
  - intros (d & [P|P]) [T1 T2]; apply progress_told in P; congruence.
  - intros N. destruct (cut_dec s) as [Z|Z]; [exact Z|exfalso]. apply N. split; [apply (told_all _ _ _ (kept_c _ _ _ En))|apply (told_all _ _ _ (kept_g _ _ _ En))]; intros d P; apply Z; exists d; auto.
Qed.
Theorem frozen_keeps : Keeps (fun s => seen s) (TSafe J21) (TConflict J21).
Proof.
  constructor.
  - intros jobs s A C. exact (proj2 (desk_consistent _ _ A C)).
  - intros jobs s A C O N. exact (over_safe _ _ A C O N).
  - intros jobs s A C O S. apply (safe_exactly _ _ A C) in S. tauto.
  - intros jobs s i n A M D. do 3 right. left. exact (wrong_shows _ _ _ _ _ _ (desk_run _ _ A) M D).
  - intros jobs jobs' s s' A A' C C' K K' E. apply (cut_told _ _ A C) in K. apply K'. apply (cut_told _ _ A' C'). apply (f_equal ta) in E. cbn [observed_cut ta] in E. now rewrite <- E.
Qed.
(** Where the verdict may differ from the frozen version's. *)
Theorem may_change O (obs : desk -> O) S V : Keeps obs S V -> forall jobs s, At jobs s -> RightDesk s -> ~ V (obs s) /\ (TSafe J21 (seen s) -> S (obs s)) /\ (S (obs s) -> ~ TSafe J21 (seen s) -> Over s /\ Reason jobs s).
Proof.
  intros K jobs s A C. split; [exact (ke_lawful _ _ _ K _ _ A C)|]. split; [intros T; apply (safe_exactly _ _ A C) in T as [O1 N]; exact (ke_safe _ _ _ K _ _ A C O1 N)|].
  intros T N. destruct (over_dec s) as [O1|O1]; [|destruct (ke_open _ _ _ K _ _ A C O1 T)]. split; [exact O1|]. destruct (reason_dec jobs s) as [Z|Z]; [exact Z|destruct (N (over_safe _ _ A C O1 Z))].
Qed.
(** [observed_over] counts a cut message as recorded and leaves it out. *)
Theorem left_out_fails (S V : two (@obs view1) hobs -> Prop) : ~ Keeps (fun s => observed_over (k_t s) (k_u s) (k_x s)) S V.
Proof.
  intros K. destruct (proj1 four_end) as (s & E & A & C & _ & F). assert (Z : Cut s) by (apply (holds_iff post s FCut); assert (I : In FCut (facts post s)) by (rewrite F; now left); apply filter_In in I; tauto).
  destruct (ends_of (post, [], []) [] ltac:(vm_compute; reflexivity)) as (s0 & E0 & A0 & C0 & _ & F0). assert (Z0 : ~ Cut s0) by (intros Q; apply (holds_iff post s0 FCut) in Q; assert (I : In FCut (facts post s0)) by (apply filter_In; split; [now left|exact Q]); rewrite F0 in I; destruct I).
  apply (ke_cut _ _ _ K _ _ _ _ A A0 C C0 Z Z0). assert (Q : over_sight (desk_state (end_of post cancel_half [])) = over_sight (desk_state (end_of post [] []))) by (vm_compute; reflexivity). rewrite E, E0 in Q. exact Q.
Qed.
(** The wrong gateway of [RTAbortEx.misrouted] at the desk. *)
Theorem misrouted_mispaired : exists s, at_desk twice misrouted = Some s /\ At twice s /\ mispaired (k_t s) 3 0 /\ given_up (gw_seen (x_core (k_x s))) 1 = true /\ done_on (gw_seen (x_core (k_x s))) R 3 = true.
Proof.
  assert (H : match at_desk twice misrouted with Some s => existsb (fun e => match e with ERelay 3 0 => true | _ => false end) (k_t s) && negb (paired_in (k_t s) 3 0) && given_up (gw_seen (x_core (k_x s))) 1 && done_on (gw_seen (x_core (k_x s))) R 3 | None => false end = true) by (vm_compute; reflexivity).
  destruct (at_desk twice misrouted) as [s|] eqn:E; [|discriminate H]. rewrite !andb_true_iff, negb_true_iff in H. destruct H as [[[H1 H2] H3] H4]. exists s. split; [reflexivity|]. split; [exact (at_desk_at _ _ _ E)|]. split; [|auto]. split.
  - apply existsb_exists in H1 as (e & I & H1). destruct e as [| | | |[|[|[|[|]]]] [|]| |]; try discriminate H1. exact I.
  - intros I. unfold paired_in in H2. rewrite (proj2 (existsb_exists _ _)) in H2; [discriminate H2|]. exists (3, 0). split; [exact I|reflexivity].
Qed.
