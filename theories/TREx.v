(** * SD-TR-I: runs of RT, and what they show (TR06, TR07, TR08, TR09)

    Every run here is one of [RTEx]'s or is made from the acts of
    [RTAbortEx]; the plan says what is done, the systems compute the rest.

    On octets ([RTEx]'s runs, [Wire]):

    | run | history | exchanges |
    | [RTEx.right_way] | right | settled |
    | [RTEx.crossed] | wrong | settled |
    | [RTEx.doubled] | wrong | not settled: one response is never used |

    [octets_gap]: the first two put the same octets on every connection, so
    without the gateway's choices no judge can tell them apart, and the
    verdict on what is seen is Gap.

    With resets and a close ([RTAbortEx]'s acts, [Walk]):

    | run | history | exchanges |
    | the four that HCC-X v0.1 calls gaps for good ([old_gaps]) | right | settled |
    | [cancel_unsent] before the gateway gives the request up | right | not settled ([unsent_pending]) |
    | [RTAbortEx.misrouted]: an abort, then a wrong relay | wrong | not settled ([misrouted_wrong]) |
    | [half_wrong]: a wrong relay, its head read, then every stream reset | wrong | settled ([half_wrong_label]) |
    | [begun_wrong]: the same before the resets | wrong | not settled |

    So all four combinations occur ([four_labels]).

    [one_hidden_gap], [two_hidden_gap], [one_hidden_safe]: two exchanges,
    with the source of one or of both not shown, for a gateway that may use
    a response twice and for one that cannot. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  RefH2Watch RefH2Run RTSys RTObs RTGen RTProxy RTAbort RTAbortObs RTAbortEx RTSettled RTCutEx RTOver RTOverEx TRObs TRMach TRRun TRSettle TRSource.
From FvHttp Require RTEx RTRightEx.
Import ListNotations String.StringSyntax.
Local Abbreviation core_of s := (x_core (k_x s)).
Local Abbreviation up_of_ s := (g_up (y_g (x_core (k_x s)))).
Local Abbreviation twice := RTEx.twice.
Local Abbreviation post := RTRightEx.post.
Local Abbreviation one := RTRightEx.one.

(** ** The runs on octets *)
Definition sourcedb (y : core) : bool := forallb (fun i => match slot (y_g y) i with Some _ => true | None => false end) (said_streams y).
Lemma sourcedb_ok y : sourcedb y = true -> sourced y.
Proof. unfold sourcedb. rewrite forallb_forall. intros H i N S. specialize (H i (said_in _ _ N)). now rewrite S in H. Qed.
(** [RTEx.drive] with a look at each state on the way. *)
Fixpoint watched (fuel d : nat) (ds : list move) (t : list event) (y : core) : option (list event * core) :=
  match fuel with
  | 0 => None
  | S f => match RTEx.first_step (RTEx.flows d y) y with
           | Some (y', es) => if sourcedb y' then watched f d ds (t ++ es) y' else None
           | None => match ds with
                     | [] => Some (t, y)
                     | m :: ds => match step m y with Some (y', es) => if sourcedb y' then watched f d ds (t ++ es) y' else None | None => None end end end end.
Definition watch_run (jobs : list job) (fuel d : nat) (ds : list move) := match start jobs with Some y => if sourcedb y then watched fuel d ds [] y else None | None => None end.
Lemma watched_wire jobs d : forall fuel ds p t y t' y', Wire jobs p t y -> watched fuel d ds t y = Some (t', y') -> RTEx.drive fuel d ds t y = Some (t', y') /\ exists p', Wire jobs p' t' y'.
Proof.
  induction fuel as [|f IH]; intros ds p t y t' y' W E; cbn [watched RTEx.drive] in *; [discriminate|]. destruct (RTEx.first_step _ _) as [[z es]|] eqn:F.
  - destruct (sourcedb z) eqn:S; [|discriminate]. apply RTEx.first_step_ok in F as [m F]. exact (IH _ _ _ _ _ _ (Wi_step _ _ _ _ _ _ _ W F (sourcedb_ok _ S)) E).
  - destruct ds as [|m ds]; [injection E as <- <-; eauto|]. destruct (step m y) as [[z es]|] eqn:F'; [|discriminate]. destruct (sourcedb z) eqn:S; [|discriminate]. exact (IH _ _ _ _ _ _ (Wi_step _ _ _ _ _ _ _ W F' (sourcedb_ok _ S)) E).
Qed.
Theorem watch_wire jobs fuel d ds t y : watch_run jobs fuel d ds = Some (t, y) -> RTEx.go_on jobs fuel d ds = Some (t, y) /\ exists p, Wire jobs p t y.
Proof. unfold watch_run, RTEx.go_on. destruct (start jobs) as [z|] eqn:S; [|discriminate]. destruct (sourcedb z) eqn:Q; [|discriminate]. exact (watched_wire _ _ _ _ _ _ _ _ _ (Wi_start _ _ S (sourcedb_ok _ Q))). Qed.

(** An execution on octets, as a state in which nobody gave anything up. *)
Definition wexe := (list commit * (list event * core))%type.
Definition whole_desk (t : list event) (y : core) : desk := Desk t [] [] (RTAbort.Cut y [] [] false false []).
Definition w_desk (e : wexe) : desk := whole_desk (fst (snd e)) (snd (snd e)).
Definition WDom (jobs : list job) (e : wexe) : Prop := Wire jobs (fst e) (fst (snd e)) (snd (snd e)) /\ Single (fst (snd e)).
Definition wok (e : wexe) : Prop := OK (fst e).
Definition wst (e : wexe) : Prop := Settled (w_desk e).
(** What every connection carried, the state of each end of it, and every
    request sent on; not what the gateway did with the responses. *)
Definition octets_of_all (e : wexe) := let y := snd (snd e) in (y_c y, g_dn (y_g y), g_up (y_g y), y_o y, filter (fun e => negb (of_stream (fun _ => true) e)) (fst (snd e))).
Definition wlabels jobs ds := match watch_run jobs 200 65536 ds with Some (t, y) => if singleb t then Some (negb (wrongb (whole_desk t y)), settledb (whole_desk t y)) else None | None => None end.
Theorem wlabels_ok jobs ds a b : wlabels jobs ds = Some (a, b) -> exists p t y, RTEx.go_on jobs 200 65536 ds = Some (t, y) /\ WDom jobs (p, (t, y)) /\ (wok (p, (t, y)) <-> a = true) /\ (wst (p, (t, y)) <-> b = true).
Proof.
  unfold wlabels. destruct (watch_run _ _ _ _) as [[t y]|] eqn:E; [|discriminate]. destruct (singleb t) eqn:Q; [|discriminate]. intros [= <- <-]. apply watch_wire in E as (E & p & W). exists p, t, y.
  split; [exact E|]. split; [split; [exact W|exact (singleb_ok _ Q)]|]. split.
  - pose proof (wire_exactly _ _ _ _ W) as X. rewrite (misdelivered_iff _ _ _ (exec_reach _ _ _ (wire_exec _ _ _ _ W))) in X. pose proof (wrongb_ok (whole_desk t y)) as V. unfold Wrong in V. cbn [whole_desk k_t k_x x_core] in V.
    unfold wok. cbn [fst]. rewrite negb_true_iff. destruct (ok_dec p) as [K|N], (wrongb (whole_desk t y)); split; intros Z; try reflexivity; try discriminate; try assumption; exfalso; [apply (proj2 X); [now apply V|exact K]|apply N; exact Z|apply X in N; apply V in N; discriminate N].
  - unfold wst, w_desk. cbn [fst snd]. symmetry. apply settledb_ok.
Qed.
Definition right_ds := RTEx.both ++ [GRelay 1 0; GRelay 3 1].
Definition crossed_ds := RTEx.both ++ [GRelay 1 1; GRelay 3 0].
Definition doubled_ds := RTEx.both ++ [GRelay 1 0; GRelay 3 0].
Theorem octet_labels : wlabels twice right_ds = Some (true, true) /\ wlabels twice crossed_ds = Some (false, true) /\ wlabels twice doubled_ds = Some (false, false).
Proof. split; [|split]; match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end. Qed.
Definition no_choice (t : list event) := filter (fun e => negb (of_stream (fun _ => true) e)) t.
Definition carried (r : option (list event * core)) := match r with Some (t, y) => Some (y_c y, g_dn (y_g y), g_up (y_g y), y_o y, no_choice t) | None => None end.
Lemma same_carried : carried (RTEx.go_on twice 200 65536 right_ds) = carried (RTEx.go_on twice 200 65536 crossed_ds).
Proof. vm_compute. reflexivity. Qed.
Theorem octets_pair : exists e f, WDom twice e /\ WDom twice f /\ RTEx.go_on twice 200 65536 right_ds = Some (snd e) /\ RTEx.go_on twice 200 65536 crossed_ds = Some (snd f) /\ octets_of_all e = octets_of_all f /\ wok e /\ wst e /\ ~ wok f /\ wst f.
Proof.
  destruct octet_labels as (A & B & _). destruct (wlabels_ok _ _ _ _ A) as (p & t & y & E & D & K & S). destruct (wlabels_ok _ _ _ _ B) as (p' & t' & y' & E' & D' & K' & S').
  exists (p, (t, y)), (p', (t', y')). pose proof same_carried as Q. rewrite E, E' in Q. cbn [carried] in Q. injection Q as Q1 Q2 Q3 Q4 Q5. split; [exact D|]. split; [exact D'|]. split; [exact E|]. split; [exact E'|].
  split; [unfold octets_of_all; cbn [fst snd]; unfold no_choice in Q5; congruence|]. split; [now apply K|]. split; [now apply S|]. split; [intros Z; apply K' in Z; discriminate Z|now apply S'].
Qed.
Theorem octets_gap : exists e, WDom twice e /\ RTEx.go_on twice 200 65536 right_ds = Some (snd e) /\ Gap (WDom twice) wok wst octets_of_all (octets_of_all e) /\
  ~ exists J, forall e, WDom twice e -> (J (octets_of_all e) <-> wok e).
Proof.
  destruct octets_pair as (e & f & D & D' & E & _ & Q & K & S & N & _). exists e. split; [exact D|]. split; [exact E|]. split; [exact (blind_pair _ _ _ _ e f D D' Q K S N)|exact (blind_no_judge _ _ _ e f D D' Q K N)].
Qed.
(** A response used for two exchanges is found wrong as well. *)
Theorem doubled_wrong : exists e, WDom twice e /\ RTEx.go_on twice 200 65536 doubled_ds = Some (snd e) /\ ~ wok e.
Proof. destruct octet_labels as (_ & _ & A). destruct (wlabels_ok _ _ _ _ A) as (p & t & y & E & D & K & _). exists (p, (t, y)). split; [exact D|]. split; [exact E|]. intros Z. apply K in Z. discriminate Z. Qed.

(** ** Runs with resets and a close *)
Definition two_up := ask 1 ++ ask 3 ++ forward 1 ++ [Flow] ++ forward 3 ++ [Flow].
Definition relay i n := Do (AStep (GRelay i n)).
Definition all_told := answers 1 ++ answers 3 ++ hears ++ hears.
Definition right_two := two_up ++ [relay 1 0; relay 3 1] ++ all_told.
Definition crossed_two := two_up ++ [relay 1 1; relay 3 0] ++ all_told.
Definition doubled_two := two_up ++ [relay 1 0; relay 3 0] ++ all_told.
Definition heads := [Do (AAnswer 1 whole_of); Do (AAnswer 3 whole_of); Do AHearC; Do AHearC].
Definition all_reset := [Do (ACancel 1); Do (ACancel 3); Do AHearG; Do AHearG].
Definition half_right := two_up ++ [relay 1 0; relay 3 1] ++ heads ++ all_reset.
Definition begun_wrong := two_up ++ [relay 3 0; relay 1 1] ++ heads.
Definition half_wrong := begun_wrong ++ all_reset.
Theorem old_gaps : labels post cancel_half [] = Some (true, true) /\ labels one cancel_reading [] = Some (true, true) /\ labels one cancel_unsent [1] = Some (true, true) /\ labels one closed_untaken [] = Some (true, true).
Proof. split; [|split; [|split]]; match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end. Qed.
Theorem unsent_pending : labels one cancel_unsent [] = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
Theorem misrouted_wrong : labels twice misrouted [] = Some (false, false).
Proof. vm_compute. reflexivity. Qed.
Theorem half_wrong_label : labels twice half_right [] = Some (true, true) /\ labels twice half_wrong [] = Some (false, true) /\ labels twice begun_wrong [] = Some (false, false).
Proof. split; [|split]; match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end. Qed.
Theorem four_labels : (exists jobs ps ls s, ends jobs ps ls s true true) /\ (exists jobs ps ls s, ends jobs ps ls s true false) /\ (exists jobs ps ls s, ends jobs ps ls s false true) /\ exists jobs ps ls s, ends jobs ps ls s false false.
Proof.
  destruct half_wrong_label as (A & B & C). split; [exists twice, half_right, []; exact (labels_ok _ _ _ _ _ A)|]. split; [exists one, cancel_unsent, []; exact (labels_ok _ _ _ _ _ unsent_pending)|].
  split; [exists twice, half_wrong, []; exact (labels_ok _ _ _ _ _ B)|exists twice, begun_wrong, []; exact (labels_ok _ _ _ _ _ C)].
Qed.
(** Safe by what the client and the gateway know, for each of the four. *)
Theorem near_end jobs ps ls : labels jobs ps ls = Some (true, true) -> exists p s, end_of jobs ps ls = Some s /\ Dom jobs (p, s) /\ Safe (Dom jobs) ok st near_exe (near_exe (p, s)).
Proof. intros H. destruct (labels_ok _ _ _ _ _ H) as (s & E & p & D & K & S). exists p, s. split; [exact E|]. split; [exact D|]. apply (near_safe _ _ D). split; [now apply K|now apply S]. Qed.
Theorem near_wrong_end jobs ps ls b : labels jobs ps ls = Some (false, b) -> exists p s, end_of jobs ps ls = Some s /\ Dom jobs (p, s) /\ Viol (Dom jobs) ok near_exe (near_exe (p, s)).
Proof. intros H. destruct (labels_ok _ _ _ _ _ H) as (s & E & p & D & K & S). exists p, s. split; [exact E|]. split; [exact D|]. apply (near_safe _ _ D). intros Z. apply K in Z. discriminate Z. Qed.

(** *** [Over] can be lost, [Settled] looks further *)
Definition way_off := [Do (AAsk 1 whole_of); Do (ACancel 1)].
Theorem over_lost : exists s s', at_desk post way_off = Some s /\ Over s /\ ~ Settled s /\ Deeds post s s' /\ ~ Over s'.
Proof.
  assert (H : match at_desk post way_off with Some s => match deed post (Act AHearG) s with Some s' => overb s && negb (settledb s) && negb (overb s') | None => false end | None => false end = true) by (vm_compute; reflexivity).
  destruct (at_desk post way_off) as [s|]; [|discriminate H]. destruct (deed post (Act AHearG) s) as [s'|] eqn:D; [|discriminate H]. rewrite !andb_true_iff, !negb_true_iff in H. destruct H as [[H1 H2] H3].
  exists s, s'. split; [reflexivity|]. split; [exact (overb_ok _ H1)|]. split; [intros Z; apply settledb_ok in Z; congruence|]. split; [exact (De_more _ _ _ _ _ (De_here _ _) D)|]. intros Z. apply overb_all in Z. congruence.
Qed.

(** ** Sources not shown *)
Lemma some_same {A} (a b : A) : Some a = Some b -> a = b.
Proof. congruence. Qed.
Definition usedb (s : desk) : bool := apart (uses (k_t s)).
Definition view_of (h : nat -> bool) jobs ps := option_map (hidden h) (end_of jobs ps []).
Lemma view_end h jobs ps s : end_of jobs ps [] = Some s -> view_of h jobs ps = Some (hidden h s).
Proof. unfold view_of. intros ->. reflexivity. Qed.
Definition both_ := fun i : nat => (i =? 1) || (i =? 3).
Lemma run_of jobs ps a b : labels jobs ps [] = Some (a, b) -> exists p s, end_of jobs ps [] = Some s /\ Dom jobs (p, s) /\ (ok (p, s) <-> a = true) /\ (st (p, s) <-> b = true).
Proof. intros H. destruct (labels_ok _ _ _ _ _ H) as (s & E & p & R). eauto. Qed.
Lemma two_labels : labels twice right_two [] = Some (true, true) /\ labels twice crossed_two [] = Some (false, true) /\ labels twice doubled_two [] = Some (false, false).
Proof. split; [|split]; match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end. Qed.
Lemma same_view_one : view_of (only 3) twice right_two = view_of (only 3) twice doubled_two.
Proof. vm_compute. reflexivity. Qed.
Lemma same_view_two : view_of both_ twice right_two = view_of both_ twice crossed_two.
Proof. vm_compute. reflexivity. Qed.
(** One source missing, any gateway: a gap. *)
Theorem one_hidden_gap : exists e, Dom twice e /\ end_of twice right_two [] = Some (snd e) /\ Gap (Dom twice) ok st (Hidden (only 3)) (Hidden (only 3) e).
Proof.
  destruct two_labels as (A & _ & B). destruct (run_of _ _ _ _ A) as (p & s & E & D & K & S). destruct (run_of _ _ _ _ B) as (p' & s' & E' & D' & K' & _). exists (p, s). split; [exact D|]. split; [exact E|].
  apply (blind_pair _ _ _ _ (p, s) (p', s') D D'); [|now apply K|now apply S|intros Z; apply K' in Z; discriminate Z].
  exact (some_same _ _ (eq_trans (eq_sym (view_end _ _ _ _ E)) (eq_trans same_view_one (view_end _ _ _ _ E')))).
Qed.
Lemma once_of jobs p s : Dom jobs (p, s) -> usedb s = true -> ODom jobs (p, s).
Proof. intros [W S] U. split; [|exact S]. apply once_iff. split; [exact W|]. exact (apart_ok _ U). Qed.
Lemma both_once : match end_of twice right_two [], end_of twice crossed_two [] with Some s, Some s' => usedb s && usedb s' | _, _ => false end = true.
Proof. vm_compute. reflexivity. Qed.
(** The gateway that exchanges the answers uses each once. *)
Theorem crossed_once : exists e, ODom twice e /\ end_of twice crossed_two [] = Some (snd e) /\ ~ ok e.
Proof.
  destruct two_labels as (_ & B & _). destruct (run_of _ _ _ _ B) as (p' & s' & E' & D' & K' & _). exists (p', s'). pose proof both_once as U. rewrite E' in U. destruct (end_of twice right_two []); [|discriminate U]. apply andb_true_iff in U as [_ U].
  split; [exact (once_of _ _ _ D' U)|]. split; [exact E'|]. intros Z. apply K' in Z. discriminate Z.
Qed.
(** Two missing, each response used once: still a gap. *)
Theorem two_hidden_gap : exists e, ODom twice e /\ end_of twice right_two [] = Some (snd e) /\ Gap (ODom twice) ok st (Hidden both_) (Hidden both_ e).
Proof.
  destruct two_labels as (A & B & _). destruct (run_of _ _ _ _ A) as (p & s & E & D & K & S). destruct (run_of _ _ _ _ B) as (p' & s' & E' & D' & K' & _). exists (p, s). pose proof both_once as U. rewrite E, E' in U. apply andb_true_iff in U as [U U'].
  split; [exact (once_of _ _ _ D U)|]. split; [exact E|]. apply (blind_pair _ _ _ _ (p, s) (p', s') (once_of _ _ _ D U) (once_of _ _ _ D' U')); [|now apply K|now apply S|intros Z; apply K' in Z; discriminate Z].
  exact (some_same _ _ (eq_trans (eq_sym (view_end _ _ _ _ E)) (eq_trans same_view_two (view_end _ _ _ _ E')))).
Qed.
(** One missing, each response used once: safe, in every execution of any
    schedule that looks like this. *)
Definition row_ready (s : desk) : bool :=
  match fwd_pairs (k_t s) with [(1, 0); (3, 1)] => true | _ => false end && existsb (fun e => match e with ERelay 1 0 => true | _ => false end) (k_t s) &&
  negb (nilb (g_said (core_of s) 3)) && match k_u s with [] => true | _ => false end.
Lemma right_ready : match end_of twice right_two [] with Some s => row_ready s | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Theorem one_hidden_safe : exists e, ODom twice e /\ end_of twice right_two [] = Some (snd e) /\ Safe (ODom twice) ok st (Hidden (only 3)) (Hidden (only 3) e).
Proof.
  destruct two_labels as (A & _ & _). destruct (run_of _ _ _ _ A) as (p & s & E & D & K & S). exists (p, s). pose proof both_once as U. rewrite E in U. destruct (end_of twice crossed_two []); [|discriminate U]. apply andb_true_iff in U as [U _].
  split; [exact (once_of _ _ _ D U)|]. split; [exact E|]. pose proof right_ready as R. rewrite E in R. unfold row_ready in R. rewrite !andb_true_iff in R. destruct R as [[[R1 R2] R3] R4].
  assert (P : fwd_pairs (k_t s) = [(1, 0); (3, 1)]).
  { destruct (fwd_pairs (k_t s)) as [|[[|[|a]] [|b]] [|[[|[|[|[|c1]]]] [|[|d1]]] [|? ?]]]; try discriminate R1. reflexivity. }
  apply (last_row_safe twice (p, s) 3 1 (once_of _ _ _ D U)); [now apply K|now apply S|cbn [snd]; rewrite P; right; now left| |now apply nilb_no|cbn [snd]; destruct (k_u s); [intros []|discriminate R4]].
  intros i n I N. cbn [snd] in *. rewrite P in I. destruct I as [I|[I|[]]]; injection I as <- <-; [|now destruct N]. apply existsb_exists in R2 as (e & I & Q). destruct e as [| | | |[|[|a]] [|b]| |]; try discriminate Q. exact I.
Qed.
