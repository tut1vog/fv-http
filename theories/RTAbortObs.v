(** * RT-III-A: what is observed of an execution with aborts, and that it is no conflict

    [observed_cut] is [RTObs.observed_as] with what the ends say of a
    stream given up and of the closed connection:

    - a side of an exchange that is not over is [Aborted] at an end that
      has written or read the RST_STREAM of its stream ([given_up]);
    - on the closed HTTP/1.1 connection, a request without a response is
      [Aborted] at the gateway once it has read the end; a message that
      its writer had decided on and not written out is [Aborted] at the
      writer;
    - an answer that the gateway gives because of the close is its own
      ([Local]);
    - a response read upstream for a stream that was reset before its
      answer was all written is [Abandoned].

    Messages, instances and forwarding pairs are those of [observed_as]:
    no record is left out, and none is changed.

    [abort_consistent]: at every moment of every execution of a right
    gateway the observation is well formed and has no conflict.  So no
    lawful abort is taken for a violation.  What it may be is a gap; three
    sufficient causes are at the end of this file, the runs are in
    [RTAbortEx]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Spec Response HFUri HFH2Frames HFH2AuditSession HFSeq HFClientConn HFServerConn HFConn RefH2Watch RefH2Run XOne XOneView XOneH1B XOneH2 XTwo XTwoHF RTSys RTObs RTGen RTConv RTProxy RTWay RTHops RTRight RTAbort.
From FvHttp Require HFH2State HFH2Message RefH2 RefH2Duo RefH2Safe RefH2App RefBridge XRun.
Import ListNotations String.StringSyntax.
Local Abbreviation content_of := RefH2Safe.content_of.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation length := List.length.
Local Abbreviation answer_of := RTAbort.answer_of.

(** ** The observation *)
Definition ending (f : nat -> bool) (i : nat) (s : st) := match s with Going => if f i then Aborted else Going | s => s end.
Definition closing (f : nat -> bool) (l : list (nat * st)) := map (fun p => (fst p, ending f (fst p) (snd p))) l.
(** The last of [n] messages was cut short. *)
Definition short (b : bool) (n : nat) (l : list (nat * st)) := map (fun p => (fst p, if b && (S (fst p) =? n) then Aborted else snd p)) l.
Definition some_left (w : bytes) := match w with [] => false | _ => true end.
Definition hopA_cut (y : core) : @obs view1 :=
  let o := hopA y in let c := given_up (cl_seen y) in let g := given_up (gw_seen y) in
  Obs (rqs o) (rsp o) (closing c (cq o)) (closing c (cr o)) (closing g (sq o)) (closing g (sr o)) (pc o) (ps o).
Definition hopB_cut (t : list event) (x : cut) : hobs :=
  let o := hopB t (x_core x) in let k := g_up (y_g (x_core x)) in let s := y_o (x_core x) in
  HObs (hq o) (hr o) (hcomp o) (short (x_end x && some_left (c_left k)) (length (c_sent k)) (hcq o)) (closing (fun _ => x_end x) (hcr o)) (hsq o)
       (short (x_shut x && some_left (s_left s)) (length (s_said s)) (hsr o)) (hpc o) (hps o) (x_end x).
Definition source_cut (t : list event) (x : cut) (i : nat) : option src :=
  match src_of t (x_core x) i with Some s => Some s | None => option_map (fun _ => Local) (failed x i) end.
Definition provenance_cut (t : list event) (x : cut) : list (iid * src) :=
  flat_map (fun w => match wi w with (i, 0) => match source_cut t x i with Some s => [((i, 0), s)] | None => [] end | _ => [] end) (swrites (gw_srv (x_core x))).
(** Stream i was reset, and the gateway's answer was not all written. *)
Definition cut_off (y : core) (i : nat) : bool := given_up (gw_seen y) i && negb (done_on (gw_seen y) HFH2State.Remote i).
(** The streams for which the n-th response read was meant when they were
    reset: its answer was settled but not all written ([ERelay]), or the
    response was dropped before that ([NDrop]). *)
Definition unsent (t : list event) (u : list note) (y : core) : list (nat * nat) :=
  filter (fun p => cut_off y (fst p)) (flat_map (fun e => match e with ERelay i n => [(i, n)] | _ => [] end) t ++ flat_map (fun e => match e with NDrop i n => [(i, n)] | _ => [] end) u).
Definition fates_cut (t : list event) (u : list note) (x : cut) : list (iid * disp) :=
  fates t (x_core x) ++ flat_map (fun p => match origin_of t (x_core x) (snd p) with Some b => [(b, Abandoned)] | None => [] end) (unsent t u (x_core x)).
Definition observed_cut (t : list event) (u : list note) (x : cut) : two (@obs view1) hobs :=
  let o := observed_as t (x_core x) in
  Two (hopA_cut (x_core x)) (hopB_cut t x) (fq o) (fqc o) (fo o) (provenance_cut t x) (all_in (provenance_cut t x) (swrites (gw_srv (x_core x)))) (fx o) (fates_cut t u x).

(** ** A right gateway *)
Record CorrectAbort (t : list event) (u : list note) (x : cut) : Prop := {
  (** Its choices are right in [RTProxy]'s sense. *)
  ca_choices : CorrectProxy t (x_core x);
  (** What it answers because of the close is a refusal. *)
  ca_refuses : forall i a, failed x i = Some a -> refusal a;
  (** It gives such an answer only if no response came for the request. *)
  ca_waits : forall i n, In (NFail i) u -> In (i, n) (fwd_pairs t) -> length (c_got (g_up (y_g (x_core x)))) <= n;
  (** It drops a response only for a stream that is reset in the state
      observed, and the one that was read for it.  This does not say that
      the stream was reset already when the response was dropped. *)
  ca_drops : forall i n, In (NDrop i n) u -> In (i, n) (fwd_pairs t) /\ given_up (gw_seen (x_core x)) i = true }.

(** ** The statuses say more; nothing else changes *)
Lemma lookup_map (g : nat -> st -> st) l k : lookup (map (fun p => (fst p, g (fst p) (snd p))) l) k = option_map (g k) (lookup l k).
Proof. unfold lookup. induction l as [|[j s] l IH]; [reflexivity|]. cbn [map find fst snd]. destruct (Nat.eqb_spec j k) as [->|]; [reflexivity|exact IH]. Qed.
Lemma lookup_closing f l k : lookup (closing f l) k = option_map (ending f k) (lookup l k).
Proof. exact (lookup_map (ending f) l k). Qed.
Lemma lookup_short b n l k : lookup (short b n l) k = option_map (fun s => if b && (S k =? n) then Aborted else s) (lookup l k).
Proof. exact (lookup_map (fun j s => if b && (S j =? n) then Aborted else s) l k). Qed.
Lemma keys_closing f l : map fst (closing f l) = map fst l.
Proof. unfold closing. rewrite map_map. reflexivity. Qed.
Lemma keys_short b n l : map fst (short b n l) = map fst l.
Proof. unfold short. rewrite map_map. reflexivity. Qed.
Lemma closing_ends f g wl rl : EndConflict (closing f wl) (closing g rl) -> EndConflict wl rl.
Proof.
  intros (k & s & R & W & N). rewrite lookup_closing in R, W. exists k. destruct (lookup rl k) as [r'|]; [|discriminate R]. destruct (lookup wl k) as [w'|]; [|discriminate W]. cbn in R, W. exists w'.
  split; [destruct r'; cbn in R; [destruct (g k); discriminate R|reflexivity|discriminate R]|]. split; [reflexivity|]. intros ->. now injection W as <-.
Qed.
Section Statuses.
Context {V : Type} (ok : V -> V -> Prop) (final : V -> bool) (o o' : @obs V).
Hypothesis Q : rqs o' = rqs o.
Hypothesis R : rsp o' = rsp o.
Lemma statuses_wf : map fst (cq o') = map fst (cq o) -> map fst (cr o') = map fst (cr o) -> map fst (sq o') = map fst (sq o) -> map fst (sr o') = map fst (sr o) -> WF o -> WF o'.
Proof. unfold WF, StWF. rewrite Q, R. intros -> -> -> ->. exact (fun H => H). Qed.
Lemma statuses_conflict : (EndConflict (cq o') (sq o') -> EndConflict (cq o) (sq o)) -> (EndConflict (sr o') (cr o') -> EndConflict (sr o) (cr o)) -> Conflict ok final o' -> Conflict ok final o.
Proof. unfold Conflict, XOne.Orphan, ExtraFinal. rewrite Q, R. intros H1 H2 [H|[H|[H|[H|[H|H]]]]]; auto 8. Qed.
End Statuses.

(** ** On the closed connection *)
Section Closed.
Variables (jobs : list job) (t : list event) (y : core).
Hypothesis X : Reach jobs t y.
Local Abbreviation k := (g_up (y_g y)).
Local Abbreviation s := (y_o y).
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let P := proj2 (exec_facts _ _ _ X).
Let L := same_places _ _ _ X.
Lemma level_same (a b : list (nat * RTSys.span)) m n : (exists z, b = a ++ z) -> map fst a = seq 0 m -> map fst b = seq 0 n -> n <= m -> a = b.
Proof. intros [z ->] E1 E2 I. apply (f_equal (@length _)) in E1, E2. rewrite length_map, length_seq in E1, E2. rewrite length_app in E2. destruct z; [now rewrite app_nil_r|]. cbn in E2. lia. Qed.
(** A message that its reader has consumed was all written. *)
Lemma took_out : length (c_sent k) <= length (s_log s) -> c_left k = [].
Proof.
  intros I. destruct (fa_fwds _ _ F) as [F1 F2]. destruct (fa_takes _ _ F) as [T1 T2]. rewrite (level_same _ _ _ _ (lv_q _ _ L) T1 F1 I) in T2. pose proof (chain_same _ _ _ _ F2 T2) as Lq.
  destruct (conn_ends _ _ _ _ (reach_h1 _ _ _ X)) as (_ & _ & [u Bu] & _). apply (f_equal (@length _)) in Bu. unfold said_up in Lq. rewrite length_app in Lq, Bu. destruct (c_left k); [reflexivity|cbn in Lq; lia].
Qed.
Lemma got_out : length (s_said s) <= length (c_got k) -> s_left s = [].
Proof.
  intros I. destruct (fa_saids _ _ F) as [S1 S2]. destruct (fa_gots _ _ F) as [G1 G2]. rewrite (level_same _ _ _ _ (lv_r _ _ L) G1 S1 I) in G2. pose proof (chain_same _ _ _ _ S2 G2) as Lr.
  destruct (conn_ends _ _ _ _ (reach_h1 _ _ _ X)) as (_ & _ & _ & [v Bv]). apply (f_equal (@length _)) in Bv. unfold said_o in Lr. rewrite length_app in Lr, Bv. destruct (s_left s); [reflexivity|cbn in Lr; lia].
Qed.
End Closed.
Section HopB.
Variables (jobs : list job) (t : list event) (x : cut).
Hypothesis X : Reach jobs t (x_core x).
Hypothesis A : Asked jobs (x_core x).
Lemma cut_q_ends : ~ EndConflict (hcq (hopB_cut t x)) (hsq (hopB_cut t x)).
Proof.
  intros (j & s & R & W & N). change (lookup (sq (xone (hopB t (x_core x)))) j = Some Ended) in R. rewrite (b_sq _ _ _ X) in R. destruct (Nat.ltb_spec j (length (s_log (y_o (x_core x))))) as [I|]; [|discriminate R]. destruct (log_le _ _ _ X) as (B1 & _ & _).
  cbn [hopB_cut hcq] in W. rewrite lookup_short in W. change (hcq (hopB t (x_core x))) with (cq (xone (hopB t (x_core x)))) in W. rewrite (b_cq _ _ _) in W. rewrite (proj2 (Nat.ltb_lt _ _)) in W by lia. cbn [option_map] in W. injection W as <-.
  match type of N with (if ?b then _ else _) <> _ => destruct b eqn:E end; [|now apply N]. rewrite !andb_true_iff in E. destruct E as [[_ E1] E2]. apply (proj1 (Nat.eqb_eq (S j) _)) in E2. rewrite (took_out _ _ _ X) in E1 by lia. discriminate E1.
Qed.
Lemma cut_r_ends : ~ EndConflict (hsr (hopB_cut t x)) (hcr (hopB_cut t x)).
Proof.
  intros (j & s & R & W & N). cbn [hopB_cut hcr hsr] in R, W. rewrite lookup_closing in R. rewrite lookup_short in W. change (hcr (hopB t (x_core x))) with (cr (xone (hopB t (x_core x)))) in R. change (hsr (hopB t (x_core x))) with (sr (xone (hopB t (x_core x)))) in W.
  rewrite b_cr in R. destruct (_ <? _); [|discriminate R]. destruct (XOneH13.has_final _) eqn:Fn; [|cbn in R; destruct (x_end x); discriminate R]. apply (got_final _ _ _ X A) in Fn. destruct (log_le _ _ _ X) as (B1 & B2 & B3).
  rewrite (b_sr _ _ _ X A) in W. rewrite (proj2 (Nat.ltb_lt _ _)) in W by lia. cbn [option_map] in W. injection W as <-.
  match type of N with (if ?b then _ else _) <> _ => destruct b eqn:E end; [|now apply N]. rewrite !andb_true_iff in E. destruct E as [[_ E1] E2]. apply (proj1 (Nat.eqb_eq (S j) _)) in E2. rewrite (got_out _ _ _ X) in E1 by lia. discriminate E1.
Qed.
Theorem cut_b_wf : HWF (hopB_cut t x).
Proof.
  destruct (hop_b_wf _ _ _ X) as (W & Bq & Br). split; [|split; [exact Bq|exact Br]]. refine (statuses_wf (xone (hopB t (x_core x))) (xone (hopB_cut t x)) eq_refl eq_refl _ _ _ _ W); cbn [xone hopB_cut cq cr sq sr hcq hcr hsq hsr]; first [apply keys_short|apply keys_closing|reflexivity].
Qed.
Lemma cut_b_conflict0 o : (hq o = hq (hopB_cut t x)) -> hcq o = hcq (hopB_cut t x) -> hsq o = hsq (hopB_cut t x) -> hsr o = hsr (hopB_cut t x) -> hcr o = hcr (hopB_cut t x) ->
  HConflict0 o -> forall o0, hq o0 = hq o -> hr o0 = hr o -> hcomp o0 = hcomp o -> HConflict0 o0.
Proof.
  intros E1 E2 E3 E4 E5 H o0 Q1 Q2 Q3. unfold HConflict0 in *. rewrite Q1, Q2, Q3. destruct H as [H|H]; [left|right; exact H].
  refine (statuses_conflict hok hfinal (xone o0) (xone o) _ _ _ _ H); cbn [xone rqs rsp cq cr sq sr]; rewrite ?Q1, ?Q2; try reflexivity; [rewrite E2, E3; intros Z; destruct (cut_q_ends Z)|rewrite E4, E5; intros Z; destruct (cut_r_ends Z)].
Qed.
Theorem cut_b_consistent : ~ HConflict (hopB_cut t x).
Proof.
  intros [H S]. apply (hop_b_consistent _ _ _ X A). split.
  - refine (cut_b_conflict0 (hopB_cut t x) eq_refl eq_refl eq_refl eq_refl eq_refl H (hopB t (x_core x)) eq_refl eq_refl eq_refl).
  - intros k R. refine (cut_b_conflict0 (strip (hopB_cut t x)) eq_refl eq_refl eq_refl eq_refl eq_refl (S k R) (strip (hopB t (x_core x))) eq_refl eq_refl eq_refl).
Qed.
End HopB.

(** ** Hop A and the forwarding records *)
Lemma refusal_final a : refusal a -> XRun.interim_fs (fst a) = false.
Proof.
  intros (m & st & [L1 L2] & ->). change (fst (own_of m st)) with (fst (own_of [] st)).
  assert (T : forallb (fun st => negb (XRun.interim_fs (fst (own_of [] st)))) (seq 400 200) = true) by (vm_compute; reflexivity). rewrite forallb_forall in T. specialize (T st ltac:(apply in_seq; lia)). now apply negb_true_iff in T.
Qed.
Section Cut.
Variables (jobs : list job) (t : list event) (u : list note) (x : cut).
Hypothesis R : Run jobs t u x.
Hypothesis C : CorrectAbort t u x.
Local Abbreviation y := (x_core x).
Let H : Held jobs t x := run_held _ _ _ _ R.
Let X : Reach jobs t y := hd_reach _ _ _ H.
Lemma run_asked : Asked jobs y.
Proof.
  intros i fs b W. destruct (read_full _ _ _ _ H (whole_ended _ _ _ W)) as (j & I & J & Fu & _). exists j. split; [exact I|]. split; [exact J|].
  unfold whole in W. change (asked (y_g y) i) with (g_read y i) in W. rewrite (RefH2Duo.full_ended _ _ _ Fu) in W. destruct (full_heads _ _ _ Fu) as [E1 E2]. rewrite E1, E2 in W. injection W as <- <-. auto.
Qed.
(** The gateway's answers are final responses. *)
Lemma answer_final i fs b : answer_of x i = Some (fs, b) -> XRun.interim_fs fs = false.
Proof.
  unfold RTAbort.answer_of. destruct (slot (y_g y) i) as [[i' a]|] eqn:S; [intros [= ->]|intros E; exact (refusal_final _ (ca_refuses _ _ _ C _ _ E))].
  destruct (settled_fit jobs t y i fs b X (ca_choices _ _ _ C)) as (fs0 & b0 & W & Ft); [unfold settled; now rewrite S|]. destruct (run_asked _ _ _ W) as (j & _ & J & -> & _). destruct (RefH2Duo.job_facts _ J) as (m & M & _ & Nc & _). exact (fit_final _ _ _ (Ft _ M Nc)).
Qed.
Lemma g_said_as i : project i (half HFH2State.Remote (gw_seen y)) = g_said y i.
Proof. unfold gw_seen. now rewrite turned_half. Qed.
Lemma g_read_as i : project i (half HFH2State.Local (gw_seen y)) = g_read y i.
Proof. unfold gw_seen. now rewrite mirror_half. Qed.
(** What the two ends have whole agrees, whatever was cut off. *)
Theorem run_ends : Ends jobs (answer_of x) y.
Proof.
  assert (Qr : forall i, RefH2Duo.ended (g_said y i) = true -> RefH2Duo.ended (g_read y i) = true /\ exists fs b, answer_of x i = Some (fs, b) /\ RefH2Duo.full fs b (g_said y i) /\ XRun.interim_fs fs = false).
  { intros i E. destruct (hd_answer _ _ _ H i) as [N|(fs & b & A & D & S)]; [rewrite N in E; discriminate E|]. split; [exact D|]. exists fs, b. split; [exact A|]. split; [exact (RefH2Duo.script_ended _ _ _ S E)|exact (answer_final _ _ _ A)]. }
  constructor; unfold done_on; intros i; rewrite ?g_said_as, ?g_read_as.
  - intros E. change (project i (half HFH2State.Local (cl_seen y))) with (c_said y i) in *. destruct (hd_job _ _ _ H i) as [N|(j & I & _ & S)]; [rewrite N in E; discriminate E|]. exists j. split; [exact I|exact (RefH2Duo.script_ended _ _ _ S E)].
  - intros E. destruct (read_full _ _ _ _ H E) as (j & I & _ & Fu & S). change (project i (half HFH2State.Local (cl_seen y))) with (c_said y i). rewrite S. eauto.
  - exact (Qr i).
  - intros E. change (project i (half HFH2State.Local (cl_seen y))) with (c_said y i). change (project i (half HFH2State.Remote (cl_seen y))) with (c_read y i) in *. destruct (hd_answers _ _ _ H i) as [_ (z & Z)].
    assert (Es : RefH2Duo.ended (g_said y i) = true) by (rewrite Z, RefH2Duo.ended_app, E; reflexivity). split; [exact Es|]. destruct (Qr i Es) as (D & fs & b & A & Fu & Nt). destruct (read_full _ _ _ _ H D) as (_ & _ & _ & _ & S). split; [now rewrite S|].
    exists fs, b. split; [exact A|]. split; [|exact Nt]. destruct (hd_answer _ _ _ H i) as [N|(fs' & b' & A' & _ & Sc)]; [rewrite N in Es; discriminate Es|]. rewrite A in A'. injection A' as <- <-. rewrite Z in Sc. exact (RefH2Duo.script_ended _ _ _ (RefH2Duo.script_prefix _ _ _ _ Sc) E).
Qed.
Lemma cut_relayed i b : In (i, Relayed b) (provenance_cut t x) -> In (i, Relayed b) (provenance t y).
Proof.
  unfold provenance_cut, provenance. intros I. apply in_flat_map in I as (v & I & J). apply in_flat_map. exists v. split; [exact I|]. destruct (wi v) as [k [|o]]; [|destruct J]. unfold source_cut in J. destruct (src_of t y k) as [s|]; [exact J|]. destruct (failed x k); [|destruct J]. destruct J as [J|[]]. discriminate J.
Qed.

(** ** The first theorem of RT-III *)
Theorem cut_wf : TWF J21 (observed_cut t u x).
Proof.
  destruct (agreed_wf _ _ _ X (ca_choices _ _ _ C) _ run_ends) as (Wa & _ & _ & Nq). split; [|split; [exact (cut_b_wf _ _ _ X)|split; [exact (sources_nodup y (source_cut t x))|exact Nq]]].
  refine (statuses_wf (hopA y) (hopA_cut y) eq_refl eq_refl _ _ _ _ Wa); apply keys_closing.
Qed.
Theorem cut_no_conflict : ~ TConflict J21 (observed_cut t u x).
Proof.
  assert (Tab : forall i a, slot (y_g y) i = Some (i, a) -> answer_of x i = Some a) by (intros i a S; unfold RTAbort.answer_of; now rewrite S).
  intros Z. apply (agreed_no_conflict _ _ _ X (ca_choices _ _ _ C) run_asked _ Tab run_ends). unfold TConflict in *. destruct Z as [[Z|Z]|[Z|[Z|[Z|[Z|[Z|[Z|Z]]]]]]].
  - left. left. refine (statuses_conflict vok1 final1 (hopA y) (hopA_cut y) eq_refl eq_refl _ _ Z); apply closing_ends.
  - destruct (cut_b_consistent _ _ _ X run_asked Z).
  - right. left. exact Z.
  - right. right. left. destruct Z as (v & b & r & I & J & K). exists v, b, r. split; [exact I|]. split; [exact (cut_relayed _ _ J)|exact K].
  - do 3 right. left. destruct Z as (Fc & v & b & r & kA & kB & I & W & J & K). split; [exact Fc|]. exists v, b, r, kA, kB. split; [exact I|]. split; [exact W|]. split; [exact (cut_relayed _ _ J)|exact K].
  - do 4 right. left. destruct Z as (Rc & v & b & I & J & K). split; [exact Rc|]. exists v, b. split; [exact I|]. split; [exact (cut_relayed _ _ J)|exact K].
  - do 5 right. left. exact Z.
  - do 6 right. left. exact Z.
  - do 7 right. destruct Z as (v & v' & b & I & I' & N & J & J'). exists v, v', b. split; [exact I|]. split; [exact I'|]. split; [exact N|]. split; [exact (cut_relayed _ _ J)|exact (cut_relayed _ _ J')].
Qed.
End Cut.
(** Whatever streams are reset, by whom and when, and wherever the
    origin's connection is closed: the execution of a right gateway is
    well formed and has no conflict, so it is no violation. *)
Theorem abort_consistent jobs t u x : Run jobs t u x -> CorrectAbort t u x -> TWF J21 (observed_cut t u x) /\ ~ TConflict J21 (observed_cut t u x).
Proof. intros R C. split; [exact (cut_wf _ _ _ _ R C)|exact (cut_no_conflict _ _ _ _ R C)]. Qed.
Corollary abort_no_violation jobs t u x : Run jobs t u x -> CorrectAbort t u x -> ~ TViol J21 (observed_cut t u x).
Proof. intros R C [_ V]. exact (cut_no_conflict _ _ _ _ R C V). Qed.

(** ** A response given up is accounted for *)
Lemma gate_asked jobs t u x i n : Run jobs t u x -> In (i, n) (fwd_pairs t) -> done_on (gw_seen (x_core x)) HFH2State.Local i = true.
Proof.
  intros R I. pose proof (run_reach _ _ _ _ R) as X. apply fwd_pair_in in I as (a & b & I). apply (fa_true _ _ (proj1 (exec_facts _ _ _ X))) in I. destruct I as (_ & fs & bd & q & W & _). unfold done_on. rewrite g_read_as. exact (whole_ended _ _ _ W).
Qed.
Lemma aborted_there jobs t u x i : Run jobs t u x -> CorrectAbort t u x -> done_on (gw_seen (x_core x)) HFH2State.Local i = true -> cut_off (x_core x) i = true -> lookup (sr (hopA_cut (x_core x))) i = Some Aborted.
Proof.
  intros R C D Z. unfold cut_off in Z. apply andb_true_iff in Z as [G N]. apply negb_true_iff in N. pose proof (kept_g _ _ _ (run_ends _ _ _ _ R C)) as Kg.
  cbn [hopA_cut sr]. rewrite lookup_closing. set (l := gw_seen (x_core x)) in *. change (sr (hopA (x_core x))) with (ccr (wholes l) (ones (wholes l))).
  pose proof (k_ccr _ _ _ Kg i) as E. unfold ccr in *. rewrite (proj1 (RTHops.lookup_map _ _ _)) in * by (now apply (in_ks _ _ _ Kg)). cbn [option_map]. unfold ending. destruct (stat _ _); [now rewrite G|exfalso; rewrite (proj1 E eq_refl) in N; discriminate N|reflexivity].
Qed.
Theorem unsent_disposed jobs t u x i n r : Run jobs t u x -> CorrectAbort t u x -> In (i, n) (unsent t u (x_core x)) ->
  In r (XOne.r (rsp (ob J21 (observed_cut t u x)))) -> rs r = Some (0, n) -> Disposed J21 (observed_cut t u x) r.
Proof.
  intros R C I Ir Sr b Eb. rewrite Sr in Eb. injection Eb as <-. pose proof (run_reach _ _ _ _ R) as X. right. right.
  destruct (read_row _ _ _ _ X Ir) as (m & Kr & Sr' & L). rewrite Sr in Sr'. injection Sr' as <-. pose proof I as I0. apply filter_In in I0 as [I0 Z]. cbn [fst] in Z.
  assert (Fw : In (i, n) (fwd_pairs t)).
  { apply in_app_or in I0 as [I0|I0]; apply in_flat_map in I0 as (e & Ie & J); destruct e; try (now destruct J); destruct J as [J|[]]; injection J as -> ->; [exact (cp_relay _ _ (ca_choices _ _ _ C) _ _ Ie)|exact (proj1 (ca_drops _ _ _ C _ _ Ie))]. }
  split.
  - cbn [observed_cut fd]. unfold fates_cut. apply in_or_app. right. apply in_flat_map. exists (i, n). split; [exact I|]. cbn [snd]. destruct (nth_error (c_got (g_up (y_g (x_core x)))) n) as [[j r']|] eqn:N; [|apply nth_error_None in N; lia].
    destruct (source_found _ _ _ _ _ _ X N) as (S & -> & _). rewrite S. now left.
  - exists i, n. split; [exact Kr|]. split; [exact Fw|]. left. exact (aborted_there _ _ _ _ _ R C (gate_asked _ _ _ _ _ _ R Fw) Z).
Qed.

(** ** What the evidence lacks
    Three sufficient causes of a gap, not shown to be all.  Each is of the
    state observed: none asks that a stream was reset or the connection
    closed, so each holds of some ordinary runs under way too, which may
    become safe as they go on. *)
(** 1. A message begun and not ended on the HTTP/2 connection. *)
Theorem cut_message_gap jobs t u x d : Run jobs t u x -> CorrectAbort t u x -> in_progress (cl_seen (x_core x)) d \/ in_progress (gw_seen (x_core x)) d -> TGap J21 (observed_cut t u x).
Proof.
  intros R C P. destruct (abort_consistent _ _ _ _ R C) as [W N]. split; [exact W|]. split; [exact N|]. intros [[Ev _] _]. destruct Ev as (_ & [Q1 Q2] & [R1 R2] & _).
  change (told (cl_seen (x_core x)) HFH2State.Local = true) in Q1. change (told (gw_seen (x_core x)) HFH2State.Local = true) in Q2. change (told (gw_seen (x_core x)) HFH2State.Remote = true) in R1. change (told (cl_seen (x_core x)) HFH2State.Remote = true) in R2.
  destruct P as [P|P]; apply progress_told in P; destruct d; congruence.
Qed.
(** 2. A request that the gateway has read and neither sent on nor
    answered to the end. *)
Theorem unserved_gap jobs t u x i : Run jobs t u x -> CorrectAbort t u x -> done_on (gw_seen (x_core x)) HFH2State.Local i = true -> (forall n, ~ In (i, n) (fwd_pairs t)) -> done_on (gw_seen (x_core x)) HFH2State.Remote i = false -> TGap J21 (observed_cut t u x).
Proof.
  intros R C D F N. destruct (abort_consistent _ _ _ _ R C) as [W V]. split; [exact W|]. split; [exact V|]. intros (_ & _ & _ & _ & _ & K & _). pose proof (run_ends _ _ _ _ R C) as En.
  destruct (K i) as [(n & I)|(v & I & Kv & _)]; [exact (proj2 (a_rkeys _ _ _ En i) D)|exact (F _ I)|]. change (In v (w (rsp (hopA (x_core x))))) in I. apply (a_wr _ _ _ En) in I as (i' & fs & b & _ & D' & ->). injection Kv as ->. congruence.
Qed.
(** 3. A request written whole on the HTTP/1.1 connection that the origin
    never took.  Its writer has not aborted it, and that the reader did not
    read it can only be said of a request whose writer has. *)
Theorem untaken_gap jobs t u x n : Run jobs t u x -> CorrectAbort t u x -> let k := g_up (y_g (x_core x)) in
  length (s_log (y_o (x_core x))) <= n < length (c_sent k) -> c_left k = [] -> TGap J21 (observed_cut t u x).
Proof.
  cbv zeta. intros R C [L1 L2] Lf. destruct (abort_consistent _ _ _ _ R C) as [W V]. split; [exact W|]. split; [exact V|]. intros (_ & [_ [_ (_ & _ & K & _)]] & _). pose proof (run_reach _ _ _ _ R) as X.
  destruct (K n) as [(I & _)|(_ & [Z|Z])].
  - exact (proj2 (b_wkeys _ _ _ X n) L2).
  - apply (b_rkeys _ _ _ X n) in I. lia.
  - change (lookup (hcq (hopB_cut t x)) n = Some Aborted) in Z. cbn [hopB_cut hcq] in Z. rewrite lookup_short, Lf, andb_false_r in Z. change (hcq (hopB t (x_core x))) with (cq (xone (hopB t (x_core x)))) in Z. rewrite b_cq in Z. destruct (_ <? _); discriminate Z.
  - destruct Z as (pre & z & prew & v & _ & _ & _ & Ew & Kv & _). assert (Ew' : saidr t (y_o (x_core x)) = prew ++ [v]) by exact Ew.
    assert (N : nth_error (saidr t (y_o (x_core x))) (length prew) = Some v) by (rewrite Ew', nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct (on_nth _ _ _ _ _ (said_on _ _ _ X) N) as (Kv' & _). congruence.
Qed.
