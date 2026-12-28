(** * RT-III-C: an execution whose exchanges are over, and why it is a gap

    [Over] says of the desk's state ([RTSettled]) that nothing more is
    owed: each stream with a request is over at both ends (both messages
    to the end, or the stream reset there), each request upstream has its
    response or the connection has ended, and the gateway has decided on
    each request and each response that it read.  It names no observation
    and no condition of HCC-X, and it is less than safe: the four gaps of
    [RTAbortEx] are all of executions that are over ([RTOverEx]).

    [Cut], [Unserved], [Untaken] and [Unnamed] are four facts of the
    execution.  Of every execution of a right gateway at the desk:

    - [safe_exactly]: it is safe if and only if it is over and none of the
      four holds;
    - [over_gap]: so, once it is over, it is a gap if and only if one of
      the four holds.  There is no fifth cause in this system;
    - [over_gap_stays]: and then it is a gap for good.

    HCC-X v0.1 is the frozen one, and so is [observed_cut]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Spec Response HFUri HFH2Frames HFH2AuditSession HFSeq HFClientConn HFServerConn RCore5 RefH2Watch RefH2Run XOne XOneView XOneDec XOneH1B XOneH2 XTwo XTwoHF RTSys RTObs RTGen RTConv RTProxy RTWay RTHops RTRight RTAbort RTAbortObs RTStages RTSettled RTCut.
From FvHttp Require HFH2State HFTargetUri HFResource RefH2 RefH2Duo RefH2Safe SNTarget XRun XOneH13 XOneH1Ex.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation content_of := RefH2Safe.content_of.
Local Abbreviation L := HFH2State.Local.
Local Abbreviation R := HFH2State.Remote.
Local Abbreviation core_of s := (x_core (k_x s)).
Local Abbreviation up_of_ s := (g_up (y_g (x_core (k_x s)))).
Local Abbreviation origin_of_ s := (y_o (x_core (k_x s))).

(** ** Over *)
(** At an end with the log [l], turned so that requests go out. *)
Definition closed_at (l : list observation) (i : nat) : bool := given_up l i || (done_on l L i && done_on l R i).
Record Over (s : desk) : Prop := {
  (** Each stream on which the client asked is over for it. *)
  ov_client : forall i e, In (i, e) (half L (cl_seen (core_of s))) -> closed_at (cl_seen (core_of s)) i = true;
  (** So is each on which the gateway has read of a request. *)
  ov_gate : forall i e, In (i, e) (half L (gw_seen (core_of s))) -> closed_at (gw_seen (core_of s)) i = true;
  (** No whole request is still on its way to the gateway. *)
  ov_arrived : forall i, done_on (cl_seen (core_of s)) L i = true -> exists e, In (i, e) (half L (gw_seen (core_of s)));
  (** Upstream each request has its response, or the end has been read. *)
  ov_upstream : x_end (k_x s) = true \/ length (c_got (up_of_ s)) = length (c_sent (up_of_ s));
  (** The gateway sent each request on, settled its answer or gave it up. *)
  ov_requests : forall i, done_on (gw_seen (core_of s)) L i = true -> (exists n, In (i, n) (fwd_pairs (k_t s))) \/ answer_of (k_x s) i <> None \/ In i (k_left s);
  (** It put each response to use, or dropped it. *)
  ov_responses : forall n, n < length (c_got (up_of_ s)) -> In n (uses (k_t s)) \/ In n (dropped (k_u s)) }.

(** ** Four facts *)
(** A message begun and not ended, at one end of the HTTP/2 connection. *)
Definition Cut (s : desk) := exists d, in_progress (cl_seen (core_of s)) d \/ in_progress (gw_seen (core_of s)) d.
(** A request that the gateway has read, not sent on and not answered to
    the end. *)
Definition Unserved (s : desk) := exists i, done_on (gw_seen (core_of s)) L i = true /\ (forall n, ~ In (i, n) (fwd_pairs (k_t s))) /\ done_on (gw_seen (core_of s)) R i = false.
(** A request written whole upstream that the origin has not taken.  The
    gateway puts a request in line when the one before is written out
    ([RefClient.ready]), so only the last can be written in part. *)
Definition Untaken (s : desk) := exists n, length (s_log (origin_of_ s)) <= n < length (c_sent (up_of_ s)) /\ (S n = length (c_sent (up_of_ s)) -> c_left (up_of_ s) = []).
(** A request that the client has written whole, for a target that is read
    as the server as a whole (OPTIONS for //x, not for //x/y): HCC-X v0.1
    has no identity for it. *)
Definition Unnamed (jobs : list job) (s : desk) := exists i m a p b, In (i, (m, a, p, b)) (asks jobs) /\ done_on (cl_seen (core_of s)) L i = true /\ HFTargetUri.server_wide m (parse_ref p) = true.
Definition Reason (jobs : list job) (s : desk) := Cut s \/ Unserved s \/ Untaken s \/ Unnamed jobs s.
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).

(** *** Each can be decided *)
Lemma in_progress_dec l d : {in_progress l d} + {~ in_progress l d}.
Proof.
  destruct (none_partial l d) eqn:N; [right|left].
  - intros (i & e & I & D). unfold none_partial in N. rewrite forallb_forall in N. specialize (N _ I). cbn in N. congruence.
  - unfold none_partial in N. assert (X : existsb (fun x => negb (done_on l d (fst x))) (half d l) = true).
    { revert N. generalize (half d l) as z. induction z as [|x z IH]; [discriminate|]. cbn. destruct (done_on l d (fst x)); [exact IH|reflexivity]. }
    destruct (find (fun x => negb (done_on l d (fst x))) (half d l)) as [[i e]|] eqn:F; [|exfalso; apply existsb_exists in X as (x & I & X); pose proof (find_none _ _ F _ I); congruence].
    apply find_some in F as [I F]. exists i, e. split; [exact I|now apply negb_true_iff in F].
Qed.
Lemma cut_dec s : {Cut s} + {~ Cut s}.
Proof.
  destruct (in_progress_dec (cl_seen (core_of s)) L) as [A|A]; [left; exists L; now left|]. destruct (in_progress_dec (cl_seen (core_of s)) R) as [B|B]; [left; exists R; now left|].
  destruct (in_progress_dec (gw_seen (core_of s)) L) as [C|C]; [left; exists L; now right|]. destruct (in_progress_dec (gw_seen (core_of s)) R) as [D|D]; [left; exists R; now right|].
  right. intros ([] & [Z|Z]); contradiction.
Qed.
Lemma any_dec {A} (P : A -> Prop) (l : list A) : (forall x, {P x} + {~ P x}) -> {exists x, In x l /\ P x} + {forall x, In x l -> ~ P x}.
Proof.
  intros D. induction l as [|x l [IH|IH]]; [right; intros x []|left; destruct IH as (y & I & Y); exists y; split; [now right|exact Y]|].
  destruct (D x) as [X|X]; [left; exists x; split; [now left|exact X]|right; intros y [<-|I]; auto].
Qed.

(** ** The HTTP/2 connection *)
Lemma whole_resets l i : reset (wholes l) i = reset l i.
Proof. unfold wholes. generalize (done_on l) as f. intros f. unfold reset. induction l as [|o l IH]; [reflexivity|]. cbn [filter]. destruct o as [d j e|d j op|g|j e a]; cbn [existsb]; rewrite <- IH; try reflexivity. now destruct (f d j). Qed.
Lemma reset_given l i : reset l i = true -> given_up l i = true.
Proof. unfold reset, given_up. rewrite !existsb_exists. intros (o & I & E). exists o. split; [exact I|]. destruct o as [d j e|[] j op|g|j e a]; try discriminate E. exact E. Qed.
Section End.
Variables (jobs : list job) (S : nat -> option (list field * bytes)) (l : list observation).
Hypothesis K : Kept jobs S l.
Lemma ask_shut i : done_on l L i = true -> lookup (closing (given_up l) (ccq (wholes l) (ones (wholes l)))) i = Some Ended.
Proof. intros D. rewrite lookup_closing, (k_ccq _ _ _ K _ D). reflexivity. Qed.
Lemma answer_shut i : done_on l L i = true -> (closed_at l i = true <-> exists s, lookup (closing (given_up l) (ccr (wholes l) (ones (wholes l)))) i = Some s /\ closed s = true).
Proof.
  intros D. rewrite lookup_closing. unfold ccr. rewrite (proj1 (RTHops.lookup_map _ _ _)) by (now apply (in_ks _ _ _ K)). cbn [option_map]. unfold closed_at. rewrite D, (whole_answer l i). cbn [andb]. unfold stat. rewrite whole_resets.
  destruct (done_on l R i) eqn:E.
  - change (ended (project i (half R l))) with (done_on l R i). rewrite E. rewrite orb_true_r. split; [intros _; exists Ended; split; reflexivity|reflexivity].
  - cbn [ended existsb]. rewrite orb_false_r. destruct (reset l i) eqn:Rs.
    + rewrite (reset_given _ _ Rs). split; [intros _; exists Aborted; split; reflexivity|reflexivity].
    + cbn [ending]. destruct (given_up l i); (split; [intros G|intros (s & Q & G)]); try discriminate G; try reflexivity; [exists Aborted; split; reflexivity|]. injection Q as <-. discriminate G.
Qed.
Lemma told_all : (forall d, told l d = true) <-> forall d, ~ in_progress l d.
Proof.
  split; [intros T d P; apply progress_told in P; now rewrite T in P|]. intros N. assert (W : forall d i e, In (i, e) (half d l) -> done_on l d i = true).
  { intros d i e I. destruct (done_on l d i) eqn:D; [reflexivity|]. exfalso. apply (N d). exists i, e. auto. }
  intros d. unfold told. apply andb_true_iff. split; [|unfold none_partial; apply forallb_forall; intros [i e] I; exact (W d i e I)].
  apply (k_covers jobs _ _ K). intros i e d' I. pose proof (W d' i e I) as D. destruct d'; [exact D|exact (proj1 (kp_answer _ _ _ K _ D))].
Qed.
End End.
Record Told (jobs : list job) (y : core) : Prop := {
  ta_whole : forall d, ~ in_progress (cl_seen y) d /\ ~ in_progress (gw_seen y) d;
  ta_client : forall i, done_on (cl_seen y) L i = true -> closed_at (cl_seen y) i = true;
  ta_arrived : forall i, done_on (cl_seen y) L i = true -> done_on (gw_seen y) L i = true;
  ta_gate : forall i, done_on (gw_seen y) L i = true -> closed_at (gw_seen y) i = true;
  ta_named : forall i j, In (i, j) (asks jobs) -> done_on (cl_seen y) L i = true -> vfull1 (qv j) }.
Section HopA.
Variables (jobs : list job) (S : nat -> option (list field * bytes)) (y : core).
Hypothesis H : Ends jobs S y.
Hypothesis Full_answer : forall i fs b, S i = Some (fs, b) -> done_on (gw_seen y) R i = true -> vfull1 (fnview fs b []).
Let Kc := kept_c _ _ _ H.
Let Kg := kept_g _ _ _ H.
Local Abbreviation o := (hopA_cut y).
Lemma a_told : (forall d, told (cl_seen y) d = true) /\ (forall d, told (gw_seen y) d = true) <-> Recorded (rqs o) /\ Recorded (rsp o).
Proof.
  change (Recorded (rqs o)) with (told (cl_seen y) L = true /\ told (gw_seen y) L = true). change (Recorded (rsp o)) with (told (gw_seen y) R = true /\ told (cl_seen y) R = true).
  split; [intros [A B]; auto|intros [[A B] [C D]]; split; intros []; assumption].
Qed.
Theorem hop_a_exact : Complete vfull1 final1 o <-> Told jobs y.
Proof.
  split.
  - intros [Ev Fi]. destruct Ev as (_ & R1 & R2 & _ & _ & _ & _ & [Fq _] & _). destruct (proj2 a_told (conj R1 R2)) as [Tc Tg]. pose proof (proj1 (told_all _ _ _ Kc) Tc) as Nc. pose proof (proj1 (told_all _ _ _ Kg) Tg) as Ng.
    destruct Fi as (_ & F2 & F3 & _). assert (Ar : forall i, done_on (cl_seen y) L i = true -> done_on (gw_seen y) L i = true).
    { intros i D. destruct (F3 i (proj2 (a_wkeys _ _ _ H i) D)) as [(I & _)|(_ & Z)]; [exact (proj1 (a_rkeys _ _ _ H i) I)|]. change (lookup (closing (given_up (cl_seen y)) (ccq (wholes (cl_seen y)) (ones (wholes (cl_seen y))))) i = Some Aborted) in Z. rewrite (ask_shut _ _ _ Kc _ D) in Z. discriminate Z. }
    constructor; [intros d; split; [apply Nc|apply Ng]| |exact Ar| |].
    + intros i D. apply (proj2 (answer_shut _ _ _ Kc _ D)). exact (F2 i (proj2 (a_wkeys _ _ _ H i) D)).
    + intros i D. destruct (F3 i (proj2 (a_wkeys _ _ _ H i) (proj1 (en_gw_asks _ _ _ H _ D)))) as [(_ & _ & C)|(N & _)]; [|destruct (N (proj2 (a_rkeys _ _ _ H i) D))]. apply (proj2 (answer_shut _ _ _ Kg _ D)). exact (C i (or_introl eq_refl)).
    + intros i j I D. apply (Fq (Wr (i, 0) (Some i) (qv j))). apply (a_wq _ _ _ H). eauto.
  - intros [W C1 A1 G1 N1]. assert (Tt : (forall d, told (cl_seen y) d = true) /\ forall d, told (gw_seen y) d = true) by (split; [apply (told_all _ _ _ Kc)|apply (told_all _ _ _ Kg)]; intros d; apply W).
    destruct (proj1 a_told Tt) as [R1 R2]. split.
    + split; [split; discriminate|]. split; [exact R1|]. split; [exact R2|].
      split; [intros v I; apply (a_rq _ _ _ H) in I as (? & ? & ? & _ & _ & ->); discriminate|]. split; [intros v I; apply (a_rr _ _ _ H) in I as (? & ? & ? & ? & _ & _ & ->); discriminate|].
      split; [|split; [|split; split]].
      * intros v b I. apply (a_rq _ _ _ H) in I as (n & i & j & Ij & D & ->). intros [= <-]. apply in_map_iff. exists (Wr (i, 0) (Some i) (qv j)). split; [reflexivity|]. apply (a_wq _ _ _ H). exists i, j. split; [exact Ij|]. split; [exact (proj1 (en_gw_asks _ _ _ H _ D))|reflexivity].
      * intros v b I. apply (a_rr _ _ _ H) in I as (n & i & fs & bd & Si & D & ->). intros [= <-]. apply in_map_iff. exists (Wr (i, 0) (Some i) (fnview fs bd [])). split; [reflexivity|]. apply (a_wr _ _ _ H). exists i, fs, bd. split; [exact Si|]. split; [exact (proj1 (en_cl_answers _ _ _ H _ D))|reflexivity].
      * intros v I. apply (a_wq _ _ _ H) in I as (i & j & Ij & D & ->). exact (N1 _ _ Ij D).
      * intros v I. apply (a_rq _ _ _ H) in I as (n & i & j & Ij & D & ->). exact (N1 _ _ Ij (proj1 (en_gw_asks _ _ _ H _ D))).
      * intros v I. apply (a_wr _ _ _ H) in I as (i & fs & bd & Si & D & ->). exact (Full_answer _ _ _ Si D).
      * intros v I. apply (a_rr _ _ _ H) in I as (n & i & fs & bd & Si & D & ->). exact (Full_answer _ _ _ Si (proj1 (en_cl_answers _ _ _ H _ D))).
    + assert (Cl : forall i, done_on (cl_seen y) L i = true -> exists s, lookup (cr o) i = Some s /\ closed s = true) by (intros i D; exact (proj1 (answer_shut _ _ _ Kc _ D) (C1 _ D))).
      split; [|split; [|split; [|split; [|split]]]].
      * intros i I. apply (a_wkeys _ _ _ H) in I. exists Ended. split; [exact (ask_shut _ _ _ Kc _ I)|reflexivity].
      * intros i I. apply (a_wkeys _ _ _ H) in I. exact (Cl _ I).
      * intros i I. apply (a_wkeys _ _ _ H) in I. pose proof (A1 _ I) as D. left. split; [now apply (a_rkeys _ _ _ H)|]. split; intros i' [<-|[]]; [exists Ended; split; [exact (ask_shut _ _ _ Kg _ D)|reflexivity]|exact (proj1 (answer_shut _ _ _ Kg _ D) (G1 _ D))].
      * intros v I. left. apply (a_wq _ _ _ H) in I as (i & j & Ij & D & ->). destruct (a_rq_in _ _ _ H _ _ Ij (A1 _ D)) as (n & I). eexists. split; [exact I|reflexivity].
      * intros v I. apply (a_wr _ _ _ H) in I as (i & fs & bd & Si & D & ->). destruct (done_on (cl_seen y) R i) eqn:E.
        -- left. destruct (a_rr_in _ _ _ H _ _ _ Si E) as (n & I). eexists. split; [exact I|reflexivity].
        -- right. exists i. split; [reflexivity|]. right. destruct (Cl i (proj1 (en_gw_asks _ _ _ H _ (proj1 (en_gw_answers _ _ _ H _ D))))) as (s & Q & Cs). rewrite Q. destruct s; [discriminate Cs|exfalso|reflexivity].
           change (lookup (closing (given_up (cl_seen y)) (ccr (wholes (cl_seen y)) (ones (wholes (cl_seen y))))) i = Some Ended) in Q. rewrite lookup_closing in Q. destruct (lookup _ i) as [[]|] eqn:Z; cbn in Q; try (destruct (given_up _ _)); try discriminate Q. apply (k_ccr _ _ _ Kc) in Z. congruence.
      * intros i Q. change (lookup (closing (given_up (cl_seen y)) (ccr (wholes (cl_seen y)) (ones (wholes (cl_seen y))))) i = Some Ended) in Q. rewrite lookup_closing in Q. destruct (lookup _ i) as [[]|] eqn:Z; cbn in Q; try (destruct (given_up _ _)); try discriminate Q.
        apply (k_ccr _ _ _ Kc) in Z. destruct (en_cl_answers _ _ _ H _ Z) as (_ & _ & fs & bd & Si & _ & _). destruct (a_rr_in _ _ _ H _ _ _ Si Z) as (n & I'). eexists. split; [exact I'|]. split; reflexivity.
Qed.
End HopA.

(** ** The HTTP/1.1 connection *)
Section HopB.
Variables (jobs : list job) (t : list event) (x : cut).
Hypothesis X : Reach jobs t (x_core x).
Hypothesis A : Asked jobs (x_core x).
Local Abbreviation k := (g_up (y_g (x_core x))).
Local Abbreviation s := (y_o (x_core x)).
Local Abbreviation o := (hopB_cut t x).
Lemma no_408 n : ~ Res408 o n.
Proof.
  intros (pre & z & prew & v & _ & _ & _ & Ew & Kv & _). assert (Ew' : saidr t s = prew ++ [v]) by exact Ew.
  assert (N : nth_error (saidr t s) (length prew) = Some v) by (rewrite Ew', nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct (on_nth _ _ _ _ _ (said_on _ _ _ X) N) as (Kv' & _). congruence.
Qed.
Lemma cq_is n : n < length (c_sent k) -> lookup (hcq o) n = Some (if x_end x && some_left (c_left k) && (S n =? length (c_sent k)) then Aborted else Ended).
Proof.
  intros I. cbn [hopB_cut hcq]. rewrite lookup_short. change (hcq (hopB t (x_core x))) with (cq (xone (hopB t (x_core x)))). rewrite b_cq, (proj2 (Nat.ltb_lt _ _) I). reflexivity.
Qed.
Lemma cr_is n : n < length (c_sent k) -> lookup (hcr o) n = Some (if n <? length (c_got k) then Ended else if x_end x then Aborted else Going).
Proof.
  intros I. cbn [hopB_cut hcr]. rewrite lookup_closing. change (hcr (hopB t (x_core x))) with (cr (xone (hopB t (x_core x)))). rewrite b_cr, (proj2 (Nat.ltb_lt _ _) I). cbn [option_map]. f_equal.
  pose proof (got_final jobs t (x_core x) X A n) as G. destruct (XOneH13.has_final _).
  - rewrite (proj2 (Nat.ltb_lt _ _)) by (now apply G). reflexivity.
  - destruct (Nat.ltb_spec n (length (c_got k))) as [J|J]; [apply G in J; discriminate J|reflexivity].
Qed.
Lemma sr_is n : n < length (s_log s) -> exists c, lookup (hsr o) n = Some c /\ closed c = true.
Proof.
  intros I. cbn [hopB_cut hsr]. rewrite lookup_short. change (hsr (hopB t (x_core x))) with (sr (xone (hopB t (x_core x)))). rewrite (b_sr _ _ _ X A), (proj2 (Nat.ltb_lt _ _) I). cbn [option_map]. eexists. split; [reflexivity|]. now destruct (_ && _).
Qed.
Theorem hop_b_exact : HComplete o <-> (forall n, n < length (c_sent k) -> n < length (c_got k) \/ x_end x = true) /\ (forall n, length (s_log s) <= n < length (c_sent k) -> S n = length (c_sent k) /\ c_left k <> []).
Proof.
  destruct (log_le _ _ _ X) as (A1 & A2 & A3). split.
  - intros Cp. pose proof Cp as (_ & _ & (_ & F2 & _)). split.
    + intros n I. destruct (F2 n (proj2 (b_wkeys _ _ _ X n) I)) as (c & Q & Cc). change (lookup (hcr o) n = Some c) in Q. rewrite (cr_is _ I) in Q. destruct (Nat.ltb_spec n (length (c_got k))); [now left|right]. destruct (x_end x); [reflexivity|]. injection Q as <-. discriminate Cc.
    + intros n [I1 I2]. assert (Z : lookup (hcq o) n = Some Aborted).
      { apply (untaken_needs_abort o n); [exact (proj2 (b_wkeys _ _ _ X n) I2)| |exact no_408|exact Cp]. intros I. apply (b_rkeys _ _ _ X n) in I. lia. }
      rewrite (cq_is _ I2) in Z. destruct (_ && _) eqn:Q; [|discriminate Z]. rewrite !andb_true_iff in Q. destruct Q as [[_ Q1] Q2]. split; [now apply Nat.eqb_eq|]. now destruct (c_left k).
  - intros [B1 B2]. destruct (hop_b_evidence _ _ _ X A) as [Hv Hm]. split; [exact Hv|]. split; [exact Hm|].
    assert (Nt : forall {A} (l : list A) n, n < length l -> exists x, nth_error l n = Some x) by (intros A0 l n I; destruct (nth_error l n) eqn:E; [eauto|apply nth_error_None in E; lia]).
    pose proof (sent_on _ _ _ X) as Wq. pose proof (took_on _ _ _ X) as Rq. pose proof (said_on _ _ _ X) as Wr. pose proof (got_on _ _ _ X) as Rr. pose proof (same_places _ _ _ X) as Lv.
    assert (Ab : forall n, length (s_log s) <= n < length (c_sent k) -> lookup (hcq o) n = Some Aborted).
    { intros n I. destruct (B2 _ I) as [E N]. rewrite (cq_is _ (proj2 I)), E, Nat.eqb_refl. destruct (B1 _ (proj2 I)) as [J|J]; [lia|]. rewrite J. now destruct (c_left k). }
    split; [|split; [|split; [|split; [|split; [|split; [|split; reflexivity]]]]]].
    + intros j I. apply (b_wkeys _ _ _ X) in I. eexists. split; [exact (cq_is _ I)|]. now destruct (_ && _).
    + intros j I. apply (b_wkeys _ _ _ X) in I. eexists. split; [exact (cr_is _ I)|]. destruct (Nat.ltb_spec j (length (c_got k))); [reflexivity|]. destruct (B1 _ I) as [J| ->]; [lia|reflexivity].
    + intros j I. apply (b_wkeys _ _ _ X) in I. destruct (Nat.lt_ge_cases j (length (s_log s))) as [J|J].
      * left. split; [now apply (b_rkeys _ _ _ X)|]. split; intros j' [<-|[]]; [|exact (sr_is _ J)]. exists Ended. split; [|reflexivity]. change (lookup (sq (xone (hopB t (x_core x)))) j = Some Ended). now rewrite (b_sq _ _ _ X), (proj2 (Nat.ltb_lt _ _) J).
      * right. split; [intros I'; apply (b_rkeys _ _ _ X) in I'; lia|]. left. exact (Ab _ (conj J I)).
    + intros z I. apply (way_w _ _ _ _ _ _ Wq) in I as (n & v & E & ->). destruct (on_nth _ _ _ _ _ Wq E) as (_ & _ & I). destruct (Nat.lt_ge_cases n (length (s_log s))) as [J|J].
      * left. destruct (Nt _ (tookq t s) n) as (x' & E'); [refine (eq_ind_r (fun v => _ < v) _ (on_length _ _ _ Rq)); lia|]. eexists. split; [apply (way_r _ _ _ _ _ _ _ _ Wq Rq (lv_q _ _ Lv)); exists n, x'; split; [exact E'|reflexivity]|]. reflexivity.
      * right. exists n. split; [reflexivity|]. left. exact (Ab _ (conj J I)).
    + intros z I. apply (way_w _ _ _ _ _ _ Wr) in I as (n & v & E & ->). destruct (on_nth _ _ _ _ _ Wr E) as (_ & _ & I). destruct (Nat.lt_ge_cases n (length (c_got k))) as [J|J].
      * left. destruct (Nt _ (gotr t k) n) as (x' & E'); [refine (eq_ind_r (fun v => _ < v) _ (on_length _ _ _ Rr)); lia|]. eexists. split; [apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ Lv)); exists n, x'; split; [exact E'|reflexivity]|]. reflexivity.
      * right. left. exists n. split; [reflexivity|]. right. assert (I' : n < length (c_sent k)) by lia. rewrite (cr_is _ I'), (proj2 (Nat.ltb_ge _ _) J). destruct (B1 _ I') as [Z| ->]; [lia|reflexivity].
    + intros j Q. change (lookup (hcr o) j = Some Ended) in Q. assert (I : j < length (c_sent k)).
      { destruct (Nat.lt_ge_cases j (length (c_sent k))) as [I|I]; [exact I|exfalso]. cbn [hopB_cut hcr] in Q. rewrite lookup_closing in Q. change (hcr (hopB t (x_core x))) with (cr (xone (hopB t (x_core x)))) in Q. rewrite b_cr, (proj2 (Nat.ltb_ge _ _) I) in Q. discriminate Q. }
      rewrite (cr_is _ I) in Q. destruct (Nat.ltb_spec j (length (c_got k))) as [J|J]; [|destruct (x_end x); discriminate Q].
      destruct (Nt _ (gotr t k) j) as (x' & E'); [refine (eq_ind_r (fun v => _ < v) _ (on_length _ _ _ Rr)); lia|]. eexists. split; [apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ Lv)); exists j, x'; split; [exact E'|reflexivity]|]. split; [reflexivity|].
      destruct (got_val _ _ _ X _ _ E') as (r & Gt & V). cbn [rv]. rewrite V. destruct (got_same _ _ _ X A _ _ _ Gt) as (_ & _ & _ & _ & _ & _ & _ & St). unfold hfinal, XOneH1Ex.rspv, h1rsp. cbn [h1k vrole]. now rewrite (proj2 (Nat.ltb_ge _ _) St).
Qed.
End HopB.

(** ** What the requests and the answers say *)
Lemma job_named m a p b : job_ok (m, a, p, b) = true -> (vfull1 (qv (m, a, p, b)) <-> HFTargetUri.server_wide m (parse_ref p) = false).
Proof.
  intros J. destruct (job_target _ _ _ _ J) as (A & P & H & C).
  assert (Q : exists cx, target_of (ask_fields (m, a, p, b)) = Some (tview_of cx (m, p, [(HFUri.B "Host", a)], [])) /\ HFTargetUri.in_scheme cx = HFResource.Http /\ HFTargetUri.in_default cx = None) by (eexists; split; [reflexivity|split; reflexivity]).
  destruct Q as (cx & Q & C1 & C2). split.
  - intros (_ & T & _). destruct (T eq_refl) as (u & v & E1 & E2 & _). change (target_of (ask_fields (m, a, p, b)) = Some u) in E1. rewrite Q in E1. injection E1 as <-. destruct (HFTargetUri.server_wide m (parse_ref p)) eqn:W; [|reflexivity]. exfalso.
    unfold tview_of in E2. cbn [tcls] in E2. unfold SNTarget.tclass_of, SNTarget.supported in E2. rewrite W in E2. cbn [negb] in E2. rewrite andb_false_r in E2. discriminate E2.
  - intros W. pose proof (origin_named m p a cx [(HFUri.B "Host", a)] P C W C1 C2 A eq_refl H) as Id. unfold tident in Id.
    split; [discriminate|]. split; [|repeat split; discriminate]. intros _. change (vt (qv (m, a, p, b))) with (target_of (ask_fields (m, a, p, b))). rewrite Q. eexists. destruct (tcls _) eqn:E1; try discriminate Id. destruct (tid _) as [z|] eqn:E2; [|discriminate Id]. exists z. auto.
Qed.
Lemma section_full r : vfull1 (fnview (RefH2App.section_of r) (rsp_body r) []).
Proof. unfold vfull1, fnview. cbn [vm vrole vt vf vc vtr]. repeat split; discriminate. Qed.
Lemma answer_full jobs t u x i fs b : Run jobs t u x -> CorrectAbort t u x -> answer_of x i = Some (fs, b) -> vfull1 (fnview fs b []).
Proof.
  intros Rn C. unfold RTAbort.answer_of. pose proof (run_reach _ _ _ _ Rn) as X. destruct (slot (y_g (x_core x)) i) as [[i' a]|] eqn:S.
  - intros [= ->]. destruct (settled_fit jobs t _ i fs b X (ca_choices _ _ _ C)) as (fs0 & b0 & W & Ft); [unfold settled; now rewrite S|]. destruct (run_asked _ _ _ _ Rn _ _ _ W) as (j & _ & J & -> & _). destruct (RefH2Duo.job_facts _ J) as (m & M & _ & Nc & _).
    destruct (Ft _ M Nc) as (r & -> & -> & _). apply section_full.
  - intros E. destruct (ca_refuses _ _ _ C _ _ E) as (m & st & _ & E'). unfold own_of in E'. cbv zeta in E'. injection E' as -> ->. unfold vfull1, fnview. cbn [vm vrole vt vf vc vtr]. repeat split; discriminate.
Qed.
Lemma has_frame l d i : done_on l d i = true -> exists e, In (i, e) (half d l).
Proof.
  unfold done_on. intros D. destruct (project i (half d l)) as [|e z] eqn:P; [discriminate D|]. exact (project_in _ _ _ _ P).
Qed.
Lemma slot_event_r jobs t y i a : Reach jobs t y -> slot (y_g y) i = Some a -> exists e, In e t /\ settles [e] = [i] /\ find (settled_by i) t = Some e.
Proof.
  intros X S. pose proof (proj1 (exec_facts _ _ _ X)) as F. assert (I : In i (settles t)). { rewrite (fa_settles _ _ F). unfold slot in S. apply find_some in S as [I S]. apply Nat.eqb_eq in S. subst i. now apply in_map. }
  unfold settles in I. apply in_flat_map in I as (e & I & J). assert (Z : settles [e] = [i]) by (destruct e; cbn in J |- *; first [destruct J as [->|[]]; reflexivity|destruct J]). exists e. split; [exact I|]. split; [exact Z|]. exact (settled_once _ (fa_once _ _ F) _ _ I Z).
Qed.

(** ** Both hops *)
Section Desk.
Variables (jobs : list job) (s : desk).
Hypothesis A : At jobs s.
Hypothesis C : RightDesk s.
Local Abbreviation t := (k_t s).
Local Abbreviation u := (k_u s).
Local Abbreviation x := (k_x s).
Local Abbreviation y := (x_core x).
Local Abbreviation k := (g_up (y_g y)).
Let Rn : Run jobs t u x := desk_run _ _ A.
Let X : Reach jobs t y := run_reach _ _ _ _ Rn.
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let Ca : CorrectAbort t u x := desk_correct _ _ A C.
Let En : Ends jobs (answer_of x) y := run_ends _ _ _ _ Rn Ca.
Let Ak : Asked jobs y := run_asked _ _ _ _ Rn.
Lemma answer_source i a : answer_of x i = Some a -> exists c, source_cut t x i = Some c.
Proof.
  unfold RTAbort.answer_of, source_cut. destruct (slot (y_g y) i) as [b|] eqn:S.
  - intros _. destruct (slot_event_r _ _ _ _ _ X S) as (e & I & Z & Fd). assert (Q : exists c, src_of t y i = Some c).
    { unfold src_of. rewrite Fd. destruct e; try discriminate Z; eauto. pose proof (fa_true _ _ F _ I) as (q & r & ? & Fe & _). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & _). rewrite (proj1 (source_found _ _ _ _ _ _ X G)). cbn. eauto. }
    destruct Q as (c & ->). eauto.
  - intros E. rewrite E. destruct (src_of t y i); eexists; reflexivity.
Qed.
Lemma write_known v : In v (w (rsp (hopA_cut y))) -> exists i fs b c, answer_of x i = Some (fs, b) /\ done_on (gw_seen y) R i = true /\ v = Wr (i, 0) (Some i) (fnview fs b []) /\ In (wi v, c) (provenance_cut t x) /\ source_cut t x i = Some c.
Proof.
  intros I. pose proof I as I0. apply (a_wr _ _ _ En) in I as (i & fs & b & S & D & ->). destruct (answer_source _ _ S) as (c & E). exists i, fs, b, c. split; [exact S|]. split; [exact D|]. split; [reflexivity|]. split; [|exact E].
  unfold provenance_cut. apply in_flat_map. exists (Wr (i, 0) (Some i) (fnview fs b [])). split; [exact I0|]. cbn [wi]. rewrite E. now left.
Qed.
Lemma prov_all : length (provenance_cut t x) = length (swrites (gw_srv y)).
Proof.
  unfold provenance_cut. assert (W : forall v, In v (swrites (gw_srv y)) -> exists i c, wi v = (i, 0) /\ source_cut t x i = Some c) by (intros v I; destruct (write_known _ I) as (i & fs & b & c & _ & _ & -> & _ & E); exists i, c; auto).
  revert W. generalize (swrites (gw_srv y)) as l. induction l as [|v l IH]; intros W; [reflexivity|]. cbn [flat_map]. destruct (W v (or_introl eq_refl)) as (i & c & -> & ->). exact (f_equal S (IH (fun v' I' => W v' (or_intror I')))).
Qed.
Lemma relayed_pair i b : In ((i, 0), Relayed b) (provenance_cut t x) -> exists n, b = (0, n) /\ In (ERelay i n) t /\ In (i, n) (fwd_pairs t).
Proof.
  intros V. apply cut_relayed in V. pose proof V as V0. unfold provenance in V0. apply in_flat_map in V0 as (w0 & Iw & V0). destruct (wi w0) as [j [|o]] eqn:W; [|destruct V0]. destruct (src_of t y j); [|destruct V0]. destruct V0 as [V0|[]]. injection V0 as <- _. rewrite <- W in V.
  destruct (source_relay _ _ _ _ _ X V (gate_write _ _ Iw)) as (i' & n & Rl & W' & _ & E & _). rewrite W in W'. injection W' as <-. exists n. split; [exact E|]. split; [exact Rl|]. exact (cp_relay _ _ (rd_choices _ C) _ _ Rl).
Qed.
(** A response is dropped before anything is said on its stream, and
    after that nothing is. *)
Lemma dropped_unsaid i n : In (NDrop i n) u -> done_on (gw_seen y) R i = false.
Proof.
  intros I. destruct (drop_in_time _ _ _ _ A I) as (s0 & s1 & A0 & D & Ds & G & _ & _).
  assert (Dz : After jobs (k_x s0) x) by (apply deeds_after; exact (deeds_trans _ _ _ _ (De_more _ _ _ _ _ (De_here _ _) D) Ds)).
  rewrite (done_stays _ _ _ _ _ _ _ (desk_run _ _ A0) Dz G). cbn [deed] in D. destruct (minds s0 _); [|discriminate]. cbn [acts] in D. destruct (answer_of (k_x s0) i) eqn:N; [discriminate D|].
  destruct (hd_answer _ _ _ (run_held _ _ _ _ (desk_run _ _ A0)) i) as [Z|(fs & b & Z & _)]; [|congruence]. unfold done_on. rewrite g_said_as, Z. reflexivity.
Qed.
Lemma read_there n : n < length (c_got k) -> exists v, In v (r (rsp (xone (hopB t y)))) /\ rk v = Some n /\ rs v = Some (0, n) /\ finalB J21 (rv v) = true.
Proof.
  intros I. assert (E : exists z, nth_error (gotr t k) n = Some z) by (destruct (nth_error (gotr t k) n) eqn:E; [eauto|apply nth_error_None in E; pose proof (on_length _ _ _ (got_on _ _ _ X)) as Ln; cbn beta in *; exfalso; apply (Nat.lt_irrefl n); refine (Nat.lt_le_trans _ _ _ I _); exact (eq_ind _ (fun z => z <= n) E _ Ln)]). destruct E as (z & E).
  eexists. split; [apply (way_r _ _ _ _ _ _ _ _ (said_on _ _ _ X) (got_on _ _ _ X) (lv_r _ _ (same_places _ _ _ X))); exists n, z; split; [exact E|reflexivity]|]. split; [reflexivity|]. split; [reflexivity|]. cbn [rv].
  destruct (got_val _ _ _ X _ _ E) as (r0 & Gt & ->). destruct (got_same _ _ _ X Ak _ _ _ Gt) as (_ & _ & _ & _ & _ & _ & _ & St). unfold XOneH1Ex.rspv, h1rsp. rewrite (proj2 (Nat.ltb_ge _ _) St). reflexivity.
Qed.
Lemma whole_unless d l i e : ~ in_progress l d -> In (i, e) (half d l) -> done_on l d i = true.
Proof. intros N I. destruct (done_on l d i) eqn:D; [reflexivity|]. exfalso. apply N. exists i, e. auto. Qed.
Lemma named_iff : (forall i j, In (i, j) (asks jobs) -> done_on (cl_seen y) L i = true -> vfull1 (qv j)) <-> ~ Unnamed jobs s.
Proof.
  assert (Ok : forall i j, In (i, j) (asks jobs) -> done_on (cl_seen y) L i = true -> job_ok j = true).
  { intros i j I D. destruct (hd_job _ _ _ (run_held _ _ _ _ Rn) i) as [Z|(j' & I' & J & _)]; [change (c_said y i) with (project i (half L (cl_seen y))) in Z; unfold done_on in D; rewrite Z in D; discriminate D|]. now rewrite (RefH2Safe.numbered_one _ _ _ _ _ I I'). }
  split.
  - intros V (i & m & a & p & b & I & D & W). rewrite (proj1 (job_named _ _ _ _ (Ok _ _ I D)) (V _ _ I D)) in W. discriminate W.
  - intros N i [[[m a] p] b] I D. apply (job_named _ _ _ _ (Ok _ _ I D)). destruct (HFTargetUri.server_wide _ _) eqn:W; [|reflexivity]. exfalso. apply N. exists i, m, a, p, b. auto.
Qed.
Lemma sent_on_dec i : (exists n, In (i, n) (fwd_pairs t)) \/ forall n, ~ In (i, n) (fwd_pairs t).
Proof.
  destruct (in_dec Nat.eq_dec i (map fst (fwd_pairs t))) as [I|I]; [left; apply in_map_iff in I as ([j n] & E & I); cbn in E; subst j; eauto|right; intros n J; apply I; exact (in_map fst _ _ J)].
Qed.
(** The observation is complete if and only if the exchanges are over and
    none of the four facts holds. *)
Theorem complete_exactly : TComplete J21 (seen s) <-> Over s /\ ~ Reason jobs s.
Proof.
  assert (Fa : forall i fs b, answer_of x i = Some (fs, b) -> done_on (gw_seen y) R i = true -> vfull1 (fnview fs b [])) by (intros i fs b S _; exact (answer_full _ _ _ _ _ _ _ Rn Ca S)).
  pose proof (hop_a_exact jobs _ y En Fa) as Ha. pose proof (hop_b_exact jobs t x X Ak) as Hb. destruct (log_le _ _ _ X) as (Ll1 & Ll2 & Ll3). split.
  - intros (Pa & Pb & _ & _ & _ & K & _ & Dp). destruct (proj1 Ha Pa) as [W C1 A1 G1 N1]. destruct (proj1 Hb Pb) as [B1 B2].
    assert (Kq : forall i, done_on (gw_seen y) L i = true -> (exists n, In (i, n) (fwd_pairs t)) \/ done_on (gw_seen y) R i = true /\ answer_of x i <> None).
    { intros i D. destruct (K i (proj2 (a_rkeys _ _ _ En i) D)) as [Q|(v & I & Kv & _)]; [now left|right]. apply write_known in I as (i' & fs & b & c & S & Dr & -> & _). injection Kv as ->. split; [exact Dr|congruence]. }
    split.
    + constructor.
      * intros i e I. exact (C1 i (whole_unless _ _ _ _ (proj1 (W L)) I)).
      * intros i e I. exact (G1 i (whole_unless _ _ _ _ (proj2 (W L)) I)).
      * intros i D. exact (has_frame _ _ _ (A1 i D)).
      * destruct (x_end x) eqn:E; [now left|right]. destruct (Nat.lt_ge_cases (length (c_got k)) (length (c_sent k))) as [J|J]; [|lia]. destruct (B1 _ J) as [Z|Z]; [lia|discriminate Z].
      * intros i D. destruct (Kq i D) as [Q|[_ Q]]; auto.
      * intros n I. destruct (read_there n I) as (v & Iv & Kv & Sv & Fv). destruct (Dp v Iv Fv _ Sv) as [(z & Iz & Pz)|[Q|(Q & _)]].
        -- apply write_known in Iz as (i & fs & b & c & _ & _ & -> & _). destruct (relayed_pair _ _ Pz) as (m & E & Rl & _). injection E as <-. left. apply uses_in. eauto.
        -- destruct (fate_of _ _ A C _ _ Q) as (i & m & E & _ & [(_ & Rp)|(Z & _)]); [|discriminate Z]. injection E as <-. left. apply uses_in. eauto.
        -- destruct (fate_of _ _ A C _ _ Q) as (i & m & E & _ & [(Z & _)|(_ & _ & [Rl|Nd])]); [discriminate Z| |]; injection E as <-; [left; apply uses_in; eauto|right; apply dropped_in; eauto].
    + intros [(d & [Z|Z])|[(i & D & N & Dr)|[(n & I & Lf)|Z]]].
      * exact (proj1 (W d) Z).
      * exact (proj2 (W d) Z).
      * destruct (Kq i D) as [(n & Q)|[Q _]]; [exact (N n Q)|congruence].
      * destruct (B2 n I) as [E Q]. exact (Q (Lf E)).
      * exact (proj1 named_iff N1 Z).
  - intros [[O1 O2 O3 O4 O5 O6] N]. assert (W : forall d, ~ in_progress (cl_seen y) d /\ ~ in_progress (gw_seen y) d) by (intros d; split; intros Z; apply N; left; exists d; auto).
    assert (Gs : forall i, done_on (gw_seen y) L i = true -> closed_at (gw_seen y) i = true) by (intros i D; destruct (has_frame _ _ _ D) as (e & I); exact (O2 i e I)).
    assert (Sv : forall i, done_on (gw_seen y) L i = true -> (exists n, In (i, n) (fwd_pairs t)) \/ (forall n, ~ In (i, n) (fwd_pairs t)) /\ done_on (gw_seen y) R i = true).
    { intros i D. destruct (sent_on_dec i) as [Q|Q]; [now left|right]. split; [exact Q|]. destruct (done_on (gw_seen y) R i) eqn:E; [reflexivity|]. exfalso. apply N. right. left. exists i. auto. }
    split; [apply Ha; constructor; [exact W| | |exact Gs|]|].
    { intros i D. destruct (has_frame _ _ _ D) as (e & I). exact (O1 i e I). }
    { intros i D. destruct (O3 i D) as (e & I). exact (whole_unless _ _ _ _ (proj2 (W L)) I). }
    { apply named_iff. intros Z. apply N. right. right. now right. }
    split; [apply Hb; split|].
    { intros n I. destruct O4 as [E|E]; [now right|left; lia]. }
    { intros n I. destruct (Nat.eq_dec (S n) (length (c_sent k))) as [E|E]; [split; [exact E|]; intros Z; apply N; right; right; left; exists n; auto|exfalso; apply N; right; right; left; exists n; split; [exact I|intros Z; contradiction]]. }
    split; [apply Nat.eqb_eq; rewrite <- (length_map snd), pairs_fwds, (proj1 (fa_fwds _ _ F)); apply length_seq|].
    split; [apply Nat.eqb_eq; exact prov_all|].
    split; [intros v I; destruct (write_known _ I) as (i & fs & b & c & _ & _ & _ & P & _); eauto|].
    split; [|split].
    + intros i I. apply (a_rkeys _ _ _ En) in I. destruct (Sv i I) as [Q|[Q D]]; [now left|right]. destruct (en_gw_answers _ _ _ En _ D) as (_ & fs & b & S & _). assert (Iw : In (Wr (i, 0) (Some i) (fnview fs b [])) (w (rsp (hopA_cut y)))) by (apply (a_wr _ _ _ En); exists i, fs, b; auto).
      eexists. split; [exact Iw|]. split; [reflexivity|]. split; [|reflexivity]. destruct (write_known _ Iw) as (i' & fs' & b' & c & _ & _ & E & P & _). cbn [wi] in P |- *. destruct c as [z|]; [|exact P]. exfalso. destruct (relayed_pair _ _ P) as (n & _ & _ & J). exact (Q n J).
    + intros (i & n & z & v & I & Ix & Kx & Iv & Kv & Nq & _). exact (Nq (asked_same _ _ _ X Ak _ En _ _ _ _ I Ix Kx Iv Kv)).
    + intros v I _. destruct (read_row _ _ _ _ X I) as (n & Kx & Sx & Ln).
      assert (Un : (exists i, In (i, n) (unsent t u y)) -> Disposed J21 (seen s) v) by (intros (i & J); exact (unsent_disposed _ _ _ _ _ _ _ Rn Ca J I Sx)).
      assert (Cu : forall i, In (i, n) (fwd_pairs t) -> done_on (gw_seen y) R i = false -> cut_off y i = true).
      { intros i J D. unfold cut_off. rewrite D, andb_true_r. pose proof (Gs i (gate_asked _ _ _ _ _ _ Rn J)) as Z. unfold closed_at in Z. rewrite D, andb_false_r, orb_false_r in Z. exact Z. }
      destruct (O6 n Ln) as [U|U].
      * apply uses_in in U as (i & [Rl|Rp]).
        -- pose proof (use_pair _ C _ _ (or_introl Rl)) as J. destruct (done_on (gw_seen y) R i) eqn:D.
           ++ intros b E. rewrite Sx in E. injection E as <-. left. destruct (en_gw_answers _ _ _ En _ D) as (_ & fs & bd & S & _). assert (Iw : In (Wr (i, 0) (Some i) (fnview fs bd [])) (w (rsp (hopA_cut y)))) by (apply (a_wr _ _ _ En); exists i, fs, bd; auto).
              eexists. split; [exact Iw|]. cbn [wi]. destruct (write_known _ Iw) as (i' & fs' & b' & c & _ & _ & E & P & Q). injection E as <- _ _. cbn [wi] in P. unfold source_cut, src_of in Q.
              rewrite (settled_once _ (fa_once _ _ F) i _ Rl eq_refl) in Q. pose proof (fa_true _ _ F _ Rl) as (q & r0 & ? & Fe & _). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & _). rewrite (proj1 (source_found _ _ _ _ _ _ X G)) in Q. injection Q as <-. exact P.
           ++ apply Un. exists i. apply filter_In. split; [|exact (Cu _ J D)]. apply in_or_app. left. apply in_flat_map. eexists. split; [exact Rl|now left].
        -- intros b E. rewrite Sx in E. injection E as <-. right. left. cbn [observed_cut fd]. unfold fates_cut. apply in_or_app. left. unfold fates. apply in_flat_map. eexists. split; [exact Rp|]. cbn beta iota.
           pose proof (fa_true _ _ F _ Rp) as (q & r0 & ? & Fe & _). destruct (got_sent _ _ _ _ _ X Fe) as (_ & r' & G & _). rewrite (proj1 (source_found _ _ _ _ _ _ X G)). now left.
      * apply dropped_in in U as (i & Nd). apply Un. exists i. apply filter_In. split; [|exact (Cu _ (proj1 (ca_drops _ _ _ Ca _ _ Nd)) (dropped_unsaid _ _ Nd))]. apply in_or_app. right. apply in_flat_map. eexists. split; [exact Nd|now left].
Qed.
End Desk.

(** ** The verdicts *)
Lemma reason_dec jobs s : {Reason jobs s} + {~ Reason jobs s}.
Proof.
  destruct (cut_dec s) as [Z|N1]; [left; now left|].
  destruct (any_dec (fun i => done_on (gw_seen (core_of s)) L i = true /\ ~ In i (map fst (fwd_pairs (k_t s))) /\ done_on (gw_seen (core_of s)) R i = false) (map fst (half L (gw_seen (core_of s))))) as [Z|N2].
  { intros i. destruct (done_on _ L i); [|right; intros (E & _); discriminate E]. destruct (in_dec Nat.eq_dec i (map fst (fwd_pairs (k_t s)))) as [I|I]; [right; tauto|]. destruct (done_on _ R i); [right; intros (_ & _ & E); discriminate E|left; auto]. }
  { left. right. left. destruct Z as (i & _ & D & Q & E). exists i. split; [exact D|]. split; [|exact E]. intros n I. exact (Q (in_map fst _ _ I)). }
  destruct (any_dec (fun n => length (s_log (origin_of_ s)) <= n /\ (S n = length (c_sent (up_of_ s)) -> c_left (up_of_ s) = [])) (seq 0 (length (c_sent (up_of_ s))))) as [Z|N3].
  { intros n. destruct (le_dec (length (s_log (origin_of_ s))) n) as [I|I]; [|right; tauto]. destruct (Nat.eq_dec (S n) (length (c_sent (up_of_ s)))) as [E|E]; [|left; split; [exact I|intros Q; contradiction]]. destruct (c_left (up_of_ s)); [left; auto|right; intros (_ & Q); discriminate (Q E)]. }
  { left. right. right. left. destruct Z as (n & I & J & Q). apply in_seq in I. exists n. split; [lia|exact Q]. }
  destruct (any_dec (fun p => done_on (cl_seen (core_of s)) L (fst p) = true /\ (let '(m, a, pa, b) := snd p in HFTargetUri.server_wide m (parse_ref pa) = true)) (asks jobs)) as [Z|N4].
  { intros [i [[[m a] pa] b]]. cbn [fst snd]. destruct (done_on _ L i); [|right; intros (E & _); discriminate E]. destruct (HFTargetUri.server_wide _ _); [left; auto|right; intros (_ & E); discriminate E]. }
  { left. right. right. right. destruct Z as ([i [[[m a] pa] b]] & I & D & W). exists i, m, a, pa, b. auto. }
  right. intros [Z|[(i & D & Q & E)|[(n & I & Q)|(i & m & a & p & b & I & D & W)]]]; [contradiction| | |].
  - destruct (has_frame _ _ _ D) as (e & I). apply (N2 i (in_map fst _ _ I)). split; [exact D|]. split; [|exact E]. intros J. apply in_map_iff in J as ([j n] & Z & J). cbn in Z. subst j. exact (Q n J).
  - apply (N3 n); [apply in_seq; lia|]. split; [lia|exact Q].
  - exact (N4 (i, (m, a, p, b)) I (conj D W)).
Qed.
Theorem safe_exactly jobs s : At jobs s -> RightDesk s -> (TSafe J21 (seen s) <-> Over s /\ ~ Reason jobs s).
Proof.
  intros A C. destruct (desk_consistent _ _ A C) as [W N]. rewrite <- (complete_exactly _ _ A C). split; [intros (_ & _ & K); exact K|intros K; exact (conj W (conj N K))].
Qed.
(** A gap has no other cause: its exchanges are not over, or one of the
    four holds. *)
Theorem gap_exactly jobs s : At jobs s -> RightDesk s -> (TGap J21 (seen s) <-> ~ Over s \/ Reason jobs s).
Proof.
  intros A C. destruct (desk_consistent _ _ A C) as [W N]. pose proof (complete_exactly _ _ A C) as E. split.
  - intros (_ & _ & K). destruct (reason_dec jobs s) as [Z|Z]; [now right|left]. intros O. apply K, E. auto.
  - intros K. split; [exact W|]. split; [exact N|]. intros T. apply E in T as [O Z]. tauto.
Qed.
Corollary over_gap jobs s : At jobs s -> RightDesk s -> Over s -> (TGap J21 (seen s) <-> Reason jobs s).
Proof. intros A C O. rewrite (gap_exactly _ _ A C). tauto. Qed.
(** Every lawful end without the four is safe. *)
Corollary over_safe jobs s : At jobs s -> RightDesk s -> Over s -> ~ Reason jobs s -> TSafe J21 (seen s).
Proof. intros A C O N. apply (safe_exactly _ _ A C). auto. Qed.

(** ** Once over, a gap is for good *)
Lemma nonempty_frame i d l : project i (half d l) <> [] -> exists e, In (i, e) (half d l).
Proof. intros N. destruct (project i (half d l)) as [|e z] eqn:P; [now destruct N|]. exact (project_in _ _ _ _ P). Qed.
Lemma taken_says who i e d : forall os s u, takes_ who s os = Some u -> In (i, e) (half d os) -> RefH2Safe.event_of e <> [].
Proof.
  induction os as [|o os IH]; intros s u G I; [destruct I|]. cbn [takes_] in G. destruct (take who s o) as [v|] eqn:Q; [|discriminate].
  change (o :: os) with ([o] ++ os) in I. unfold half in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [|exact (IH _ _ G I)].
  destruct o as [d' j e'|? ? ?|?|? ? ?]; [|destruct d; destruct I|destruct d; destruct I|destruct d; destruct I]. assert (Ee : (j, e') = (i, e)) by (destruct d, d'; cbn in I; first [destruct I as [I|[]]; exact I|destruct I]). injection Ee as -> ->.
  cbn [take go] in Q. destruct (message_op e) as [op|] eqn:M; [|discriminate]. clear -M. destruct e as [[]| |]; cbn in M |- *; discriminate.
Qed.
Lemma frame_says jobs t u x l i e d : Run jobs t u x -> l = cl_seen (x_core x) \/ l = gw_seen (x_core x) -> In (i, e) (half d l) -> project i (half d l) <> [].
Proof.
  intros Rn [->| ->] I; apply (project_some _ _ _ I).
  - exact (taken_says _ _ _ _ _ _ _ (client_ran _ _ _ _ Rn) I).
  - pose proof (hd_gate _ _ _ (run_held _ _ _ _ Rn)) as G. unfold gw_seen in I. destruct d; [rewrite mirror_half in I|rewrite turned_half in I]; exact (taken_says _ _ _ _ _ _ _ G I).
Qed.
Lemma cut_over jobs s d : At jobs s -> Over s -> (in_progress (cl_seen (core_of s)) d -> cut_short (cl_seen (core_of s)) d) /\ (in_progress (gw_seen (core_of s)) d -> cut_short (gw_seen (core_of s)) d).
Proof.
  intros A O. pose proof (run_held _ _ _ _ (desk_run _ _ A)) as H.
  assert (Rd : forall i, c_read (core_of s) i <> [] -> g_said (core_of s) i <> []) by (intros i N E; destruct (hd_answers _ _ _ H i) as [_ (z & Z)]; rewrite E in Z; symmetry in Z; apply app_eq_nil in Z as [Z _]; contradiction).
  assert (Sg : forall i, g_said (core_of s) i <> [] -> g_read (core_of s) i <> []) by (intros i N E; destruct (hd_answer _ _ _ H i) as [Z|(_ & _ & _ & D & _)]; [contradiction|rewrite E in D; discriminate D]).
  assert (Sc : forall i, g_read (core_of s) i <> [] -> c_said (core_of s) i <> []) by (intros i N E; destruct (hd_asks _ _ _ H i) as [_ (z & Z)]; rewrite E in Z; symmetry in Z; apply app_eq_nil in Z as [Z _]; contradiction).
  assert (Gv : forall l i, closed_at l i = true -> done_on l d i = false -> given_up l i = true) by (intros l i G D; unfold closed_at in G; apply orb_true_iff in G as [G|G]; [exact G|apply andb_true_iff in G as [G1 G2]; destruct d; congruence]).
  pose proof (desk_run _ _ A) as Rn.
  split; intros (i & e & I & D); exists i, e; (split; [exact I|]); (split; [exact D|]); apply Gv; try exact D.
  - assert (F : exists e', In (i, e') (half L (cl_seen (core_of s)))) by (destruct d; [eauto|]; apply nonempty_frame; apply Sc, Sg, Rd; exact (frame_says _ _ _ _ _ _ _ _ Rn (or_introl eq_refl) I)). destruct F as (e' & F). exact (ov_client _ O _ _ F).
  - assert (F : exists e', In (i, e') (half L (gw_seen (core_of s)))) by (destruct d; [eauto|]; apply nonempty_frame; rewrite g_read_as; apply Sg; rewrite <- g_said_as; exact (frame_says _ _ _ _ _ _ _ _ Rn (or_intror eq_refl) I)). destruct F as (e' & F). exact (ov_gate _ O _ _ F).
Qed.
Lemma failed_end jobs t u x i : Run jobs t u x -> failed x i <> None -> x_end x = true.
Proof.
  intros Rn N. assert (Z : x_fail x <> []) by (intros Z; apply N; unfold failed; now rewrite Z). clear N. induction Rn as [x B|t u x a x' es ns Rn IH Ac].
  - unfold begin in B. destruct (start jobs); [|discriminate]. injection B as <-. now destruct Z.
  - destruct (x_fail x) as [|p l] eqn:E; [|exact (proj1 (proj2 (act_fixed _ _ _ _ _ _ Ac) (IH ltac:(discriminate))))]. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in Ac;
      try (unfold c_does, g_does in Ac; repeat match type of Ac with match ?q with _ => _ end = Some _ => destruct q eqn:?; try discriminate Ac end; injection Ac as <- <- <-; cbn in Z |- *; congruence).
    destruct (whole _ _) as [[? ?]|]; [|discriminate]. destruct (answer_of _ _); [discriminate|]. destruct (x_end x && _) eqn:Q; [|discriminate]. injection Ac as <- _ _. apply andb_true_iff in Q as [Q _]. exact Q.
Qed.
Lemma end_shut jobs t u x : Run jobs t u x -> x_end x = true -> x_shut x = true.
Proof.
  induction 1 as [x B|t u x a x' es ns R0 IH Ac]; intros E; [unfold begin in B; destruct (start jobs); [|discriminate]; injection B as <-; discriminate E|].
  destruct (x_end x) eqn:Q; [exact (proj1 (proj1 (act_fixed _ _ _ _ _ _ Ac) (IH eq_refl)))|]. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in Ac;
    try (unfold c_does, g_does in Ac; repeat match type of Ac with match ?q with _ => _ end = Some _ => destruct q eqn:?; try discriminate Ac end; injection Ac as <- <- <-; cbn in E |- *; congruence).
  destruct (x_shut x && _ && _) eqn:G; [|discriminate]. injection Ac as <- _ _. rewrite !andb_true_iff in G. exact (proj1 (proj1 G)).
Qed.
(** Nothing is sent on once the end is read. *)
Lemma end_pairs jobs s s' : Deeds jobs s s' -> x_end (k_x s) = true -> fwd_pairs (k_t s') = fwd_pairs (k_t s).
Proof.
  intros D E. induction D as [|d s1 s2 D IH De]; [reflexivity|]. rewrite <- IH. pose proof (proj1 (gateway_stays _ _ _ (deeds_after _ _ _ D) E)) as E1. destruct d as [a|i]; cbn [deed] in De; [|destruct (may_leave _ _); [|discriminate]; now injection De as <-].
  destruct (minds s1 a); [|discriminate]. destruct (acts _ _ _) as [[[x' es] ns]|] eqn:Ac; [|discriminate]. injection De as <-. cbn [k_t]. rewrite pairs_app. destruct (fwd_pairs es) as [|[i n] l] eqn:P; [apply app_nil_r|exfalso].
  pose proof (act_fwds _ _ _ _ _ _ i n Ac ltac:(rewrite P; now left)) as ->. cbn [acts allowed] in Ac. rewrite E1 in Ac. discriminate Ac.
Qed.
Section Later.
Variables (jobs : list job) (s s' : desk).
Hypothesis A : At jobs s.
Hypothesis O : Over s.
Hypothesis D : Deeds jobs s s'.
Hypothesis C : RightDesk s.
Let A' : At jobs s'.
Proof. destruct A as (z & Oz & Dz). exists z. split; [exact Oz|exact (deeds_trans _ _ _ _ Dz D)]. Qed.
Let Af : After jobs (k_x s) (k_x s') := deeds_after _ _ _ D.
Let Rn : Run jobs (k_t s) (k_u s) (k_x s) := desk_run _ _ A.
Lemma cut_later : Cut s -> Cut s'.
Proof. intros (d & Z). exists d. destruct (cut_over _ _ d A O) as [K1 K2]. destruct (cut_after _ _ _ _ _ d Rn Af) as [S1 S2]. destruct Z as [Z|Z]; [left|right]; apply cut_progress; auto. Qed.
Lemma unserved_later : Unserved s -> Unserved s'.
Proof.
  intros (i & D1 & N & D2). assert (G : given_up (gw_seen (core_of s)) i = true).
  { destruct (has_frame _ _ _ D1) as (e & I). pose proof (ov_gate _ O _ _ I) as G. unfold closed_at in G. now rewrite D2, andb_false_r, orb_false_r in G. }
  exists i. rewrite !(done_stays _ _ _ _ _ _ _ Rn Af G). split; [exact D1|]. split; [|exact D2].
  destruct (ov_requests _ O i D1) as [(n & I)|[S|Lv]]; [destruct (N n I)| |].
  - unfold RTAbort.answer_of in S. destruct (slot (y_g (core_of s)) i) as [a|] eqn:Sl.
    + destruct (slot_event_r _ _ _ _ _ (run_reach _ _ _ _ Rn) Sl) as (e & I & Z & _). assert (Q : e = EOwn i).
      { destruct e as [| | | |j n|j|j n]; try discriminate Z; injection Z as ->; [exfalso|reflexivity|exfalso]; [exact (N n (use_pair _ C _ _ (or_introl I)))|exact (N n (use_pair _ C _ _ (or_intror I)))]. }
      subst e. destruct (deeds_more _ _ _ D) as ((es & E) & _). assert (I' : In (EOwn i) (k_t s')) by (rewrite E; apply in_or_app; now left). pose proof (proj1 (exec_facts _ _ _ (run_reach _ _ _ _ (desk_run _ _ A')))) as F.
      intros n J. apply fwd_pair_in in J as (a1 & b1 & J). apply (fa_true _ _ F) in J. apply (fa_true _ _ F) in I'. destruct J as (_ & fs & bd & q & W & U & _). destruct I' as (fs' & bd' & st & W' & U' & _). rewrite W in W'. injection W' as <- <-. congruence.
    + rewrite (end_pairs _ _ _ D (failed_end _ _ _ _ _ Rn S)). exact N.
  - assert (Lv' : In i (k_left s')) by (destruct (deeds_more _ _ _ D) as (_ & _ & l & ->); apply in_or_app; now left). exact (gv_unsent _ _ (left_stays _ _ _ A' Lv')).
Qed.
Lemma untaken_later : Untaken s -> Untaken s'.
Proof.
  intros (n & I & Q). destruct (log_le _ _ _ (run_reach _ _ _ _ Rn)) as (L1 & L2 & L3). destruct (ov_upstream _ O) as [E|E]; [|lia].
  destruct (gateway_stays _ _ _ Af E) as (_ & Es & _ & El & _). destruct (origin_stays _ _ _ Af (end_shut _ _ _ _ Rn E)) as (_ & Eo). exists n. rewrite Es, El, Eo. auto.
Qed.
Lemma unnamed_later : Unnamed jobs s -> Unnamed jobs s'.
Proof.
  intros (i & m & a & p & b & I & Dn & W). exists i, m, a, p, b. split; [exact I|]. split; [|exact W]. destruct (after_written _ _ _ Asking i Af) as [(z & Z) _].
  change (ended (written (k_x s') Asking i) = true). rewrite Z. change (ended (written (k_x s) Asking i ++ z)) with (RefH2Duo.ended (written (k_x s) Asking i ++ z)). rewrite RefH2Duo.ended_app. change (RefH2Duo.ended (written (k_x s) Asking i) = true) in Dn. now rewrite Dn.
Qed.
Lemma reason_later : Reason jobs s -> Reason jobs s'.
Proof. intros [Z|[Z|[Z|Z]]]; [left; exact (cut_later Z)|right; left; exact (unserved_later Z)|right; right; left; exact (untaken_later Z)|right; right; right; exact (unnamed_later Z)]. Qed.
End Later.
Theorem over_gap_stays jobs s s' : At jobs s -> RightDesk s -> Over s -> TGap J21 (seen s) -> Deeds jobs s s' -> RightDesk s' -> TGap J21 (seen s').
Proof.
  intros A C O G D C'. assert (A' : At jobs s') by (destruct A as (z & Oz & Dz); exists z; split; [exact Oz|exact (deeds_trans _ _ _ _ Dz D)]).
  apply (gap_exactly _ _ A' C'). right. apply (reason_later _ _ _ A O D C). exact (proj1 (over_gap _ _ A C O) G).
Qed.

(** ** A response dropped is not used later
    Of any gateway: the desk alone sees to it. *)
Theorem not_used_again jobs s s' es n : Deeds jobs s s' -> k_t s' = k_t s ++ es -> In n (dropped (k_u s)) -> forall i, ~ In (ERelay i n) es /\ ~ In (EReplace i n) es.
Proof.
  intros D E Dr. assert (Z : ~ In n (uses es)).
  { revert es E. induction D as [|d s1 s2 D IH De]; intros es E; [replace es with (@nil event) by (rewrite <- (app_nil_r (k_t s)) in E at 1; now apply app_inv_head in E); intros []|].
    destruct (deeds_more _ _ _ D) as ((e1 & E1) & (n1 & N1) & _). assert (Dr1 : In n (dropped (k_u s1))) by (rewrite N1, dropped_app; apply in_or_app; now left). specialize (IH _ E1). destruct d as [a|j]; cbn [deed] in De.
    - destruct (minds s1 a) eqn:M; [|discriminate]. destruct (acts _ _ _) as [[[x' e2] nn]|] eqn:Ac; [|discriminate]. injection De as <-. cbn [k_t] in E. rewrite E1, <- app_assoc in E. apply app_inv_head in E. subst es. rewrite uses_app. intros I. apply in_app_or in I as [I|I]; [exact (IH I)|].
      destruct (act_uses _ _ _ _ _ _ _ Ac I) as (i & [-> |(st & ->)]); cbn [minds] in M; exact (held_no _ _ M Dr1).
    - destruct (may_leave _ _); [|discriminate]. injection De as <-. cbn [k_t] in E. rewrite E1 in E. apply app_inv_head in E. now subst es. }
  intros i. split; intros I; apply Z, uses_in; eauto.
Qed.

(** ** What the ends give up hides no wrong pairing (RT-F18)
    Of any gateway: once the answer relayed to the wrong stream is
    written, the conflict is there, whatever is reset, dropped or closed
    before the observation. *)
Lemma answer_row jobs t u x i : Run jobs t u x -> done_on (gw_seen (x_core x)) R i = true -> exists v, In v (w (rsp (hopA_cut (x_core x)))) /\ wi v = (i, 0).
Proof.
  intros Rn Dn. pose proof (run_held _ _ _ _ Rn) as H. pose proof Dn as D0. unfold done_on in D0. rewrite g_said_as in D0. destruct (hd_answer _ _ _ H i) as [Z|(fs & b & _ & _ & Sc)]; [rewrite Z in D0; discriminate D0|].
  destruct (full_heads _ _ _ (RefH2Duo.script_ended _ _ _ Sc D0)) as [H1 H2]. set (l := gw_seen (x_core x)) in *.
  assert (Ik : In i (ones (wholes l))).
  { unfold ones. apply nodup_In. unfold astreams. apply filter_In. split.
    - destruct (has_frame _ _ _ Dn) as (e & I). rewrite map_app. apply in_or_app. right. apply in_map_iff. exists (i, e). split; [reflexivity|]. rewrite half_wholes. apply filter_In. split; [exact I|exact Dn].
    - apply negb_true_iff, Nat.eqb_neq. intros ->. destruct (hd_answer _ _ _ H 0) as [Z|(_ & _ & _ & Dq & _)]; [rewrite Z in D0; discriminate D0|]. destruct (read_full _ _ _ _ H Dq) as (j & Ij & _). destruct (RefH2Safe.numbered_in _ _ _ _ Ij) as (_ & Q & _). lia. }
  assert (Rw : exists v, In v (rinsts (wholes l) i) /\ wi v = (i, 0)).
  { unfold rinsts. rewrite (whole_answer l i), Dn. unfold l. rewrite g_said_as. unfold h2rsp. rewrite H1. cbn [rinst]. destruct (XRun.interim_fs fs); (eexists; split; [now left|reflexivity]). }
  destruct Rw as (v & Iv & Wv). exists v. split; [|exact Wv]. change (In v (rw (wholes l) (ones (wholes l)))). unfold rw. apply in_flat_map. exists i. auto.
Qed.
Theorem wrong_shows jobs t u x i n : Run jobs t u x -> mispaired t i n -> done_on (gw_seen (x_core x)) R i = true -> Assoc J21 (observed_cut t u x).
Proof.
  intros Rn M Dn. destruct (answer_row _ _ _ _ _ Rn Dn) as (v & Iv & Wv). destruct (mispaired_assoc _ _ _ _ _ _ (run_reach _ _ _ _ Rn) M Iv Wv) as (Fc & v1 & b & r1 & kA & kB & I1 & K1 & P1 & Rest). split; [exact Fc|]. exists v1, b, r1, kA, kB. split; [exact I1|]. split; [exact K1|]. split; [|exact Rest].
  change (In (wi v1, Relayed b) (provenance_cut t x)). change (In (wi v1, Relayed b) (provenance t (x_core x))) in P1. unfold provenance, provenance_cut in *. apply in_flat_map in P1 as (v2 & I2 & P1). apply in_flat_map. exists v2. split; [exact I2|]. destruct (wi v2) as [j [|q]]; [|exact P1]. unfold source_cut. destruct (src_of t (x_core x) j); [exact P1|destruct P1].
Qed.
Theorem wrong_stays jobs t u x t' u' x' i n : Run jobs t u x -> mispaired t i n -> done_on (gw_seen (x_core x)) R i = true -> Onward jobs t u x t' u' x' -> TConflict J21 (observed_cut t' u' x').
Proof.
  intros Rn [Rl N] Dn Ow. destruct (onward_run _ _ _ _ _ _ _ Rn Ow) as [Rn' Af]. pose proof (run_reach _ _ _ _ Rn) as X. pose proof (run_reach _ _ _ _ Rn') as X'.
  assert (Pr : exists es, t' = t ++ es) by (clear - Ow; induction Ow as [|t1 u1 x1 a x2 es ns _ (z & ->) _]; [exists []; now rewrite app_nil_r|exists (z ++ es); now rewrite app_assoc]). destruct Pr as (es & ->).
  do 3 right. left. apply (wrong_shows _ _ _ _ i n Rn').
  - split; [unfold relays in *; apply in_or_app; now left|]. intros J. pose proof (fa_true _ _ (proj1 (exec_facts _ _ _ X)) _ Rl) as (q & r0 & a & Fe & _). destruct (got_sent _ _ _ _ _ X Fe) as (Ln & _). destruct (fwd_pair_of _ _ _ _ X Ln) as (k & K).
    assert (K' : In (k, n) (fwd_pairs (t ++ es))) by (rewrite pairs_app; apply in_or_app; now left). rewrite <- (fwd_pair_once _ _ _ _ _ _ X' J K') in K. exact (N K).
  - destruct (after_written _ _ _ Answering i Af) as [(z & Z) _]. unfold done_on in *. rewrite (proj2 (gw_side x i)) in Dn. rewrite (proj2 (gw_side x' i)), Z, RefH2Duo.ended_app. now rewrite Dn.
Qed.
