(** * RT-III-B: gaps that are for good, and where the evidence is lost

    [RTAbortObs] gives three causes of a gap in the state observed.  Here,
    of every run:

    - which of them are for good, and by what fact of the execution:
      [cut_gap_stays] (the stream was reset at the end that has the
      partial message), [untaken_gap_stays] (the gateway has read the end
      of the connection), [RTSettled.left_gap] (the gateway has given the
      request up), [unserved_gap_stays] (the stream is reset and the
      connection upstream is over);
    - what HCC-X v0.1 can say of each, whatever is written in the fields
      that are free: [part_unknown], [request_needs_fate],
      [untaken_needs_abort].  These speak of any observation, not of ours;
    - for a message cut short, what our own flags add: [observed_over]
      counts a direction as recorded when each message in it is whole or
      over.  It is never a conflict ([over_consistent]).  What it does not
      say is that something was cut ([RTCutEx.half_forgotten]), so it is
      no replacement for [observed_cut]; [cuts] is the record that it
      lacks, and [cuts_true] what holds of it.

    HCC-X v0.1 is not changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2AuditSession HFSeq HFClientConn HFServerConn RefH2Watch RefH2Run XOne XOneView XOneDec XOneH1B XOneH2 XTwo XTwoHF RTSys RTObs RTGen RTConv RTProxy RTHops RTRight RTAbort RTAbortObs RTStages RTSettled.
From FvHttp Require HFH2State RefH2Duo RefH2Safe.
Import ListNotations.
Local Abbreviation length := List.length.
Local Abbreviation upstream x := (g_up (y_g (x_core x))).
Local Abbreviation origin x := (y_o (x_core x)).

(** ** Gaps for good *)
(** A message begun and not ended in the log [l], on a stream that is
    reset there. *)
Definition cut_short (l : list observation) (d : HFH2State.direction) := exists i e, In (i, e) (half d l) /\ done_on l d i = false /\ given_up l i = true.
Lemma cut_progress l d : cut_short l d -> in_progress l d.
Proof. intros (i & e & I & D & _). exists i, e. auto. Qed.
Lemma half_app d a b : half d (a ++ b) = half d a ++ half d b.
Proof. apply flat_map_app. Qed.
Lemma cut_after jobs t u x x' d : Run jobs t u x -> After jobs x x' ->
  (cut_short (cl_seen (x_core x)) d -> cut_short (cl_seen (x_core x')) d) /\ (cut_short (gw_seen (x_core x)) d -> cut_short (gw_seen (x_core x')) d).
Proof.
  intros R A. destruct (after_logs _ _ _ A) as (o1 & o2 & A1 & _ & A3 & _). split; intros (i & e & I & D & G); exists i, e.
  - destruct (cut_stays _ _ _ _ _ i d R A) as [K _]. specialize (K G). change (cl_seen (x_core x')) with (w_seen (c_watch (x_core x'))). change (cl_seen (x_core x)) with (w_seen (c_watch (x_core x))) in *.
    split; [rewrite A1, half_app; apply in_or_app; now left|]. split; [unfold done_on in *; now rewrite K|]. rewrite A1, given_app, G. reflexivity.
  - split; [|split; [now rewrite (done_stays _ _ _ _ _ _ d R A G)|exact (given_after _ _ _ _ A G)]].
    unfold gw_seen in *. change (watch_of (y_g (x_core x'))) with (g_watch (x_core x')). change (watch_of (y_g (x_core x))) with (g_watch (x_core x)) in I. rewrite A3, mirror_app, half_app. apply in_or_app. now left.
Qed.
Theorem cut_gap_stays jobs t u x t' u' x' d : Run jobs t u x -> cut_short (cl_seen (x_core x)) d \/ cut_short (gw_seen (x_core x)) d ->
  After jobs x x' -> Run jobs t' u' x' -> CorrectAbort t' u' x' -> TGap J21 (observed_cut t' u' x').
Proof.
  intros R C A R' Ca. destruct (cut_after _ _ _ _ _ d R A) as [Kc Kg]. apply (cut_message_gap _ _ _ _ d R' Ca). destruct C as [C|C]; [left|right]; apply cut_progress; auto.
Qed.
(** On the closed connection: the end is read, the request was written
    whole and never taken. *)
Theorem untaken_gap_stays jobs t u x t' u' x' n : Run jobs t u x -> x_end x = true -> length (s_log (origin x)) <= n < length (c_sent (upstream x)) -> c_left (upstream x) = [] ->
  After jobs x x' -> Run jobs t' u' x' -> CorrectAbort t' u' x' -> TGap J21 (observed_cut t' u' x').
Proof.
  intros R E L Lf A R' Ca. assert (Sh : x_shut x = true).
  { clear - R E. induction R as [x B|t u x a x' es ns R IH Ac]; [unfold begin in B; destruct (start jobs); [|discriminate]; injection B as <-; discriminate E|].
    destruct (x_end x) eqn:Q; [exact (proj1 (proj1 (act_fixed _ _ _ _ _ _ Ac) (IH eq_refl)))|]. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in Ac;
      try (unfold c_does, g_does in Ac; repeat match type of Ac with match ?q with _ => _ end = Some _ => destruct q eqn:?; try discriminate Ac end; injection Ac as <- <- <-; cbn in E |- *; congruence).
    destruct (x_shut x && _ && _) eqn:G; [|discriminate]. injection Ac as <- _ _. rewrite !andb_true_iff in G. exact (proj1 (proj1 G)). }
  destruct (gateway_stays _ _ _ A E) as (_ & Es & _ & El & _). refine (untaken_gap _ _ _ _ n R' Ca _ _); [rewrite Es; split; [exact (never_taken _ _ _ _ A Sh (proj1 L))|exact (proj2 L)]|now rewrite El].
Qed.
(** A request read, not sent on and not answered to the end, once its
    stream is reset and the connection upstream over: there is no way left
    to serve it. *)
Inductive Onward (jobs : list job) (t : list event) (u : list note) (x : cut) : list event -> list note -> cut -> Prop :=
| On_here : Onward jobs t u x t u x
| On_act t1 u1 x1 a x2 es ns : Onward jobs t u x t1 u1 x1 -> acts jobs a x1 = Some (x2, es, ns) -> Onward jobs t u x (t1 ++ es) (u1 ++ ns) x2.
Lemma onward_run jobs t u x t' u' x' : Run jobs t u x -> Onward jobs t u x t' u' x' -> Run jobs t' u' x' /\ After jobs x x'.
Proof. intros R. induction 1 as [|t1 u1 x1 a x2 es ns _ [I1 I2] A]; [split; [exact R|constructor]|split; [exact (R_act _ _ _ _ _ _ _ _ I1 A)|exact (Af_act _ _ _ _ _ _ _ I2 A)]]. Qed.
Theorem unserved_gap_stays jobs t u x t' u' x' i : Run jobs t u x -> x_end x = true -> given_up (gw_seen (x_core x)) i = true ->
  done_on (gw_seen (x_core x)) HFH2State.Local i = true -> done_on (gw_seen (x_core x)) HFH2State.Remote i = false -> (forall n, ~ In (i, n) (fwd_pairs t)) ->
  Onward jobs t u x t' u' x' -> CorrectAbort t' u' x' -> TGap J21 (observed_cut t' u' x').
Proof.
  intros R E G D1 D2 N O Ca. destruct (onward_run _ _ _ _ _ _ _ R O) as [R' A].
  assert (N' : forall n, ~ In (i, n) (fwd_pairs t')).
  { clear Ca. revert R' A. induction O as [|t1 u1 x1 a x2 es ns O IH Ac]; intros R' A n I; [exact (N n I)|]. destruct (onward_run _ _ _ _ _ _ _ R O) as [R1 A1]. rewrite pairs_app in I. apply in_app_or in I as [I|I]; [exact (IH R1 A1 n I)|].
    pose proof (act_fwds _ _ _ _ _ _ _ _ Ac I) as ->. cbn [acts allowed] in Ac. rewrite (proj1 (gateway_stays _ _ _ A1 E)) in Ac. discriminate Ac. }
  apply (unserved_gap _ _ _ _ i R' Ca); [now rewrite (done_stays _ _ _ _ _ _ _ R A G)|exact N'|now rewrite (done_stays _ _ _ _ _ _ _ R A G)].
Qed.

(** ** What HCC-X v0.1 can say
    Of any observation, whatever its other fields hold. *)
(** 1. A record whose content is not known is not full. *)
Theorem part_unknown (o : @obs view1) v : In v (w (rqs o)) \/ In v (w (rsp o)) -> vc (wv v) = None -> ~ Complete vfull1 final1 o.
Proof.
  intros I N [(_ & _ & _ & _ & _ & _ & _ & [Fq _] & [Fr _]) _]. assert (F : vfull1 (wv v)) by (destruct I as [I|I]; auto). unfold vfull1 in F. tauto.
Qed.
(** 2. A request that was read is either sent on or answered by the proxy
    itself, with a final response that it wrote.  No other field helps:
    not the dispositions, nor the proxy's own requests, nor a flag. *)
Theorem request_needs_fate {HA HB VA VB} (J : judge HA HB VA VB) (o : two HA HB) i : In i (rkeys (rqs (oa J o))) -> (forall n, ~ In (i, n) (fq o)) -> (forall v, In v (w (rsp (oa J o))) -> wk v <> Some i) -> ~ TComplete J o.
Proof. intros I F N (_ & _ & _ & _ & _ & K & _). destruct (K i I) as [(n & X)|(v & X & Y & _)]; [exact (F n X)|exact (N v X Y)]. Qed.
(** 3. A request that was written and not taken: complete only if its
    writer aborted it, or the connection's own 408 answered it. *)
Theorem untaken_needs_abort (o : hobs) n : In n (wkeys (rqs (xone o))) -> ~ In n (rkeys (rqs (xone o))) -> (forall k, ~ Res408 o k) -> HComplete o -> lookup (hcq o) n = Some Aborted.
Proof. intros I N Q (_ & _ & (_ & _ & K & _)). destruct (K n I) as [(X & _)|(_ & [X|X])]; [now destruct N|exact X|now destruct (Q n)]. Qed.

(** ** A message cut short: the flags and the missing record *)
(** Every message of the direction is whole, or its stream is reset. *)
Definition accounted (l : list observation) (d : HFH2State.direction) : bool := forallb (fun x => done_on l d (fst x) || given_up l (fst x)) (half d l).
Lemma told_accounted l d : told l d = true -> accounted l d = true.
Proof. unfold told, none_partial, accounted. rewrite andb_true_iff, !forallb_forall. intros [_ H] x I. now rewrite (H x I). Qed.
Definition flagged (qw qr rw rr : bool) (o : @obs view1) := Obs (Dir (w (rqs o)) (r (rqs o)) qw qr) (Dir (w (rsp o)) (r (rsp o)) rw rr) (cq o) (cr o) (sq o) (sr o) (pc o) (ps o).
Definition hopA_over (y : core) :=
  flagged (accounted (cl_seen y) HFH2State.Local) (accounted (gw_seen y) HFH2State.Local) (accounted (gw_seen y) HFH2State.Remote) (accounted (cl_seen y) HFH2State.Remote) (hopA_cut y).
Definition observed_over (t : list event) (u : list note) (x : cut) : two (@obs view1) hobs :=
  let o := observed_cut t u x in Two (hopA_over (x_core x)) (tb o) (fq o) (fqc o) (fo o) (fr o) (frc o) (fx o) (fd o).
Section Flags.
Variables (jobs : list job) (S : nat -> option (list field * bytes)) (y : core).
Hypothesis H : Ends jobs S y.
Variables f1 f2 f3 f4 : bool.
Let o := flagged f1 f2 f3 f4 (hopA_cut y).
(** What a reader has whole its writer has written whole; no conflict on
    this hop rests on a flag. *)
Lemma flags_consistent : ~ Conflict vok1 final1 o.
Proof.
  destruct (a_dir_nodup y) as (N1 & N2 & N3 & N4).
  intros [A|[A|[A|[A|[A|A]]]]].
  - revert A. apply noconf_dir; [exact N1|exact (delivered_once (creq (wholes (gw_seen y)) (ones (wholes (gw_seen y)))) _ true true N2)|]. intros v I. apply (a_rq _ _ _ H) in I as (n & i & j & Ij & D & ->). left. exists (Wr (i, 0) (Some i) (qv j)).
    split; [apply (a_wq _ _ _ H); exists i, j; split; [exact Ij|split; [exact (proj1 (en_gw_asks _ _ _ H _ D))|reflexivity]]|]. split; [reflexivity|]. split; [reflexivity|]. apply vok1_refl.
  - revert A. apply noconf_dir; [exact N3|exact (delivered_once (rw (wholes (cl_seen y)) (ones (wholes (cl_seen y)))) _ true true N4)|]. intros v I. apply (a_rr _ _ _ H) in I as (n & i & fs & b & Si & D & ->). left. exists (Wr (i, 0) (Some i) (fnview fs b [])).
    split; [apply (a_wr _ _ _ H); exists i, fs, b; split; [exact Si|split; [exact (proj1 (en_cl_answers _ _ _ H _ D))|reflexivity]]|]. split; [reflexivity|]. split; [reflexivity|]. apply vok1_refl.
  - destruct A as [(_ & i & I & N)|(_ & i & I & N)]; apply N.
    + unfold wkeys in I. apply keys_w in I as (v & I & K). apply (a_wr _ _ _ H) in I as (i' & fs & b & _ & D & ->). injection K as ->. apply (a_rkeys _ _ _ H). exact (proj1 (en_gw_answers _ _ _ H _ D)).
    + unfold rkeys in I. apply keys_r in I as (v & I & K). apply (a_rr _ _ _ H) in I as (n & i' & fs & b & _ & D & ->). injection K as ->. apply (a_wkeys _ _ _ H). exact (proj1 (proj2 (en_cl_answers _ _ _ H _ D))).
  - apply (hop_a_consistent _ _ _ H). right. right. right. left. exact A.
  - apply (hop_a_consistent _ _ _ H). do 4 right. left. exact (closing_ends _ _ _ _ A).
  - apply (hop_a_consistent _ _ _ H). do 5 right. exact (closing_ends _ _ _ _ A).
Qed.
End Flags.
(** Counting the direction of a cut message as recorded makes no lawful
    run a conflict. *)
Theorem over_consistent jobs t u x : Run jobs t u x -> CorrectAbort t u x -> TWF J21 (observed_over t u x) /\ ~ TConflict J21 (observed_over t u x).
Proof.
  intros R C. destruct (abort_consistent _ _ _ _ R C) as [W N]. pose proof (run_ends _ _ _ _ R C) as En. split; [exact W|]. intros Z. unfold TConflict in Z. destruct Z as [[Z|Z]|[Z|[Z|[Z|[Z|[Z|[Z|Z]]]]]]].
  - exact (flags_consistent _ _ _ En _ _ _ _ Z).
  - apply N. left. right. exact Z.
  - apply N. right. left. exact Z.
  - apply N. do 2 right. left. exact Z.
  - apply N. do 3 right. left. exact Z.
  - apply N. do 4 right. left. exact Z.
  - destruct Z as (i & n & I & [Z|(_ & Z)]); [apply N; do 5 right; left; exists i, n; auto|]. apply Z. apply (a_rkeys _ _ _ En). exact (gate_asked _ _ _ _ _ _ R I).
  - apply N. do 6 right. left. exact Z.
  - apply N. do 7 right. exact Z.
Qed.

(** A message that may still go on keeps the gap: only an end that has
    seen the reset counts its part as all there will be. *)
Theorem over_open_gap jobs t u x : Run jobs t u x -> CorrectAbort t u x ->
  (exists d, accounted (cl_seen (x_core x)) d = false \/ accounted (gw_seen (x_core x)) d = false) -> TGap J21 (observed_over t u x).
Proof.
  intros R C (d & P). destruct (over_consistent _ _ _ _ R C) as [W N]. split; [exact W|]. split; [exact N|]. intros [[Ev _] _]. destruct Ev as (_ & [Q1 Q2] & [R1 R2] & _).
  change (accounted (cl_seen (x_core x)) HFH2State.Local = true) in Q1. change (accounted (gw_seen (x_core x)) HFH2State.Local = true) in Q2. change (accounted (gw_seen (x_core x)) HFH2State.Remote = true) in R1. change (accounted (cl_seen (x_core x)) HFH2State.Remote = true) in R2.
  destruct P as [P|P]; destruct d; congruence.
Qed.

(** *** The record that is missing
    For each stream reset at an end, and each direction, what that end had
    of a message that it does not have to the end. *)
Record piece_of := Piece_of { q_way : way; q_reads : bool; q_stream : nat; q_got : list HFH2Frames.event }.
Definition cuts_in (w : way) (reads : bool) (l : list observation) (d : HFH2State.direction) : list piece_of :=
  map (fun i => Piece_of w reads i (project i (half d l))) (filter (fun i => negb (done_on l d i) && given_up l i) (nodup Nat.eq_dec (map fst (half d l)))).
Definition cuts (x : cut) : list piece_of :=
  cuts_in Asking false (writer_log x Asking) HFH2State.Local ++ cuts_in Asking true (reader_log x Asking) HFH2State.Remote ++
  cuts_in Answering false (writer_log x Answering) HFH2State.Local ++ cuts_in Answering true (reader_log x Answering) HFH2State.Remote.
Lemma cuts_in_spec w b l d p : In p (cuts_in w b l d) <-> q_way p = w /\ q_reads p = b /\ q_got p = project (q_stream p) (half d l) /\ In (q_stream p) (map fst (half d l)) /\ done_on l d (q_stream p) = false /\ given_up l (q_stream p) = true.
Proof.
  unfold cuts_in. rewrite in_map_iff. split.
  - intros (i & <- & I). apply filter_In in I as [I G]. apply nodup_In in I. apply andb_true_iff in G as [G1 G2]. apply negb_true_iff in G1. cbn. auto 8.
  - intros (E1 & E2 & E3 & I & D & G). exists (q_stream p). split; [destruct p; cbn in *; congruence|]. apply filter_In. split; [now apply nodup_In|]. now rewrite D, G.
Qed.
(** Each entry is what that end had, for good: a beginning of what the
    writer has generated, and at the reader a beginning of what was
    written.  Its stream was reset at that end. *)
Theorem cuts_true jobs t u x p : Run jobs t u x -> In p (cuts x) ->
  let log := if q_reads p then reader_log x (q_way p) else writer_log x (q_way p) in
  given_up log (q_stream p) = true /\ RefH2Duo.ended (q_got p) = false /\
  q_got p = (if q_reads p then read x (q_way p) (q_stream p) else written x (q_way p) (q_stream p)) /\
  (exists z, written x (q_way p) (q_stream p) = q_got p ++ z) /\
  (forall x', After jobs x x' -> (if q_reads p then read x' (q_way p) (q_stream p) else written x' (q_way p) (q_stream p)) = q_got p).
Proof.
  intros R I. assert (K : exists w b, q_way p = w /\ q_reads p = b /\ q_got p = project (q_stream p) (half (if b then HFH2State.Remote else HFH2State.Local) (if b then reader_log x w else writer_log x w)) /\ done_on (if b then reader_log x w else writer_log x w) (if b then HFH2State.Remote else HFH2State.Local) (q_stream p) = false /\ given_up (if b then reader_log x w else writer_log x w) (q_stream p) = true).
  { unfold cuts in I. rewrite !in_app_iff in I. destruct I as [I|[I|[I|I]]]; apply cuts_in_spec in I as (E1 & E2 & E3 & _ & D & G); [exists Asking, false|exists Asking, true|exists Answering, false|exists Answering, true]; auto 8. }
  destruct K as (w & b & E1 & E2 & E3 & D & G). cbv zeta. rewrite E1, E2. split; [exact G|]. destruct (stages _ _ _ _ w (q_stream p) R) as (P & (z & Z) & _). unfold done_on in D. rewrite <- E3 in D. split; [exact D|].
  assert (St : forall x', After jobs x x' -> (if b then read x' w (q_stream p) = read x w (q_stream p) else written x' w (q_stream p) = written x w (q_stream p))).
  { intros x' A. destruct (stopped_stays _ _ _ _ _ w (q_stream p) R A) as [K1 K2]. destruct b; [apply K2|apply K1]; unfold stopped; rewrite G; apply orb_true_r. }
  destruct b; (split; [exact E3|]); (split; [|intros x' A; rewrite E3; exact (St x' A)]); rewrite E3.
  - change (project (q_stream p) (half HFH2State.Remote (reader_log x w))) with (read x w (q_stream p)). exists (z ++ transit x w (q_stream p)). now rewrite P, Z, app_assoc.
  - exists []. now rewrite app_nil_r.
Qed.
(** Nothing cut short is left out: a direction that is accounted for has
    each message whole or in [cuts]. *)
Theorem cuts_all x w i : (project i (half HFH2State.Local (writer_log x w)) <> [] -> accounted (writer_log x w) HFH2State.Local = true -> done_on (writer_log x w) HFH2State.Local i = true \/ In (Piece_of w false i (written x w i)) (cuts x)) /\
  (project i (half HFH2State.Remote (reader_log x w)) <> [] -> accounted (reader_log x w) HFH2State.Remote = true -> done_on (reader_log x w) HFH2State.Remote i = true \/ In (Piece_of w true i (read x w i)) (cuts x)).
Proof.
  assert (K : forall l d b, project i (half d l) <> [] -> accounted l d = true -> done_on l d i = true \/ In (Piece_of w b i (project i (half d l))) (cuts_in w b l d)).
  { intros l d b N A. destruct (done_on l d i) eqn:D; [now left|right]. assert (I : In i (map fst (half d l))).
    { clear - N. induction (half d l) as [|[j e] z IH]; [now destruct N|]. cbn [map fst]. unfold project in *. cbn [flat_map] in N. unfold for_stream in N at 1. cbn [fst snd] in N. destruct (Nat.eqb_spec i j) as [->|]; [now left|right; exact (IH N)]. }
    apply cuts_in_spec. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|]. split; [exact D|]. unfold accounted in A. rewrite forallb_forall in A. apply in_map_iff in I as ([j e] & E & I). cbn in E. subst j. specialize (A _ I). cbn [fst] in A. now rewrite D in A. }
  unfold cuts. split; intros N A.
  - destruct (K _ _ false N A) as [D|I]; [now left|right]. rewrite !in_app_iff. destruct w; auto.
  - destruct (K _ _ true N A) as [D|I]; [now left|right]. rewrite !in_app_iff. destruct w; auto.
Qed.
