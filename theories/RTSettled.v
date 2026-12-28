(** * RT-III-B: what the gateway gives up, bound to the moment it does so

    [RTAbort.ADrop] only makes a note, and [RTAbortObs.ca_drops] looks at
    the stream in the state observed.  So [CorrectAbort] says "is reset
    when observed", not "was reset when the response was dropped", and it
    lets one response be dropped twice, or dropped and then used
    ([RTSettledEx]).  Here the same system is run with a desk that keeps
    what was given up:

    - a response is dropped only when its stream is reset already, it was
      read for the request of that stream, and it was not dropped before;
      a dropped response is not used afterwards;
    - a request may be given up too ([Leave]): one that the gateway has
      read, not sent on and not answered to the end, on a stream that is
      reset.  It is not sent on afterwards.  [RTAbort] has no such act: in
      it a gateway that does nothing yet and one that never will are in
      the same state.

    Nothing of [RTAbort] is changed, and every run of the desk is a run of
    it ([desk_run]).  Main results:

    - [drop_in_time]: at the act that drops a response the stream was
      reset; [desk_correct]: so [ca_drops] is no premise any more;
    - [used_once], [one_fate]: a response is put to use or dropped at most
      once, and in the observation it has at most one disposition;
    - [left_stays]: a request given up stays unsent and unanswered. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2AuditSession HFSeq HFClientConn HFServerConn RefH2Watch RefH2Run XOne XOneView XOneH1B XTwo XTwoHF RTSys RTObs RTGen RTConv RTProxy RTHops RTRight RTRightEx RTAbort RTAbortObs RTStages.
From FvHttp Require HFH2State RefH2Duo.
Import ListNotations.
Local Abbreviation length := List.length.

(** ** The desk *)
Record desk := Desk { k_t : list event; k_u : list note; k_left : list nat; k_x : cut }.
Definition dropped (u : list note) : list nat := flat_map (fun e => match e with NDrop _ n => [n] | _ => [] end) u.
Definition uses (t : list event) : list nat := flat_map (fun e => match e with ERelay _ n | EReplace _ n => [n] | _ => [] end) t.
Definition held (n : nat) (l : list nat) := existsb (Nat.eqb n) l.
Definition minds (s : desk) (a : act) : bool :=
  match a with
  | AStep (GFwd i) => negb (held i (k_left s))
  | AStep (GRelay _ n | GReplace _ n _) => negb (held n (dropped (k_u s)))
  | ADrop i n => given_up (gw_seen (x_core (k_x s))) i && paired_in (k_t s) i n && negb (held n (dropped (k_u s)))
  | _ => true end.
Definition unsent_yet (t : list event) i := negb (existsb (fun p => fst p =? i) (fwd_pairs t)).
Definition may_leave (s : desk) (i : nat) : bool :=
  let l := gw_seen (x_core (k_x s)) in
  given_up l i && done_on l HFH2State.Local i && negb (done_on l HFH2State.Remote i) && unsent_yet (k_t s) i && negb (held i (k_left s)).
Inductive duty := Act (a : act) | Leave (i : nat).
Definition deed (jobs : list job) (d : duty) (s : desk) : option desk :=
  match d with
  | Act a => if minds s a then match acts jobs a (k_x s) with Some (x', es, ns) => Some (Desk (k_t s ++ es) (k_u s ++ ns) (k_left s) x') | None => None end else None
  | Leave i => if may_leave s i then Some (Desk (k_t s) (k_u s) (k_left s ++ [i]) (k_x s)) else None end.
Inductive Deeds (jobs : list job) (s : desk) : desk -> Prop :=
| De_here : Deeds jobs s s
| De_more d s' s'' : Deeds jobs s s' -> deed jobs d s' = Some s'' -> Deeds jobs s s''.
Definition open_desk (jobs : list job) : option desk := option_map (Desk [] [] []) (begin jobs).
Definition At (jobs : list job) (s : desk) := exists s0, open_desk jobs = Some s0 /\ Deeds jobs s0 s.

Lemma held_in n l : held n l = true <-> In n l.
Proof. unfold held. rewrite existsb_exists. split; [intros (m & I & E); apply Nat.eqb_eq in E; now subst|intros I; exists n; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma held_no n l : negb (held n l) = true -> ~ In n l.
Proof. intros N I. apply held_in in I. now rewrite I in N. Qed.
Lemma deeds_trans jobs a b c : Deeds jobs a b -> Deeds jobs b c -> Deeds jobs a c.
Proof. intros A. induction 1 as [|d s' s'' _ IH D]; [exact A|]. exact (De_more _ _ _ _ _ IH D). Qed.
Theorem desk_run jobs s : At jobs s -> Run jobs (k_t s) (k_u s) (k_x s).
Proof.
  intros (s0 & O & D). induction D as [|d s' s'' _ IH D].
  - unfold open_desk in O. destruct (begin jobs) as [x|] eqn:B; [|discriminate]. injection O as <-. exact (R_start _ _ B).
  - destruct d as [a|i]; cbn [deed] in D; [destruct (minds _ _); [|discriminate]; destruct (acts _ _ _) as [[[x' es] ns]|] eqn:A; [|discriminate]; injection D as <-; exact (R_act _ _ _ _ _ _ _ _ IH A)|].
    destruct (may_leave _ _); [|discriminate]. injection D as <-. exact IH.
Qed.
Lemma deeds_after jobs s s' : Deeds jobs s s' -> After jobs (k_x s) (k_x s').
Proof.
  induction 1 as [|d s' s'' _ IH D]; [constructor|]. destruct d as [a|i]; cbn [deed] in D.
  - destruct (minds _ _); [|discriminate]. destruct (acts _ _ _) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. exact (Af_act _ _ _ _ _ _ _ IH A).
  - destruct (may_leave _ _); [|discriminate]. injection D as <-. exact IH.
Qed.
(** What is on record is never taken back. *)
Lemma deed_more jobs d s s' : deed jobs d s = Some s' -> (exists es, k_t s' = k_t s ++ es) /\ (exists ns, k_u s' = k_u s ++ ns) /\ exists l, k_left s' = k_left s ++ l.
Proof.
  destruct d as [a|i]; cbn [deed].
  - destruct (minds _ _); [|discriminate]. destruct (acts _ _ _) as [[[x' es] ns]|]; [|discriminate]. intros [= <-]. cbn. split; [eauto|]. split; [eauto|exists []; now rewrite app_nil_r].
  - destruct (may_leave _ _); [|discriminate]. intros [= <-]. cbn. split; [exists []; now rewrite app_nil_r|]. split; [exists []; now rewrite app_nil_r|eauto].
Qed.
Lemma deeds_more jobs s s' : Deeds jobs s s' -> (exists es, k_t s' = k_t s ++ es) /\ (exists ns, k_u s' = k_u s ++ ns) /\ exists l, k_left s' = k_left s ++ l.
Proof.
  induction 1 as [|d s' s'' _ ((e1 & E1) & (n1 & N1) & (l1 & L1)) D]; [repeat split; exists []; now rewrite app_nil_r|].
  destruct (deed_more _ _ _ _ D) as ((e2 & E2) & (n2 & N2) & (l2 & L2)). rewrite E2, N2, L2, E1, N1, L1, <- !app_assoc. eauto 6.
Qed.
Lemma mirror_app a b : mirror (a ++ b) = mirror a ++ mirror b.
Proof. apply map_app. Qed.
Lemma given_mirror os i : given_up (mirror os) i = given_up os i.
Proof. unfold given_up, mirror. induction os as [|o os IH]; [reflexivity|]. cbn [map existsb]. rewrite IH. now destruct o as [? ? ?|? ? []| |]. Qed.
Lemma given_after jobs x x' i : After jobs x x' -> given_up (gw_seen (x_core x)) i = true -> given_up (gw_seen (x_core x')) i = true.
Proof.
  intros A. unfold gw_seen. rewrite !given_mirror. destruct (after_logs _ _ _ A) as (_ & o2 & _ & _ & A3 & _). unfold g_watch in A3. rewrite A3, given_app. now intros ->.
Qed.

(** ** A dropped response *)
Lemma act_notes jobs a x x' es ns i n : acts jobs a x = Some (x', es, ns) -> In (NDrop i n) ns -> a = ADrop i n /\ x' = x /\ es = [] /\ ns = [NDrop i n].
Proof.
  intros A I. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A;
    try (unfold c_does, g_does in A; repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; now destruct I);
    try (repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; destruct I as [I|[]]; try discriminate I; injection I as -> ->; auto).
Qed.
(** The stream was reset when its response was dropped, not merely by the
    time somebody looks. *)
Theorem drop_in_time jobs s i n : At jobs s -> In (NDrop i n) (k_u s) -> exists s0 s1, At jobs s0 /\ deed jobs (Act (ADrop i n)) s0 = Some s1 /\ Deeds jobs s1 s /\
  given_up (gw_seen (x_core (k_x s0))) i = true /\ In (i, n) (fwd_pairs (k_t s0)) /\ ~ In n (dropped (k_u s0)).
Proof.
  intros (z & O & D). induction D as [|d s' s'' D1 IH D]; intros I.
  - unfold open_desk in O. destruct (begin jobs); [|discriminate]. injection O as <-. destruct I.
  - assert (Old : In (NDrop i n) (k_u s') -> exists s0 s1, At jobs s0 /\ deed jobs (Act (ADrop i n)) s0 = Some s1 /\ Deeds jobs s1 s'' /\ given_up (gw_seen (x_core (k_x s0))) i = true /\ In (i, n) (fwd_pairs (k_t s0)) /\ ~ In n (dropped (k_u s0))).
    { intros J. destruct (IH J) as (s0 & s1 & A & B & C & R). exists s0, s1. split; [exact A|]. split; [exact B|]. split; [exact (De_more _ _ _ _ _ C D)|exact R]. }
    pose proof D as D0. destruct d as [a|j]; cbn [deed] in D.
    + destruct (minds s' a) eqn:M; [|discriminate]. destruct (acts _ _ _) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as D. rewrite <- D in I. cbn [k_u] in I. apply in_app_or in I as [I|I]; [exact (Old I)|].
      destruct (act_notes _ _ _ _ _ _ _ _ A I) as (-> & _). cbn [minds] in M. rewrite !andb_true_iff in M. destruct M as [[M1 M2] M3]. exists s', s''. split; [exists z; auto|]. split; [exact D0|]. split; [constructor|]. split; [exact M1|]. split; [exact (paired_in_ok _ _ _ M2)|exact (held_no _ _ M3)].
    + destruct (may_leave _ _); [|discriminate]. injection D as D. rewrite <- D in I. exact (Old I).
Qed.
(** What makes a gateway right, without a word on drops: the desk sees to
    them. *)
Record RightDesk (s : desk) : Prop := {
  rd_choices : CorrectProxy (k_t s) (x_core (k_x s));
  rd_refuses : forall i a, failed (k_x s) i = Some a -> refusal a;
  rd_waits : forall i n, In (NFail i) (k_u s) -> In (i, n) (fwd_pairs (k_t s)) -> length (c_got (g_up (y_g (x_core (k_x s))))) <= n }.
Theorem desk_correct jobs s : At jobs s -> RightDesk s -> CorrectAbort (k_t s) (k_u s) (k_x s).
Proof.
  intros A [R1 R2 R3]. constructor; [exact R1|exact R2|exact R3|]. intros i n I. destruct (drop_in_time _ _ _ _ A I) as (s0 & s1 & _ & D & Ds & G & P & _).
  pose proof (De_more _ _ _ _ _ (De_here _ _) D) as D1. pose proof (deeds_trans _ _ _ _ D1 Ds) as Dz. split; [|exact (given_after _ _ _ _ (deeds_after _ _ _ Dz) G)].
  destruct (deeds_more _ _ _ Dz) as ((es & E) & _). rewrite E, pairs_app. apply in_or_app. now left.
Qed.
Corollary desk_consistent jobs s : At jobs s -> RightDesk s -> TWF J21 (observed_cut (k_t s) (k_u s) (k_x s)) /\ ~ TConflict J21 (observed_cut (k_t s) (k_u s) (k_x s)).
Proof. intros A R. exact (abort_consistent _ _ _ _ (desk_run _ _ A) (desk_correct _ _ A R)). Qed.

(** ** Each response has one use *)
Lemma uses_app a b : uses (a ++ b) = uses a ++ uses b.
Proof. apply flat_map_app. Qed.
Lemma dropped_app a b : dropped (a ++ b) = dropped a ++ dropped b.
Proof. apply flat_map_app. Qed.
Lemma dropped_in u n : In n (dropped u) <-> exists i, In (NDrop i n) u.
Proof. unfold dropped. rewrite in_flat_map. split; [intros ([i|i m] & I & J); [destruct J|destruct J as [->|[]]; eauto]|intros (i & I); exists (NDrop i n); split; [exact I|now left]]. Qed.
Lemma uses_in t n : In n (uses t) <-> exists i, In (ERelay i n) t \/ In (EReplace i n) t.
Proof.
  unfold uses. rewrite in_flat_map. split; [intros (e & I & J); destruct e; try (now destruct J); destruct J as [->|[]]; eauto|intros (i & [I|I]); eexists; (split; [exact I|now left])].
Qed.
Lemma act_uses jobs a x x' es ns n : acts jobs a x = Some (x', es, ns) -> In n (uses es) -> exists i, a = AStep (GRelay i n) \/ exists st, a = AStep (GReplace i n st).
Proof.
  intros A I. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A;
    try (unfold c_does, g_does in A; repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; now destruct I).
  destruct (allowed x m); [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- <- <-.
  destruct m; stepped S; try (now destruct I); destruct I as [<-|[]]; eauto.
Qed.
(** Nothing dropped is used later. *)
Lemma not_used_later jobs s s' n : Deeds jobs s s' -> In n (dropped (k_u s)) -> In n (uses (k_t s')) -> In n (uses (k_t s)).
Proof.
  intros D Dr. induction D as [|d s' s'' D1 IH D]; [auto|]. intros U. destruct (deeds_more _ _ _ D1) as (_ & (ns & N) & _).
  assert (Dr' : In n (dropped (k_u s'))) by (rewrite N, dropped_app; apply in_or_app; now left).
  destruct d as [a|j]; cbn [deed] in D.
  - destruct (minds s' a) eqn:M; [|discriminate]. destruct (acts _ _ _) as [[[x' es] nn]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_t] in U. rewrite uses_app in U. apply in_app_or in U as [U|U]; [exact (IH U)|exfalso].
    destruct (act_uses _ _ _ _ _ _ _ A U) as (i & [-> |(st & ->)]); cbn [minds] in M; exact (held_no _ _ M Dr').
  - destruct (may_leave _ _); [|discriminate]. injection D as <-. exact (IH U).
Qed.
Lemma dropped_once jobs s : At jobs s -> NoDup (dropped (k_u s)).
Proof.
  intros (z & O & D). induction D as [|d s' s'' D1 IH D].
  - unfold open_desk in O. destruct (begin jobs); [|discriminate]. injection O as <-. constructor.
  - destruct d as [a|j]; cbn [deed] in D; [|destruct (may_leave _ _); [|discriminate]; injection D as <-; exact IH].
    destruct (minds s' a) eqn:M; [|discriminate]. destruct (acts _ _ _) as [[[x' es] nn]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_u]. rewrite dropped_app.
    destruct (dropped nn) as [|n l] eqn:E; [now rewrite app_nil_r|]. assert (I : In n (dropped nn)) by (rewrite E; now left). apply dropped_in in I as (i & I). destruct (act_notes _ _ _ _ _ _ _ _ A I) as (-> & _ & _ & ->).
    injection E as <-. cbn [minds] in M. rewrite !andb_true_iff in M. destruct M as [_ M]. apply once; [exact IH|exact (held_no _ _ M)].
Qed.
Lemma nodup_seconds (l : list (nat * nat)) : NoDup (map fst l) -> (forall i k n, In (i, n) l -> In (k, n) l -> i = k) -> NoDup (map snd l).
Proof.
  induction l as [|[i n] l IH]; intros N U; [constructor|]. cbn [map fst snd] in *. inversion N as [|? ? N1 N2]; subst. constructor; [|apply IH; [exact N2|intros a b m I J; apply (U a b m); now right]].
  intros I. apply in_map_iff in I as ([k m] & E & I). cbn in E. subst m. apply N1. rewrite (U i k n (or_introl eq_refl) (or_intror I)). exact (in_map fst _ _ I).
Qed.
Section Right.
Variables (jobs : list job) (s : desk).
Hypothesis A : At jobs s.
Hypothesis C : RightDesk s.
Local Abbreviation t := (k_t s).
Local Abbreviation x := (k_x s).
Local Abbreviation y := (x_core x).
Let R : Run jobs t (k_u s) x := desk_run _ _ A.
Let X : Reach jobs t y := run_reach _ _ _ _ R.
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let Ca : CorrectAbort t (k_u s) x := desk_correct _ _ A C.
Lemma use_pair i n : In (ERelay i n) t \/ In (EReplace i n) t -> In (i, n) (fwd_pairs t).
Proof. intros [I|I]; [exact (cp_relay _ _ (rd_choices _ C) _ _ I)|exact (cp_replace _ _ (rd_choices _ C) _ _ I)]. Qed.
Lemma uses_once : NoDup (uses t).
Proof.
  set (l := flat_map (fun e => match e with ERelay i n | EReplace i n => [(i, n)] | _ => [] end) t).
  assert (E : uses t = map snd l) by (unfold l, uses; clear; induction t as [|e z IH]; [reflexivity|]; cbn [flat_map]; rewrite map_app, IH; now destruct e).
  rewrite E. apply nodup_seconds.
  - pose proof (fa_once _ _ F) as N. unfold l. clear - N. induction t as [|e z IH]; [constructor|]. cbn [flat_map]. unfold settles in *. cbn [flat_map] in N. rewrite map_app.
    assert (Sub : forall i, In i (map fst (flat_map (fun e => match e with ERelay i n | EReplace i n => [(i, n)] | _ => [] end) z)) -> In i (settles z)).
    { intros i I. apply in_map_iff in I as ([j n] & <- & I). apply in_flat_map in I as (e' & I & J). unfold settles. apply in_flat_map. exists e'. split; [exact I|]. destruct e'; try (now destruct J); destruct J as [J|[]]; injection J as <- _; now left. }
    destruct e; cbn in N |- *; try exact (IH N); inversion N as [|? ? N1 N2]; subst; try exact (IH N2); constructor; auto.
  - intros i k n I J. assert (P : forall i, In (i, n) l -> In (i, n) (fwd_pairs t)) by (intros j Q; unfold l in Q; apply in_flat_map in Q as (e & Q & Z); apply use_pair; destruct e; try (now destruct Z); destruct Z as [Z|[]]; injection Z as <- <-; auto).
    exact (fwd_pair_once _ _ _ _ _ _ X (P _ I) (P _ J)).
Qed.
(** Relayed, replaced or dropped: at most one, and that once. *)
Theorem used_once : NoDup (uses t ++ dropped (k_u s)).
Proof.
  assert (Ap : forall n, In n (uses t) -> ~ In n (dropped (k_u s))).
  { intros n U D. apply dropped_in in D as (i & D). destruct (drop_in_time _ _ _ _ A D) as (s0 & s1 & A0 & Dd & Ds & _ & P0 & _).
    pose proof (De_more _ _ _ _ _ (De_here _ _) Dd) as D01. destruct (deeds_more _ _ _ (deeds_trans _ _ _ _ D01 Ds)) as ((es & Et) & _).
    cbn [deed] in Dd. destruct (minds s0 _); [|discriminate]. destruct (acts _ _ _) as [[[x' es'] ns]|] eqn:Ac; [|discriminate]. injection Dd as Dd.
    assert (Z : x' = k_x s0 /\ es' = [] /\ ns = [NDrop i n] /\ answer_of (k_x s0) i = None) by (cbn [acts] in Ac; destruct (answer_of _ _); [discriminate|]; destruct (fetched _ _); [|discriminate]; injection Ac as <- <- <-; auto). destruct Z as (-> & -> & -> & Na).
    assert (U1 : In n (uses (k_t s0))).
    { replace (k_t s0) with (k_t s1) by (rewrite <- Dd; cbn; apply app_nil_r). apply (not_used_later _ _ _ _ Ds); [|exact U]. rewrite <- Dd. cbn [k_u]. rewrite dropped_app. apply in_or_app. right. now left. }
    pose proof (run_reach _ _ _ _ (desk_run _ _ A0)) as X0. pose proof (proj1 (exec_facts _ _ _ X0)) as F0. apply uses_in in U1 as (k & U1).
    assert (k = i) as ->.
    { apply (fwd_pair_once _ _ _ _ _ n X); [apply use_pair; destruct U1 as [U1|U1]; [left|right]; rewrite Et; apply in_or_app; now left|rewrite Et, pairs_app; apply in_or_app; now left]. }
    unfold RTAbort.answer_of in Na. assert (Sl : exists a, slot (y_g (x_core (k_x s0))) i = Some (i, a)) by (destruct U1 as [U1|U1]; [destruct (fa_true _ _ F0 _ U1) as (? & ? & a & _ & _ & S)|destruct (fa_true _ _ F0 _ U1) as (? & ? & ? & _ & _ & S)]; eauto).
    destruct Sl as (a & Sl). rewrite Sl in Na. discriminate Na. }
  pose proof uses_once as N1. pose proof (dropped_once _ _ A) as N2. revert N1 Ap. generalize (uses t). intros l. induction l as [|n l IH]; intros N1 Ap; [exact N2|]. cbn. inversion N1; subst. constructor; [intros I; apply in_app_or in I as [I|I]; [contradiction|exact (Ap n (or_introl eq_refl) I)]|apply IH; [assumption|intros m I; apply Ap; now right]].
Qed.

(** *** and one disposition in the observation *)
Lemma origin_is n b : origin_of t y n = Some b -> b = (0, n).
Proof.
  intros O. pose proof O as O1. unfold origin_of, read_at in O1. destruct (find _ (gots t)) as [[m sp]|] eqn:Fd; [|discriminate O1]. apply find_some in Fd as [I E]. apply Nat.eqb_eq in E. cbn in E. subst m.
  apply (in_map fst) in I. rewrite (proj1 (fa_gots _ _ F)) in I. apply in_seq in I. destruct (nth_error (c_got (g_up (y_g y))) n) as [[j r]|] eqn:N; [|apply nth_error_None in N; cbn in I; lia].
  destruct (source_found _ _ _ _ _ _ X N) as (S & _ & _). rewrite O in S. now injection S.
Qed.
Lemma fate_of b d : In (b, d) (fates_cut t (k_u s) x) -> exists i n, b = (0, n) /\ In (i, n) (fwd_pairs t) /\
  (d = Replaced /\ In (EReplace i n) t \/ d = Abandoned /\ cut_off y i = true /\ (In (ERelay i n) t \/ In (NDrop i n) (k_u s))).
Proof.
  intros I. unfold fates_cut in I. apply in_app_or in I as [I|I].
  - unfold fates in I. apply in_flat_map in I as (e & I & J). destruct e as [| | | | | |i n]; try (now destruct J). destruct (origin_of t y n) eqn:O; [|destruct J]. destruct J as [J|[]]. injection J as <- <-. exists i, n. split; [exact (origin_is _ _ O)|]. split; [apply use_pair; now right|left; auto].
  - apply in_flat_map in I as ([i n] & I & J). cbn [snd] in J. destruct (origin_of t y n) eqn:O; [|destruct J]. destruct J as [J|[]]. injection J as <- <-. unfold unsent in I. apply filter_In in I as [I Z]. exists i, n. split; [exact (origin_is _ _ O)|].
    assert (Q : In (ERelay i n) t \/ In (NDrop i n) (k_u s)) by (apply in_app_or in I as [I|I]; apply in_flat_map in I as (e & I & J); destruct e; try (now destruct J); destruct J as [J|[]]; injection J as -> ->; auto).
    split; [destruct Q as [Q|Q]; [apply use_pair; now left|exact (proj1 (ca_drops _ _ _ Ca _ _ Q))]|right; auto].
Qed.
(** An upstream response has at most one disposition, and one that was
    relayed to the client whole has none besides. *)
Theorem one_fate b d d' : In (b, d) (fates_cut t (k_u s) x) -> (In (b, d') (fates_cut t (k_u s) x) -> d = d') /\ forall v, ~ In (v, Relayed b) (provenance_cut t x).
Proof.
  intros I. apply fate_of in I as (i & n & -> & P & D). pose proof (fa_once _ _ F) as Os. pose proof used_once as U.
  assert (Rr : forall k, In (EReplace k n) t -> In (ERelay k n) t -> False).
  { intros k I J. pose proof (settled_once _ Os k _ I eq_refl) as E1. pose proof (settled_once _ Os k _ J eq_refl) as E2. congruence. }
  assert (Rd : forall k k', In (EReplace k n) t -> In (NDrop k' n) (k_u s) -> False).
  { intros k k' I J. assert (Iu : In n (uses t)) by (apply uses_in; eauto). assert (Id : In n (dropped (k_u s))) by (apply dropped_in; eauto). apply in_split in Iu as (a & c & E). rewrite E, <- app_assoc in U. apply NoDup_remove_2 in U. apply U. apply in_or_app. right. apply in_or_app. now right. }
  split.
  - intros I'. apply fate_of in I' as (k & m & E & P' & D'). injection E as <-. pose proof (fwd_pair_once _ _ _ _ _ _ X P P') as <-.
    destruct D as [[-> D]|[-> [_ D]]], D' as [[-> D']|[-> [_ D']]]; try reflexivity; exfalso; [destruct D'|destruct D]; eauto.
  - intros v V. apply cut_relayed in V. pose proof V as V0. unfold provenance in V0. apply in_flat_map in V0 as (w & Iw & V0). destruct (wi w) as [k [|o]] eqn:W; [|destruct V0]. destruct (src_of t y k); [|destruct V0]. destruct V0 as [V0|[]]. injection V0 as <- _. rewrite <- W in V.
    destruct (source_relay _ _ _ _ _ X V (gate_write _ _ Iw)) as (k' & m & Rl & W' & _ & E & _). rewrite W in W'. injection W' as <-. injection E as <-.
    pose proof (fwd_pair_once _ _ _ _ _ _ X P (use_pair _ _ (or_introl Rl))) as <-. destruct D as [[_ D]|[_ [Z _]]]; [exact (Rr _ D Rl)|].
    apply (a_wr _ _ _ (run_ends _ _ _ _ R Ca)) in Iw as (i' & fs & bd & _ & Dn & ->). cbn in W. injection W as ->. unfold cut_off in Z. rewrite Dn in Z. now rewrite andb_false_r in Z.
Qed.
End Right.

(** ** A request given up *)
Lemma gw_side x i : project i (half HFH2State.Local (gw_seen (x_core x))) = read x Asking i /\ project i (half HFH2State.Remote (gw_seen (x_core x))) = written x Answering i.
Proof. unfold gw_seen. now rewrite mirror_half, turned_half. Qed.
Lemma done_stays jobs t u x x' i d : Run jobs t u x -> After jobs x x' -> given_up (gw_seen (x_core x)) i = true -> done_on (gw_seen (x_core x')) d i = done_on (gw_seen (x_core x)) d i.
Proof.
  intros R A G. unfold gw_seen in G. rewrite given_mirror in G. destruct (cut_stays _ _ _ _ _ i HFH2State.Local R A) as [_ Gl]. destruct (cut_stays _ _ _ _ _ i HFH2State.Remote R A) as [_ Gr]. specialize (Gl G). specialize (Gr G).
  unfold done_on. destruct (gw_side x i) as [E1 E2], (gw_side x' i) as [E1' E2']. destruct d; [rewrite E1, E1'|rewrite E2, E2']; f_equal; [exact Gr|exact Gl].
Qed.
Lemma act_fwds jobs a x x' es ns i n : acts jobs a x = Some (x', es, ns) -> In (i, n) (fwd_pairs es) -> a = AStep (GFwd i).
Proof.
  intros A I. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A;
    try (unfold c_does, g_does in A; repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; now destruct I).
  destruct (allowed x m); [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- <- <-.
  destruct m; stepped S; try (now destruct I); destruct I as [I|[]]; now injection I as -> _.
Qed.
Record Given (s : desk) (i : nat) : Prop := {
  gv_reset : given_up (gw_seen (x_core (k_x s))) i = true;
  gv_read : done_on (gw_seen (x_core (k_x s))) HFH2State.Local i = true;
  gv_unsaid : done_on (gw_seen (x_core (k_x s))) HFH2State.Remote i = false;
  gv_unsent : forall n, ~ In (i, n) (fwd_pairs (k_t s)) }.
Lemma unsent_ok t i : unsent_yet t i = true -> forall n, ~ In (i, n) (fwd_pairs t).
Proof. unfold unsent_yet. intros N n I. apply negb_true_iff in N. rewrite (proj2 (existsb_exists _ _)) in N; [discriminate|]. exists (i, n). split; [exact I|apply Nat.eqb_refl]. Qed.
Theorem left_stays jobs s i : At jobs s -> In i (k_left s) -> Given s i.
Proof.
  intros (z & O & D). induction D as [|d s' s'' D1 IH D]; intros I.
  - unfold open_desk in O. destruct (begin jobs); [|discriminate]. injection O as <-. destruct I.
  - pose proof (desk_run _ _ (ex_intro _ z (conj O D1))) as R. destruct d as [a|j]; cbn [deed] in D.
    + destruct (minds s' a) eqn:M; [|discriminate]. destruct (acts _ _ _) as [[[x' es] nn]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_left] in I. destruct (IH I) as [G1 G2 G3 G4]. pose proof (Af_act _ _ _ _ _ _ _ (Af_here _ _) A) as Af.
      constructor; cbn [k_x k_t]; [exact (given_after _ _ _ _ Af G1)|now rewrite (done_stays _ _ _ _ _ _ _ R Af G1)|now rewrite (done_stays _ _ _ _ _ _ _ R Af G1)|].
      intros n Q. rewrite pairs_app in Q. apply in_app_or in Q as [Q|Q]; [exact (G4 n Q)|]. rewrite (act_fwds _ _ _ _ _ _ _ _ A Q) in M. exact (held_no _ _ M I).
    + destruct (may_leave s' j) eqn:M; [|discriminate]. injection D as <-. cbn [k_left] in I. apply in_app_or in I as [I|[<-|[]]]; [destruct (IH I); constructor; assumption|].
      unfold may_leave in M. rewrite !andb_true_iff in M. destruct M as [[[[M1 M2] M3] M4] _]. apply negb_true_iff in M3. constructor; [exact M1|exact M2|exact M3|exact (unsent_ok _ _ M4)].
Qed.
(** The gap of a request given up is for good: whatever the system does
    next.  Without [Leave] it need not be ([RTSettledEx.unsent_recovers]). *)
Theorem left_gap jobs s s' i : At jobs s -> In i (k_left s) -> Deeds jobs s s' -> RightDesk s' -> TGap J21 (observed_cut (k_t s') (k_u s') (k_x s')).
Proof.
  intros A I D C. assert (A' : At jobs s') by (destruct A as (z & O & D0); exists z; split; [exact O|exact (deeds_trans _ _ _ _ D0 D)]).
  assert (I' : In i (k_left s')) by (destruct (deeds_more _ _ _ D) as (_ & _ & l & ->); apply in_or_app; now left).
  destruct (left_stays _ _ _ A' I') as [_ G2 G3 G4]. exact (unserved_gap _ _ _ _ i (desk_run _ _ A') (desk_correct _ _ A' C) G2 G4 G3).
Qed.
