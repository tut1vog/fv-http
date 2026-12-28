(** * SD-TR: the core candidate on the executions of RTSys

    [TRSync] on the first domain of two hops, where the gateway makes no
    representation.

    - [run_sync]: a joint history is in step exactly if the transaction
      machine accepts the execution; [run_sync_good]: exactly if it is
      [TRJoint.Good].  The candidate changes no verdict here.
    - [run_desync]: Desync is that a response was misdelivered.
    - [conflicts_desync], [safe_desync]: the conflicts of HCC-X v0.2 are
      the Desyncs, neither more nor fewer, and Safe is of executions that
      are settled and in step.
    - [no_tunnel]: neither end of the connection to the origin leaves HTTP;
      this domain has only GET and POST and an origin that does not
      switch. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFSwitch XOneView XTwo
  RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRPlace TRReal TRSettle TRJoint TRJointRun TRHcc TRJointHcc TRSync.
From FvHttp Require HFUri RefClient RefRelay RefLife RTWay RefServer UFinalI UObsC UObsD.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation U0 := RefRelay.upc.
Local Abbreviation O0 := RefLife.origin.
Local Abbreviation U := HFUri.B.
Local Abbreviation hopof y := (g_up (y_g y), y_o y).

(** ** Neither end of the connection to the origin leaves HTTP *)
Lemma origin_open jobs t y : Reach jobs t y -> s_write (y_o y) = WOpen.
Proof.
  induction 1 as [y S|t y m y' es _ IH H _ _|t y c dn _ IH y' _ _]; [|clear -IH H|exact IH].
  - unfold RTSys.start in S. destruct (mux_client jobs); [|discriminate S]. destruct gate_link; [|discriminate S]. injection S as <-. reflexivity.
  - assert (Sv : forall s s' q w, serve s = Some (s', q, w) -> s_write s' = WOpen).
    { intros s s' q w E. unfold serve in E. repeat match type of E with match ?x with _ => _ end = _ => destruct x; try discriminate E end. injection E as <- _ _. reflexivity. }
    destruct m; stepped H; cbn [set_c set_dn set_up set_o settle_with y_g y_o] in *; try exact IH; try (match goal with E : serve _ = Some _ |- _ => exact (Sv _ _ _ _ E) end); unfold o_wrote, o_came; cbn [s_write]; assumption.
Qed.
Lemma plain_method m st : (m = U "GET" \/ m = U "POST") -> 200 <= st -> tunnel m st = false.
Proof. intros M L. unfold tunnel. replace (st =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). destruct M as [->| ->]; reflexivity. Qed.
Section Run.
Variables (jobs : list job) (p : list commit) (s : desk).
Hypothesis W : Walk jobs p s.
Local Abbreviation y := (x_core (k_x s)).
Let Rn := desk_run _ _ (walk_at _ _ _ W).
Let X : Reach jobs (k_t s) y := run_reach _ _ _ _ Rn.
Let Ak : Asked jobs y := run_asked _ _ _ _ Rn.
Lemma no_tunnel t : XRun U0 O0 t (hopof y) -> ~ BadSwitch t.
Proof.
  intros R (t1 & e & t2 & i & m & -> & T & N). apply N. split.
  - intros ->. exfalso. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (xrun_split _ _ _ _ _ R) as ((k1 & s1) & R1 & J). apply jrun_srun in J as [_ K]. cbn [fst snd] in K.
    destruct (xrun_last _ _ _ _ _ R1) as (b0 & R0 & (_ & Eb & _)). assert (M : c_mode k1 = MSwitched) by (destruct T as [(? & ? & ? & ->)|(? & ? & ? & ->)]; unfold xapply in Eb; cbn [kapply] in Eb; injection Eb as -> _; reflexivity).
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R1)) as (K1 & _). destruct (client_switch _ _ K1 M) as (l & j & r & q & G & Q & _ & Tn & _). destruct (client_over _ _ _ (or_introl M) K) as (_ & S1 & _ & G1 & _). rewrite G in G1. rewrite <- S1 in Q.
    assert (Nl : nth_error (c_got (g_up (y_g y))) (len l) = Some (j, r)) by (rewrite G1, nth_error_app2, Nat.sub_diag by lia; reflexivity).
    destruct (got_same _ _ _ X Ak _ _ _ Nl) as (-> & q' & w & _ & Sq & _ & _ & L). rewrite Q in Sq. injection Sq as <-. destruct (sent_solid _ _ _ X Ak _ _ Q) as (_ & _ & Mq). rewrite (plain_method _ _ Mq L) in Tn. discriminate Tn.
  - intros (gs & I). exfalso. apply in_split in I as (a & b & ->). rewrite <- app_assoc in R. cbn [app] in R. change (XsSwitch i gs :: b ++ e :: t2) with ([XsSwitch i gs] ++ (b ++ e :: t2)) in R. rewrite app_assoc in R. destruct (xrun_split _ _ _ _ _ R) as ((k1 & s1) & R1 & J). apply jrun_srun in J as [K _]. cbn [fst snd] in K.
    destruct (xrun_last _ _ _ _ _ R1) as (b0 & R0 & (_ & Eb & _)). assert (M : s_write s1 = WSwitched) by (unfold xapply in Eb; cbn [sapply] in Eb; injection Eb as _ ->; reflexivity).
    destruct (server_over _ _ _ (or_introl M) K) as (Ov & _). rewrite (origin_open _ _ _ X) in Ov. destruct Ov as [E|[E|E]]; discriminate E.
Qed.

(** ** The requests that were written, in order *)
Lemma ids_of_ats c l : sent_at c l = [] -> sent_ids c l = [].
Proof. intros E. apply length_zero_iff_nil. now rewrite sent_ids_len, E. Qed.
Lemma ids_app c l l' : sent_ids c (l ++ l') = sent_ids c l ++ sent_ids c l'.
Proof. apply flat_map_app. Qed.
Lemma ids_events l : sent_ids 0 (all_facts (map Ev l)) = map fst (fwd_pairs l).
Proof. induction l as [|e l IH]; [reflexivity|]. unfold sent_ids, all_facts, fwd_pairs in *. cbn [map flat_map]. rewrite !flat_map_app, map_app, IH. now destruct e. Qed.
End Run.
Lemma ids_walk jobs p s : Walk jobs p s -> sent_ids 0 (all_facts p) = map fst (fwd_pairs (k_t s)).
Proof.
  induction 1 as [s S|p s d s' W IH D]; [unfold open_desk in S; destruct (begin jobs); [|discriminate S]; injection S as <-; reflexivity|].
  rewrite facts_app, ids_app, IH. rewrite (since_grown _ _ (proj1 (deed_more _ _ _ _ D))) at 1. unfold fwd_pairs at 2. rewrite flat_map_app, map_app. f_equal.
  destruct (news_are s s') as (mid & Sm & ->). rewrite !facts_app, !ids_app, ids_events. unfold puts. rewrite (ids_of_ats _ _ (proj1 (note_quiet 0 _))), (ids_of_ats _ _ (proj1 (mid_quiet 0 _ Sm))), (ids_of_ats _ _ (proj1 (put_quiet 0 _))), !app_nil_r. reflexivity.
Qed.
Lemma pairs_num t y : Facts t y -> forall i n, In (i, n) (fwd_pairs t) <-> nth_error (map fst (fwd_pairs t)) n = Some i.
Proof.
  intros F. assert (E : map snd (fwd_pairs t) = seq 0 (len (fwd_pairs t))).
  { pose proof (proj1 (fa_fwds _ _ F)) as Q. assert (Z : map fst (fwds t) = map snd (fwd_pairs t)) by (unfold fwds, fwd_pairs; clear; induction t as [|e t IH]; [reflexivity|]; cbn [flat_map]; rewrite !map_app, IH; now destruct e). rewrite Z in Q. rewrite Q. f_equal. apply (f_equal (@len _)) in Q. rewrite length_map, length_seq in Q. now symmetry. }
  intros i n. split.
  - intros I. apply In_nth_error in I as (k & K). pose proof (map_nth_error snd _ _ K) as K2. rewrite E in K2. assert (Lk : k < len (fwd_pairs t)) by (apply nth_error_Some; now rewrite K). rewrite (nth_error_nth' _ 0) in K2 by (now rewrite length_seq). rewrite seq_nth in K2 by exact Lk. injection K2 as <-. exact (map_nth_error fst _ _ K).
  - intros K. rewrite nth_error_map in K. destruct (nth_error (fwd_pairs t) n) as [[i' n']|] eqn:Q; [|discriminate K]. injection K as ->. pose proof (map_nth_error snd _ _ Q) as K2. rewrite E in K2. assert (Lk : n < len (fwd_pairs t)) by (apply nth_error_Some; now rewrite Q). rewrite (nth_error_nth' _ 0) in K2 by (now rewrite length_seq). rewrite seq_nth in K2 by exact Lk. injection K2 as <-. exact (nth_error_In _ _ Q).
Qed.

(** ** The joint histories of these executions *)
Section Joined.
Variables (jobs : list job) (e : exe) (h : hist).
Hypothesis W : Walk jobs (fst e) (snd e).
Hypothesis H : TRJointHcc.Realizes jobs e h.
Theorem run_link : OK (fst e) -> TransactionLink h.
Proof.
  intros K. destruct e as [p s]. cbn [fst snd] in *. destruct H as (r & Jn). cbn [fst snd] in Jn. pose proof Jn as [A F Xr El Cv]. exists r. split; [exact (actual_account _ _ A)|]. intros v I. apply Cv in I as (i & n & q & r0 & a & -> & Re & G & Sq & _).
  pose proof (desk_run _ _ (walk_at _ _ _ W)) as Rn. pose proof (run_reach _ _ _ _ Rn) as X. pose proof (run_asked _ _ _ _ Rn) as Ak. destruct (exec_facts _ _ _ X) as [Fa _].
  unfold Linked. cbn [relay_of cv_key cv_to]. intros Pl. apply (place_emitted _ (account_run _ _ A)) in Pl. destruct F as (T & M & Rl & Em). apply Em in Pl.
  assert (Pr : In (i, n) (fwd_pairs (k_t s))).
  { destruct (in_dec (fun a b : nat * nat => ltac:(decide equality; apply Nat.eq_dec)) (i, n) (fwd_pairs (k_t s))) as [Y|N]; [exact Y|exfalso]. exact (wrong_not_ok _ _ _ W i n (conj Re N) Pl K). }
  destruct (x_core (k_x s)) as [yc yg yo] eqn:Ec. cbn [y_g y_o] in *. destruct (reads_got _ _ _ _ _ Xr) as (Eg & _). pose proof G as G'. rewrite <- Eg, nth_error_map in G'. destruct (nth_error (reads_in (wire 0 h)) n) as [y0|] eqn:N; [|discriminate G']. injection G' as G1 G2.
  exists y0. split; [reflexivity|]. rewrite G1. destruct T as (e0 & _ & Lg). cbn [app] in Lg. change (st_log start) with (@nil fact) in Lg. cbn [app] in Lg. rewrite Lg, (ids_walk _ _ _ W). exact (proj1 (pairs_num _ _ Fa _ _) Pr).
Qed.
Lemma run_closes : Closes h.
Proof.
  destruct e as [p s]. cbn [fst snd] in *. destruct H as (r & Jn). cbn [fst snd] in Jn. intros l1 v l2 v' E I T Fi. assert (Iv : In v (convs h)) by (rewrite E; apply in_elt). assert (Iv' : In v' (convs h)) by (rewrite E; apply in_or_app; right; now right).
  apply (jn_convs _ _ _ _ _ Jn) in Iv, Iv'. assert (Q : v' = v); [|subst v'; auto]. apply (carried_one s); [exact Iv'|exact Iv|exact T|]. pose proof (desk_run _ _ (walk_at _ _ _ W)) as Rn. pose proof (run_reach _ _ _ _ Rn) as X. destruct (exec_facts _ _ _ X) as [Fa _].
  destruct Iv as (i & n & q & r0 & a & -> & R1 & _). destruct Iv' as (i' & n' & q' & r0' & a' & -> & R2 & _). cbn in T |- *. subst i'. f_equal.
  assert (B1 : In (i, From n) (bases (k_t s))) by (apply bases_in; left; eauto). assert (B2 : In (i, From n') (bases (k_t s))) by (apply bases_in; left; eauto).
  assert (Nd : NoDup (map fst (bases (k_t s)))) by (rewrite bases_fst; exact (fa_once _ _ Fa)). pose proof (nodup_fst _ _ _ _ Nd B1 B2) as Z. now injection Z.
Qed.
(** On the first domain the core candidate says what the joint reference
    of before says: nothing is recoded there. *)
Theorem run_sync : Sync h <-> OK (fst e).
Proof.
  destruct (run_parts _ _ _ W H) as (Bd & T & G & A). split; [intros S; exact (proj1 A (sy_attribution _ S))|]. intros K. split; [exact Bd|now apply A| |now apply run_link|exact G]. split; [exact (proj1 (proj1 (transformation_split h) T))|exact run_closes|].
  intros c. destruct e as [p s]. cbn [fst snd] in *. destruct H as (r & [A' F Xr El Cv]). cbn [fst snd] in *. destruct (Nat.eq_dec c 0) as [->|N]; [exact (no_tunnel _ _ _ W _ Xr)|]. rewrite (El _ N). intros (t1 & x & t2 & ? & ? & E & _). destruct t1; discriminate E.
Qed.
Theorem run_sync_good : Sync h <-> Good h.
Proof. rewrite run_sync. symmetry. exact (run_good _ _ _ W H). Qed.
End Joined.
Theorem run_desync jobs e : Walk jobs (fst e) (snd e) -> (Desync (TRJointHcc.Realizes jobs) e <-> Misdelivered (k_t (snd e)) (x_core (k_x (snd e)))).
Proof.
  intros W. rewrite <- (walk_exactly _ _ _ W). destruct (run_joint _ _ W) as ((h & H) & _). split.
  - intros N K. apply N. exists h. split; [exact H|]. now apply (run_sync _ _ _ W H).
  - intros N (h' & H' & S). apply N. exact (proj1 (run_sync _ _ _ W H') S).
Qed.
(** v0.2 there: its conflicts are the desyncs, neither more nor fewer. *)
Theorem conflicts_desync jobs f : forall e, FDom jobs e -> Shows_ e f -> (UFinalI.FConf f <-> Desync (TRJointHcc.Realizes jobs) e).
Proof.
  intros e D S. pose proof (proj1 (proj1 D)) as W. rewrite (conflicts_exact _ _ _ D S). split; intros N (h & H & G); apply N; exists h; (split; [exact H|]); now apply (run_sync_good _ _ _ W H).
Qed.
Theorem safe_desync jobs f : UFinalI.FSafe f -> forall e, FDom jobs e -> Shows_ e f -> Settled (snd e) /\ InStep (TRJointHcc.Realizes jobs) e.
Proof.
  intros Sf e D S. destruct (safe_joint _ _ Sf e D S) as (St & (h & H & G) & _). split; [exact St|]. exists h. split; [exact H|]. now apply (run_sync_good _ _ _ (proj1 (proj1 D)) H).
Qed.
