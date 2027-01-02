(** * DELTA-O95 (file CacheOld): which executions follow the order

    [CacheWorld.qhist] is [CapWorld.chist] with a queue for each worker.  Here is
    the other direction, for executions of the layers below that have no workers
    and no clock.

    - [queue]: the queue of the one worker of the proxy, read from the states of
      the programs alone;
    - [Fair]: what one step has to keep: an attempt takes the head, or opens a
      connection if the queue is empty; a connection in the queue is closed only
      behind something that arrived;
    - [good_step]: one more step of an execution that stands at time 0, with any
      change of the queue that the rules allow;
    - [line_enters]: an execution of [TcpWorld.lhist] that is fair, and within
      the limits, is one of [qhist], with the same queue.  As in [LifeOld]: the
      states of the programs are the same, and a timeout that was noted is a
      trouble of nginx itself here;
    - [counts_last]: of the counts it is enough to look at the last state.

    No room is made in such an execution ([CacheTwo] has one where it is).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld TcpFacts LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime CapOld CacheWorld CacheFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The queue of one worker, from the states *)
Definition idle_b (w : oworld) (c : nat) : bool := match con_o w c with Some u => X.u_open u && match user w c with None => true | _ => false end | None => false end.
Definition idles (w : oworld) : list nat := filter (idle_b w) (seq 0 (len (m_cs (o_px w)))).
Fixpoint queue (h : nat -> oworld) (n : nat) : list nat := match n with 0 => [] | S n => line_next (idle_b (h (S n))) (idles (h (S n))) (queue h n) end.
Lemma idle_con w c : idle_b w c = true -> c < len (m_cs (o_px w)).
Proof. unfold idle_b, con_o. destruct (nth_error _ c) eqn:E; [|discriminate]. intros _. apply nth_error_Some. congruence. Qed.
Lemma idles_in w c : In c (idles w) <-> idle_b w c = true.
Proof. unfold idles. rewrite filter_In, in_seq. split; [tauto|]. intros I. split; [|exact I]. pose proof (idle_con _ _ I). lia. Qed.
Lemma next_exact f all ord : (forall c, In c all <-> f c = true) -> forall c, In c (line_next f all ord) <-> f c = true.
Proof.
  intros H c. unfold line_next. rewrite in_app_iff, !filter_In, negb_true_iff, H. destruct (here c ord) eqn:E; [apply here_in in E|]; tauto.
Qed.
Lemma next_same f all ord : (forall c, In c all <-> f c = true) -> (forall c, In c ord <-> f c = true) -> line_next f all ord = ord.
Proof.
  intros A B. unfold line_next. rewrite filter_no, filter_all; [reflexivity| |]; intros c I; [now apply B|]. apply negb_false_iff, here_in, B, A, I.
Qed.
Lemma queue_exact h n c : m_cs (o_px (h 0)) = [] -> In c (queue h n) <-> idle_b (h n) c = true.
Proof. intros Z. destruct n as [|n]; cbn [queue]; [|apply next_exact; intros; apply idles_in]. split; [intros []|]. intros I. apply idle_con in I. rewrite Z in I. cbn in I. lia. Qed.
(** A step that an attempt or a closing makes. *)
Record Fair (l l' : lworld) (ord : list nat) : Prop := mkFair {
  fr_take : forall k d, Takes_up (l_w l) (l_w l') k d -> match ord with [] => con_o (l_w l) d = None | c :: _ => d = c end;
  fr_shut : forall c, In c ord -> quit (l_w l') (Up c) Front = true -> Heard l c }.

Section WORLD.
Context {Tm : times}.
Variables (ca : caps) (ph : nat) (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca) (L5 : 5 <= c_drain ca).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Qstep := (qstep ca ph rd cd1 cd2 hostv).
Local Abbreviation Qhist := (qhist ca ph rd cd1 cd2 hostv).

(** ** An execution at time 0, and one more step *)
Record Good (h : nat -> qworld) (N : nat) : Prop := mkGood {
  go_hist : Qhist h N; go_plain : Plain ca ph (z_c (h N)); go_steady : Steady (z_t (h N)); go_zero : At0 (z_t (h N)) }.
Definition more_ (h : nat -> qworld) (N : nat) (q : qworld) : nat -> qworld := Hist.goes_on h N q.
Lemma good_rank h N : Good h N -> Rank ca ph (h N).
Proof. intros G. exact (ranks ca ph rd cd1 cd2 hostv One Two h N N (go_hist _ _ G) (le_n N)). Qed.
Lemma good_had h N : Good h N -> Had (z_t (h N)).
Proof. intros G. exact (had_all rd cd1 cd2 hostv _ N N (cap_under _ _ _ _ _ _ _ _ (cache_under _ _ _ _ _ _ _ _ (go_hist _ _ G))) (le_n N)). Qed.
Definition then_ (q : qworld) (t' : tworld) (o' : wid -> option nat) : qworld := QW (next ca ph (z_c q) t') (ord_next q t') o'.
Theorem good_step h N t' o' : Good h N -> Tstep (z_t (h N)) t' -> Steady t' -> At0 t' -> Few ca t' -> Turns ca (h N) t' o' -> Good (more_ h N (then_ (h N) t' o')) (S N).
Proof.
  intros G S St Z Fw Tu. pose proof (ra_fact _ _ _ (good_rank _ _ G)) as F. pose proof (go_zero _ _ G) as Z0. destruct (within_step ca ph rd cd1 cd2 hostv One Two (z_c (h N)) t' F (go_plain _ _ G) (good_had _ _ G) S Fw) as (Wi & Pl).
  - destruct Z0 as (Q & _). fold (z_t (h N)). lia.
  - destruct Z0 as (Q & _). fold (z_t (h N)). lia.
  - right. auto.
  - unfold more_. split; rewrite ?Hist.goes_last; [|exact Pl|exact St|exact Z]. apply Hist.hist_on; [exact (go_hist _ _ G)|]. exact (QsStep _ _ _ _ _ _ _ t' o' S Wi Tu).
Qed.
Lemma good_few h N : Good h N -> Few ca (z_t (h N)).
Proof.
  intros G. pose proof (ra_fact _ _ _ (good_rank _ _ G)) as F. split.
  - intros i. destruct (fa_dn _ _ _ F i) as (K & Fo). split; [exact K|]. intros o E So Ke. destruct (Fo o E) as (_ & F2 & F3). auto.
  - intros d. apply (fa_up _ _ _ F).
  - apply (fa_room _ _ _ F).
Qed.

(** *** Steps that change no program *)
Lemma still_turns q t' : Rank ca ph q -> t_w t' = z_w q -> (forall W, z_out q W = None) -> Turns ca q t' (fun _ => None).
Proof.
  intros R E O. split; rewrite ?E.
  - intros W k d _ (T & T'). congruence.
  - intros W c I Q. apply (ra_in _ _ _ R) in I as (F & _). rewrite (open_quit _ _ (proj1 F)) in Q. discriminate Q.
  - intros W. apply OuNone, O.
Qed.
Lemma still_few h N t' : Good h N -> t_w t' = z_w (h N) -> t_own t' = t_own (z_t (h N)) -> Few ca t'.
Proof.
  intros G E Eo. destruct (good_few _ _ G) as [A B C]. fold (z_w (h N)) in A, B. split; rewrite ?E; [exact A|exact B|]. intros W. specialize (C W). unfold parks, parked in *. rewrite E, Eo. exact C.
Qed.
Definition put_ents (t : tworld) (t1 : (slot -> option ent) -> tworld) : tworld := t1 (fun q => set_to (clk_at (t1 (t_ent t)) q) (t_ent t q) (has (t1 (t_ent t)) q)).
Definition accept_ (t : tworld) (i : conn) (E : slot -> option ent) : tworld := TW (t_l t) (t_now t) (t_clk t) (t_ph t) (fun j => if conn_eqb j i then Some (main i) else t_acc t j) (t_own t) E.
Definition run_ (t : tworld) (i : conn) : tworld := TW (t_l t) (t_now t) (set_w (main i) (t_now t) (t_clk t)) (set_w (main i) Run (t_ph t)) (t_acc t) (t_own t) (t_ent t).
Definition work_ (t : tworld) (W : wid) (l' : lworld) (E : slot -> option ent) : tworld := TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (own_next (t_own t) W (l_w l')) E.
Lemma zero_put t (t1 : (slot -> option ent) -> tworld) : At0 t -> (forall E, t_now (t1 E) = 0 /\ (forall W, t_clk (t1 E) W = 0) /\ t_ent (t1 E) = E) -> At0 (put_ents t t1).
Proof.
  intros (_ & _ & Z3) H. unfold put_ents. destruct (H (fun q => set_to (clk_at (t1 (t_ent t)) q) (t_ent t q) (has (t1 (t_ent t)) q))) as (A & B & C). split; [exact A|]. split; [exact B|]. intros q e. rewrite C.
  assert (Zc : clk_at (t1 (t_ent t)) q = 0) by (unfold clk_at; destruct (qowner _ q); [apply (H (t_ent t))|reflexivity]). rewrite Zc. apply set_zero. intros y. apply Z3.
Qed.
Lemma run_step t i : Steady t -> At0 t -> t_ph t (main i) = Off -> Tstep t (run_ t i) /\ Steady (run_ t i) /\ At0 (run_ t i).
Proof.
  intros S (A & B & C) P. pose proof (TsStart rd cd1 cd2 hostv t (main i) P) as St. split; [exact St|]. split.
  - split; [exact (tidy_step _ _ _ _ _ _ St S)|exact (sy_acc _ S)|exact (sy_own _ S)| | |exact (sy_few _ S)].
    + intros j. cbn [run_ t_ph]. destruct (wid_dec (main j) (main i)) as [->|N]; [rewrite set_w_at; auto|rewrite set_w_off by exact N; apply (sy_ph _ S)].
    + intros V N1 N2. cbn [run_ t_ph]. rewrite set_w_off; [exact (sy_rest _ S V N1 N2)|]. destruct (main_at i) as [->| ->]; assumption.
  - split; [exact A|]. split; [|exact C]. intros W. cbn [run_ t_clk]. destruct (wid_dec W (main i)) as [->|N]; [rewrite set_w_at; exact A|rewrite set_w_off by exact N; apply B].
Qed.
Lemma accept_step t i : Steady t -> At0 t -> t_ph t (main i) = Run -> t_acc t i = None -> (forall c, i = Up c -> con_o (t_w t) c <> None) -> let t' := put_ents t (accept_ t i) in Tstep t t' /\ Steady t' /\ At0 t' /\ t_acc t' i = Some (main i).
Proof.
  intros S Z P A Co t'. assert (St : Tstep t t'). { apply (TsAccept rd cd1 cd2 hostv t (main i) i _); [exact P|destruct i; exact Logic.I|exact A|exact Co|]. intros q. exact (set_to_reset _ _ _). }
  split; [exact St|]. split; [|split; [apply zero_put; [exact Z|]; intros E; split; [apply Z|split; [apply Z|reflexivity]]|cbn; now rewrite (proj2 (conn_is i i) eq_refl)]].
  split; [exact (tidy_step _ _ _ _ _ _ St S)| |exact (sy_own _ S)|exact (sy_ph _ S)|exact (sy_rest _ S)|].
  - intros j. cbn. destruct (conn_eqb j i) eqn:B; [apply conn_is in B as ->; auto|apply (sy_acc _ S)].
  - destruct (sy_few _ S) as (B & Q). exists (B + match i with Dn k => Datatypes.S k | Up _ => 0 end). intros k L. change (t_acc t' (Dn k)) with (if conn_eqb (Dn k) i then Some (main i) else t_acc t (Dn k)). destruct (conn_eqb (Dn k) i) eqn:Ek; [|apply Q; lia]. apply conn_is in Ek. subst i. lia.
Qed.
Lemma work_step t W l' : Steady t -> At0 t -> (W = Px 0 \/ W = Or 0) -> t_ph t W = Run -> Lstep (t_l t) l' -> (forall c, con_o (l_w l') c <> None -> t_own t c = None -> W = Px 0) ->
  (forall i s, same_end (t_w t) (l_w l') i s \/ at_end (t_acc t) (own_next (t_own t) W (l_w l')) i s = Some W) -> (forall k, l_sent l' k = l_sent (t_l t) k /\ l_saw l' k = l_saw (t_l t) k \/ t_acc t (Dn k) = Some W) ->
  (exists N, l_log l' = l_log (t_l t) ++ N /\ Forall (fun x => timed x = false) N) -> let t' := put_ents t (work_ t W l') in Tstep t t' /\ Steady t' /\ At0 t'.
Proof.
  intros S Z Wm P St Ow On Cl Fi t'. assert (Ts : Tstep t t'). { apply (TsWork rd cd1 cd2 hostv t W None l' _ St On Cl); [unfold Obeys; rewrite P; exact Logic.I|exact Fi|]. intros q. exact (set_to_reset _ _ _). }
  split; [exact Ts|]. split; [|apply zero_put; [exact Z|]; intros E; split; [apply Z|split; [apply Z|reflexivity]]].
  split; [exact (tidy_step _ _ _ _ _ _ Ts S)|exact (sy_acc _ S)| |exact (sy_ph _ S)|exact (sy_rest _ S)|exact (sy_few _ S)]. intros c. cbn. unfold own_next. destruct (sy_own _ S c) as [Q|Q]; rewrite Q; [|auto]. destruct (con_o (l_w l') c) eqn:C; [|auto]. right. f_equal. apply (Ow c); [congruence|exact Q].
Qed.

(** ** Its queue *)
Lemma parked_idle t c : Steady t -> parked t (Px 0) c = idle_b (t_w t) c /\ forall W, W <> Px 0 -> parked t W c = false.
Proof.
  intros S. unfold parked, idle_b. destruct (con_o (t_w t) c) as [u|] eqn:E; [|auto]. destruct (sy_own _ S c) as [O|O]; [apply (ho_own _ (td_home _ (sy_tidy _ S))) in O; congruence|]. rewrite O. split.
  - destruct (user _ c); [now rewrite andb_false_r|]. now rewrite (proj2 (wid_is _ _) eq_refl).
  - intros W N. destruct (user _ c); [reflexivity|]. destruct (wid_eqb (Px 0) W) eqn:Q; [apply wid_is in Q; congruence|apply andb_false_r].
Qed.
Lemma parks_idles t : Steady t -> parks t (Px 0) = idles (t_w t) /\ forall W, W <> Px 0 -> parks t W = [].
Proof.
  intros S. unfold parks, idles. split; [apply filter_ext; intros c; exact (proj1 (parked_idle t c S))|]. intros W N. apply filter_no. intros c _. exact (proj2 (parked_idle t c S) W N).
Qed.
Lemma ord_queue q t' : Steady t' -> ord_next q t' (Px 0) = line_next (idle_b (t_w t')) (idles (t_w t')) (z_ord q (Px 0)).
Proof. intros S. unfold ord_next, line_next. rewrite (proj1 (parks_idles _ S)). f_equal. apply filter_ext. intros c. exact (proj1 (parked_idle _ c S)). Qed.
Lemma rank_idle q c : Rank ca ph q -> Steady (z_t q) -> In c (z_ord q (Px 0)) <-> idle_b (z_w q) c = true.
Proof.
  intros R S. rewrite (ra_in _ _ _ R). unfold z_w. rewrite <- (proj1 (parked_idle (z_t q) c S)). rewrite (parked_is _ _ _ (fa_user _ _ _ (ra_fact _ _ _ R))). tauto.
Qed.
Lemma other_line q W : Rank ca ph q -> Steady (z_t q) -> W <> Px 0 -> z_ord q W = [].
Proof.
  intros R S N. destruct (z_ord q W) as [|c l] eqn:E; [reflexivity|]. exfalso. assert (I : In c (z_ord q W)) by (rewrite E; now left). apply (ra_in _ _ _ R) in I as (_ & O). destruct (sy_own _ S c); congruence.
Qed.

(** ** All of it *)
(** [e m]: the state of the old execution that state [m] has. *)
Section ENTERS.
Variables (h : nat -> lworld) (M : nat).
Hypothesis H : Lhist h M.
Local Abbreviation old n := (with_log (h n) (map plain (l_log (h n)))).
Local Abbreviation qu n := (queue (fun m => l_w (h m)) n).
Record Pace (g : nat -> qworld) (N : nat) (e : nat -> nat) (n : nat) : Prop := mkPace {
  pc_good : Good g N; pc_zero : e 0 = 0; pc_end : e N = n; pc_go : forall m, m < N -> e (S m) = e m \/ e (S m) = S (e m);
  pc_is : forall m, m <= N -> e m <= n /\ t_l (z_t (g m)) = old (e m) /\ Steady (z_t (g m)) /\ At0 (z_t (g m)) /\ z_ord (g m) (Px 0) = qu (e m) /\ forall W, z_out (g m) W = None }.
Lemma base_none : m_cs (o_px (l_w (h 0))) = []. Proof. destruct (Hist.hi_start _ _ _ _ H) as [[_ B _] _ _ _ _ _]. now rewrite B. Qed.
Lemma pace_add g N e n t' n' : Pace g N e n -> n' = n \/ n' = S n -> Tstep (z_t (g N)) t' -> Steady t' -> At0 t' -> Few ca t' -> Turns ca (g N) t' (fun _ => None) -> t_l t' = old n' ->
  Pace (more_ g N (then_ (g N) t' (fun _ => None))) (S N) (fun m => if m <=? N then e m else n') n'.
Proof.
  intros P Nn S St Z Fw Tu El. pose proof P as [G E0 En Go Is]. pose proof (good_step _ _ _ _ G S St Z Fw Tu) as G'. assert (Zb : (Datatypes.S N <=? N) = false) by (apply Nat.leb_gt; lia).
  split; [exact G'|exact E0|now rewrite Zb| |].
  - intros m L. rewrite (proj2 (Nat.leb_le m N)) by lia. destruct (Nat.eq_dec m N) as [->|Ne]; [rewrite Zb; lia|]. rewrite (proj2 (Nat.leb_le (Datatypes.S m) N)) by lia. apply Go. lia.
  - intros m L. unfold more_, Hist.goes_on. destruct (Nat.leb_spec m N) as [Le|Gt]; [destruct (Is m Le) as (Q & R); split; [lia|exact R]|]. split; [lia|]. unfold z_t, then_. cbn [z_c next r_t z_ord z_out]. split; [exact El|]. split; [exact St|]. split; [exact Z|]. split; [|auto].
    rewrite (ord_queue _ _ St). destruct (Is N (le_n N)) as (_ & El0 & St0 & _ & Eo & _). rewrite En in *. assert (Ew : t_w t' = l_w (h n')) by (unfold t_w; rewrite El; reflexivity). rewrite Ew, Eo. destruct Nn as [->| ->]; [|reflexivity].
    apply next_same; intros c; [apply idles_in|]. exact (queue_exact (fun m => l_w (h m)) n c base_none).
Qed.
Hypothesis Fa : forall n, n < M -> Fair (h n) (h (S n)) (qu n).
Hypothesis Cn : forall n, n <= M -> (forall i, kepts (back (l_w (h n)) i) < cp_req ca /\ forall o, D.s_cur (back (l_w (h n)) i) = Some o -> D.o_sent o = true -> D.o_keep o = true -> S (kepts (back (l_w (h n)) i)) < cp_req ca) /\
  (forall d, Free (l_w (h n)) d -> asks (l_w (h n)) d < cu_req ca) /\ len (idles (l_w (h n))) <= cu_room ca.
Lemma few_old t n : n <= M -> t_w t = l_w (h n) -> Steady t -> Few ca t.
Proof.
  intros L E S. destruct (Cn n L) as (A & B & C). split; rewrite ?E; [exact A|exact B|]. intros W. destruct (wid_dec W (Px 0)) as [->|N]; [rewrite (proj1 (parks_idles _ S)), E; exact C|]. rewrite (proj2 (parks_idles _ S) W N). cbn. lia.
Qed.
(** A worker is there, and has the connection. *)
Lemma pace_still g N e n t' : Pace g N e n -> Tstep (z_t (g N)) t' -> Steady t' -> At0 t' -> t_l t' = t_l (z_t (g N)) -> t_own t' = t_own (z_t (g N)) -> exists g' N' e', Pace g' N' e' n /\ z_t (g' N') = t'.
Proof.
  intros P S St Z El Eo. pose proof (pc_good _ _ _ _ P) as G. destruct (pc_is _ _ _ _ P N (le_n N)) as (_ & E & _ & _ & _ & O). rewrite (pc_end _ _ _ _ P) in E. assert (Ew : t_w t' = z_w (g N)) by (unfold z_w, t_w; now rewrite El).
  do 3 eexists. split; [exact (pace_add _ _ _ _ t' n P (or_introl eq_refl) S St Z (still_few _ _ _ G Ew Eo) (still_turns _ _ (good_rank _ _ G) Ew O) ltac:(congruence))|]. unfold more_. now rewrite Hist.goes_last.
Qed.
Lemma pace_take g N e n i : Pace g N e n -> (forall c, i = Up c -> con_o (l_w (h n)) c <> None) -> exists g' N' e', Pace g' N' e' n /\ t_acc (z_t (g' N')) i = Some (main i) /\ t_ph (z_t (g' N')) (main i) = Run.
Proof.
  intros P Co. assert (exists g1 N1 e1, Pace g1 N1 e1 n /\ t_ph (z_t (g1 N1)) (main i) = Run) as (g1 & N1 & e1 & P1 & R).
  { destruct (pc_is _ _ _ _ P N (le_n N)) as (_ & _ & S & Z & _). destruct (sy_ph _ S i) as [Q|Q]; [|eauto 6]. destruct (run_step _ _ S Z Q) as (Ts & S' & Z'). destruct (pace_still _ _ _ _ _ P Ts S' Z' eq_refl eq_refl) as (g1 & N1 & e1 & P1 & E1). exists g1, N1, e1. split; [exact P1|]. rewrite E1. cbn. apply set_w_at. }
  destruct (pc_is _ _ _ _ P1 N1 (le_n N1)) as (_ & E & S & Z & _). destruct (sy_acc _ S i) as [A|A]; [|eauto 8]. rewrite (pc_end _ _ _ _ P1) in E. destruct (accept_step _ _ S Z R A) as (Ts & S' & Z' & A'); [unfold t_w; rewrite E; exact Co|].
  destruct (pace_still _ _ _ _ _ P1 Ts S' Z' eq_refl eq_refl) as (g2 & N2 & e2 & P2 & E2). exists g2, N2, e2. split; [exact P2|]. rewrite E2. split; [exact A'|exact R].
Qed.
Lemma fair_turns g N e n t' : Pace g N e n -> n < M -> t_l t' = old (S n) -> Turns ca (g N) t' (fun _ => None).
Proof.
  intros P L El. destruct (pc_is _ _ _ _ P N (le_n N)) as (_ & E & S & _ & Eo & O). rewrite (pc_end _ _ _ _ P) in E, Eo. destruct (Fa n L) as [F1 F2]. pose proof (good_rank _ _ (pc_good _ _ _ _ P)) as Ra.
  assert (Ew : z_w (g N) = l_w (h n)) by (unfold z_w, t_w; rewrite E; reflexivity). assert (Ew' : t_w t' = l_w (h (Datatypes.S n))) by (unfold t_w; rewrite El; reflexivity). split; rewrite ?Ew, ?Ew'.
  - intros W k d A Tk. destruct (sy_acc _ S (Dn k)) as [Q|Q]; [congruence|]. assert (W = Px 0) as -> by (cbn in Q; congruence). rewrite Eo. exact (F1 k d Tk).
  - intros W c I Q. apply CzHeard. destruct (wid_dec W (Px 0)) as [->|N0]; [|rewrite (other_line _ _ Ra S N0) in I; destruct I]. rewrite Eo in I. pose proof (F2 c I Q) as Hd. unfold Heard, told, arrived in *. rewrite E. exact Hd.
  - intros W. apply OuNone, O.
Qed.
Lemma pace_work g N e n W l' : Pace g N e n -> n < M -> l' = old (S n) -> (W = Px 0 \/ W = Or 0) -> t_ph (z_t (g N)) W = Run -> Lstep (old n) l' -> (forall c, con_o (l_w l') c <> None -> t_own (z_t (g N)) c = None -> W = Px 0) ->
  (forall i s, same_end (l_w (h n)) (l_w l') i s \/ at_end (t_acc (z_t (g N))) (own_next (t_own (z_t (g N))) W (l_w l')) i s = Some W) -> (forall k, l_sent l' k = l_sent (h n) k /\ l_saw l' k = l_saw (h n) k \/ t_acc (z_t (g N)) (Dn k) = Some W) ->
  (exists X, l_log l' = l_log (old n) ++ X /\ Forall (fun x => timed x = false) X) -> exists g' N' e', Pace g' N' e' (S n).
Proof.
  intros P L -> Wm R St Ow On Sn Lg. destruct (pc_is _ _ _ _ P N (le_n N)) as (_ & E & S & Z & _). rewrite (pc_end _ _ _ _ P) in E. destruct (work_step (z_t (g N)) W (old (Datatypes.S n)) S Z Wm R) as (Ts & S' & Z').
  - rewrite E. exact St.
  - exact Ow.
  - unfold t_w. rewrite E. exact On.
  - rewrite E. exact Sn.
  - rewrite E. exact Lg.
  - do 3 eexists. exact (pace_add _ _ _ _ (put_ents (z_t (g N)) (work_ (z_t (g N)) W (old (Datatypes.S n)))) _ P (or_intror eq_refl) Ts S' Z' (few_old (put_ents (z_t (g N)) (work_ (z_t (g N)) W (old (Datatypes.S n)))) (Datatypes.S n) L eq_refl S') (fair_turns _ _ _ _ (put_ents (z_t (g N)) (work_ (z_t (g N)) W (old (Datatypes.S n)))) P L eq_refl) eq_refl).
Qed.
Lemma pace_quiet g N e n : Pace g N e n -> n < M -> Lstep (old n) (old (S n)) -> Quiet (old n) (old (S n)) -> exists g' N' e', Pace g' N' e' (S n).
Proof.
  intros P L St Q. destruct (pc_is _ _ _ _ P N (le_n N)) as (_ & E & S & Z & _). rewrite (pc_end _ _ _ _ P) in E. set (t := z_t (g N)) in *. rewrite <- E in St, Q. pose proof (TsQuiet rd cd1 cd2 hostv t _ St Q) as Ts.
  assert (S' : Steady (TW (old (Datatypes.S n)) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t))) by (split; [exact (tidy_step _ _ _ _ _ _ Ts S)|exact (sy_acc _ S)|exact (sy_own _ S)|exact (sy_ph _ S)|exact (sy_rest _ S)|exact (sy_few _ S)]).
  do 3 eexists. exact (pace_add _ _ _ _ (TW (old (Datatypes.S n)) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)) _ P (or_intror eq_refl) Ts S' Z (few_old (TW (old (Datatypes.S n)) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)) (Datatypes.S n) L eq_refl S') (fair_turns _ _ _ _ (TW (old (Datatypes.S n)) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)) P L eq_refl) eq_refl).
Qed.
Lemma pace_one g N e n : Pace g N e n -> n < M -> exists g' N' e', Pace g' N' e' (S n).
Proof.
  intros P L. pose proof (relabel _ _ _ _ _ _ H) as H'. pose proof (Hist.hi_step _ _ _ _ H' n L) as St. cbv beta in St. pose proof (under_all _ _ _ _ _ _ n H' ltac:(lia)) as U. cbv beta in U.
  assert (Lg : exists X, l_log (old (Datatypes.S n)) = l_log (old n) ++ X /\ Forall (fun x => timed x = false) X).
  { destruct (relog _ _ _ _ _ _ (Hist.hi_step _ _ _ _ H n L)) as (X & E & _). exists (map plain X). cbn [with_log l_log]. rewrite E, map_app. split; [reflexivity|]. apply Forall_map, Forall_forall. intros x _. apply plain_untimed. }
  assert (Gq : Quiet (old n) (old (Datatypes.S n)) -> exists g' N' e', Pace g' N' e' (Datatypes.S n)) by exact (pace_quiet _ _ _ _ P L St).
  assert (Gw : forall i, (forall c, i = Up c -> con_o (l_w (h n)) c <> None) -> (forall c, con_o (l_w (h (Datatypes.S n))) c <> None -> con_o (l_w (h n)) c = None -> main i = Px 0) ->
    (forall j s, same_end (l_w (h n)) (l_w (h (Datatypes.S n))) j s \/ (j, s) = (i, Back) \/ (main i = Px 0 /\ exists d, (j, s) = (Up d, Front))) -> (forall k, l_sent (h (Datatypes.S n)) k = l_sent (h n) k /\ l_saw (h (Datatypes.S n)) k = l_saw (h n) k \/ i = Dn k) -> exists g' N' e', Pace g' N' e' (Datatypes.S n)).
  { intros i Co Nw On Sn. destruct (pace_take _ _ _ _ i P Co) as (g1 & N1 & e1 & P1 & A & R). destruct (pc_is _ _ _ _ P1 N1 (le_n N1)) as (_ & E & S & _). rewrite (pc_end _ _ _ _ P1) in E. pose proof (td_home _ (sy_tidy _ S)) as Ho.
    assert (Ew : t_w (z_t (g1 N1)) = l_w (h n)) by (unfold t_w; now rewrite E). apply (pace_work _ _ _ _ (main i) _ P1 L eq_refl (main_at i) R St).
    - intros c C O. apply (ho_own _ Ho) in O. rewrite Ew in O. exact (Nw c C O).
    - intros j s. destruct (On j s) as [Q|[[= -> ->]|(Mi & d & [= -> ->])]]; [left; exact Q|right; destruct i; exact A|]. cbn [at_end]. unfold own_next. rewrite Mi. destruct (sy_own _ S d) as [Q|Q]; rewrite Q; [|right; reflexivity]. destruct (con_o (l_w (old (Datatypes.S n))) d) eqn:Ed; [right; reflexivity|]. left. cbn [same_end with_log l_w]. cbn [with_log l_w] in Ed. rewrite Ed. apply (ho_own _ Ho) in Q. rewrite Ew in Q. now symmetry.
    - intros k. destruct (Sn k) as [Q|Q]; [left; exact Q|right; subst i; exact A].
    - exact Lg. }
  assert (Snt : forall w' j, tx_of w' j = tx_of (l_w (h n)) j -> (forall c, X.tx_on (tx_of (l_w (h n)) j) = Some c -> con_o w' c = con_o (l_w (h n)) c) -> sent_next (old n) w' j = l_sent (h n) j).
  { intros w' j Q Qc. unfold sent_next. cbn [with_log l_w l_sent]. rewrite Q. pose proof (un_sent _ _ _ _ U j) as F. cbn [with_log l_w l_sent] in F. destruct (X.tx_on (tx_of (l_w (h n)) j)) as [c|]; [|destruct (l_sent (h n) j); [contradiction F; reflexivity|reflexivity]]. cbn [wrote]. rewrite (Qc c eq_refl), Nat.ltb_irrefl. apply orb_false_r. }
  assert (Es : forall w j s, same_end w w j s) by exact end_same.
  remember (old (Datatypes.S n)) as l' eqn:El'. assert (Ew' : l_w (h (Datatypes.S n)) = l_w l') by now rewrite El'. assert (E1 : l_sent (h (Datatypes.S n)) = l_sent l') by now rewrite El'. assert (E2 : l_saw (h (Datatypes.S n)) = l_saw l') by now rewrite El'. rewrite Ew', E1, E2 in Gw.
  destruct St as [i s d T|i C|k c A B C E|k A B C|w' X Sp La No]; cbn [with_log l_w l_dir l_cut l_sent l_saw l_log] in *.
  - apply Gq. split; cbn; auto.
  - apply Gq. split; cbn; auto.
  - apply (Gw (Dn k)); [discriminate|intros; reflexivity|auto|]. intros j. destruct (Nat.eq_dec j k) as [->|N0]; [right; reflexivity|left; rewrite put_off by exact N0; auto].
  - apply (Gw (Dn k)); [discriminate|intros; reflexivity|auto|]. intros j. destruct (Nat.eq_dec j k) as [->|N0]; [right; reflexivity|left; rewrite put_off by exact N0; auto].
  - destruct Sp as [k ev0 ev Cn0 R Ev Eo|k p' Pb Al Cv Cu|c u o' Cn0 B Cv].
    + apply Gq. split; cbn [with_log l_w l_log l_sent l_saw].
      * intros [j|d] []; try (left; reflexivity). right. eauto.
      * destruct No as [_ _|k0 c x f q _ (X1 & X2) _ _|i r _ (X1 & X2) _]; [apply app_nil_r| |exfalso; destruct i; cbn in X1, X2; unfold side_o in *; cbn in X2; congruence]. exfalso. unfold tx_of in X1, X2. cbn in X1, X2. congruence.
      * intros j. apply Snt; reflexivity.
      * reflexivity.
    + apply (Gw (Dn k)); [discriminate|intros; reflexivity| |].
      * intros [j|d] []; try (left; reflexivity); [|right; right; eauto]. destruct (Nat.eq_dec j k) as [->|Nq]; [right; left; reflexivity|left; cbn [same_end o_px]; now apply after_off].
      * intros j. destruct (Nat.eq_dec j k) as [->|Nq]; [right; reflexivity|]. left. split; [|reflexivity]. apply Snt; [unfold tx_of; cbn [o_px]; now rewrite after_off by exact Nq|]. intros c T. exact (proj1 (Al j c Nq T)).
    + assert (Co : con_o (l_w (h n)) c <> None) by (unfold con_o; rewrite Cn0; discriminate). apply (Gw (Up c)).
      * intros d [= <-]. exact Co.
      * intros d Cd Od. contradiction.
      * intros [j|d] []; try (left; reflexivity). destruct (Nat.eq_dec d c) as [->|Nq]; [right; left; reflexivity|left; cbn [same_end o_or]; now apply put_off].
      * intros j. left. split; [apply Snt; reflexivity|reflexivity].
Qed.
Lemma pace_start : Pace (fun _ => QW (CW (origin_of (old 0)) (fun _ _ => None) (fun _ => None) (fun _ => false)) (fun _ => []) (fun _ => None)) 0 (fun _ => 0) 0.
Proof.
  pose proof (Hist.hi_start _ _ _ _ (relabel _ _ _ _ _ _ H)) as I. cbv beta in I. destruct (steady_origin rd _ I) as (S0 & Z0). split; [|reflexivity|reflexivity|intros; lia|].
  - split; [split; [|intros; lia]|split|exact S0|exact Z0].
    + split; [split; [exact (origin_start _ I)|reflexivity|reflexivity|reflexivity]|reflexivity|reflexivity].
    + intros i o E. exfalso. destruct I as [[A B C] _ _ _ _ _]. destruct i as [k|d]; cbn in A, B, C, E; unfold t_w in E; cbn in E; unfold side_o in E; rewrite ?B, ?C in E; discriminate E.
    + discriminate.
  - intros m _. split; [lia|]. split; [reflexivity|]. split; [exact S0|]. split; [exact Z0|]. split; reflexivity.
Qed.
Theorem line_enters : exists g N e, Pace g N e M.
Proof. enough (Q : forall n, n <= M -> exists g N e, Pace g N e n) by exact (Q M (le_n M)). induction n as [|n IH]; intros L; [do 3 eexists; exact pace_start|]. destruct (IH ltac:(lia)) as (g & N & e & P). exact (pace_one _ _ _ _ P L). Qed.
End ENTERS.

(** ** Counts: the last state is enough *)
Theorem counts_last h M : Lhist h M -> (forall i, S (kepts (back (l_w (h M)) i)) < cp_req ca \/ (kepts (back (l_w (h M)) i) < cp_req ca /\ forall o, D.s_cur (back (l_w (h M)) i) = Some o -> D.o_sent o = false)) ->
  (forall d, asks (l_w (h M)) d < cu_req ca \/ (asks (l_w (h M)) d <= cu_req ca /\ exists k, X.tx_on (tx_of (l_w (h M)) k) = Some d)) -> forall n, n <= M ->
  (forall i, kepts (back (l_w (h n)) i) < cp_req ca /\ forall o, D.s_cur (back (l_w (h n)) i) = Some o -> D.o_sent o = true -> D.o_keep o = true -> S (kepts (back (l_w (h n)) i)) < cp_req ca) /\ forall d, Free (l_w (h n)) d -> asks (l_w (h n)) d < cu_req ca.
Proof.
  intros H A B n L. set (cb := Caps (cp_req ca) (cp_ms ca) (cu_req ca) (cu_ms ca) (len (m_cs (o_px (l_w (h M))))) (c_drain ca)). destruct (timeless _ _ _ _ _ _ H) as (g & N & f & G & Fm & Mo & Z). destruct (Z M (le_n M)) as (El & _). rewrite Fm in El.
  assert (Ew : forall m, m <= M -> t_w (g (f m)) = l_w (h m)) by (intros m Lm; unfold t_w; now rewrite (proj1 (Z m Lm))). pose proof (Ew M (le_n M)) as EM. rewrite Fm in EM.
  destruct (few_last cb rd cd1 cd2 hostv One Two g N G) with (n := f n) as [Q1 Q2 _]; [split; rewrite EM; [exact A|exact B|apply le_n]|rewrite <- Fm; apply Mo; lia|]. rewrite (Ew n L) in Q1, Q2. split; [exact Q1|exact Q2].
Qed.
End WORLD.
