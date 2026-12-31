(** * DELTA-V (file PoolWorld): many clients, one nginx with its pool, and an
      origin at the end of each connection

    Any number of clients, each with its own connection to the proxy and with
    the steps that [ClientRun] gives it; the proxy with its pool
    ([PoolView.mrun]); and for each connection of the pool an nginx as the
    origin, with the steps of [NgxOrigin.origin_step].  They are joined by
    octets only, by the same conditions as with one client: what a side has got
    is a front part of what the other side wrote on that connection.  No step
    looks at the state of another program, and none names the client whose
    request or response it is.

    - [phist_w]: the executions, moment by moment;
    - [basic_all]: each program does a run of its own, and on each line what is
      got is a front part of what was written;
    - [follow]: how one execution is laid over another, moment by moment;
    - [world_pool]: what the proxy does is a [PoolNgx.History];
    - [world_loans]: its loans say for each connection whom each request there
      was sent for ([PoolLoans]).

    [Alone] is a premise on the steps of the proxy: a connection in use by one
    client is not touched by another.  Neither nginx refuses a request here,
    and a request to the origin has a length, no chunks.

    Nothing is said here of whether a response goes to the right client: no
    step excludes an execution in which it does not.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree.
From IVPair Require Import ClientRun PoolView PoolLoans.
From IVPair Require PoolNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Module XF := DMNgxProxy.NgxProxyFacts.

Definition put {T : Type} (k : nat) (v : T) (f : nat -> T) : nat -> T := fun j => if j =? k then v else f j.
Lemma put_at {T : Type} k (v : T) f : put k v f k = v. Proof. unfold put. now rewrite Nat.eqb_refl. Qed.
Lemma put_off {T : Type} k (v : T) f j : j <> k -> put k v f j = f j. Proof. unfold put. intros N. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. Qed.

(** ** One execution laid over another *)
Section FOLLOW.
Context {S T : Type}.
Variable st : T -> T -> Prop.
Definition star : T -> T -> Prop := clos_refl_trans_n1 T st.
Lemma star_refl a : star a a. Proof. constructor. Qed.
Lemma star_one a b : st a b -> star a b. Proof. intros H. exact (rtn1_trans _ _ _ _ _ H (rtn1_refl _ _ _)). Qed.
Lemma star_app a b c : star a b -> star b c -> star a c. Proof. intros A. induction 1 as [|b' c H _ IH]; [exact A|exact (rtn1_trans _ _ _ _ _ H IH)]. Qed.
Lemma star_on (g : nat -> T) N b : (forall n, n < N -> st (g n) (g (Datatypes.S n))) -> star (g N) b ->
  exists g' N', N <= N' /\ (forall n, n <= N -> g' n = g n) /\ (forall n, n < N' -> st (g' n) (g' (Datatypes.S n))) /\ g' N' = b.
Proof.
  intros G. induction 1 as [|b c H _ (g' & N' & L & Sa & G' & E)]; [exists g, N; auto|]. exists (fun n => if n <=? N' then g' n else c), (Datatypes.S N'). split; [lia|]. split; [|split].
  - intros n Ln. destruct (Nat.leb_spec n N'); [exact (Sa n Ln)|lia].
  - intros n Ln. destruct (Nat.leb_spec n N'); [|lia]. destruct (Nat.leb_spec (Datatypes.S n) N'); [apply G'; lia|]. assert (n = N') as -> by lia. now rewrite E.
  - destruct (Nat.leb_spec (Datatypes.S N') N'); [lia|reflexivity].
Qed.
(** If each step of [h] can be followed in some steps, then all of [h] can,
    and each moment of it is one moment of the other, in the same order. *)
Theorem follow (R : S -> T -> Prop) (h : nat -> S) M t0 : R (h 0) t0 -> (forall n t, n < M -> R (h n) t -> exists t', star t t' /\ R (h (Datatypes.S n)) t') ->
  exists g N f, g 0 = t0 /\ (forall n, n < N -> st (g n) (g (Datatypes.S n))) /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> R (h n) (g (f n)).
Proof.
  intros R0. induction M as [|M IH]; intros St.
  - exists (fun _ => t0), 0, (fun _ => 0). split; [reflexivity|]. split; [intros n L; lia|]. split; [reflexivity|]. split; [auto|]. intros n L. now replace n with 0 by lia.
  - destruct (IH (fun n t L => St n t (Nat.lt_lt_succ_r _ _ L))) as (g & N & f & G0 & G & Fm & Mo & A). destruct (St M (g N) (Nat.lt_succ_diag_r M)) as (t' & S1 & R1); [rewrite <- Fm; apply A; lia|].
    destruct (star_on g N t' G S1) as (g' & N' & L & Sa & G' & E). exists g', N', (fun n => if n <=? M then f n else N'). split; [rewrite Sa by lia; exact G0|]. split; [exact G'|]. split; [destruct (Nat.leb_spec (Datatypes.S M) M); [lia|reflexivity]|]. split.
    + intros i j I J. destruct (Nat.leb_spec i M), (Nat.leb_spec j M); try lia; [apply Mo; lia|]. pose proof (Mo i M ltac:(lia) (le_n M)). lia.
    + intros n Ln. destruct (Nat.leb_spec n M) as [K|K]; [pose proof (Mo n M K (le_n M)); rewrite Sa by lia; exact (A n K)|]. assert (n = Datatypes.S M) as -> by lia. now rewrite E.
Qed.
End FOLLOW.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Record world := World { w_ev : nat -> list xev; w_cl : nat -> cconn; w_px : mst; w_or : nat -> D.st }.
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Inductive pstep_w (w : world) : world -> Prop :=
| PwClient k e : let k' := kapply e (w_cl w k) in Kstep (cc k) e (w_cl w k) -> HFConn.Begins (c_all k') (D.s_wire (side w k)) ->
    HFConn.FinFrom (c_end (w_cl w k)) (c_end k') (D.s_shut (side w k) = true) (c_all k') (D.s_wire (side w k)) ->
    pstep_w w (World (put k (w_ev w k ++ [e]) (w_ev w)) (put k k' (w_cl w)) (w_px w) (w_or w))
| PwPool k p' : X.pstep cd1 (zs hostv) (as_one (w_px w) k) p' -> Alone (w_px w) k p' -> D.covers_down (X.p_n p') (c_out (w_cl w k)) ->
    (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z) -> pstep_w w (World (w_ev w) (w_cl w) (after (w_px w) k p') (w_or w))
| PwOrigin c u o' : con w c = Some u -> sized_step cd2 (w_or w c) o' -> (exists r, starts r (X.u_wire u) /\ D.covers_down o' r) -> pstep_w w (World (w_ev w) (w_cl w) (w_px w) (put c o' (w_or w))).
Record pstart_w (w : world) : Prop := mkStartW {
  sw_ev : forall k, w_ev w k = []; sw_cl : forall k, w_cl w k = cfresh; sw_px : w_px w = m0; sw_or : forall c, w_or w c = D.s0 }.
Definition phist_w : (nat -> world) -> nat -> Prop := Hist.Hist pstart_w pstep_w.

(** ** Each by itself, and the lines between them *)
Record Basic (w : world) : Prop := mkBasic {
  ba_px : mrun cd1 (zs hostv) (w_px w);
  ba_own : forall k, Own (w_ev w k) (w_cl w k);
  ba_up : forall k, exists z, octz (c_out (w_cl w k)) = D.s_got (side w k) ++ z;
  ba_or : forall c, O.origin_run cd2 (w_or w c);
  ba_none : forall c, con w c = None -> w_or w c = D.s0;
  ba_sent : forall c u, con w c = Some u -> exists z, octz (X.u_wire u) = D.s_got (w_or w c) ++ z;
  ba_got : forall c u, con w c = Some u -> exists z, octz (D.s_wire (w_or w c)) = X.u_got u ++ z }.
Lemma octz_app a b : octz (a ++ b) = octz a ++ octz b. Proof. apply map_app. Qed.
Lemma basic_start w : pstart_w w -> Basic w.
Proof.
  intros [A B C E]. split; rewrite ?C; try (intros c u Q; destruct c; discriminate Q).
  - constructor.
  - intros k. rewrite A, B. exact own_fresh.
  - intros k. rewrite B. exists []. reflexivity.
  - intros c. rewrite E. constructor.
  - auto.
Qed.
Lemma con_goes w k p' c : X.pstep cd1 (zs hostv) (as_one (w_px w) k) p' -> match con w c with Some u => exists u', nth_error (X.p_cs p') c = Some u' /\ XF.UOn u u' | None => True end.
Proof. intros S. destruct (XF.pstep_onward _ _ _ _ S) as (_ & C & _). destruct (con w c) as [u|] eqn:E; [exact (C _ _ E)|exact Logic.I]. Qed.
Lemma basic_step w w' : pstep_w w w' -> Basic w -> Basic w'.
Proof.
  intros S [A B C E F G H]. destruct S as [k e k' K _ _|k p' S Al Cv Cu|c u o' Ec S (r & (z & Ez) & (z1 & Cv) & _)]; split; cbn [w_ev w_cl w_px w_or]; auto.
  - intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite !put_at; exact (ClientRun.own_step _ _ _ _ K (B k))|rewrite !put_off by exact N; apply B].
  - intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite put_at|rewrite put_off by exact N; apply C]. destruct (kapply_grows _ _ _ K) as ((x & Ex) & _). destruct (C k) as (z & Ez). unfold k'. rewrite Ex, octz_app, Ez, <- app_assoc. eauto.
  - exact (MRS _ _ _ _ _ A S Al).
  - intros j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|N]; [exact (proj1 Cv)|apply C].
  - intros c Q. apply F. pose proof (con_goes w k p' c S) as X1. destruct (con w c) as [u|]; [|reflexivity]. destruct X1 as (u' & X1 & _). cbn [after m_cs] in Q. congruence.
  - intros c u' Q. cbn [after m_cs] in Q. pose proof (con_goes w k p' c S) as X1. destruct (con w c) as [u|] eqn:Ec; [|rewrite (F _ Ec); exists (octz (X.u_wire u')); reflexivity].
    destruct X1 as (u1 & X1 & On). assert (u1 = u') as -> by congruence. destruct (XF.uo_wire _ _ On) as (x & ->). destruct (G _ _ Ec) as (z & Ez). rewrite octz_app, Ez, <- app_assoc. eauto.
  - intros j. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at; exact (O.ORS _ _ _ (E c) S)|rewrite put_off by exact N; apply E].
  - intros j Q. rewrite put_off by congruence. exact (F _ Q).
  - intros j v Q. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact (G _ _ Q)]. assert (v = u) as -> by congruence. rewrite Ez, octz_app, Cv, <- app_assoc. eauto.
  - intros j v Q. destruct (Nat.eq_dec j c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; exact (H _ _ Q)]. destruct (H _ _ Q) as (y & Ey).
    assert (M : More (D.s_wire (w_or w c)) (D.s_wire o')) by (destruct S as [S|h b m r1 S _ _ _ _]; [exact (NgxFacts.on_wire _ _ (NgxFacts.side_onward _ _ _ S))|exact (NgxFacts.on_wire _ _ (NgxFacts.answer_onward _ _ _ _ _ S))]). destruct M as (x & ->). rewrite octz_app, Ey, <- app_assoc. eauto.
Qed.
Theorem basic_all h M k : phist_w h M -> k <= M -> Basic (h k).
Proof. intros Hh K. exact (Hist.hist_all _ _ Basic h M basic_start (fun s s' J S => basic_step s s' S J) Hh k K). Qed.

(** ** What the proxy does in it *)
Lemma px_step w w' : pstep_w w w' -> w_px w' = w_px w \/ exists k p', X.pstep cd1 (zs hostv) (as_one (w_px w) k) p' /\ Alone (w_px w) k p' /\ w_px w' = after (w_px w) k p'.
Proof. intros S. destruct S as [k e k' _ _ _|k p' S Al _ _|c u o' _ _ _]; [left; reflexivity|right; exists k, p'; auto|left; reflexivity]. Qed.
(** The steps of the proxy alone, in their order; each moment of them is one
    of the whole. *)
Theorem world_pool h M : phist_w h M -> exists g N f, PoolNgx.History cd1 (zs hostv) g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = w_px (h n)) /\ (forall n, n <= N -> exists j, j <= M /\ g n = w_px (h j)) /\ forall n, n < M -> f (S n) <= S (f n).
Proof.
  intros [I St]. induction M as [|M IH].
  - exists (fun _ => w_px (h 0)), 0, (fun _ => 0). split; [split; [exact (sw_px _ I)|intros n L; lia]|]. split; [reflexivity|]. split; [auto|]. split; [intros n L; now replace n with 0 by lia|]. split; [intros n _; exists 0; auto|intros n L; lia].
  - destruct IH as (g & N & f & [G0 G] & Fm & Mo & A & On & Sp); [intros n L; apply St; lia|]. destruct (px_step _ _ (St M (Nat.lt_succ_diag_r M))) as [Q|(k & p' & S1 & S2 & Q)].
    + exists g, N, (fun n => if n <=? M then f n else N). split; [split; assumption|]. split; [destruct (Nat.leb_spec (S M) M); [lia|reflexivity]|]. split; [|split; [|split]].
      * intros i j L K. destruct (Nat.leb_spec i M), (Nat.leb_spec j M); try lia; [apply Mo; lia|]. rewrite <- Fm. apply Mo; lia.
      * intros n L. destruct (Nat.leb_spec n M) as [K|K]; [exact (A n K)|]. assert (n = S M) as -> by lia. rewrite Q, <- Fm. apply A. lia.
      * intros n L. destruct (On n L) as (j & K & E). exists j. split; [lia|exact E].
      * intros n L. destruct (Nat.leb_spec n M); [|lia]. destruct (Nat.leb_spec (S n) M); [apply Sp; lia|]. assert (n = M) as -> by lia. lia.
    + assert (En : g N = w_px (h M)) by (rewrite <- Fm; apply A; lia). exists (fun n => if n <=? N then g n else w_px (h (S M))), (S N), (fun n => if n <=? M then f n else S N). split; [split|split; [|split; [|split; [|split]]]].
      * exact G0.
      * intros n L. destruct (Nat.leb_spec n N); [|lia]. destruct (Nat.leb_spec (S n) N); [apply G; lia|]. assert (n = N) as -> by lia. rewrite En. eauto.
      * destruct (Nat.leb_spec (S M) M); [lia|reflexivity].
      * intros i j L K. destruct (Nat.leb_spec i M), (Nat.leb_spec j M); try lia; [apply Mo; lia|]. pose proof (Mo i M ltac:(lia) (le_n M)). lia.
      * intros n L. destruct (Nat.leb_spec n M) as [K|K].
        -- pose proof (Mo n M K (le_n M)). destruct (Nat.leb_spec (f n) N); [exact (A n K)|lia].
        -- assert (n = S M) as -> by lia. destruct (Nat.leb_spec (S N) N); [lia|reflexivity].
      * intros n L. destruct (Nat.leb_spec n N) as [K|K]; [destruct (On n K) as (j & J & E); exists j; split; [lia|exact E]|exists (S M); auto].
      * intros n L. destruct (Nat.leb_spec n M); [|lia]. destruct (Nat.leb_spec (S n) M); [apply Sp; lia|]. assert (n = M) as -> by lia. lia.
Qed.
Theorem world_loans h M : phist_w h M -> exists L, lrun cd1 (zs hostv) (w_px (h M)) L /\ forall c j k i, nth_error (loans c L) j = Some (k, i) <->
  nth_error (m_who (w_px (h M)) c) j = Some k /\ exists u a, nth_error (m_cs (w_px (h M))) c = Some u /\ nth_error (X.u_att u) j = Some a /\ X.a_no a = i.
Proof. intros H. destruct (run_lrun _ _ _ (ba_px _ (basic_all h M M H (le_n M)))) as (L & R). exists L. split; [exact R|]. intros c j k i. exact (loan_request _ _ _ _ c j k i R). Qed.
End WORLD.
