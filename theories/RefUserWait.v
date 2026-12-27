(** One request of the client that holds its content back, and any server:
    together they make a run of [HFExpect].  The server's side is the
    environment; it does any of that run's steps.  The client's side is
    [RefUser], move by move. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFPipe HFClientConn HFAssoc HFClientRead HFDuplex HFDuplexEx HFServerRead HFClient HFRequestFields ClientReq HFClientStream HFOctets RefClient RefOutbound RefTransport RefSend RefUser RefUserLife HFGiven HFExpect.
Import ListNotations.

(** ** The client, as [HFExpect] sees it *)
Definition closed k := match c_mode k with MClosed => true | _ => false end.
Definition consumed k := firstn (length (c_all k) - length (c_in k)) (c_all k).
Definition holds u := match u_hold u with Some _ => true | None => false end.
Definition view u tm s :=
  let k := u_conn u in
  mkX (c_out k) (holds u) tm (closed k) (closed k) (c_all k) (consumed k) (map snd (c_got k))
    (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s).
Definition clocks u o := match o with TimedOut => holds u | _ => false end.
(** The client gets what the server wrote. *)
Definition Fed (u : user) (o : outcome) (s : xst) :=
  match o with Came y => Starts (c_all (u_conn u) ++ y) (sw s) | _ => True end.
Definition client_kept s s' :=
  cw s' = cw s /\ c_hold s' = c_hold s /\ c_timed s' = c_timed s /\ c_stop s' = c_stop s /\
  c_shut s' = c_shut s /\ cr s' = cr s /\ cc s' = cc s /\ got s' = got s.

Section Wait.
Variables (c : xcfg) (p : xplan).
Hypothesis Hro : x_ro c = RoleUA.
Hypothesis Hfv : wt_forever (x_wt c) = false.

(** The client and a server, from the moment the client begins. *)
Inductive Joint u0 : user -> xst -> Prop :=
| J_begin : Joint u0 u0 (xinit c)
| J_server u s s' : Joint u0 u s -> XStep c p s s' -> client_kept s s' -> Joint u0 u s'
| J_next u s : Joint u0 u s -> let v := snd (user_next u) in Joint u0 v (view v (c_timed s) s)
| J_did u s o : Joint u0 u s -> Fed u o s -> let v := user_did u o in
    Joint u0 v (view v (c_timed s || clocks u o) s).

Record Fit u : Prop := {
  ft_inv : KInv ua (u_conn u);
  ft_todo : u_todo u = [];
  ft_text : c_out (u_conn u) ++ c_left (u_conn u) = x_all p;
  ft_wait : (c_wait (u_conn u) = [x_q p] /\ final_got (map snd (c_got (u_conn u))) = false) \/ c_wait (u_conn u) = [];
  ft_hold : forall n, u_hold u = Some n -> length (c_out (u_conn u)) + n = length (x_hd p) }.

Lemma view_same u v tm s : u_conn v = u_conn u -> holds v = holds u -> view v tm s = view u tm s.
Proof. intros E H. unfold view. now rewrite E, H. Qed.
Lemma run_to a b d : XStep c p a b -> b = d -> XRun c p a d.
Proof. intros S <-. exact (xrun_one _ _ _ _ S). Qed.
Lemma fit_inv u ev : KInv ua (u_conn u) -> KInv ua (paced_client (u_conn u) ev).
Proof. intros I. exact (krun_inv _ _ _ I (prun_krun _ _ _ _ _ _ (pace_one _ ev))). Qed.

Lemma cut_front {A} (a b : list A) : firstn (length (a ++ b) - length b) (a ++ b) = a.
Proof. rewrite length_app, Nat.add_sub, firstn_app, Nat.sub_diag, firstn_all. apply app_nil_r. Qed.
Lemma consumed_split k : KInv ua k -> c_all k = consumed k ++ c_in k.
Proof. intros I. destruct (ki_suffix _ _ I) as (u & E). unfold consumed. rewrite E, cut_front. reflexivity. Qed.
Lemma consumed_at k a : c_all k = a ++ c_in k -> consumed k = a.
Proof. intros E. unfold consumed. rewrite E. apply cut_front. Qed.

Lemma close_run u tm s : Fit u ->
  let v := with_conn u (paced_client (u_conn u) Abort) in
  Fit v /\ XRun c p (view u tm s) (view v tm s).
Proof.
  intros F v. assert (E : u_conn v = shut (u_conn u) \/ u_conn v = u_conn u).
  { unfold v, with_conn. cbn [u_conn paced_client]. unfold client. destruct (c_mode (u_conn u)); auto. }
  pose proof (fit_inv u Abort (ft_inv _ F)) as I. change (KInv ua (u_conn v)) in I.
  destruct F as [I0 T X W H]. split.
  - constructor; [exact I|exact T|..]; destruct E as [E|E]; rewrite ?E; assumption.
  - destruct E as [E|E].
    + eapply run_to; [apply X_cshut|]. unfold view. rewrite E. reflexivity.
    + rewrite (view_same u v); [constructor|exact E|reflexivity].
Qed.

(** *** Writing *)
Lemma no_closing_seen u tm s : KInv ua (u_conn u) -> reads (u_conn u) -> ~ ClosingSeen (view u tm s).
Proof.
  intros I R (r & J & _ & P). cbn [view got] in J. apply in_map_iff in J as ((i & r') & <- & J).
  destruct (ki_told _ _ I _ _ J P); destruct R; congruence.
Qed.
Lemma write_run u tm s n : Fit u ->
  Fit (user_did u (Wrote n)) /\ XRun c p (view u tm s) (view (user_did u (Wrote n)) tm s).
Proof.
  intros F. set (v := user_did u (Wrote n)). pose proof F as [I T X W H].
  pose proof (fit_inv u (Sent (Nat.min n (length (writable u)))) I) as I'. change (KInv ua (u_conn v)) in I'.
  assert (C : (reads (u_conn u) /\ let m := Nat.min n (length (writable u)) in
      u_conn v = mkCconn (c_all (u_conn u)) (c_in (u_conn u)) (c_end (u_conn u)) (c_sent (u_conn u)) (c_wait (u_conn u))
        (c_got (u_conn u)) (c_out (u_conn u) ++ firstn m (c_left (u_conn u))) (skipn m (c_left (u_conn u))) (c_mode (u_conn u))) \/
    (writable u = [] /\ u_conn v = u_conn u)).
  { unfold v, user_did. cbn [u_conn paced_client]. unfold client, writable, reads. destruct (c_mode (u_conn u)); auto. }
  assert (B : holds v = holds u) by (unfold v, user_did, holds; cbn [u_hold]; destruct (u_hold u); reflexivity).
  destruct C as [[R C]|[N C]].
  2: { split; [constructor; [exact I'|exact T|..]; rewrite ?C; try assumption|rewrite (view_same u v) by assumption; constructor].
    intros h Eh. unfold v, user_did in Eh. cbn [u_hold] in Eh. rewrite N in Eh. cbn [length] in Eh. rewrite Nat.min_0_r in Eh.
    destruct (u_hold u) as [j|]; [|discriminate]. injection Eh as <-. rewrite Nat.sub_0_r. now apply H. }
  cbv zeta in C. set (m := Nat.min n (length (writable u))) in *.
  assert (Lm : m <= length (c_left (u_conn u)) /\ forall j, u_hold u = Some j -> m <= j).
  { unfold m, writable. destruct R as [->| ->]; (destruct (u_hold u) as [j|]; [rewrite length_firstn; split; [lia|intros ? [= <-]; lia]|split; [lia|discriminate]]). }
  assert (Lf : length (firstn m (c_left (u_conn u))) = m) by (rewrite length_firstn; lia).
  split.
  - constructor; [exact I'|exact T|..]; rewrite C; cbn [c_out c_left c_wait c_got]; [|exact W|].
    + rewrite <- app_assoc, firstn_skipn. exact X.
    + intros h Eh. unfold v, user_did in Eh. cbn [u_hold] in Eh. fold m in Eh. destruct (u_hold u) as [j|] eqn:Ej; [|discriminate].
      injection Eh as <-. rewrite length_app, Lf. specialize (H j eq_refl). destruct Lm as [_ Lm]. specialize (Lm j eq_refl). lia.
  - destruct (firstn m (c_left (u_conn u))) as [|b w] eqn:Ew.
    + replace (view v tm s) with (view u tm s); [constructor|]. unfold view. rewrite B, C. cbn. rewrite app_nil_r. reflexivity.
    + assert (Cl : closed (u_conn u) = false) by (unfold closed; destruct R as [->| ->]; reflexivity).
      refine (run_to _ _ _ (X_write c p (view u tm s) (b :: w) Cl Cl _ _ _ _) _); cbn [cw c_hold view];
        [discriminate| | | |unfold view; rewrite B, C; reflexivity].
      * exists (skipn m (c_left (u_conn u))). rewrite <- app_assoc, <- Ew, firstn_skipn. symmetry. exact X.
      * unfold holds. destruct (u_hold u) as [j|]; [|discriminate]. intros _. rewrite length_app, Lf.
        specialize (H j eq_refl). destruct Lm as [_ Lm]. specialize (Lm j eq_refl). lia.
      * intros _. apply no_closing_seen; assumption.
Qed.

(** *** Receiving *)
Lemma come_run u tm s y : Fit u -> Fed u (Came y) s ->
  Fit (user_did u (Came y)) /\ XRun c p (view u tm s) (view (user_did u (Came y)) tm s).
Proof.
  intros F G. set (v := user_did u (Came y)). pose proof F as [I T X W H].
  pose proof (fit_inv u (Input y) I) as I'. change (KInv ua (u_conn v)) in I'.
  assert (C : (closed (u_conn u) = false /\
      u_conn v = mkCconn (c_all (u_conn u) ++ y) (c_in (u_conn u) ++ y) EOpen (c_sent (u_conn u)) (c_wait (u_conn u))
        (c_got (u_conn u)) (c_out (u_conn u)) (c_left (u_conn u)) (c_mode (u_conn u))) \/ u_conn v = u_conn u).
  { unfold v, user_did, closed. cbn [with_conn u_conn paced_client]. unfold client. destruct (c_mode (u_conn u)), (c_end (u_conn u)); auto. }
  destruct C as [[Cl C]|C].
  2: { split; [constructor; [exact I'|exact T|..]; rewrite C; assumption|rewrite (view_same u v); [constructor|exact C|reflexivity]]. }
  split; [constructor; [exact I'|exact T|..]; rewrite C; assumption|].
  assert (Q : consumed (u_conn v) = consumed (u_conn u)).
  { apply consumed_at. rewrite C. cbn [c_all c_in]. rewrite (consumed_split _ I) at 1. symmetry. apply app_assoc. }
  destruct y as [|b y].
  - replace (view v tm s) with (view u tm s); [constructor|]. unfold view. rewrite Q, C. cbn [c_all c_out c_got]. rewrite app_nil_r. reflexivity.
  - refine (run_to _ _ _ (X_crecv c p (view u tm s) (b :: y) Cl _ G) _); [discriminate|].
    unfold view. rewrite Q, C. reflexivity.
Qed.

Lemma final_got_snoc l r : final_got (l ++ [r]) = final_got l || negb (interim (rsp_status r)).
Proof. unfold final_got. rewrite existsb_app. cbn. now rewrite orb_false_r. Qed.

Lemma decok_101 m up d e : DecOk m up d -> In e d -> rsp_status (fst e) = 101 -> up = true.
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; [intros []|..]; intros Ne E;
    (apply in_app_iff in Ne as [Ne|[<-|[]]]; [auto|]); cbn [fst] in E; [rewrite E in I; discriminate|auto].
Qed.

(** One look at the input: nothing, a response, or the connection given up. *)
Lemma poll_run u tm s : Fit u -> c_end (u_conn u) = EOpen -> XInv c p (view u tm s) ->
  c_wait (u_conn u) <> [] ->
  let t := paced_client (u_conn u) Poll in
  Fit (with_conn u t) /\ XRun c p (view u tm s) (view (with_conn u t) tm s).
Proof.
  intros F O V N. cbv zeta. pose proof F as [I T X W H]. destruct W as [[W L]|W]; [|contradiction].
  pose proof (fit_inv u Poll I) as I'. 
  assert (St : Fit (with_conn u (u_conn u)) /\ XRun c p (view u tm s) (view (with_conn u (u_conn u)) tm s)).
  { split; [|constructor]. constructor; auto. }
  cbn [paced_client] in *. unfold client in *.
  destruct (c_mode (u_conn u)) eqn:M; try exact St.
  all: assert (Cl : closed (u_conn u) = false) by (unfold closed; rewrite M; reflexivity).
  all: unfold poll in *; rewrite W in *; pose proof (client_says_ok RoleUA (c_end (u_conn u)) (req_method (x_q p)) (c_in (u_conn u))) as J;
    destruct (client_says _ _ _ _) as [r z k| | | |]; try exact St.
  all: try (split; [constructor; auto|eapply run_to; [apply X_cshut|reflexivity]]).
  all: rewrite O in J; destruct (client_reads _ _ _ _ _ _ _ J) as [(y & Ey & _)|(? & _)]; [|discriminate].
  all: assert (Sp : cr (view u tm s) = cc (view u tm s) ++ y ++ z) by (cbn [cr cc view]; rewrite <- Ey; apply consumed_split; exact I).
  all: rewrite <- Hro in J; rewrite Ey in J.
  all: pose proof (X_read c p (view u tm s) r y z k Cl L Sp J) as Rd.
  all: assert (Fi : is_final (x_q p) r = false -> interim (rsp_status r) = true).
  1,3: intros Nf; destruct (interim (rsp_status r)) eqn:Ei; [reflexivity|]; exfalso;
    enough (is_final (x_q p) r = true) by congruence;
    apply final_interim; [exact Ei|]; intros E1;
    destruct (read_step _ _ _ _ _ _ _ V Sp J) as (e & Ne & _ & Sm);
    apply (decok_101 _ _ _ _ (xi_dec _ _ _ V) (nth_error_In _ _ Ne));
    rewrite (proj1 (proj2 Sm)); exact E1.
  all: set (a := answer _ _ _ _ _ _) in *.
  all: assert (Ca : consumed a = consumed (u_conn u) ++ y)
    by (apply consumed_at; unfold a, answer; cbn [c_all c_in]; rewrite (consumed_split _ I), Ey at 1; apply app_assoc).
  all: assert (Fa : Fit (with_conn u a)).
  1,3: constructor; [exact I'|exact T|exact X| |exact H]; unfold a, answer; cbn [with_conn u_conn c_wait c_got];
    destruct (is_final (x_q p) r) eqn:Ef; [now right|left]; split; [exact W|];
    rewrite map_app; cbn [map snd]; rewrite final_got_snoc, L; now rewrite (Fi eq_refl).
  all: split; [exact Fa|].
  all: assert (Mid : view (with_conn u a) tm s =
    mkX (c_out (u_conn u)) (holds u) tm (closed a) (closed a) (c_all (u_conn u)) (consumed (u_conn u) ++ y)
      (map snd (c_got (u_conn u)) ++ [r]) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
    by (unfold view; cbn [with_conn u_conn]; rewrite Ca; unfold a; cbn [answer c_out c_all c_got]; rewrite map_app; reflexivity).
  all: rewrite Mid; destruct (closed a);
    [eapply XR_step; [exact (xrun_one _ _ _ _ Rd)|]; refine (eq_rect _ (XStep c p _) (X_cshut c p _) _ _); reflexivity
    |refine (run_to _ _ _ Rd _); cbn [view cw c_hold c_timed c_stop c_shut cr cc got]; rewrite Cl; reflexivity].
Qed.

Lemma timed_run u tm s : Fit u ->
  Fit (user_did u TimedOut) /\ XRun c p (view u tm s) (view (user_did u TimedOut) (tm || holds u) s).
Proof.
  intros [I T X W H]. split; [constructor; try assumption; discriminate|].
  destruct (holds u) eqn:B.
  - refine (run_to _ _ _ (X_timeout c p (view u tm s) B Hfv) _). unfold view. rewrite orb_true_r. reflexivity.
  - rewrite orb_false_r. unfold view. rewrite B. constructor.
Qed.
Lemma go_run u tm s i r fault : Fit u -> In (i,r) (c_got (u_conn u)) -> rsp_status r = 100 ->
  let v := mkUser (u_conn u) (u_todo u) (u_serial u) None fault in
  Fit v /\ XRun c p (view u tm s) (view v tm s).
Proof.
  intros [I T X W H] J E v. split; [constructor; try assumption; discriminate|].
  destruct (holds u) eqn:B.
  - refine (run_to _ _ _ (X_go c p (view u tm s) B _) _); [|reflexivity].
    exists r. split; [exact (in_map snd _ _ J)|left]. unfold is_100. now rewrite E.
  - unfold view. rewrite B. constructor.
Qed.
Lemma fault_run u tm s fault : Fit u ->
  let v := mkUser (u_conn u) (u_todo u) (u_serial u) (u_hold u) fault in Fit v /\ XRun c p (view u tm s) (view v tm s).
Proof. intros [I T X W H] v. split; [constructor; assumption|constructor]. Qed.

Lemma next_run u tm s : Fit u -> c_end (u_conn u) = EOpen -> XInv c p (view u tm s) ->
  Fit (snd (user_next u)) /\ XRun c p (view u tm s) (view (snd (user_next u)) tm s).
Proof.
  intros F O V. unfold user_next. rewrite (ft_todo _ F). destruct (writable u); [|split; [exact F|constructor]].
  unfold user_receive. destruct (u_fault u); [apply close_run; exact F|].
  destruct (c_wait (u_conn u)) as [|q0 qs] eqn:W.
  { destruct (c_mode (u_conn u)); try (apply close_run; exact F). split; [exact F|constructor]. }
  assert (N : c_wait (u_conn u) <> []) by congruence. clear q0 qs W.
  destruct (poll_run u tm s F O V N) as [F1 R1]. unfold guarded_poll.
  set (t := paced_client (u_conn u) Poll) in *.
  destruct (nth_error _ _) as [[i r]|] eqn:G.
  2: { assert (S : Fit (with_conn u t) /\ XRun c p (view u tm s) (view (with_conn u t) tm s)) by auto.
    destruct (c_mode t); try exact S;
      (destruct (close_run (with_conn u t) tm s F1) as [F2 R2]; split; [exact F2|exact (xrun_trans _ _ _ _ _ R1 R2)]). }
  apply nth_error_In in G.
  assert (S : exists w, u_conn w = (if unsafe_reuse r then paced_client t Abort else t) /\ u_hold w = u_hold u /\
    u_todo w = u_todo u /\ u_serial w = u_serial u /\ In (i,r) (c_got (u_conn w)) /\ Fit w /\ XRun c p (view u tm s) (view w tm s)).
  { destruct (unsafe_reuse r); [|exists (with_conn u t); auto 9].
    destruct (close_run (with_conn u t) tm s F1) as [F2 R2]. exists (with_conn (with_conn u t) (paced_client t Abort)).
    do 4 (split; [reflexivity|]). split; [|split; [exact F2|exact (xrun_trans _ _ _ _ _ R1 R2)]].
    cbn [with_conn u_conn paced_client]. unfold client. destruct (c_mode t); exact G. }
  destruct S as (w & E1 & E2 & E3 & E4 & J & F2 & R2). cbn [fst snd]. rewrite <- E1, <- E2, <- E3, <- E4.
  destruct (Nat.eqb_spec (rsp_status r) 100) as [E|E].
  - destruct (go_run w tm s i r (unsafe_reuse r) F2 J E) as [F3 R3]. split; [exact F3|exact (xrun_trans _ _ _ _ _ R2 R3)].
  - destruct (fault_run w tm s (unsafe_reuse r) F2) as [F3 R3]. split; [exact F3|exact (xrun_trans _ _ _ _ _ R2 R3)].
Qed.

(** *** The input stays open only if it was *)
Lemma end_back k k' : KRun ua k k' -> c_end k' = EOpen -> c_end k = EOpen.
Proof.
  induction 1 as [|k1 k2 _ IH S]; [auto|]. intros E. apply IH.
  destruct S; cbn [c_end] in E; try assumption; try contradiction.
  destruct (interim_up _ _); exact E.
Qed.
Lemma step_open u v : UStep u v -> c_end (u_conn v) = EOpen -> c_end (u_conn u) = EOpen.
Proof. intros S. exact (end_back _ _ (prun_krun _ _ _ _ _ _ (step_paced _ _ S))). Qed.
Lemma gone_open u e : c_end (u_conn (user_did u (Gone e))) = EOpen -> u_conn (user_did u (Gone e)) = u_conn u.
Proof.
  cbn [user_did with_conn u_conn paced_client]. unfold client.
  destruct (c_mode (u_conn u)), (c_end (u_conn u)) eqn:O, e; cbn; intros E; try reflexivity; discriminate.
Qed.

(** ** Together they are a run of [HFExpect] *)
Lemma same_view u s s' : s = view u (c_timed s) s -> client_kept s s' -> s' = view u (c_timed s') s'.
Proof.
  intros E (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). rewrite E in A1, A2, A4, A5, A6, A7, A8.
  destruct s'. cbn in *. subst. reflexivity.
Qed.
Theorem joint_run u0 : Fit u0 -> view u0 false (xinit c) = xinit c ->
  forall u s, Joint u0 u s -> c_end (u_conn u) = EOpen ->
  Fit u /\ s = view u (c_timed s) s /\ XRun c p (xinit c) s.
Proof.
  intros F0 E0. induction 1 as [|u s s' J IH S K|u s J IH v|u s o J IH G v]; intros O.
  - split; [exact F0|]. split; [symmetry; exact E0|constructor].
  - destruct (IH O) as (F & E & R). split; [exact F|]. split; [exact (same_view _ _ _ E K)|exact (XR_step _ _ _ _ _ R S)].
  - pose proof (step_open _ _ (U_next u) O) as O1. destruct (IH O1) as (F & E & R).
    assert (V : XInv c p (view u (c_timed s) s)) by (rewrite <- E; exact (xrun_inv _ _ _ R)).
    destruct (next_run u (c_timed s) s F O1 V) as [F1 R1]. rewrite <- E in R1.
    split; [exact F1|]. split; [reflexivity|exact (xrun_trans _ _ _ _ _ R R1)].
  - pose proof (step_open _ _ (U_did u o) O) as O1. destruct (IH O1) as (F & E & R).
    assert (S : Fit v /\ XRun c p (view u (c_timed s) s) (view v (c_timed s || clocks u o) s)).
    { destruct o as [n|y|e|]; cbn [clocks]; rewrite ?orb_false_r.
      - apply write_run; exact F.
      - apply come_run; assumption.
      - assert (Q : u_conn v = u_conn u) by (apply gone_open; exact O).
        rewrite (view_same u v) by (exact Q || reflexivity). split; [|constructor].
        destruct F as [I T X W H]. constructor; [| exact T|..]; rewrite Q; assumption.
      - apply timed_run; exact F. }
    destruct S as [F1 R1]. rewrite <- E in R1. split; [exact F1|]. split; [reflexivity|exact (xrun_trans _ _ _ _ _ R R1)].
Qed.
End Wait.

(** ** The first move sends the header section, or everything *)
Definition hold_of (p : xplan) (waits : bool) := if waits then Some (length (x_hd p)) else None.
Theorem first_move p waits serial u : check_q (x_all p) = Some (x_q p) -> x_hd p <> [] ->
  user_open [x_all p] serial (hold_of p waits) = Some u ->
  let v := snd (user_next u) in
  fst (user_next u) = Write (if waits then x_hd p else x_all p) /\ Fit p v /\ c_end (u_conn v) = EOpen /\
  forall c, wt_waits (x_wt c) = waits -> view v false (xinit c) = xinit c.
Proof.
  intros Q N U. assert (Eu : u = mkUser cfresh [x_all p] serial (hold_of p waits) false)
    by (unfold user_open, hold_of in U; destruct waits; injection U as <-; reflexivity).
  assert (Na : x_all p <> []) by (unfold x_all; destruct (x_hd p); [contradiction|discriminate]).
  assert (I0 : KInv ua (u_conn u)) by (rewrite Eu; exact (cfresh_inv ua)).
  pose proof (krun_inv _ _ _ I0 (prun_krun _ _ _ _ _ _ (step_paced _ _ (U_next u)))) as I.
  assert (W : forall k, c_left k = x_all p -> reads k ->
    writable (mkUser k [] serial (hold_of p waits) false) = if waits then x_hd p else x_all p).
  { intros k L R. unfold writable. cbn [u_conn u_hold]. rewrite L.
    destruct R as [->| ->]; destruct waits; cbn [hold_of]; try reflexivity; unfold x_all; rewrite firstn_app, Nat.sub_diag, firstn_all; apply app_nil_r. }
  set (k := enqueue cfresh (x_all p) (x_q p)).
  assert (S : user_next u = (Write (if waits then x_hd p else x_all p), mkUser k [] serial (hold_of p waits) false)).
  { rewrite Eu. unfold user_next. cbn [u_conn u_todo u_serial u_hold u_fault].
    assert (W0 : writable (mkUser cfresh [x_all p] serial (hold_of p waits) false) = []) by (destruct waits; cbn; [destruct (length _)|]; reflexivity).
    rewrite W0. cbn [cfresh c_wait is_nil_list orb]. 
    assert (K : paced_client cfresh (RefClient.Start (x_all p)) = k) by (cbn [paced_client]; change (may_start cfresh) with true; unfold client; cbn [cfresh c_mode ready c_left c_end c_wait c_in]; rewrite Q; reflexivity).
    change (mkCconn _ _ _ _ _ _ _ _ _) with cfresh. rewrite K. cbv zeta. rewrite W;
      [|reflexivity|unfold reads, k, enqueue; cbn [c_mode]; destruct (says_close _); auto].
    destruct waits; [destruct (x_hd p)|destruct (x_all p)]; try contradiction; reflexivity. }
  cbv zeta. rewrite S in I |- *. cbn [fst snd] in I |- *. split; [reflexivity|]. split; [|split; [reflexivity|]].
  - constructor; [exact I|reflexivity|reflexivity|left; split; reflexivity|].
    intros n En. destruct waits; [|discriminate]. injection En as <-. reflexivity.
  - intros c E. unfold view, xinit. rewrite E. unfold closed, holds. cbn [u_conn u_hold k enqueue c_mode].
    destruct (says_close _), waits; reflexivity.
Qed.

(** ** The statement *)
Theorem user_waits c p serial u : x_ro c = RoleUA -> wt_forever (x_wt c) = false ->
  check_q (x_all p) = Some (x_q p) -> x_hd p <> [] ->
  user_open [x_all p] serial (hold_of p (wt_waits (x_wt c))) = Some u ->
  forall v s, Joint c p (snd (user_next u)) v s -> c_end (u_conn v) = EOpen ->
  XRun c p (xinit c) s /\ s = view v (c_timed s) s.
Proof.
  intros R F Q N O v s J E. destruct (first_move p _ serial u Q N O) as (_ & F0 & _ & V0).
  destruct (joint_run c p R F _ F0 (V0 c eq_refl) v s J E) as (_ & A & B). auto.
Qed.
