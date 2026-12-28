(** * SD-TR: the joint condition made short, and what a fixed span hides (TR35, TR36)

    - [joint_short]: on runs whose record is true, [Judge] and
      [BoundaryOK] together are [EOK] and [Within] together.  [Judge]'s
      own check of how much was read when an answer was made is not to be
      left out where [Judge] stands alone: [joint_needs].
    - [Late]: an octet was counted in for a request beyond an end that was
      declared for it.  It speaks of the reader alone, of no request
      written.
    - [late_step]: it can only come about when the origin counts more in
      for a request that it has declared over ([More]); so a reader can
      keep it as one bit.  [late_for_good]: the bit never falls.
    - [bound_not_late]: [BoundaryOK] excludes it.
    - [eok_last_open]: under [EOK] only the last request of a connection
      can be open: another one is begun only when the one before is over. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun TREarly TRGround TRConsume TRBound.
Import ListNotations.
Local Abbreviation len := List.length.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

(** ** Judge and BoundaryOK together *)
Theorem joint_short s : Run true s -> (Judge s /\ BoundaryOK s <-> EOK (st_log s) /\ Within s).
Proof.
  intros R. split; [intros ([K _] & (_ & W & _)); auto|]. intros [K W]. assert (B : BoundaryOK s) by now apply (eok_bound _ _ R K). split; [exact (bound_judge _ R K B)|exact B].
Qed.
Theorem joint_right s : Run true s -> EOK (st_log s) -> Within s -> Right s /\ BoundaryOK s.
Proof. intros R K W. destruct (proj2 (joint_short _ R) (conj K W)) as [J B]. split; [exact (right_sound _ R J)|exact B]. Qed.
(** [EOK] alone gives neither, and neither [Judge] nor [EOK] gives [Within]. *)
Theorem joint_needs : (exists s, Run true s /\ EOK (st_log s) /\ ~ Judge s) /\ exists s, Run true s /\ EOK (st_log s) /\ Judge s /\ ~ Within s.
Proof.
  destruct bound_runs as (_ & _ & _ & _ & (s & _ & R & K & J & _) & (s' & _ & R' & K' & J' & _ & B' & _) & _). split.
  - exists s. split; [exact R|]. split; [now apply K|]. intros H. apply J in H. discriminate H.
  - exists s'. assert (E : EOK (st_log s')) by now apply K'. split; [exact R'|]. split; [exact E|]. split; [now apply J'|]. intros W. pose proof (proj2 B' (proj2 (eok_bound _ _ R' E) W)) as H. discriminate H.
Qed.

(** ** More after the end *)
Definition Late (s : state) : Prop := exists c j a m x, nth_error (eps s c) j = Some (a, m) /\ In (Consumed c j x) (st_log s) /\ x < a + m.
Theorem not_late s : ~ Late s <-> forall c j a m x, nth_error (eps s c) j = Some (a, m) -> In (Consumed c j x) (st_log s) -> a + m <= x.
Proof.
  split; [intros N c j a m x E I; destruct (Nat.le_gt_cases (a + m) x) as [L|L]; [exact L|destruct N; exists c, j, a, m, x; auto]|]. intros H (c & j & a & m & x & E & I & L). pose proof (H _ _ _ _ _ E I). lia.
Qed.
Definition lateb (s : state) : bool := existsb (fun e => match e with Consumed c j x => match nth_error (eps s c) j with Some (a, m) => x <? a + m | None => false end | _ => false end) (st_log s).
Theorem lateb_ok s : lateb s = true <-> Late s.
Proof.
  unfold lateb. rewrite existsb_exists. split.
  - intros (e & I & E). destruct e as [| |c j x| | | | | | |]; try discriminate E. destruct (nth_error _ j) as [[a m]|] eqn:N; [|discriminate E]. apply Nat.ltb_lt in E. exists c, j, a, m, x. auto.
  - intros (c & j & a & m & x & E & I & L). exists (Consumed c j x). split; [exact I|]. rewrite E. now apply Nat.ltb_lt.
Qed.
Theorem late_for_good h s x s' : Run h s -> does s x = Some s' -> Late s -> Late s'.
Proof.
  intros _ D (c & j & a & m & y & E & I & L). destruct (eps_grow _ _ _ D _ _ _ _ E) as (m' & E' & Lm). destruct (log_grows _ _ _ D) as (z & Z). exists c, j, a, m', y. split; [exact E'|]. split; [rewrite Z; apply in_or_app; now left|lia].
Qed.
Theorem late_step h s x s' : Run h s -> does s x = Some s' ->
  (Late s' <-> Late s \/ exists c n e a m y, x = More c n /\ 0 < n /\ eps s c = e ++ [(a, m)] /\ In (Consumed c (len e) y) (st_log s) /\ y < a + m + n).
Proof.
  intros R D. pose proof (told_run _ _ R) as T. split.
  - intros (c & j & a & m & y & E & I & L). apply (done_step _ _ _ _ _ _ D) in I as [I|(-> & -> & Lj)].
    + destruct (eps_step _ _ _ D c) as [Q|[(n & -> & Q)|(n & e & a0 & m0 & -> & Q0 & Q & Ep)]].
      * left. rewrite Q in E. exists c, j, a, m, y. auto.
      * left. rewrite Q in E. destruct (Nat.lt_ge_cases j (len (eps s c))) as [Lj|Lj]; [rewrite (nth_error_app1 (eps s c) _ Lj) in E; exists c, j, a, m, y; auto|].
        exfalso. assert (F : forall s c j y, Run h s -> In (Consumed c j y) (st_log s) -> j < len (eps s c)); [|pose proof (F _ _ _ _ R I); lia].
        clear. intros s c j y R. induction R as [|s x s' R IH D _]; [intros []|]. intros I. pose proof (eps_grow _ _ _ D) as G. apply (done_step _ _ _ _ _ _ D) in I as [I|(-> & _ & Lj)].
        -- apply IH in I. destruct (nth_error (eps s c) j) as [[a m]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (G _ _ _ _ E) as (m' & E' & _). apply nth_error_Some. intros Z. pose proof (eq_trans (eq_sym E') Z) as Q. discriminate Q.
        -- destruct (nth_error (eps s c) j) as [[a m]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (G _ _ _ _ E) as (m' & E' & _). apply nth_error_Some. intros Z. pose proof (eq_trans (eq_sym E') Z) as Q. discriminate Q.
      * rewrite Q in E. destruct (Nat.lt_ge_cases j (len e)) as [Lj|Lj]; [rewrite (nth_error_app1 e _ Lj) in E; left; exists c, j, a, m, y; split; [rewrite Q0; exact (nth_old _ _ _ _ E)|auto]|].
        rewrite (nth_error_app2 e _ Lj) in E. destruct (j - len e) as [|[|?]] eqn:Z; try discriminate E. injection E as <- <-. assert (j = len e) as -> by lia.
        destruct (Nat.le_gt_cases (a0 + m0) y) as [L0|L0].
        -- right. exists c, n, e, a0, m0, y. split; [reflexivity|]. split; [lia|]. split; [exact Q0|]. split; [exact I|lia].
        -- left. exists c, (len e), a0, m0, y. split; [rewrite Q0, (nth_error_app2 e _ (le_n _)), Nat.sub_diag; reflexivity|auto].
    + left. exfalso. destruct (eps_step _ _ _ D c) as [Q|[(n & Q & _)|(n & e & a0 & m0 & Q & _)]]; [|discriminate Q|discriminate Q]. rewrite Q in E. destruct (t_eps _ _ _ T _ _ _ _ E) as (_ & _ & Le). lia.
  - intros [H|(c & n & e & a & m & y & -> & Ln & E & I & L)]; [exact (late_for_good _ _ _ _ R D H)|]. destruct (log_grows _ _ _ D) as (z & Z).
    destruct (eps_step _ _ _ D c) as [Q|[(n' & Q & _)|(n' & e' & a' & m' & [= <-] & Q0 & Q & Ep)]]; [|discriminate Q|].
    + exfalso. destruct s as [f o l r]. cbn [does st_pipe] in *. rewrite E, rev_app_distr in D. cbn [rev app] in D. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe] in Q. rewrite set_same in Q. cbn [p_eps] in Q. rewrite rev_involutive, E in Q. apply app_inj_tail in Q as [_ Q]. injection Q as Q. lia.
    + rewrite E in Q0. apply app_inj_tail in Q0 as [<- Q0]. injection Q0 as <- <-. exists c, (len e), a, (m + n), y. split; [rewrite Q, (nth_error_app2 e _ (le_n _)), Nat.sub_diag; reflexivity|]. split; [rewrite Z; apply in_or_app; now left|lia].
Qed.
Theorem bound_not_late h s : Run h s -> BoundaryOK s -> ~ Late s.
Proof.
  intros R (H1 & H2 & H3) (c & j & a & m & x & E & I & L). destruct (H1 _ _ _ _ E) as (i & b & S). pose proof (sent_in _ _ R _ _ _ _ S) as Lb. pose proof (H2 _ _ _ _ _ _ _ E S ltac:(lia)) as W. pose proof (H3 _ _ _ _ _ _ _ _ I E S ltac:(lia)). lia.
Qed.

(** Connection by connection. *)
Definition LateOn (s : state) (c : nat) : Prop := exists j a m x, nth_error (eps s c) j = Some (a, m) /\ In (Consumed c j x) (st_log s) /\ x < a + m.
Theorem late_on s : Late s <-> exists c, LateOn s c.
Proof. split; [intros (c & H); exists c; exact H|intros (c & H); exists c; exact H]. Qed.
Definition lateb_on (s : state) (c : nat) : bool := existsb (fun e => match e with Consumed c' j x => (c' =? c) && match nth_error (eps s c') j with Some (a, m) => x <? a + m | None => false end | _ => false end) (st_log s).
Theorem lateb_on_ok s c : lateb_on s c = true <-> LateOn s c.
Proof.
  unfold lateb_on. rewrite existsb_exists. split.
  - intros (e & I & E). destruct e as [| |c' j x| | | | | | |]; try discriminate E. apply andb_true_iff in E as [Q E]. apply Nat.eqb_eq in Q. subst c'. destruct (nth_error _ j) as [[a m]|] eqn:N; [|discriminate E]. apply Nat.ltb_lt in E. exists j, a, m, x. auto.
  - intros (j & a & m & x & E & I & L). exists (Consumed c j x). split; [exact I|]. rewrite Nat.eqb_refl, E. now apply Nat.ltb_lt.
Qed.

(** ** At most the last request is open *)
Definition LastOpen (s : state) : Prop := forall c j a m, nth_error (eps s c) j = Some (a, m) -> (forall x, ~ In (Consumed c j x) (st_log s)) -> len (eps s c) = S j.
Theorem eok_last_open h s : Run h s -> EOK (st_log s) -> LastOpen s.
Proof.
  induction 1 as [|s x s' R IH D _]; [intros _ c [|j] a m E; discriminate E|]. intros K c j a m E N. destruct (log_grows _ _ _ D) as (z & Z). pose proof K as K0. rewrite Z in K0. specialize (IH (eok_before _ _ K0)).
  assert (N0 : forall x, ~ In (Consumed c j x) (st_log s)) by (intros y I; apply (N y); rewrite Z; apply in_or_app; now left).
  destruct (eps_step _ _ _ D c) as [Q|[(n & -> & Q)|(n & e & a0 & m0 & -> & Q0 & Q & Ep)]]; rewrite Q in *.
  - exact (IH _ _ _ _ E N0).
  - destruct (Nat.lt_ge_cases j (len (eps s c))) as [Lj|Lj]; [|rewrite length_app; assert (j < len (eps s c ++ [(p_pos (st_pipe s c), n)])) by (apply nth_error_Some; intros Zz; pose proof (eq_trans (eq_sym E) Zz) as Q'; discriminate Q'); rewrite length_app in *; cbn in *; lia].
    exfalso. rewrite (nth_error_app1 (eps s c) _ Lj) in E. destruct (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E) as (B & _). destruct s as [f o l r]. cbn [does st_pipe st_log] in *. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_log] in *.
    destruct (next_waits _ _ _ _ _ _ _ K B) as (_ & _ & i & b & _ & C). exact (N0 _ C).
  - rewrite length_app. cbn. destruct (Nat.lt_ge_cases j (len e)) as [Lj|Lj].
    + rewrite (nth_error_app1 e _ Lj) in E. assert (E0 : nth_error (eps s c) j = Some (a, m)) by (rewrite Q0; exact (nth_old _ _ _ _ E)). pose proof (IH _ _ _ _ E0 N0) as W. rewrite Q0, length_app in W. exact W.
    + rewrite (nth_error_app2 e _ Lj) in E. destruct (j - len e) as [|[|?]] eqn:Zj; try discriminate E. lia.
Qed.
