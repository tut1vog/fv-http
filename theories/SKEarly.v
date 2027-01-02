(** * SK-Q7-E4-B (file SKEarly): early data that is taken, turned away, or
      sent again (T163 to T169)

    An execution of HF is one record of a connection: what each end wrote,
    what came to the other, in order.  With early data (TLS 1.3 0-RTT, QUIC
    0-RTT) the client writes before it knows whether what it writes will be
    taken.  Here that is said apart from any version, by what the transport
    does with the client's octets, and it is asked when a record of HF tells
    the truth about it.

    A connection with early data ([session]) has four moments (T163):
    - the client writes its early octets ([s_pre], and on in [s_mid]); they
      are at [Zero], 0-RTT;
    - the transport of the server decides, once, to take them all or none
      ([s_acc]; RFC 8446 §4.2.10, RFC 9001 §4.6.2).  Before that the
      server's application does nothing ([TOk], first part);
    - the server's application gets octets: after the decision, and only the
      ones that were taken;
    - the client learns the decision.  Before that it reads nothing of the
      server's ([TOk], second part): in TLS 1.3 the EncryptedExtensions, that
      say it, come before the server's Finished, and all that the server's
      application writes comes after.  What the client writes after it knows
      is at [One], 1-RTT.
    That the transport keeps these is not of HTTP; it is what TLS and QUIC
    must give ([TOk] is asked, not shown).

    On learning, the client may go on as it was, or start again as though
    the connection were new ([s_fresh]; RFC 8470 §4: after a refusal it MUST
    do the latter).  So the record that is made of a session ([record]) is
    one execution, or two: the client's early attempt, and the connection
    after.  The octets that the server's application got ([delivered]) are
    numbered over all that the client wrote; a record names them by where
    they are in it ([claimed]).  [Faithful]: what the record says came to the
    server is what did, in that order.

    - [acc_one] (T164 to T166): taken, and the client goes on: the record is
      one execution, and it is faithful.  [acc_any_run]: every execution is
      the record of such a session, with any beginning of it early in which
      the client has read nothing.  So what is proved of all executions holds
      of a connection whose early data was taken, as it is;
    - [rej_fresh]: turned away, and the client starts again: faithful.
      [attempt_silent], [rej_no_use] (T167): the early attempt is then an
      execution in which nothing came to the server, the server did
      nothing, nothing came to the client, and nothing was used;
      [silent_attempt]: and every such execution of the client's is one;
    - [rej_carry], [carry_names_rejected] (T167): turned away, and the client
      goes on as it was: not faithful.  The first octets that the record
      says came to the server are ones that were turned away;
    - [acc_fresh]: taken, and the client starts again: not faithful either;
    - [faithful_follows]: so, once anything has come, a faithful record has
      the client start again exactly when the early data was turned away;
    - [Resent], [resent_use] (T168): what was sent early and is sent again
      is a second exchange, of the second execution.  Its name is the pair
      of the attempt and the place in it; every use is of the second;
    - [back_always]: what came to the client is always named rightly, since
      it reads nothing before it learns.

    Nothing here says that what the server does with a request is done once
    (RFC 8470 §3, §4 on replay): that is another property.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

(** The protection of octets: 0-RTT, and after. *)
Inductive level := Zero | One.

Section Early.
(** ** An execution of one connection, by its octets

    [wr e]: octets the client writes with [e]; [ar e]: octets of the client's
    that come to the server; [sw e], [rc e] the other way.  An event is the
    server's ([srv e = true]) or the client's. *)
Variable A : Type.
Variable run : list A -> Prop.
Variable srv : A -> bool.
Variables wr ar sw rc : A -> nat.
Fixpoint sum (f : A -> nat) (t : list A) : nat := match t with [] => 0 | e :: t => f e + sum f t end.
Lemma sum_app f t t' : sum f (t ++ t') = sum f t + sum f t'. Proof. induction t as [|e t IH]; cbn; lia. Qed.
Hypothesis cl_only : forall e, srv e = false -> ar e = 0 /\ sw e = 0.
Hypothesis sv_only : forall e, srv e = true -> wr e = 0 /\ rc e = 0.
(** Octets come in the order they were written, and only those. *)
Hypothesis came_written : forall t, run t -> sum ar t <= sum wr t.
Hypothesis back_written : forall t, run t -> sum rc t <= sum sw t.

Definition cl (t : list A) : list A := filter (fun e => negb (srv e)) t.
Definition sv (t : list A) : list A := filter srv t.
Lemma sum_cl_wr t : sum wr (cl t) = sum wr t.
Proof. unfold cl, sv in *. induction t as [|e t IH]; [reflexivity|]. cbn. destruct (srv e) eqn:S; cbn; [rewrite (proj1 (sv_only e S)); lia|lia]. Qed.
Lemma sum_sv_wr t : sum wr (sv t) = 0.
Proof. unfold cl, sv in *. induction t as [|e t IH]; [reflexivity|]. cbn. destruct (srv e) eqn:S; cbn; [rewrite (proj1 (sv_only e S)); lia|lia]. Qed.
Lemma sum_cl_ar t : sum ar (cl t) = 0.
Proof. unfold cl, sv in *. induction t as [|e t IH]; [reflexivity|]. cbn. destruct (srv e) eqn:S; cbn; [lia|rewrite (proj1 (cl_only e S)); lia]. Qed.
Lemma sum_cl_sw t : sum sw (cl t) = 0.
Proof. unfold cl, sv in *. induction t as [|e t IH]; [reflexivity|]. cbn. destruct (srv e) eqn:S; cbn; [lia|rewrite (proj2 (cl_only e S)); lia]. Qed.
Lemma sum_sv_sw t : sum sw (sv t) = sum sw t.
Proof. unfold cl, sv in *. induction t as [|e t IH]; [reflexivity|]. cbn. destruct (srv e) eqn:S; cbn; [lia|rewrite (proj2 (cl_only e S)); lia]. Qed.

(** ** A connection with early data *)
Record session := Session {
  s_pre : list A;      (* before the transport decides *)
  s_acc : bool;        (* the early data is taken *)
  s_mid : list A;      (* after it decides, before the client learns *)
  s_post : list A;     (* after the client learns *)
  s_fresh : bool }.    (* on learning, the client starts again as though the connection were new *)
Definition whole (s : session) : list A := s_pre s ++ s_mid s ++ s_post s.
(** What TLS and QUIC give: the server's application waits for the decision;
    the client reads nothing of the server's before it learns. *)
Definition TOk (s : session) : Prop :=
  (forall e, In e (s_pre s) -> srv e = false) /\
  (forall e, In e (s_pre s ++ s_mid s) -> srv e = false -> rc e = 0).
(** The octets written early, and all. *)
Definition e0 (s : session) : nat := sum wr (s_pre s ++ s_mid s).
Definition wt (s : session) : nat := sum wr (whole s).
Definition level_of (s : session) (i : nat) : level := if i <? e0 s then Zero else One.
Definition delivered (s : session) : list nat := if s_acc s then seq 0 (wt s) else seq (e0 s) (wt s - e0 s).
Lemma delivered_level s i : In i (delivered s) -> s_acc s = false -> level_of s i = One.
Proof. unfold delivered, level_of. intros I Ac. rewrite Ac in I. apply in_seq in I. destruct (Nat.ltb_spec i (e0 s)); [lia|reflexivity]. Qed.

(** The record: one execution, or the early attempt and the connection
    after.  The server's events all go after: it never knew of the attempt. *)
Definition record (s : session) : list (list A) :=
  if s_fresh s then [cl (s_pre s ++ s_mid s); sv (s_mid s) ++ s_post s] else [whole s].
Fixpoint claimed_from (b : nat) (ts : list (list A)) : list nat :=
  match ts with [] => [] | t :: ts => seq b (sum ar t) ++ claimed_from (b + sum wr t) ts end.
Fixpoint back_from (b : nat) (ts : list (list A)) : list nat :=
  match ts with [] => [] | t :: ts => seq b (sum rc t) ++ back_from (b + sum sw t) ts end.
Definition claimed (s : session) : list nat := claimed_from 0 (record s).
Definition Faithful (s : session) : Prop := exists r, delivered s = claimed s ++ r.
Definition Runs_rec (s : session) : Prop := forall t, In t (record s) -> run t.

Lemma seq_cut b n m : n <= m -> seq b m = seq b n ++ seq (b + n) (m - n).
Proof. intros L. replace m with (n + (m - n)) at 1 by lia. apply seq_app. Qed.
Lemma whole_wr s : wt s = e0 s + sum wr (s_post s).
Proof. unfold wt, e0, whole. rewrite app_assoc, sum_app. reflexivity. Qed.

(** *** Taken *)
Theorem acc_one s : s_acc s = true -> s_fresh s = false -> Runs_rec s -> record s = [whole s] /\ Faithful s.
Proof.
  intros Ac Fr R. unfold Faithful, claimed, delivered, record. rewrite Ac, Fr. split; [reflexivity|]. cbn. rewrite app_nil_r.
  pose proof (came_written _ (R (whole s) ltac:(unfold record; rewrite Fr; left; reflexivity))) as L.
  exists (seq (0 + sum ar (whole s)) (wt s - sum ar (whole s))). apply seq_cut. exact L.
Qed.
Theorem acc_any_run t a b : run t -> t = a ++ b -> (forall e, In e a -> srv e = false -> rc e = 0) ->
  let s := Session [] true a b false in TOk s /\ whole s = t /\ record s = [t] /\ Faithful s.
Proof.
  intros R -> H s. assert (Rs : Runs_rec s) by (intros t0 [<-|[]]; exact R).
  split; [split; [intros e []|exact H]|]. split; [reflexivity|]. exact (acc_one s eq_refl eq_refl Rs).
Qed.

(** *** Turned away *)
Lemma attempt_sums s : sum ar (cl (s_pre s ++ s_mid s)) = 0 /\ sum wr (cl (s_pre s ++ s_mid s)) = e0 s /\ sum sw (cl (s_pre s ++ s_mid s)) = 0.
Proof. split; [apply sum_cl_ar|split; [apply sum_cl_wr|apply sum_cl_sw]]. Qed.
Theorem rej_fresh s : s_acc s = false -> s_fresh s = true -> Runs_rec s -> Faithful s.
Proof.
  intros Ac Fr R. unfold Faithful, claimed, delivered, record. rewrite Ac, Fr. cbn [claimed_from].
  destruct (attempt_sums s) as (A0 & W0 & _). rewrite A0, W0. cbn [seq app]. rewrite app_nil_r.
  assert (L : sum ar (sv (s_mid s) ++ s_post s) <= wt s - e0 s).
  { pose proof (came_written _ (R _ ltac:(unfold record; rewrite Fr; right; left; reflexivity))) as L. rewrite !sum_app, sum_sv_wr in L. rewrite sum_app, whole_wr. lia. }
  eexists. exact (seq_cut _ _ _ L).
Qed.
(** The early attempt: nothing came to the server, the server did nothing,
    nothing came to the client. *)
Theorem attempt_silent s : TOk s -> s_fresh s = true -> exists t, hd_error (record s) = Some t /\
  (forall e, In e t -> srv e = false) /\ sum ar t = 0 /\ sum sw t = 0 /\ sum rc t = 0 /\ sum wr t = e0 s.
Proof.
  intros (_ & Rc) Fr. exists (cl (s_pre s ++ s_mid s)). unfold record. rewrite Fr. split; [reflexivity|].
  destruct (attempt_sums s) as (A0 & W0 & S0). split; [|split; [exact A0|split; [exact S0|split; [|exact W0]]]].
  - intros e I. apply filter_In in I as [_ N]. now destruct (srv e).
  - assert (G : forall t, (forall e, In e t -> srv e = false -> rc e = 0) -> sum rc (filter (fun e => negb (srv e)) t) = 0).
    { induction t as [|e t IH]; intros H; [reflexivity|]. cbn. destruct (srv e) eqn:S; cbn; [apply IH; intros x I; apply H; right; exact I|]. rewrite (H e (or_introl eq_refl) S), IH; [reflexivity|]. intros x I; apply H; right; exact I. }
    apply G, Rc.
Qed.
(** Every execution of the client's alone, in which it read nothing, is the
    early attempt of a session that was turned away; so these are what such
    attempts are, and an execution in which something came to the server
    is none. *)
Theorem silent_attempt t : (forall e, In e t -> srv e = false /\ rc e = 0) ->
  let s := Session t false [] [] true in TOk s /\ hd_error (record s) = Some t.
Proof.
  intros H s. split; [split; [intros e I; exact (proj1 (H e I))|intros e I _; rewrite app_nil_r in I; exact (proj2 (H e I))]|].
  unfold record. cbn. f_equal. rewrite app_nil_r. unfold cl. apply forallb_filter_id. apply forallb_forall. intros e I. now rewrite (proj1 (H e I)).
Qed.
Corollary not_attempt t : sum ar t <> 0 -> forall s, TOk s -> s_fresh s = true -> hd_error (record s) <> Some t.
Proof. intros N s Ok Fr E. destruct (attempt_silent s Ok Fr) as (t' & E' & _ & A0 & _). rewrite E in E'. injection E' as ->. exact (N A0). Qed.

(** The client goes on as it was: the first octets the record names as come
    are ones that were turned away. *)
Theorem carry_names_rejected s i : s_acc s = false -> s_fresh s = false -> In i (claimed s) -> i < e0 s -> ~ In i (delivered s).
Proof. intros Ac Fr _ L I. unfold delivered in I. rewrite Ac in I. apply in_seq in I. lia. Qed.
Lemma claimed_carry s : s_fresh s = false -> claimed s = seq 0 (sum ar (whole s)).
Proof. intros Fr. unfold claimed, record. rewrite Fr. cbn. apply app_nil_r. Qed.
Theorem rej_carry s : s_acc s = false -> s_fresh s = false -> 0 < e0 s -> 0 < sum ar (whole s) -> ~ Faithful s /\ In 0 (claimed s) /\ level_of s 0 = Zero.
Proof.
  intros Ac Fr L P. split; [|split; [rewrite (claimed_carry s Fr); apply in_seq; lia|unfold level_of; destruct (Nat.ltb_spec 0 (e0 s)); [reflexivity|lia]]].
  intros (r & E). assert (I : In 0 (delivered s)) by (rewrite E; apply in_or_app; left; rewrite (claimed_carry s Fr); apply in_seq; lia).
  exact (carry_names_rejected s 0 Ac Fr ltac:(rewrite (claimed_carry s Fr); apply in_seq; lia) L I).
Qed.
(** Taken, and the client starts again. *)
Lemma claimed_fresh s : s_fresh s = true -> claimed s = seq (e0 s) (sum ar (sv (s_mid s) ++ s_post s)).
Proof. intros Fr. unfold claimed, record. rewrite Fr. cbn [claimed_from]. destruct (attempt_sums s) as (A0 & W0 & _). rewrite A0, W0. cbn. apply app_nil_r. Qed.
Theorem acc_fresh s : s_acc s = true -> s_fresh s = true -> 0 < e0 s -> 0 < sum ar (sv (s_mid s) ++ s_post s) -> ~ Faithful s.
Proof.
  intros Ac Fr L P (r & E). unfold delivered in E. rewrite Ac, (claimed_fresh s Fr) in E.
  destruct (wt s) as [|w]; [destruct (sum ar _); [lia|discriminate E]|]. destruct (sum ar _) as [|n]; [lia|]. cbn in E. injection E as E _. lia.
Qed.
Lemma claimed_len s : length (claimed s) = if s_fresh s then sum ar (sv (s_mid s) ++ s_post s) else sum ar (whole s).
Proof. destruct (s_fresh s) eqn:Fr; [rewrite (claimed_fresh s Fr)|rewrite (claimed_carry s Fr)]; apply length_seq. Qed.
(** Once something has come, a faithful record starts again exactly when the
    early data was turned away. *)
Theorem faithful_follows s : 0 < e0 s -> 0 < length (claimed s) -> Faithful s -> s_fresh s = negb (s_acc s).
Proof.
  intros L P F. rewrite claimed_len in P. destruct (s_acc s) eqn:Ac, (s_fresh s) eqn:Fr; try reflexivity.
  - destruct (acc_fresh s Ac Fr L P F).
  - destruct (rej_carry s Ac Fr L P) as [N _]. destruct (N F).
Qed.
(** What came to the client is named rightly in every case. *)
Theorem back_always s : TOk s -> Runs_rec s -> exists r, seq 0 (sum sw (whole s)) = back_from 0 (record s) ++ r.
Proof.
  intros Ok R. unfold record. destruct (s_fresh s) eqn:Fr.
  - destruct (attempt_silent s Ok Fr) as (t & E & _ & _ & S0 & R0 & _). unfold record in E. rewrite Fr in E. injection E as E. cbn [back_from]. rewrite E, S0, R0. cbn.
    pose proof (back_written _ (R _ ltac:(unfold record; rewrite Fr; right; left; reflexivity))) as L. rewrite app_nil_r.
    assert (Sw : sum sw (sv (s_mid s) ++ s_post s) <= sum sw (whole s)) by (unfold whole; rewrite !sum_app, sum_sv_sw; lia).
    eexists. apply seq_cut. lia.
  - cbn. rewrite app_nil_r. eexists. apply seq_cut. exact (back_written _ (R _ ltac:(unfold record; rewrite Fr; left; reflexivity))).
Qed.

(** ** Uses, and what is sent again

    [uses e]: the places (in its own execution) of the exchanges for which
    the client, with [e], uses what it has read.  A use is of what came
    before it ([use_came]; for HF, [SKStay.used1_come], [SKStay.used2_read]). *)
Variable uses : A -> list nat.
Hypothesis use_came : forall a e b j, run (a ++ e :: b) -> In j (uses e) -> 0 < sum rc a.
Theorem rej_no_use s : TOk s -> s_fresh s = true -> Runs_rec s -> forall t, hd_error (record s) = Some t -> forall e j, In e t -> ~ In j (uses e).
Proof.
  intros Ok Fr R t E e j I U. destruct (attempt_silent s Ok Fr) as (t' & E' & _ & _ & _ & R0 & _). rewrite E in E'. injection E' as <-.
  apply in_split in I as (a & b & ->). assert (Rt : run (a ++ e :: b)) by (apply R; unfold record in *; rewrite Fr in *; injection E as <-; left; reflexivity).
  pose proof (use_came _ _ _ _ Rt U). rewrite sum_app in R0. lia.
Qed.
(** An exchange is named by its execution and its place there.  What was
    sent early, turned away and sent again, is the pair of two: the first in
    the attempt, the second after, with the same request. *)
Variable Req : Type.
Variable ask : list A -> nat -> Req -> Prop.
Definition Resent (s : session) (j j' : nat) : Prop :=
  s_acc s = false /\ s_fresh s = true /\ exists q, ask (cl (s_pre s ++ s_mid s)) j q /\ ask (sv (s_mid s) ++ s_post s) j' q.
(** Every use is of the second execution; what the client has for a request
    sent early, it has by the exchange that sent it again. *)
Theorem resent_use s j j' : TOk s -> Runs_rec s -> Resent s j j' ->
  (forall e k, In e (cl (s_pre s ++ s_mid s)) -> ~ In k (uses e)) /\ exists q, ask (cl (s_pre s ++ s_mid s)) j q /\ ask (sv (s_mid s) ++ s_post s) j' q.
Proof.
  intros Ok R (_ & Fr & H). split; [|exact H]. intros e k. apply (rej_no_use s Ok Fr R). unfold record. rewrite Fr. reflexivity.
Qed.
End Early.
