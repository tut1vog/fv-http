(** * HS-IV-M: what [HFMulti.Steady] is actually for (HS269 to HS272)

    The attribution results so far need [HFMulti.Steady], which asks, of
    every state along the run, that the server has answered no more
    entries than the client has registered requests.  [HSRefuse
    .done_can_pass_sent] shows [HFConn.JRun] does not give it.  This file
    pins down how much of it the proofs really use.

    Reading HF's own script settles the first half: [HFMulti.client_step]
    takes the bound and never mentions it again, and [HSGot
    .sim_client_step] does not take it at all.  [HFMulti.server_step] uses
    it exactly twice, in the [W_answer] and [W_switch] branches, each time
    to produce the same fact — that the entry the server is about to
    answer has a request registered at the same index.

    So the whole dependence reduces to that one fact, and this file shows
    [HFMulti.conn_asked] already supplies it, under [JRun] alone, for
    every entry the server read as a request.  What is left over is the
    connection-level record, which has no request by construction: it
    sits at one index, which this file computes. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Lemma forall_nth {A : Type} (P : A -> Prop) l i a : Forall P l -> nth_error l i = Some a -> P a.
Proof. intros F E. rewrite Forall_forall in F. exact (F a (nth_error_In _ _ E)). Qed.
Lemma nth_some_lt {A : Type} (l : list A) i a : nth_error l i = Some a -> i < length l.
Proof. intros E. apply nth_error_Some. congruence. Qed.

(** ** HS271: for an entry read as a request, [JRun] already gives it

    This is the fact [HFMulti.server_step] took the bound for, and
    [HFMulti.conn_asked] proves it without [HFMulti.Steady]. *)
Lemma asked_has_request c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a -> asked a = true ->
  exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R E A. pose proof (conn_asked _ _ _ _ _ _ R E A) as L.
  destruct (nth_error (c_sent k) i) as [q|] eqn:X; [exists q; reflexivity|].
  apply nth_error_None in X. lia.
Qed.

(** ** HS272: the connection-level record, and where it sits

    An entry with no request is the connection's own record, it is the
    last one, the server has stopped, and its index is exactly the
    client's request count — so it is the one index at which the server
    has answered an entry the client has not asked for. *)
Theorem answer_has_request c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  (exists q, nth_error (c_sent k) i = Some q) \/
  (exists m, a = Idled m /\ i = length (c_sent k) /\ S i = length (s_log s) /\ s_mode s = Halted).
Proof.
  intros R E. destruct (nth_error (c_sent k) i) as [q|] eqn:X; [left; exists q; reflexivity|right].
  apply nth_error_None in X.
  assert (Af : asked a = false).
  { destruct (asked a) eqn:A; [exfalso|reflexivity]. destruct (asked_has_request _ _ _ _ _ _ R E A) as (q & Q).
    pose proof (nth_some_lt _ _ _ Q) as LQ. lia. }
  destruct (log_bounds _ _ _ _ R) as (_ & Bi & _). destruct (Bi i a E Af) as ((m & Em) & Ls & Hm).
  destruct (conn_log_split _ _ _ _ R) as (l & o & El & Fl & Ll & Eo).
  assert (Le : i <= length (c_sent k)).
  { assert (Nl : length l <= i).
    { destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [exfalso|exact L].
      rewrite El, nth_error_app1 in E by exact L. rewrite (forall_nth _ _ _ _ Fl E) in Af. discriminate Af. }
    assert (Eo2 : o <> []).
    { intros Z. rewrite Z, app_nil_r in El. rewrite El in E. pose proof (nth_some_lt _ _ _ E). lia. }
    destruct Eo as [Z|(m2 & Em2 & _)]; [destruct (Eo2 Z)|]. subst o.
    rewrite El, length_app in Ls. cbn in Ls. lia. }
  exists m. split; [exact Em|]. split; [lia|]. split; [exact Ls|exact Hm].
Qed.

(** ** HS269 restated, and the exact reduction

    [HSAttrib.jrun_steady_no_idled] recovers [HFMulti.Steady] from
    [HFMulti.NoIdled].  Together with [answer_has_request] that is not a
    coincidence: the connection-level record is the only entry the server
    can answer without a request of the client's at the same index, so
    ruling it out is exactly what the bound was being used for. *)
Corollary no_idled_has_requests c d k s : JRun c d jfresh (k, s) -> NoIdled (s_log s) ->
  Steady c d (k, s) /\ forall i a, nth_error (s_log s) i = Some a -> exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R Nd. split; [exact (jrun_steady_no_idled _ _ _ _ R Nd)|].
  intros i a E. destruct (answer_has_request _ _ _ _ _ _ R E) as [H|(m & -> & _)]; [exact H|].
  destruct (Nd i m E).
Qed.

(** ** HS274 narrowed: the index that breaks the bound is never tested

    [HSParse.StrictAttrib] is quantified over the indices the client has
    filed a response at, and [HSParse.conn_got_request] puts every one of
    those below the client's request count.  The entry that has no
    request, by [answer_has_request], sits at exactly that count.  So the
    index whose answer breaks [HFMulti.Steady]'s bound is never an index
    the proposition is tested at.  What is left of HS274 is the indices
    below the count, after the server has stopped. *)
Corollary read_below_sent c d k s i r' : JRun c d jfresh (k, s) -> RespRead k i r' -> i < length (c_sent k).
Proof. intros R Rr. destruct (conn_got_request _ _ _ _ _ _ R Rr) as (q & Q). exact (nth_some_lt _ _ _ Q). Qed.

Theorem crossing_index_not_read c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  (exists q, nth_error (c_sent k) i = Some q) \/ (i = length (c_sent k) /\ forall r', ~ RespRead k i r').
Proof.
  intros R E. destruct (answer_has_request _ _ _ _ _ _ R E) as [H|(m & _ & Ei & _)]; [left; exact H|right].
  split; [exact Ei|]. intros r' Rr. pose proof (read_below_sent _ _ _ _ _ _ R Rr) as L. lia.
Qed.

(** ** HS274: the condition is about the answered prefix, not the whole log

    [HSAttrib.jrun_steady_no_idled] asks the whole log to be free of the
    connection's own record.  That is more than the proof uses.  By
    [HFMulti.conn_log_split] the log splits as [l ++ o], every entry of
    [l] asked and [length l <= length (c_sent k)], and [o] is empty or
    the connection's own record sitting at index [length l].  The bound
    [s_done s <= length (c_sent k)] therefore fails only when the server
    has answered that record.  So the condition to carry is: *)
Definition IdleUnanswered (s : sconn) : Prop :=
  forall i m, nth_error (s_log s) i = Some (Idled m) -> s_done s <= i.

Lemma no_idled_unanswered s : NoIdled (s_log s) -> IdleUnanswered s.
Proof. intros N i m E. destruct (N i m E). Qed.

(** [s_done] never goes back: [HFMulti.sstep_grows] for the server's step,
    and the client's step leaves the server's state alone. *)
Lemma jrun_done_grows c d b b' : JRun c d b b' -> s_done (snd b) <= s_done (snd b').
Proof.
  induction 1 as [|b1 b2 _ IH H]; [lia|].
  destruct H as [k k' s _ _ _|k s s' S _ _]; cbn [snd] in *; [exact IH|].
  destruct (sstep_grows _ _ _ S) as (_ & _ & L). lia.
Qed.

(** Unlike [NoIdled], this one is not inherited entry by entry; it is
    inherited because the log only grows and [s_done] only grows. *)
Lemma idle_unanswered_back c d b b' : JRun c d b b' -> IdleUnanswered (snd b') -> IdleUnanswered (snd b).
Proof.
  intros R H i m E. destruct (completed_kept _ _ _ _ R) as (G & _).
  pose proof (jrun_done_grows _ _ _ _ R) as L.
  pose proof (H i m (grows_nth _ _ _ _ G E)) as L2. lia.
Qed.

(** So the bound holds along the whole run: strictly weaker than
    [HSAttrib.jrun_steady_no_idled], which follows by
    [no_idled_unanswered].  A run may now idle, as long as the server has
    not answered that record. *)
Theorem jrun_steady_idle_unanswered c d k s : JRun c d jfresh (k, s) -> IdleUnanswered s -> Steady c d (k, s).
Proof.
  intros R Iu. apply (jrun_steady_if _ _ _ R). intros k2 s2 R1 R2.
  pose proof (idle_unanswered_back _ _ (k2, s2) (k, s) R2 Iu) as Iu2. cbn [snd] in Iu2.
  destruct (conn_log_split _ _ _ _ R1) as (l & o & El & _ & Ll & Eo).
  destruct (conn_ends _ _ _ _ R1) as (_ & R2s & _).
  pose proof (si_done _ _ (run_inv _ _ _ (fresh_inv d) R2s)) as Ld.
  destruct Eo as [->|(m & -> & _)].
  - rewrite app_nil_r in El. rewrite El in Ld. lia.
  - assert (L : s_done s2 <= length l).
    { apply (Iu2 (length l) m). rewrite El, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    lia.
Qed.

(** The attribution judgements under that weaker condition. *)
Theorem strict_attrib_idle_unanswered c d k s : JRun c d jfresh (k, s) -> HeadKnown k s ->
  IdleUnanswered s -> StrictAttrib k s.
Proof. intros R Hk Iu. exact (strict_attrib_head _ _ _ _ (jrun_steady_idle_unanswered _ _ _ _ R Iu) Hk). Qed.

Theorem exception_attrib_idle_unanswered c d k s : JRun c d jfresh (k, s) -> NoPre s -> HeadKnown k s ->
  IdleUnanswered s -> ExceptionAttrib k s.
Proof. intros R Np Hk Iu. exact (exception_attrib_head _ _ _ _ (jrun_steady_idle_unanswered _ _ _ _ R Iu) Np Hk). Qed.

Theorem sim_attrib_idle_unanswered c d k s : JRun c d jfresh (k, s) -> HeadKnown k s ->
  opens k -> IdleUnanswered s -> SimAttrib k s /\ SimExact k s.
Proof. intros R Hk Op Iu. exact (steady_sim_head_open _ _ _ _ (jrun_steady_idle_unanswered _ _ _ _ R Iu) Hk Op). Qed.

(** The two conditions are not the same one written twice: a state whose
    log holds the connection's own record, with nothing answered yet,
    satisfies [IdleUnanswered] and not [NoIdled].  This separates the
    conditions as propositions on a state; it does **not** exhibit a
    reachable run, which would have to idle ([W_take]) and
    then stop short of answering it ([W_answer]). *)
Theorem idle_unanswered_weaker : exists s, ~ NoIdled (s_log s) /\ IdleUnanswered s.
Proof.
  exists (mkSconn [] [] EOpen [Idled []] Halted false 0 [] [] [] WOpen []). split.
  - intros N. exact (N 0 [] eq_refl).
  - intros i m E. cbn. lia.
Qed.

(** ** HS-F123: [HFMulti.client_step] without the bound

    HS270 claimed that [HFMulti.client_step] takes the bound [s_done s <=
    length (c_sent k)] and never uses it, because the name does not
    appear again.  Review found that wrong: in the [HFClientConn.K_extra]
    branch the [lia] that discards the second branch of [HFMulti.Ahead]
    reads the bound out of the context.  With [c_wait k = []] the owner is
    [length (c_sent k)], the branch gives [c_owner k < s_done s], and the
    bound closes it.  So a name not appearing again settles nothing, and
    the only way to decide the dependence is to prove the statement
    without the hypothesis.

    Here it is.  The one branch that used the bound is closed instead
    from the branch's own [nth_error (c_sent k) (c_owner k) = Some q]:
    with an empty wait queue that index is [length (c_sent k)], which no
    list holds.  Every other branch is HF's proof unchanged, so this also
    machine-checks that no other branch used it. *)
Lemma client_step_free c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> MInv k s -> MInv k' s.
Proof.
  intros R H [G [Po [Ob P]]]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ Ahead k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [intros Np; destruct (Po Np) as (q0 & Q0 & W0); exists q0; cbn [c_sent]; split; [exact (grows_nth _ _ _ _ (grows_snoc _ _) Q0)|exact W0]|].
    split; [rewrite Eo'; exact Ob|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    exact (ahead_client _ _ _ _ Eo' eq_refl (grows_snoc _ _) A).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { pose proof (run_inv _ _ _ (fresh_inv d) (proj1 (proj2 (conn_ends _ _ _ _ R)))) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls.
        rewrite length_firstn, Nat.min_l in Ls by exact Dl. unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [rewrite Eop, skipn_nil in Sk; discriminate Sk|].
        rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      split; [unfold GotInv; rewrite Eg; exact (got_add _ _ _ _ r0 (map fst rest) r false G (fun i x I0 => proj2 (Ow i x I0)) Nv Ew V (fun X => ltac:(discriminate X)))|].
      split; [exact Po|]. split; [rewrite Eg; exact Ob|].
      intros _. exists (cons ++ t), (pre_text rest). cbn [c_all c_in]. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET1, app_assoc; reflexivity|].
      left. rewrite Eg. split; [exact J|]. cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
      assert (Ls' : skipn (length (got_of (c_owner k) (c_got k)) + 1) (vopen s) = rest).
      { rewrite Nat.add_1_r. rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite Sk, skipn_app, length_firstn, Nat.min_l by exact Lg.
        replace (S (length (got_of (c_owner k) (c_got k))) - length (got_of (c_owner k) (c_got k))) with 1 by lia. rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
      rewrite Ls'. split; [|reflexivity]. assert (X : length (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) = length ((r0, t) :: rest)) by (rewrite Sk; reflexivity).
      rewrite length_skipn in X. cbn in X. lia.
    + assert (Lo : c_owner k < vdone s) by lia.
      destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
      split.
      * unfold GotInv. rewrite Eg. exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
      * split; [exact Po|]. split; [rewrite Eg; exact Ob|]. intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs ++ pre_text (vopen s)). cbn [c_all c_in].
        split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
        right. rewrite Eg. split; [exact Lo|]. exists q, ws, t, w', dd, kk, gs. split; [exact Nq|]. split; [exact W|].
        split; [|split; [exact Nt|split; [exact Wr|split; [exact D|split; [exact L|reflexivity]]]]].
        cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (ahead_le _ _ _ A); lia).
    destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    split; [exact Po|]. split; [rewrite Eo'; lia|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1]; subst.
    + exists (cons ++ u), (pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite app_assoc; reflexivity|].
      left. rewrite Eo'. cbn [c_got]. rewrite Z. cbn. split; [exact Ei|]. split; [lia|reflexivity].
    + exists (cons ++ u), (w1 ++ concat gs1 ++ pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_assoc; reflexivity|].
      pose proof (later_len _ _ _ _ _ _ L1) as Ln. right. rewrite Eo'. split; [lia|].
      exists q1, ws1, ws1, w1, dd1, kk1, gs1. cbn [c_got]. rewrite Z. cbn [length firstn app]. split; [exact Q1|]. split; [exact W1|]. split; [reflexivity|].
      split; [exact (wrote_some _ _ _ _ _ _ Wr1)|]. split; [exact Wr1|]. split; [exact D1|]. split; [exact L1|reflexivity].
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [exact Po|]. split; [rewrite Eo'; exact Ob|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    (* this is the branch that used the bound: the owner holds no request *)
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & _)];
      [|exfalso; pose proof (nth_some_lt _ _ _ Q1) as LQ; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. rewrite Eo'. split; [exact J|]. split; [exact Lg|]. rewrite Eo0, skipn_nil. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros [X|X]; discriminate X.
Qed.

(** ** HS-F125: the weaker condition reaches a run the stronger one does not

    [idle_unanswered_weaker] separates the two conditions on a state.
    This separates them on a **reachable** run: the first step of
    [HSRefuse.ref_run], which takes the connection's own record
    ([HFServerConn.W_take]) and stops before answering it
    ([HFServerConn.W_answer]).  There [IdleUnanswered] holds and
    [HFMulti.NoIdled] does not, and [HFMulti.Steady] holds, so the new
    condition really does cover runs [HSAttrib.jrun_steady_no_idled]
    cannot reach.  One step further is [HSRefuse.ref_run] itself, where
    the record is answered and [Steady] fails
    ([HSRefuse.done_can_pass_sent]): the two states are one step apart. *)
Theorem idle_unanswered_run : exists c d k s,
  JRun c d jfresh (k, s) /\ ~ NoIdled (s_log s) /\ IdleUnanswered s /\ Steady c d (k, s).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  assert (R2 : SRun origin_late sfresh (ref_s2 m)).
  { eapply SR_step; [apply SR_here|].
    refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
    - apply R1_idle. reflexivity.
    - apply E_idle; [reflexivity|exact I|exact Am]. }
  assert (J : JRun cl2 origin_late jfresh (cfresh, ref_s2 m))
    by (apply (lift_server cl2 origin_late cfresh sfresh (ref_s2 m) R2); [exists []; reflexivity|apply fin_same]).
  assert (Iu : IdleUnanswered (ref_s2 m)) by (intros i m0 E; cbn [s_done ref_s2]; lia).
  exists cl2, origin_late, cfresh, (ref_s2 m).
  split; [exact J|]. split; [intros N; exact (N 0 m eq_refl)|].
  split; [exact Iu|]. exact (jrun_steady_idle_unanswered _ _ _ _ J Iu).
Qed.
