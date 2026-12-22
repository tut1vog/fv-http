(** * JD14–JD18 (file JDCarrier): the two targets on the SD v1.0 carrier and on MT's port trace

    [JDDomain] fixes D1 and the targets without SD.  This file relates them to
    frozen objects, which it only uses.

    The SD v1.0 carrier.
    - JD14 [cross_sd]: on D1 the carrier [sd_hop e] is safe ([SDsafe]) exactly
      when [QCross] fails; [cross_si] is the clause [HopSI] alone.
    - JD15, JD18 [end_hop]: [QEnd] is a predicate of the same carrier
      ([EndDiffers]); [sd_verdict_not_end]: it is not a function of the SD v1.0
      verdict: two executions of D1, both safe, one with [QEnd].

    The port trace of a buffered back end ([MTHttpBuf.bufC], the [bev]
    events).  A run is an execution of D1 by [run_exec]: the received writes,
    and the consumption and message ends that [MTSDCarrier] records.
    - JD17, JD18 [trace_insufficient]: over the runs of all readers, the trace
      determines neither target (the runs of [MTSDCarrier.reader_hidden]).
    - [trace_run]: for one reader the trace determines the run, so
      [reader_trace_sufficient]: the pair (reader, trace) is sufficient for
      every criterion.  What the trace lacks is the reader's boundaries, and
      the reader supplies them.
    - [faithful_free]: a run of a faithful, stable reader with faithful
      message ends violates neither target, whatever the trace is.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpRun ChainRun PCHapImpl
  SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDH1 SDMsg SDContract SDTransChain SDAudit
  SDTransMulti SDTransJoint INVCore INVEvent PCCore PCComp MTSufficiency MTHttp MTHttpCompose MTHttpBuf MTHttpCrit MTSDCarrier JDDomain.
Import ListNotations.

(** ** The SD v1.0 carrier of an execution of D1 *)
Definition sd_hop (e : exec) : hop nat :=
  Hop (map (fun x => WM (fst x) (fst x) (iv (fst x) (snd x))) (wr e))
      (map (fun x => RM (fst (fst x)) (iv (fst (fst x)) (snd (fst x)))) (rd e)).

Lemma cross_si e : Legal e -> (HopSI (sd_hop e) <-> ~ QCross e).
Proof.
  intros (_ & Wr & _). unfold HopSI, StructIntegrity, sd_hop. cbn [hw hr]. split.
  - intros H (s & m & c & I & N). destruct (rchain_low _ _ _ _ _ Wr I) as (_ & L & _).
    destruct (H _ (in_map _ _ _ I)) as (w & Iw & A & F). apply in_map_iff in Iw as ((a, b) & <- & Iw). cbn in A, F.
    apply (N a b Iw). split; [congruence|]. destruct (F (pred m)) as (_ & U); [split; lia|lia].
  - intros N m Im. apply in_map_iff in Im as (((s, m0), c) & <- & I). cbn [fst snd].
    destruct (existsb (fun w => (fst w =? s) && (m0 <=? snd w)) (wr e)) eqn:E.
    + apply existsb_exists in E as ((a, b) & Iw & X). cbn in X. apply andb_true_iff in X as (A & L).
      apply Nat.eqb_eq in A. apply Nat.leb_le in L. subst a. exists (WM s s (iv s b)).
      split; [exact (in_map (fun x => WM (fst x) (fst x) (iv (fst x) (snd x))) _ _ Iw)|].
      split; [reflexivity|]. intros u (U1 & U2). cbn. split; lia.
    + exfalso. apply N. exists s, m0, c. split; [exact I|]. intros a b Iw (-> & L).
      enough (existsb (fun w => (fst w =? s) && (m0 <=? snd w)) (wr e) = true) by congruence.
      apply existsb_exists. exists (s, b). split; [exact Iw|]. cbn. rewrite Nat.eqb_refl. apply Nat.leb_le, L.
Qed.

Lemma rchain_starts p l j k x y : RChain p l -> nth_error l j = Some x -> nth_error l k = Some y ->
  fst (fst x) = fst (fst y) -> j = k.
Proof.
  revert p j k. induction l as [|((s, m), c) l IH]; intros p j k; [destruct j; discriminate|]. intros (-> & L & K & W) Ej Ek E.
  destruct j as [|j], k as [|k]; cbn in Ej, Ek; [reflexivity| | |f_equal; exact (IH c j k W Ej Ek E)].
  - injection Ej as <-. destruct y as ((s', m'), c'). destruct (rchain_low _ _ _ _ _ W (nth_error_In _ _ Ek)). cbn in E. lia.
  - injection Ek as <-. destruct x as ((s', m'), c'). destruct (rchain_low _ _ _ _ _ W (nth_error_In _ _ Ej)). cbn in E. lia.
Qed.

Theorem cross_sd e : Legal e -> (SDsafe (sd_hop e) <-> ~ QCross e).
Proof.
  intros L. split; [intros (S & _); exact (proj1 (cross_si e L) S)|]. intros N. split; [exact (proj2 (cross_si e L) N)|].
  destruct L as (_ & Wr & _). intros j k a b Ej Ek E. cbn [hr sd_hop] in Ej, Ek. rewrite nth_error_map in Ej, Ek.
  destruct (nth_error (rd e) j) as [x|] eqn:Xj; [|discriminate]. destruct (nth_error (rd e) k) as [y|] eqn:Xk; [|discriminate].
  injection Ej as <-. injection Ek as <-. exact (rchain_starts _ _ _ _ _ _ Wr Xj Xk E).
Qed.

(** The end question on any SD v1.0 carrier: a reader message and a writer
    message with one anchor and different footprints. *)
Definition EndDiffers {U} (H : hop U) : Prop :=
  exists m w u, In m (hr H) /\ In w (hw H) /\ r_anchor U m = w_anchor U w /\
    ((r_foot U m u /\ ~ w_foot U w u) \/ (w_foot U w u /\ ~ r_foot U m u)).

Theorem end_hop e : Legal e -> (EndDiffers (sd_hop e) <-> QEnd e).
Proof.
  intros (Ww & Wr & _). split.
  - intros (m & w & u & Im & Iw & A & D). apply in_map_iff in Im as (((s, m0), c) & <- & I).
    apply in_map_iff in Iw as ((a, b) & <- & Iw). cbn in A, D. subst a. exists s, m0, c, b.
    split; [exact I|]. split; [exact Iw|]. unfold iv in D. lia.
  - intros (s & m & c & b & I & Iw & N). destruct (rchain_low _ _ _ _ _ Wr I) as (_ & L & _). destruct (wchain_low _ _ _ _ Ww Iw) as (_ & L').
    exists (RM s (iv s m)), (WM s s (iv s b)), (min m b).
    split; [exact (in_map (fun x => RM (fst (fst x)) (iv (fst (fst x)) (snd (fst x)))) _ _ I)|].
    split; [exact (in_map (fun x => WM (fst x) (fst x) (iv (fst x) (snd x))) _ _ Iw)|]. split; [reflexivity|]. cbn. unfold iv. lia.
Qed.

Theorem sd_verdict_not_end :
  Legal agree /\ Legal close4 /\ SDsafe (sd_hop agree) /\ SDsafe (sd_hop close4) /\ ~ QEnd agree /\ QEnd close4.
Proof.
  destruct ex_legal as (La & Lc & _). split; [exact La|]. split; [exact Lc|].
  split; [apply (cross_sd _ La), agree_free|]. split; [apply (cross_sd _ Lc), early_close|]. split; [apply agree_free|apply early_close].
Qed.

(** ** Runs of a buffered back end as executions of D1 *)
Definition cfg_ex (cs ce me : list nat) : exec :=
  Ex (map (fun i => (SDCorrespondence.prev cs i, List.nth i cs 0)) (List.seq 0 (length cs)))
     (map (fun j => (SDSyntax.ms ce j, List.nth j me 0, List.nth j ce 0)) (List.seq 0 (length me))).

Definition brun : Type := (list (tr bst bev) * bst)%type.
Definition run_exec (me : bytes -> nat) (x : brun) : exec := cfg_ex (wends (writes (fst x))) (rf (fst x)) (rm me (fst x)).

(** The same carrier: [alphaX] up to the writer's event names. *)
Lemma run_exec_alphaX mr me (x : HRun (bufC mr)) :
  hr (alphaX me x) = hr (sd_hop (run_exec me x)) /\
  map (fun w => (w_anchor nat w, w_foot nat w)) (hw (alphaX me x)) = map (fun w => (w_anchor nat w, w_foot nat w)) (hw (sd_hop (run_exec me x))).
Proof. unfold alphaX, sd_hop, run_exec, cfg_ex, h1_w, h1_r. cbn. rewrite !map_map. split; reflexivity. Qed.

(** A reader together with one of its runs, and the port trace. *)
Definition rrun : Type := (rdr * brun)%type.
Definition RReach (x : rrun) : Prop := HReachR (bufC (fst x)) (snd x) /\ Legal (run_exec (cons_end (fst x)) (snd x)).
Definition rtrace (x : rrun) : list bev := hbeta (bufC (fst x)) (snd x).
Definition rexec (x : rrun) : exec := run_exec (cons_end (fst x)) (snd x).

Lemma rexec_a : rexec (mra, xa) = Ex [(0, 50); (50, 100)] [(0, 50, 50); (50, 100, 100)].
Proof. vm_compute. reflexivity. Qed.
Lemma rexec_b : rexec (mrb, xb) = Ex [(0, 50); (50, 100)] [(0, 1, 1); (1, 100, 100)].
Proof. vm_compute. reflexivity. Qed.

Theorem hidden_pair :
  RReach (mra, xa) /\ RReach (mrb, xb) /\ rtrace (mra, xa) = rtrace (mrb, xb) /\
  (~ QCross (rexec (mra, xa)) /\ QCross (rexec (mrb, xb))) /\ (~ QEnd (rexec (mra, xa)) /\ QEnd (rexec (mrb, xb))).
Proof.
  destruct reader_hidden as (Ra & Rb & E & _).
  split; [split; [exact Ra|change (Legal (rexec (mra, xa))); rewrite rexec_a; legal]|].
  split; [split; [exact Rb|change (Legal (rexec (mrb, xb))); rewrite rexec_b; legal]|].
  split; [exact E|]. rewrite rexec_a, rexec_b. split; split; byb.
Qed.

Theorem trace_insufficient :
  ~ ObsSufficient rrun (list bev) RReach rtrace (fun x => QCross (rexec x)) /\
  ~ ObsSufficient rrun (list bev) RReach rtrace (fun x => QEnd (rexec x)).
Proof.
  destruct hidden_pair as (Ra & Rb & E & (Na & Yb) & (Na' & Yb')).
  split; apply obs_insufficient; exists (mrb, xb), (mra, xa); auto.
Qed.

(** ** One reader: the trace is the run *)
Lemma bstep_det mr b e b1 b2 : BBStep mr b e b1 -> BBStep mr b e b2 -> b1 = b2.
Proof.
  intros S1 S2. inversion S1; subst; inversion S2; subst; try reflexivity; try congruence;
    try match goal with H : ?l ++ [_] = ?l |- _ => apply (f_equal (@length _)) in H; rewrite length_app in H; cbn in H; lia
                   | H : ?l = ?l ++ [_] |- _ => apply (f_equal (@length _)) in H; rewrite length_app in H; cbn in H; lia end.
Qed.

Theorem trace_run mr (x y : HRun (bufC mr)) : HReachR (bufC mr) x -> HReachR (bufC mr) y ->
  hbeta (bufC mr) x = hbeta (bufC mr) y -> x = y.
Proof.
  destruct x as [h b], y as [h' b']. rewrite !hbeta_buf. unfold HReachR. cbn [fst snd]. intros R. revert h' b'.
  induction R as [b Ib|h b e b1 R IH St]; intros h' b' R' E.
  - inversion R' as [c Ic|h1 c e1 c1 R1 St1]; subst; [cbn in Ib, Ic; subst; reflexivity|].
    unfold evs in E. rewrite map_app in E. destruct (map _ h1); discriminate E.
  - inversion R' as [c Ic|h1 c e1 c1 R1 St1]; subst.
    + unfold evs in E. rewrite map_app in E. destruct (map _ h); discriminate E.
    + unfold evs in E. rewrite !map_app in E. cbn in E. apply app_inj_tail in E as (E & <-).
      injection (IH _ _ R1 E) as <- <-. rewrite (bstep_det mr b e b1 b' (proj1 St) (proj1 St1)). reflexivity.
Qed.

Theorem reader_trace_sufficient (Q : exec -> Prop) :
  ObsSufficient rrun (rdr * list bev) RReach (fun x => (fst x, rtrace x)) (fun x => Q (rexec x)).
Proof.
  apply obs_sufficient_iff. intros (mr, x) (mr', y) (Rx & _) (Ry & _) E. cbn [fst snd] in Rx, Ry. injection E as <- E.
  rewrite (trace_run mr x y Rx Ry E). reflexivity.
Qed.

(** ** Faithful readers *)
Theorem faithful_free R mr me (x : HRun (bufC mr)) :
  faithful_tr qw_bytes_sp qw_full R qw_ok mr -> accept_stable mr -> MsgFaithful byte qwrite request qw_bytes_sp qw_ok mr me ->
  HReachR (bufC mr) x -> ~ QCross (run_exec me x) /\ ~ QEnd (run_exec me x).
Proof.
  intros Hf Hs Hm Rx. destruct x as [h b]. destruct (buf_exec mr h b Rx) as (s & t & X & _ & Ef & Erf & Erm).
  destruct (exec_facts byte qwrite request request qw_bytes_sp qw_full R qw_ok mr Hf Hs me Hm s t X) as (Lm & Lg & F).
  pose proof (trace_safe _ _ _ _ qw_bytes_sp qw_full R qw_ok mr Hf Hs s (exec_reach _ _ _ _ _ _ s t X)) as (Fp & _).
  rewrite Erm in Lm, F. rewrite Erf in F. rewrite Ef in *. unfold run_exec. cbn [fst].
  set (ws := writes h) in *. set (CU := cum byte qwrite qw_bytes_sp ws) in *.
  assert (W : forall i, i < length ws -> prev (wends ws) i = CU i /\ nth i (wends ws) 0 = CU (S i)).
  { intros i Li. split; [apply prev_ends_cum; lia|]. apply nth_error_nth, ends_nth. exact Li. }
  assert (A : forall s0 m c, In (s0, m, c) (rd (cfg_ex (wends ws) (rf h) (rm me h))) ->
    exists j, j < length ws /\ s0 = CU j /\ m = CU (S j)).
  { intros s0 m c I. apply in_map_iff in I as (j & E & Ij). apply List.in_seq in Ij. rewrite Lm in Ij.
    destruct (F j ltac:(lia)) as (E1 & E2). injection E as <- <- _. exists j. split; [lia|]. split; assumption. }
  assert (B : forall a z, In (a, z) (wr (cfg_ex (wends ws) (rf h) (rm me h))) -> exists i, i < length ws /\ a = CU i /\ z = CU (S i)).
  { intros a z I. apply in_map_iff in I as (i & E & Ii). apply List.in_seq in Ii. unfold wends in Ii. rewrite length_ends' in Ii.
    destruct (W i ltac:(lia)) as (E1 & E2). injection E as <- <-. exists i. split; [lia|]. split; assumption. }
  split.
  - intros (s0 & m & c & I & N). destruct (A _ _ _ I) as (j & Lj & -> & ->). apply (N (CU j) (CU (S j))); [|split; [reflexivity|apply le_n]].
    apply in_map_iff. exists j. destruct (W j Lj) as (E1 & E2). rewrite E1, E2. split; [reflexivity|].
    apply List.in_seq. unfold wends. rewrite length_ends'. lia.
  - intros (s0 & m & c & z & I & Iw & N). destruct (A _ _ _ I) as (j & Lj & Es & ->). destruct (B _ _ Iw) as (i & Li & Es' & ->).
    assert (i = j); [|subst; congruence].
    pose proof (cum_strict byte qwrite qw_bytes_sp qw_ok ws (fun w _ => qw_bytes_sp_ne w) Fp) as M. fold CU in M.
    destruct (lt_eq_lt_dec i j) as [[L|E]|L]; [|exact E|].
    + pose proof (M i j L ltac:(lia)). lia.
    + pose proof (M j i L ltac:(lia)). lia.
Qed.

Corollary noclose_free R mr (x : HRun (bufC mr)) :
  faithful_tr qw_bytes_sp qw_full R qw_ok mr -> accept_stable mr -> (forall y q r c, mr y = MAcc q r c -> c = false) ->
  HReachR (bufC mr) x -> ~ QCross (rexec (mr, x)) /\ ~ QEnd (rexec (mr, x)).
Proof.
  intros Hf Hs Nc. exact (faithful_free R mr (cons_end mr) x Hf Hs (consumption_msgfaithful qw_bytes_sp qw_full R qw_ok mr Hf Nc)).
Qed.
