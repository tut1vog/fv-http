(** * ES190, INV80: the multiplexed execution semantics, collected

    [es190_mux]: for any finite interleaved execution of the abstract
    multiplexed model from an initial state,
    (1) the joint invariant [INVMux.MInv] holds at the end (INV80: it is
        the first component);
    (2) each stream's projection of the shared trace is a legal lifecycle
        run that ends in the stream's state;
    (3) each submission received exactly one final response if it is
        completed, and none otherwise;
    (4) every delivery in the trace, at whatever position and in
        whatever order relative to other streams, went to the client
        that submitted its owner, on a stream of the current generation
        of a live connection, and that (stream key, owner) pair stays in
        the stream table for the rest of the execution;
    (5) between any two points of the execution, every submission's
        state moves in [INVJoint.jadv] order.
    The independence results are [ESMux.local_commute] and
    [INVMux.start_commute]; their premises are shown necessary in
    [ESMuxWitness].  ES189 is [ESMuxWitness.mx_reverse] (completion in
    the reverse of submission order) and [ESMuxWitness.mx_generation]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVJoint ESMux INVMux.
Import ListNotations.

Section Main.
Context {Q R : Type}.
Variable lim : nat.

Lemma run_split (s : mst Q) (es : list (mev Q R)) s' ls1 l ls2 : run lim s es = Some (s', ls1 ++ l :: ls2) ->
  exists es1 e es2 sa sb, es = es1 ++ e :: es2 /\ run lim s es1 = Some (sa, ls1) /\
    mstep lim sa e = Some (sb, l) /\ run lim sb es2 = Some (s', ls2).
Proof.
  revert s ls1. induction es as [|e0 es IH]; cbn; intros s ls1 H.
  - injection H as _ E. destruct ls1; discriminate.
  - destruct (mstep lim s e0) as [(s1, l0)|] eqn:E; [|discriminate].
    destruct (run lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- Eq.
    destruct ls1 as [|l1 ls1]; cbn in Eq.
    + injection Eq as <- <-. exists [], e0, es, s, s1. cbn. auto.
    + injection Eq as <- Eq. subst ls'.
      destruct (IH s1 ls1 F) as (es1 & e & es2 & sa & sb & -> & R1 & M & R2).
      exists (e0 :: es1), e, es2, sa, sb. cbn. rewrite E, R1. auto.
Qed.

Lemma run_split2 (s : mst Q) (es : list (mev Q R)) s' ls1 ls2 : run lim s es = Some (s', ls1 ++ ls2) ->
  exists es1 es2 sa, es = es1 ++ es2 /\ run lim s es1 = Some (sa, ls1) /\ run lim sa es2 = Some (s', ls2).
Proof.
  revert s ls1. induction es as [|e0 es IH]; cbn; intros s ls1 H.
  - injection H as <- E. destruct ls1; [|discriminate]. exists [], [], s. cbn in *. subst. auto.
  - destruct (mstep lim s e0) as [(s1, l0)|] eqn:E; [|discriminate].
    destruct (run lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- Eq.
    destruct ls1 as [|l1 ls1]; cbn in Eq.
    + subst ls2. exists [], (e0 :: es), s. cbn. rewrite E, F. auto.
    + injection Eq as <- Eq. subst ls'.
      destruct (IH s1 ls1 F) as (es1 & es2 & sa & -> & R1 & R2).
      exists (e0 :: es1), es2, sa. cbn. rewrite E, R1. auto.
Qed.

Lemma step_keep (s : mst Q) (e : mev Q R) s' l t : mstep lim s e = Some (s', l) -> In t (mstr s) ->
  (exists more, msubs s' = msubs s ++ more) /\
  exists t', In t' (mstr s') /\ skey t' = skey t /\ ssub t' = ssub t.
Proof.
  intros H Ht. destruct e as [c q|k|g k|k sid|k sid r fin|k sid|k]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- <-. split; [exists [(c, q)]; reflexivity|exists t; auto].
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [discriminate|].
    injection H as <- <-. split; [exists []; rewrite app_nil_r; reflexivity|exists t; auto].
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (_ && _); [|discriminate].
    injection H as <- <-. split; [exists []; rewrite app_nil_r; reflexivity|].
    exists t. split; [apply in_or_app; left; exact Ht|auto].
  - apply local_shape in H as (sl & t0 & y & _ & _ & _ & _ & -> & _).
    split; [exists []; rewrite app_nil_r; reflexivity|]. exists (act_on (k, sgen sl, sid) AEnd t).
    split; [apply in_map; exact Ht|split; [apply act_on_key|apply act_on_sub]].
  - apply local_shape in H as (sl & t0 & y & _ & _ & _ & _ & -> & _).
    split; [exists []; rewrite app_nil_r; reflexivity|]. exists (act_on (k, sgen sl, sid) (AResp fin) t).
    split; [apply in_map; exact Ht|split; [apply act_on_key|apply act_on_sub]].
  - apply local_shape in H as (sl & t0 & y & _ & _ & _ & _ & -> & _).
    split; [exists []; rewrite app_nil_r; reflexivity|]. exists (act_on (k, sgen sl, sid) ARst t).
    split; [apply in_map; exact Ht|split; [apply act_on_key|apply act_on_sub]].
  - destruct (nth_error (mslots s) k) as [sl|]; [|discriminate]. destruct (slive sl); [|discriminate].
    injection H as <- <-. split; [exists []; rewrite app_nil_r; reflexivity|].
    exists (rst_on k (sgen sl) t). split; [apply in_map; exact Ht|split; [apply rst_on_key|apply rst_on_sub]].
Qed.

Lemma run_keep (s : mst Q) (es : list (mev Q R)) s' ls t : run lim s es = Some (s', ls) -> In t (mstr s) ->
  (exists more, msubs s' = msubs s ++ more) /\
  exists t', In t' (mstr s') /\ skey t' = skey t /\ ssub t' = ssub t.
Proof.
  revert s ls t. induction es as [|e es IH]; cbn; intros s ls t H Ht.
  - injection H as <- _. split; [exists []; rewrite app_nil_r; reflexivity|exists t; auto].
  - destruct (mstep lim s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (run lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    destruct (step_keep s e s1 l t E Ht) as ((m1 & M1) & t1 & Ht1 & K1 & S1).
    destruct (IH s1 ls' t1 F Ht1) as ((m2 & M2) & t2 & Ht2 & K2 & S2).
    split; [exists (m1 ++ m2); rewrite M2, M1, app_assoc; reflexivity|].
    exists t2. split; [exact Ht2|split; congruence].
Qed.

Lemma run_len (s : mst Q) (es : list (mev Q R)) s' ls : run lim s es = Some (s', ls) -> length ls = length es.
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls H.
  - injection H as _ <-. reflexivity.
  - destruct (mstep lim s e) as [(s1, l)|]; [|discriminate].
    destruct (run lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    cbn. f_equal. exact (IH s1 ls' F).
Qed.

Lemma init_sstat (s : mst Q) x : MInit s -> sstat s x = None.
Proof. intros (_ & Ht & _). unfold sstat, find_str. rewrite Ht. reflexivity. Qed.

Lemma init_mstat (s : mst Q) g : MInit s -> mstat s g = JNone.
Proof. intros (Hs & _ & _). unfold mstat. rewrite Hs. reflexivity. Qed.

Theorem es190_mux (s0 : mst Q) (es : list (mev Q R)) s ls : MInit s0 -> run lim s0 es = Some (s, ls) ->
  MInv lim s /\
  (forall x, LRun None (proj x ls) (sstat s x)) /\
  (forall g, length (filter (fin_for g) ls) = if is_done (mstat s g) then 1 else 0) /\
  (forall ls1 l ls2 c g r fin, ls = ls1 ++ l :: ls2 -> ldel l = Some (c, g, r, fin) ->
     g < length (msubs s) /\ c = client_of (msubs s) g /\
     (exists x, In (x, EAct (AResp fin)) (lfx l) /\
        (exists sa sl, run lim s0 (firstn (length ls1) es) = Some (sa, ls1) /\
           nth_error (mslots sa) (kslot x) = Some sl /\ kgen x = sgen sl /\ slive sl = true) /\
        exists t, In t (mstr s) /\ skey t = x /\ ssub t = g)) /\
  (forall ls1 ls2 g, ls = ls1 ++ ls2 -> exists sa, run lim s0 (firstn (length ls1) es) = Some (sa, ls1) /\
     jadv (mstat sa g) (mstat s g)).
Proof.
  intros Hi H. pose proof (minv_init lim s0 Hi) as I0.
  split; [exact (minv_run lim s0 es s ls I0 H)|].
  split; [intros x; rewrite <- (init_sstat s0 x Hi); exact (run_local lim s0 es s ls x I0 H)|].
  split.
  { intros g. pose proof (final_count lim s0 es s ls g I0 H) as Fc. rewrite (init_mstat s0 g Hi) in Fc. cbn in Fc. lia. }
  split.
  - intros ls1 l ls2 c g r fin -> D.
    destruct (run_split s0 es s ls1 l ls2 H) as (es1 & e & es2 & sa & sb & -> & R1 & M & R2).
    assert (Ia : MInv lim sa) by exact (minv_run lim s0 es1 sa ls1 I0 R1).
    destruct (delivery_owner lim sa e sb l c g r fin Ia M D)
      as (k & sid & sl & t & -> & Sl & V & F & Sg & Lt & Ec & _ & Fx & _).
    assert (Rb : run lim sa (MResp k sid r fin :: es2) = Some (s, l :: ls2)) by (cbn [ESMux.run]; rewrite M, R2; reflexivity).
    unfold find_str in F. apply find_some in F as (Ht & Ek). apply keyeq_iff in Ek.
    destruct (run_keep sa _ s _ t Rb Ht) as ((more & Ms) & t' & Ht' & K' & S').
    assert (Len : length ls1 = length es1) by exact (run_len s0 es1 sa ls1 R1).
    rewrite Ms, length_app. split; [lia|]. split; [rewrite Ec; symmetry; apply client_of_app_more; exact Lt|].
    exists (k, sgen sl, sid). split; [rewrite Fx; left; reflexivity|]. split.
    + exists sa, sl. rewrite Len, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. cbn.
      split; [exact R1|]. unfold kslot, kgen. cbn. auto.
    + exists t'. split; [exact Ht'|]. split; congruence.
  - intros ls1 ls2 g ->.
    destruct (run_split2 s0 es s ls1 ls2 H) as (es1 & es2 & sa & -> & R1 & R2).
    assert (Len : length ls1 = length es1) by exact (run_len s0 es1 sa ls1 R1).
    exists sa. rewrite Len, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. cbn. split; [exact R1|].
    exact (mstat_run lim sa es2 s ls2 g (minv_run lim s0 es1 sa ls1 I0 R1) R2).
Qed.

End Main.
