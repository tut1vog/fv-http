(** * TD-Σ v0.3: the output record of the candidate (TDS51–TDS54)

    TD-Σ-II-D.  In TD-Σ v0.2 ([TSEval]) the four outcomes are
    propositions: a theorem shows that an object is in one of them.  This
    module computes the output.  [explain q x] is a record with, for each
    member of the family on D1, whether it applies, what it says and on
    what basis, or why it says nothing; the members that apply and the
    members that contribute an answer; and three verdicts: from the
    execution members alone ([v_exec]), from the system member alone
    ([v_sys]) and from all of them ([v_all]).

    - TDS51 [explain], [status], [reason], [basis].  A member that applies
      and says nothing has a reason: its information does not decide the
      question ([R_SILENT]), its judgement is a proposition that this
      record does not compute ([R_PROPOSITIONAL], MSD on Q-CROSS), or the
      question is not one it answers ([R_OUTSIDE], MSD on Q-END).  A
      member that does not apply names the missing fact ([R_NO_FACT]).
    - TDS52 [explain_exec], [explain_sys].  The execution entry takes an
      anonymous execution of D1 (two lists of numbers), checks that it is
      legal ([legal_dec]) and refuses it otherwise; it never sees a
      system.  The system entry takes TD-α v1.0 evidence for a system and
      the proof that the run belongs to it; it still needs the run.
      [v_exec_no_sys], [v_sys_no_rec]: removing the other fact changes
      neither verdict, so the two kinds of judgement stay apart;
      [exec_sys_consistent]: they never answer oppositely, and an answer of
      either is the answer of the family ([exec_answer_all], [sys_answer_all]).
    - TDS53 [explain_correct]: the computed verdict is the outcome of
      [TSEval.D1] — not applicable, no answer, or an answer — and never a
      conflict; [explain_iff]: conversely each outcome gives its verdict.
      The unreachability of the conflict rests on [TSEval.D1.d1_no_conflict].
    - TDS54 [out_skip2] .. [out_illegal]: complete records, computed by
      [vm_compute], on raw inputs.  The register lists the same inputs and
      records; the checker recomputes the targets on the inputs.

    Every [Said] is what the member says ([step_said]).  MSD is the only
    member whose judgement is not computed; it never decides an outcome
    alone here, because whenever it applies MT1 answers.

    Scope (TDS-F22).  The record is computed for EF-D1 only; EF-PAIR has no
    computed record.  It keeps the verdict of the whole family, and the
    answer of MT1, MTDB and MTDA ([step_complete]), not that of MSD
    ([sd_not_kept]).  TDS-F23: [exec_sys_consistent] holds when both kinds
    answer; one may answer while the other is undecided ([exec_without_sys]).
    The system entry is an entry for system evidence about a given run, not
    a native system evaluation.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TSFamily.
From FvHttp Require JDDomain JCLocal TDAlpha TDAlphaEntry TSProto TSCand TSEval.
Import ListNotations.

(** ** Legality of an execution of D1, decided *)
Fixpoint wchainb (p : nat) (l : list (nat * nat)) : bool :=
  match l with [] => true | (a, b) :: l => (a =? p) && (a <? b) && wchainb b l end.
Fixpoint rchainb (p : nat) (l : list (nat * nat * nat)) : bool :=
  match l with [] => true | (s, m, c) :: l => (s =? p) && (s <? m) && (m <=? c) && rchainb c l end.
Definition legalb (e : JDDomain.exec) : bool :=
  wchainb 0 (JDDomain.wr e) && rchainb 0 (JDDomain.rd e) &&
  forallb (fun x => let '(_, _, c) := x in c <=? JDDomain.wend (JDDomain.wr e)) (JDDomain.rd e).

Lemma wchainb_spec p l : wchainb p l = true <-> JDDomain.WChain p l.
Proof.
  revert p. induction l as [|(a, b) l IH]; intros p; cbn [wchainb JDDomain.WChain]; [tauto|].
  rewrite !andb_true_iff, Nat.eqb_eq, Nat.ltb_lt, IH. tauto.
Qed.

Lemma rchainb_spec p l : rchainb p l = true <-> JDDomain.RChain p l.
Proof.
  revert p. induction l as [|((s, m), c) l IH]; intros p; cbn [rchainb JDDomain.RChain]; [tauto|].
  rewrite !andb_true_iff, Nat.eqb_eq, Nat.ltb_lt, Nat.leb_le, IH. tauto.
Qed.

Theorem legalb_spec e : legalb e = true <-> JDDomain.Legal e.
Proof.
  unfold legalb, JDDomain.Legal. rewrite !andb_true_iff, wchainb_spec, rchainb_spec, forallb_forall.
  split.
  - intros ((A & B) & C). split; [exact A|split; [exact B|]]. intros s m c I. apply Nat.leb_le, (C _ I).
  - intros (A & B & C). split; [split; [exact A|exact B]|]. intros ((s, m), c) I. apply Nat.leb_le, (C _ _ _ I).
Qed.

Definition legal_dec (e : JDDomain.exec) : { JDDomain.Legal e } + { ~ JDDomain.Legal e } :=
  match legalb e as b return legalb e = b -> _ with
  | true => fun H => left (proj1 (legalb_spec e) H)
  | false => fun H => right (fun L => diff_false_true (eq_trans (eq_sym H) (proj2 (legalb_spec e) L)))
  end eq_refl.

Module Out.
  Import TSEval.D1.

  (** ** TDS51: the record *)
  Inductive fact := F_REC | F_SYS.
  Inductive kind := K_EXEC | K_SYS.
  Definition kind_of (i : emem) : kind := match i with E_TDA => K_SYS | _ => K_EXEC end.
  Definition needs (i : emem) : fact := match i with E_TDA => F_SYS | _ => F_REC end.

  (** What a contributing member's answer rests on: [JCLocal.t1_exact],
      [TDBeta.aligned_safe], [TDAlphaEntry.decideAlpha_sound]. *)
  Inductive basis := B_T1_EXACT | B_TDB_ALIGNED | B_TDA_GUARANTEED.
  Inductive reason := R_NO_FACT (f : fact) | R_SILENT | R_PROPOSITIONAL | R_OUTSIDE.
  Inductive status := Said (b : bool) (w : basis) | Unsaid (r : reason).
  Record entry := En { who : emem; applies : bool; st : status }.
  Inductive verdict := V_NOT_APPLICABLE | V_NO_ANSWER | V_ANSWER (b : bool) | V_CONFLICT.
  Record out := Out {
    asked : question;
    entries : list entry;
    applicable : list emem;
    contributing : list (emem * bool);
    v_exec : verdict;
    v_sys : verdict;
    v_all : verdict }.

  Definition step (q : question) (x : obj) (i : emem) : status :=
    match i with
    | E_T1 => match t1_obs_of x with Some t => Said (t1_judge q t) B_T1_EXACT | None => Unsaid (R_NO_FACT F_REC) end
    | E_TDB => match rec_of x with
               | Some e => if alignedb (JDDomain.wr (TSProto.ex e)) (JCLocal.marks (JDDomain.rd (TSProto.ex e)))
                           then Said false B_TDB_ALIGNED else Unsaid R_SILENT
               | None => Unsaid (R_NO_FACT F_REC) end
    | E_SD => match rec_of x with
              | Some _ => match q with CQC => Unsaid R_PROPOSITIONAL | CQE => Unsaid R_OUTSIDE end
              | None => Unsaid (R_NO_FACT F_REC) end
    | E_TDA => match sys_of x with
               | Some s => match TDAlphaEntry.decideAlpha _ _ (projT2 s) with
                           | TDAlpha.Guaranteed => Said false B_TDA_GUARANTEED
                           | _ => Unsaid R_SILENT end
               | None => Unsaid (R_NO_FACT F_SYS) end
    end.

  Definition said (s : status) : list bool := match s with Said b _ => [b] | Unsaid _ => [] end.
  Definition combine (a : bool) (vs : list bool) : verdict :=
    if negb a then V_NOT_APPLICABLE else
    match existsb (fun b => b) vs, existsb negb vs with
    | true, true => V_CONFLICT | true, false => V_ANSWER true
    | false, true => V_ANSWER false | false, false => V_NO_ANSWER end.
  Definition verdict_of (l : list entry) : verdict :=
    combine (existsb applies l) (flat_map (fun en => said (st en)) l).
  Definition kind_eqb (k k' : kind) : bool :=
    match k, k' with K_EXEC, K_EXEC | K_SYS, K_SYS => true | _, _ => false end.
  Definition of_kind (k : kind) (l : list entry) : list entry := filter (fun en => kind_eqb (kind_of (who en)) k) l.

  Definition entries_of (q : question) (x : obj) : list entry := map (fun i => En i (app i x) (step q x i)) all.

  Definition explain (q : question) (x : obj) : out :=
    let l := entries_of q x in
    Out q l (map who (filter applies l))
      (flat_map (fun en => map (fun b => (who en, b)) (said (st en))) l)
      (verdict_of (of_kind K_EXEC l)) (verdict_of (of_kind K_SYS l)) (verdict_of l).

  (** ** TDS52: the two entries *)
  Definition explain_exec (e : JDDomain.exec) (q : question) : option out :=
    match legal_dec e with left L => Some (explain q (Obj e (Some (lx e L)) None)) | right _ => None end.
  Definition explain_sys (r : JDDomain.exec) (s : SysFact r) (q : question) : out := explain q (Obj r None (Some s)).

  Theorem explain_exec_refuses e q : explain_exec e q = None <-> ~ JDDomain.Legal e.
  Proof. unfold explain_exec. destruct (legal_dec e); split; intros H; [discriminate|contradiction|tauto|reflexivity]. Qed.

  (** ** Properties of a step *)
  Lemma step_said q x i b w : step q x i = Said b w -> app i x = true /\ Says1 obj question (fam i) q x b.
  Proof.
    unfold app, facts. destruct i; cbn [Says1 fam says alpha step fst snd]; unfold t1_obs_of, rec_of, sys_of.
    - destruct (record x) as [e|]; cbn; [|discriminate]. intros H. injection H as <- _. split; reflexivity.
    - destruct (record x) as [e|]; cbn; [|discriminate].
      destruct (alignedb _ _) eqn:A; [|discriminate]. intros H. injection H as <- _. split; [reflexivity|split; reflexivity].
    - destruct (record x); [destruct q|]; discriminate.
    - destruct (system x) as [s|]; cbn; [|discriminate].
      destruct (TDAlphaEntry.decideAlpha _ _ _) eqn:G; [|discriminate]. intros H. injection H as <- _.
      split; [reflexivity|split; reflexivity].
  Qed.

  Lemma step_app q x i : app i x = false <-> step q x i = Unsaid (R_NO_FACT (needs i)).
  Proof.
    destruct i; unfold step, app, facts, needs, t1_obs_of, rec_of, sys_of; cbn [fst snd];
      [destruct (record x)|destruct (record x)|destruct (record x)|destruct (system x)]; cbn;
      repeat match goal with
      | |- context [alignedb ?a ?b] => destruct (alignedb a b)
      | |- context [TDAlphaEntry.decideAlpha ?a ?b ?c] => destruct (TDAlphaEntry.decideAlpha a b c)
      end; try destruct q; split; intros H; try reflexivity; discriminate.
  Qed.

  (** Whenever some member of the family says something, some member's
      step is [Said]: MSD applies only with a record, and then MT1 says. *)
  Lemma says_step x q b : Says obj question emem fam app all x q b ->
    exists i b' w, In i all /\ step q x i = Said b' w.
  Proof.
    intros (i & _ & A & H). unfold app, facts in A. destruct i; cbn [fst snd] in A.
    - exists E_T1. unfold step, t1_obs_of, rec_of. destruct (record x); [|discriminate A].
      do 2 eexists. split; [cbn; tauto|reflexivity].
    - exists E_T1. unfold step, t1_obs_of, rec_of. destruct (record x); [|discriminate A].
      do 2 eexists. split; [cbn; tauto|reflexivity].
    - exists E_T1. unfold step, t1_obs_of, rec_of. destruct (record x); [|discriminate A].
      do 2 eexists. split; [cbn; tauto|reflexivity].
    - exists E_TDA. cbn [Says1 fam says alpha] in H. unfold tda_says in H. unfold step.
      destruct (sys_of x) as [s|]; [|contradiction]. destruct H as (_ & ->).
      do 2 eexists. split; [cbn; tauto|reflexivity].
  Qed.

  (** ** The verdict of a list *)
  Lemma in_said_entries q x b : In b (flat_map (fun en => said (st en)) (entries_of q x)) ->
    exists i w, In i all /\ step q x i = Said b w.
  Proof.
    unfold entries_of. rewrite flat_map_concat_map, map_map. intros H. apply in_concat in H as (l & Il & Ib).
    apply in_map_iff in Il as (i & <- & Ii). cbn in Ib. destruct (step q x i) as [b' w|] eqn:S; [|contradiction].
    destruct Ib as [<-|[]]. exists i, w. split; assumption.
  Qed.

  Lemma said_in_entries q x i b w : In i all -> step q x i = Said b w ->
    In b (flat_map (fun en => said (st en)) (entries_of q x)).
  Proof.
    intros I S. apply in_flat_map. exists (En i (app i x) (step q x i)). split; [exact (in_map (fun i => En i (app i x) (step q x i)) _ _ I)|]. cbn [st]. rewrite S. left; reflexivity.
  Qed.

  Lemma combine_na a vs : combine a vs = V_NOT_APPLICABLE <-> a = false.
  Proof.
    unfold combine. destruct a; cbn; [|tauto]. split; [|discriminate].
    destruct (existsb _ vs), (existsb negb vs); discriminate.
  Qed.

  Lemma combine_answer a vs b : combine a vs = V_ANSWER b -> a = true /\ In b vs.
  Proof.
    unfold combine. destruct a; cbn; [|discriminate].
    destruct (existsb (fun b => b) vs) eqn:T, (existsb negb vs) eqn:F; intros H; try discriminate; injection H as <-;
      split; try reflexivity.
    - apply existsb_exists in T as (c & I & ->). exact I.
    - apply existsb_exists in F as (c & I & N). destruct c; [discriminate|exact I].
  Qed.

  Lemma combine_none a vs : combine a vs = V_NO_ANSWER -> a = true /\ forall b, ~ In b vs.
  Proof.
    unfold combine. destruct a; cbn; [|discriminate].
    destruct (existsb (fun b => b) vs) eqn:T, (existsb negb vs) eqn:F; intros H; try discriminate.
    split; [reflexivity|]. intros [] I.
    - assert (existsb (fun b => b) vs = true) by (apply existsb_exists; exists true; split; [exact I|reflexivity]). congruence.
    - assert (existsb negb vs = true) by (apply existsb_exists; exists false; split; [exact I|reflexivity]). congruence.
  Qed.

  Lemma combine_conflict a vs : combine a vs = V_CONFLICT -> In true vs /\ In false vs.
  Proof.
    unfold combine. destruct a; cbn; [|discriminate].
    destruct (existsb (fun b => b) vs) eqn:T, (existsb negb vs) eqn:F; intros H; try discriminate.
    apply existsb_exists in T as (c & I & ->). apply existsb_exists in F as ([] & J & N); [discriminate|]. split; assumption.
  Qed.

  Lemma existsb_map' {A B} (f : B -> bool) (g : A -> B) l : existsb f (map g l) = existsb (fun a => f (g a)) l.
  Proof. induction l as [|a l IH]; [reflexivity|cbn; rewrite IH; reflexivity]. Qed.

  Lemma applies_entries q x : existsb applies (entries_of q x) = false <-> NotApplicable obj emem app all x.
  Proof.
    unfold entries_of, NotApplicable. rewrite existsb_map'. cbn [applies].
    split; intros H.
    - intros i I. destruct (app i x) eqn:A; [|reflexivity].
      assert (existsb (fun i => app i x) all = true) by (apply existsb_exists; exists i; split; assumption). congruence.
    - destruct (existsb _ all) eqn:E; [|reflexivity]. apply existsb_exists in E as (i & I & A). rewrite (H i I) in A. discriminate.
  Qed.

  (** ** TDS53: the computed verdict is the outcome *)
  Theorem explain_correct q x :
    (v_all (explain q x) = V_NOT_APPLICABLE <-> NotApplicable obj emem app all x) /\
    (forall b, v_all (explain q x) = V_ANSWER b -> Answer obj question emem fam app all x q b) /\
    (v_all (explain q x) = V_NO_ANSWER -> NoAnswer obj question emem fam app all x q) /\
    v_all (explain q x) <> V_CONFLICT.
  Proof.
    cbn [explain v_all]. unfold verdict_of. split; [rewrite combine_na; apply applies_entries|].
    split; [|split].
    - intros b H. apply combine_answer in H as (_ & I). apply in_said_entries in I as (i & w & Ii & S).
      apply step_said in S as (A & H). apply (answer_by i); assumption.
    - intros H. apply combine_none in H as (A & N). split; [intros M; apply (applies_entries q) in M; congruence|].
      split; intros Y; destruct (says_step _ _ _ Y) as (i & b' & w & I & S); exact (N b' (said_in_entries _ _ _ _ _ I S)).
    - intros H. apply combine_conflict in H as (T & F). apply (d1_no_conflict x q).
      apply in_said_entries in T as (i & w & Ii & S). apply in_said_entries in F as (j & w' & Ij & S').
      apply step_said in S as (A & H). apply step_said in S' as (A' & H').
      split; [exists i|exists j]; repeat split; assumption.
  Qed.

  Corollary explain_no_conflict q x : v_all (explain q x) <> V_CONFLICT.
  Proof. exact (proj2 (proj2 (proj2 (explain_correct q x)))). Qed.

  Theorem explain_iff q x :
    (NotApplicable obj emem app all x -> v_all (explain q x) = V_NOT_APPLICABLE) /\
    (NoAnswer obj question emem fam app all x q -> v_all (explain q x) = V_NO_ANSWER) /\
    (forall b, Answer obj question emem fam app all x q b -> v_all (explain q x) = V_ANSWER b).
  Proof.
    destruct (explain_correct q x) as (NA & AN & NO & NC).
    split; [exact (proj2 NA)|split].
    - intros (M & Y & N). destruct (v_all (explain q x)) eqn:V.
      + exfalso. exact (M (proj1 NA eq_refl)).
      + reflexivity.
      + exfalso. destruct b; [apply Y|apply N]; exact (proj1 (AN _ eq_refl)).
      + contradiction.
    - intros b (Y & N). destruct (v_all (explain q x)) eqn:V.
      + exfalso. destruct Y as (i & I & A & _). rewrite (proj1 NA eq_refl i I) in A. discriminate.
      + exfalso. destruct (NO eq_refl) as (_ & T & F). destruct b; [exact (T Y)|exact (F Y)].
      + destruct (Bool.bool_dec b0 b) as [->|D]; [reflexivity|]. exfalso. apply N.
        replace (negb b) with b0 by (destruct b, b0; cbn; congruence). exact (proj1 (AN _ eq_refl)).
      + contradiction.
  Qed.

  (** ** TDS52: execution and system judgements stay apart *)
  Theorem v_exec_no_sys q x : v_exec (explain q x) = v_exec (explain q (Obj (run x) (record x) None)).
  Proof. destruct x as [r o s]. destruct o; destruct s; reflexivity. Qed.

  Theorem v_sys_no_rec q x : v_sys (explain q x) = v_sys (explain q (Obj (run x) None (system x))).
  Proof. destruct x as [r o s]. destruct o; destruct s; reflexivity. Qed.

  Theorem v_sys_only_false q x : v_sys (explain q x) <> V_ANSWER true /\ v_sys (explain q x) <> V_CONFLICT.
  Proof.
    cbn [explain v_sys]. unfold sys_of. destruct x as [r o [s|]]; cbn;
      [destruct (TDAlphaEntry.decideAlpha _ _ _)|]; split; discriminate.
  Qed.

  Theorem exec_entry_no_sys e q o : explain_exec e q = Some o -> v_sys o = V_NOT_APPLICABLE.
  Proof. unfold explain_exec. destruct (legal_dec e); intros H; [injection H as <-; reflexivity|discriminate]. Qed.

  Theorem sys_entry_no_exec r s q : v_exec (explain_sys r s q) = V_NOT_APPLICABLE.
  Proof. reflexivity. Qed.

  Lemma in_said_kind q x k b : verdict_of (of_kind k (entries_of q x)) = V_ANSWER b ->
    exists i w, In i all /\ kind_of i = k /\ step q x i = Said b w.
  Proof.
    unfold verdict_of. intros H. apply combine_answer in H as (_ & I). apply in_flat_map in I as (en & Ie & Ib).
    unfold of_kind in Ie. apply filter_In in Ie as (Ie & K). unfold entries_of in Ie.
    apply in_map_iff in Ie as (i & <- & Ii). cbn in Ib, K. destruct (step q x i) as [b' w|] eqn:S; [|contradiction].
    destruct Ib as [<-|[]]. exists i, w. split; [exact Ii|split; [destruct (kind_of i), k; first [reflexivity|discriminate]|exact S]].
  Qed.

  (** TI-01 [consistency]: an answer of either kind is the answer of the
      whole family, so the two kinds never answer oppositely. *)
  Theorem exec_answer_all q x b : v_exec (explain q x) = V_ANSWER b -> v_all (explain q x) = V_ANSWER b.
  Proof.
    intros H. apply in_said_kind in H as (i & w & I & _ & S). apply step_said in S as (A & H).
    apply (proj2 (proj2 (explain_iff q x))). apply (answer_by i); assumption.
  Qed.

  Theorem sys_answer_all q x b : v_sys (explain q x) = V_ANSWER b -> v_all (explain q x) = V_ANSWER b.
  Proof.
    intros H. apply in_said_kind in H as (i & w & I & _ & S). apply step_said in S as (A & H).
    apply (proj2 (proj2 (explain_iff q x))). apply (answer_by i); assumption.
  Qed.

  Theorem exec_sys_consistent q x b b' :
    v_exec (explain q x) = V_ANSWER b -> v_sys (explain q x) = V_ANSWER b' -> b = b'.
  Proof.
    intros E S. apply exec_answer_all in E. apply sys_answer_all in S. rewrite E in S. injection S as ->. reflexivity.
  Qed.

  (** ** TDS-F22: what the record keeps of each member

      The record covers EF-D1 only.  It keeps the verdict of the whole
      family ([explain_correct], [explain_iff]).  It keeps the answer of
      MT1, MTDB and MTDA ([step_complete]); it does not keep the answer of
      MSD ([sd_not_kept]): MSD answers Q-CROSS on [o_close4], the record
      says [R_PROPOSITIONAL]. *)
  Theorem step_complete q x i b : i <> E_SD -> Says1 obj question (fam i) q x b -> exists w, step q x i = Said b w.
  Proof.
    intros D. destruct i; [| |contradiction|]; cbn [Says1 fam says alpha]; unfold step.
    - unfold t1_obs_of, t1_says. destruct (rec_of x); cbn; [intros ->; eexists; reflexivity|contradiction].
    - unfold tdb_says. destruct (rec_of x) as [e|]; [|contradiction]. intros (-> & A). rewrite A. eexists; reflexivity.
    - unfold tda_says. destruct (sys_of x) as [s|]; [|contradiction]. intros (-> & G). rewrite G. eexists; reflexivity.
  Qed.

  Theorem sd_not_kept : Says1 obj question (fam E_SD) CQC o_close4 false /\ step CQC o_close4 E_SD = Unsaid R_PROPOSITIONAL.
  Proof. split; [exact (proj2 (proj2 close4_out))|reflexivity]. Qed.

  (** TDS-F23: the execution verdict may answer while the system verdict
      stays undecided; [exec_sys_consistent] is about the case where both
      answer, it does not say [v_exec = v_sys]. *)
  Theorem exec_without_sys (s : SysFact JDDomain.skip2) :
    TDAlphaEntry.decideAlpha _ _ (fst (projT2 s)) <> TDAlpha.Guaranteed ->
    v_exec (explain CQC (Obj JDDomain.skip2 (Some (lx _ L_skip2)) (Some s))) = V_ANSWER true /\
    v_sys (explain CQC (Obj JDDomain.skip2 (Some (lx _ L_skip2)) (Some s))) = V_NO_ANSWER.
  Proof.
    intros G. unfold explain, entries_of, step, sys_of. cbn.
    destruct (TDAlphaEntry.decideAlpha _ _ _); [contradiction|]. split; reflexivity.
  Qed.

  (** ** TDS54: complete records on raw inputs *)
  Theorem out_skip2 : explain_exec JDDomain.skip2 CQC = Some (Out CQC
    [En E_T1 true (Said true B_T1_EXACT); En E_TDB true (Unsaid R_SILENT);
     En E_SD true (Unsaid R_PROPOSITIONAL); En E_TDA false (Unsaid (R_NO_FACT F_SYS))]
    [E_T1; E_TDB; E_SD] [(E_T1, true)] (V_ANSWER true) V_NOT_APPLICABLE (V_ANSWER true)).
  Proof. vm_compute. reflexivity. Qed.

  Theorem out_skip2_end : explain_exec JDDomain.skip2 CQE = Some (Out CQE
    [En E_T1 true (Said false B_T1_EXACT); En E_TDB true (Unsaid R_SILENT);
     En E_SD true (Unsaid R_OUTSIDE); En E_TDA false (Unsaid (R_NO_FACT F_SYS))]
    [E_T1; E_TDB; E_SD] [(E_T1, false)] (V_ANSWER false) V_NOT_APPLICABLE (V_ANSWER false)).
  Proof. vm_compute. reflexivity. Qed.

  Theorem out_close4_end : explain_exec JDDomain.close4 CQE = Some (Out CQE
    [En E_T1 true (Said true B_T1_EXACT); En E_TDB true (Unsaid R_SILENT);
     En E_SD true (Unsaid R_OUTSIDE); En E_TDA false (Unsaid (R_NO_FACT F_SYS))]
    [E_T1; E_TDB; E_SD] [(E_T1, true)] (V_ANSWER true) V_NOT_APPLICABLE (V_ANSWER true)).
  Proof. vm_compute. reflexivity. Qed.

  Theorem out_agree : explain_exec JDDomain.agree CQC = Some (Out CQC
    [En E_T1 true (Said false B_T1_EXACT); En E_TDB true (Said false B_TDB_ALIGNED);
     En E_SD true (Unsaid R_PROPOSITIONAL); En E_TDA false (Unsaid (R_NO_FACT F_SYS))]
    [E_T1; E_TDB; E_SD] [(E_T1, false); (E_TDB, false)] (V_ANSWER false) V_NOT_APPLICABLE (V_ANSWER false)).
  Proof. vm_compute. reflexivity. Qed.

  Theorem out_split4 : explain_exec JDDomain.split4 CQE = Some (Out CQE
    [En E_T1 true (Said true B_T1_EXACT); En E_TDB true (Unsaid R_SILENT);
     En E_SD true (Unsaid R_OUTSIDE); En E_TDA false (Unsaid (R_NO_FACT F_SYS))]
    [E_T1; E_TDB; E_SD] [(E_T1, true)] (V_ANSWER true) V_NOT_APPLICABLE (V_ANSWER true)).
  Proof. vm_compute. reflexivity. Qed.

  (** The read takes bytes 0..12 of a ten-byte write stream: refused. *)
  Theorem out_illegal : explain_exec (JDDomain.Ex [(0, 10)] [(0, 10, 12)]) CQC = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem out_bare e q : explain q (o_bare e) = Out q
    [En E_T1 false (Unsaid (R_NO_FACT F_REC)); En E_TDB false (Unsaid (R_NO_FACT F_REC));
     En E_SD false (Unsaid (R_NO_FACT F_REC)); En E_TDA false (Unsaid (R_NO_FACT F_SYS))]
    [] [] V_NOT_APPLICABLE V_NOT_APPLICABLE V_NOT_APPLICABLE.
  Proof. destruct q; reflexivity. Qed.

  Theorem out_system r (s : SysFact r) q :
    TDAlphaEntry.decideAlpha _ _ (fst (projT2 s)) = TDAlpha.Guaranteed ->
    explain_sys r s q = Out q
      [En E_T1 false (Unsaid (R_NO_FACT F_REC)); En E_TDB false (Unsaid (R_NO_FACT F_REC));
       En E_SD false (Unsaid (R_NO_FACT F_REC)); En E_TDA true (Said false B_TDA_GUARANTEED)]
      [E_TDA] [(E_TDA, false)] V_NOT_APPLICABLE (V_ANSWER false) (V_ANSWER false).
  Proof. intros G. unfold explain_sys, explain, entries_of, step, sys_of. cbn. rewrite G. reflexivity. Qed.

  Theorem out_system_undecided r (s : SysFact r) q :
    TDAlphaEntry.decideAlpha _ _ (fst (projT2 s)) <> TDAlpha.Guaranteed ->
    explain_sys r s q = Out q
      [En E_T1 false (Unsaid (R_NO_FACT F_REC)); En E_TDB false (Unsaid (R_NO_FACT F_REC));
       En E_SD false (Unsaid (R_NO_FACT F_REC)); En E_TDA true (Unsaid R_SILENT)]
      [E_TDA] [] V_NOT_APPLICABLE V_NO_ANSWER V_NO_ANSWER.
  Proof.
    intros G. unfold explain_sys, explain, entries_of, step, sys_of. cbn.
    destruct (TDAlphaEntry.decideAlpha _ _ _); [contradiction|reflexivity].
  Qed.
End Out.
