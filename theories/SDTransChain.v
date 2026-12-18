(** * SD112-SD118 (file SDTransChain): the generic pieces of an executed translation

    - [SemFull] (SD117, SD-R46): [SDTrans.SemPres] is vacuous when no
      output has a content record ([sempres_vacuous]).  [OutTotal] and
      [InTotal] require a record for every output write and for every
      input commit it carries; [semfull_witness]: with them every output
      write has a related input content.
    - [h1hop] (SD114-SD116): the HTTP/1.1 hop of a [CompTrace]
      execution: the writes of the front end and the reader messages the
      run records ([recf], [recm]).  [exec_hop_si]: it meets [HopSI];
      [exec_hop_excl]: its reader is [Exclusive] when no write is empty;
      [exec_hop_indep]: it does not depend on which run reached the
      state.  These are the back-end obligations of [SDTrans] for a
      faithful, stable reader that reports message ends ([MsgFaithful]).
    - [chain_life] (SD118, SD-R47): a chain whose front commits and
      front writes move together and whose back end commits no more than
      was written.  Its event trace [ctrace h X] is a function of one run
      [h] ([SDObsJoint.ReachH]): each step contributes the commits,
      starts and ends of writes, and back-end commits it made.  On it,
      [LifeSafe], [SFProfile], [BReaderOK], [BWF], [StartUnique] hold,
      and the events name exactly the commits and writes of the state:
      the trace's identities are the structural model's. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDExecution SDCorrespondence SDCarrier SDH1 SDMsg
  SDContract SDSyntax SDGeneric SDGenericH1 SDObsJoint SDTrans.
Import ListNotations.

(** ** SD117 *)
Section Sem.
  Variables (UA UB CA CB : Type) (A : hop UA) (B : hop UB) (src : nat -> option nat).
  Variables (ca : nat -> option CA) (cb : nat -> option CB) (Rel : CA -> CB -> Prop).

  Definition InTotal : Prop := forall w i, In w (hw B) -> src (w_id _ w) = Some i -> exists a, ca i = Some a.
  Definition OutTotal : Prop := forall w, In w (hw B) -> exists b, cb (w_id _ w) = Some b.
  Definition SemFull : Prop := InTotal /\ OutTotal /\ SemPres B src ca cb Rel.

  Theorem semfull_witness : TransSource A B src -> SemFull ->
    forall w, In w (hw B) -> exists i a b, src (w_id _ w) = Some i /\ ca i = Some a /\ cb (w_id _ w) = Some b /\ Rel a b.
  Proof.
    intros TS (_ & Ot & Sp) w Iw. destruct (TS w Iw) as (i & Ei & _). destruct (Ot w Iw) as (b & Eb).
    destruct (Sp w i b Iw Ei Eb) as (a & Ea & R). exists i, a, b. auto.
  Qed.
End Sem.

Theorem sempres_vacuous :
  SemPres hopB srcB (fun _ => @None nat) (fun _ => @None nat) (fun _ _ => False) /\
  ~ OutTotal nat nat hopB (fun _ => @None nat).
Proof.
  split; [intros w i b _ _ E; discriminate E|]. intros H. destruct (H (WM 0 0 (iv 0 4)) ltac:(cbn; auto)) as (b & E).
  discriminate E.
Qed.

(** ** SD116 (SD-R45): writer-level exclusivity *)
Definition E2EWriterExclusive {UA UB} (A : hop UA) (B : hop UB) (src : nat -> option nat) : Prop :=
  forall k k' m m' i i' ma ma' wa, nth_error (hr B) k = Some m -> nth_error (hr B) k' = Some m' ->
    Origin B src m i -> Origin B src m' i' -> nth_error (hr A) i = Some ma -> nth_error (hr A) i' = Some ma' ->
    In wa (hw A) -> Owns ma wa -> Owns ma' wa -> k = k'.

Theorem e2e_writer_exclusive {UA UB} (A : hop UA) (B : hop UB) src :
  Exclusive (hr A) -> E2EExclusive B src -> E2EWriterExclusive A B src.
Proof.
  intros XA XB k k' m m' i i' ma ma' wa Ek Ek' O O' Ei Ei' _ [Aw _] [Aw' _].
  assert (i = i') as <- by (apply (XA i i' ma ma' Ei Ei'); congruence). exact (XB k k' m m' i Ek Ek' O O').
Qed.

Lemma map_fst_combine' {T V} (l1 : list T) (l2 : list V) : length l1 = length l2 -> map fst (combine l1 l2) = l1.
Proof. revert l2. induction l1 as [|a l1 IH]; intros [|b l2] L; cbn in *; try discriminate; [reflexivity|]. f_equal. apply IH. lia. Qed.

Lemma excl_map {U T} (g : nat -> U) (F : nat * T -> U -> Prop) (cms : list (nat * T)) :
  (forall a b, g a = g b -> a = b) -> NoDup (map fst cms) -> Exclusive (map (fun c => RM (g (fst c)) (F c)) cms).
Proof.
  intros Gi Nd j k a b Ea Eb E. rewrite nth_error_map in Ea, Eb.
  destruct (nth_error cms j) as [cj|] eqn:Ej; [|discriminate Ea]. destruct (nth_error cms k) as [ck|] eqn:Ek; [|discriminate Eb].
  injection Ea as <-. injection Eb as <-. cbn in E. apply Gi in E.
  apply (proj1 (NoDup_nth_error (map fst cms)) Nd j k).
  - rewrite length_map. apply nth_error_Some. congruence.
  - rewrite !nth_error_map, Ej, Ek. cbn. congruence.
Qed.

(** ** SD114-SD116: the HTTP/1.1 hop of an execution *)
Section H1Hop.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).
  Variable me : list A -> nat.
  Hypothesis Hmf : MsgFaithful A W Q' wbytes P mr me.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation sgot s := (s_got A W Q' s).
  Local Abbreviation sfwd s := (s_fwd A W Q' s).

  Definition h1hop (h : list St) (s : St) : hop nat :=
    Hop (h1_w (ends A W wbytes (sfwd s))) (h1_r (recf A W Q' h) (recm A W Q' wbytes me h)).

  Lemma prev_ends_cum ws j : j <= length ws -> prev (ends A W wbytes ws) j = cum A W wbytes ws j.
  Proof. intros L. destruct j as [|k]; [reflexivity|]. cbn [prev]. apply nth_error_nth, ends_nth. lia. Qed.

  Lemma length_ends' ws : length (ends A W wbytes ws) = length ws.
  Proof. unfold ends. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma exec_facts s t : Exec A W Q' wbytes P mr (s :: t) ->
    length (recm A W Q' wbytes me (s :: t)) = length (sgot s) /\ length (sgot s) <= length (sfwd s) /\
    forall j, j < length (sgot s) ->
      ms (recf A W Q' (s :: t)) j = cum A W wbytes (sfwd s) j /\
      nth j (recm A W Q' wbytes me (s :: t)) 0 = cum A W wbytes (sfwd s) (S j).
  Proof.
    intros X. destruct (exec_ends_nms _ _ _ _ wbytes view R P mr Hf Hs me Hmf _ X s t eq_refl) as (Lm & _ & HE).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ _ _ _ _ _ _ X s t eq_refl)) as (Lf & RI).
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s (exec_reach _ _ _ _ _ _ s t X)) as (_ & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    split; [exact Lm|]. split; [exact Lg|]. intros j Lj. split; [|exact (proj1 (HE j Lj))].
    unfold ms. destruct j as [|k]; [reflexivity|]. cbn [prev]. apply RI; lia.
  Qed.

  Theorem exec_hop_si s t : Exec A W Q' wbytes P mr (s :: t) -> HopSI (h1hop (s :: t) s).
  Proof.
    intros X. destruct (exec_facts s t X) as (Lm & Lg & F).
    intros m Hm. unfold h1hop, h1_r in Hm. cbn [hr] in Hm. apply in_map_iff in Hm as (j & <- & Ij). apply in_seq in Ij.
    rewrite Lm in Ij. destruct (F j ltac:(lia)) as (E1 & E2).
    exists (WM j (prev (ends A W wbytes (sfwd s)) j) (iv (prev (ends A W wbytes (sfwd s)) j) (nth j (ends A W wbytes (sfwd s)) 0))).
    split.
    - unfold h1hop, h1_w. cbn. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. rewrite length_ends'. lia.
    - assert (Lw : j < length (sfwd s)) by lia.
      rewrite prev_ends_cum by lia. rewrite (nth_error_nth _ _ _ (ends_nth A W wbytes (sfwd s) j Lw)).
      split; cbn [r_anchor w_anchor r_foot w_foot]; [exact E1|]. intros u Hu. rewrite E1, E2 in Hu. exact Hu.
  Qed.

  Lemma cum_S ws j w : nth_error ws j = Some w -> cum A W wbytes ws (S j) = cum A W wbytes ws j + length (wbytes w).
  Proof.
    intros E. unfold cum. rewrite (firstn_S_nth_error _ ws j w E). unfold carrier.
    rewrite flat_map_app, length_app. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma cum_strict ws : (forall w, P w -> wbytes w <> []) -> Forall P ws ->
    forall j k, j < k -> k <= length ws -> cum A W wbytes ws j < cum A W wbytes ws k.
  Proof.
    intros Ne F j k L. induction k as [|k IH]; [lia|]. intros Lk.
    destruct (nth_error ws k) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
    rewrite (cum_S _ _ _ Ew). assert (0 < length (wbytes w)).
    { rewrite Forall_forall in F. pose proof (Ne w (F w (nth_error_In _ _ Ew))). destruct (wbytes w); [congruence|cbn; lia]. }
    destruct (Nat.eq_dec j k) as [->|N]; [lia|]. specialize (IH ltac:(lia) ltac:(lia)). lia.
  Qed.

  Theorem exec_hop_excl s t : (forall w, P w -> wbytes w <> []) -> Exec A W Q' wbytes P mr (s :: t) ->
    Exclusive (hr (h1hop (s :: t) s)).
  Proof.
    intros Ne X. destruct (exec_facts s t X) as (Lm & Lg & F).
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s (exec_reach _ _ _ _ _ _ s t X)) as (Fp & _).
    unfold h1hop. cbn [hr]. revert Lm F. generalize (recf A W Q' (s :: t)) as rf. generalize (recm A W Q' wbytes me (s :: t)) as rm.
    intros rm rf Lm F j k a b Ea Eb E. unfold h1_r in Ea, Eb. rewrite nth_error_map in Ea, Eb.
    destruct (nth_error (seq 0 (length rm)) j) as [j'|] eqn:Ej; [|discriminate Ea].
    destruct (nth_error (seq 0 (length rm)) k) as [k'|] eqn:Ek; [|discriminate Eb].
    rewrite nth_error_seq in Ej, Ek. rewrite Lm in Ej, Ek.
    destruct (Nat.ltb_spec j (length (sgot s))) as [Lj|]; [|discriminate Ej].
    destruct (Nat.ltb_spec k (length (sgot s))) as [Lk|]; [|discriminate Ek].
    injection Ej as <-. injection Ek as <-. injection Ea as <-. injection Eb as <-. cbn [r_anchor] in E.
    rewrite (proj1 (F j Lj)), (proj1 (F k Lk)) in E.
    destruct (Nat.lt_trichotomy j k) as [L|[->|L]]; [|reflexivity|].
    - pose proof (cum_strict _ Ne Fp j k L ltac:(lia)). lia.
    - pose proof (cum_strict _ Ne Fp k j L ltac:(lia)). lia.
  Qed.

  Theorem exec_hop_indep s t t' : Exec A W Q' wbytes P mr (s :: t) -> Exec A W Q' wbytes P mr (s :: t') ->
    h1hop (s :: t) s = h1hop (s :: t') s.
  Proof.
    intros X X'. unfold h1hop. f_equal.
    rewrite (exec_record_unique _ _ _ _ wbytes view R P mr Hf Hs s t t' X X'). f_equal.
    destruct (exec_facts s t X) as (Lm & _ & F). destruct (exec_facts s t' X') as (Lm' & _ & F').
    apply (nth_ext _ _ 0 0); [congruence|]. intros j Lj. rewrite Lm in Lj.
    rewrite (proj2 (F j Lj)), (proj2 (F' j Lj)). reflexivity.
  Qed.
End H1Hop.

(** ** SD118: the lifecycle trace of a chain run *)
Definition triple (j : nat) : list tev := [ACommit j; BStart j j; BFin j].

Lemma flat3_nth a n p e : nth_error (flat_map triple (seq a n)) p = Some e ->
  exists k r, k < n /\ r < 3 /\ p = 3 * k + r /\ nth_error (triple (a + k)) r = Some e.
Proof.
  revert a p. induction n as [|n IH]; intros a p E; [destruct p; discriminate E|].
  cbn [seq flat_map] in E. destruct (Nat.lt_ge_cases p 3) as [Lp|Lp].
  - rewrite nth_error_app1 in E by (cbn; lia). exists 0, p. rewrite Nat.add_0_r. repeat split; auto; lia.
  - rewrite nth_error_app2 in E by (cbn; lia). cbn [length triple] in E. destruct (IH (S a) (p - 3) E) as (k & r & Lk & Lr & Ep & Et).
    exists (S k), r. split; [lia|]. split; [lia|]. split; [lia|]. replace (a + S k) with (S a + k) by lia. exact Et.
Qed.

Lemma flat3_at a n k r : k < n -> r < 3 -> nth_error (flat_map triple (seq a n)) (3 * k + r) = nth_error (triple (a + k)) r.
Proof.
  revert a k. induction n as [|n IH]; intros a k Lk Lr; [lia|]. cbn [seq flat_map].
  destruct k as [|k].
  - rewrite Nat.add_0_r. cbn [Nat.mul]. rewrite nth_error_app1 by (cbn; lia). reflexivity.
  - rewrite nth_error_app2 by (cbn; lia). cbn [length triple].
    replace (3 * S k + r - 3) with (3 * k + r) by lia. rewrite IH by lia. replace (a + S k) with (S a + k) by lia. reflexivity.
Qed.

Lemma length_flat3 a n : length (flat_map triple (seq a n)) = 3 * n.
Proof. revert a. induction n as [|n IH]; intros a; [reflexivity|]. cbn [seq flat_map]. rewrite length_app, IH. cbn. lia. Qed.

Section Chain.
  Variables (X : Type) (init : X) (step : X -> X -> Prop) (ncm ngot : X -> nat).

  Definition stepev (Y Z : X) : list tev :=
    flat_map triple (seq (ncm Y) (ncm Z - ncm Y)) ++ map BCommit (seq (ngot Y) (ngot Z - ngot Y)).

  Fixpoint ctl (l : list X) : list tev :=
    match l with
    | Y :: r => match r with Z :: _ => stepev Y Z ++ ctl r | [] => [] end
    | [] => []
    end.

  Definition ctrace (h : list X) (Y : X) : list tev := ctl (h ++ [Y]).

  Lemma ctl_cc a b r : ctl (a :: b :: r) = stepev a b ++ ctl (b :: r).
  Proof. reflexivity. Qed.

  Lemma ctl_snoc l Y Z : ctl (l ++ [Y; Z]) = ctl (l ++ [Y]) ++ stepev Y Z.
  Proof.
    induction l as [|a l IH]; [cbn; rewrite !app_nil_r; reflexivity|].
    destruct l as [|b l].
    - cbn. rewrite !app_nil_r. reflexivity.
    - change ((a :: b :: l) ++ [Y; Z]) with (a :: b :: (l ++ [Y; Z])).
      change ((a :: b :: l) ++ [Y]) with (a :: b :: (l ++ [Y])).
      rewrite !ctl_cc. change (b :: l ++ [Y; Z]) with ((b :: l) ++ [Y; Z]).
      change (b :: l ++ [Y]) with ((b :: l) ++ [Y]). rewrite IH, app_assoc. reflexivity.
  Qed.

  Lemma ctrace_snoc h Y Z : ctrace (h ++ [Y]) Z = ctrace h Y ++ stepev Y Z.
  Proof. unfold ctrace. rewrite <- app_assoc. exact (ctl_snoc h Y Z). Qed.

  Hypothesis Init : ncm init = 0 /\ ngot init = 0.
  (** A step either commits and writes on the front (the back end does
      not commit), or the back end commits (the front does not). *)
  Hypothesis StepK : forall Y Z, step Y Z ->
    (ngot Z = ngot Y /\ ncm Y <= ncm Z) \/ (ncm Z = ncm Y /\ ngot Y <= ngot Z).

  Definition CInv (tr : list tev) (Y : X) : Prop :=
    (forall p e, At tr p e ->
       match e with
       | ACommit j => j < ncm Y
       | BStart j i => i = j /\ j < ncm Y /\ exists q, q < p /\ At tr q (ACommit j)
       | BFin j => j < ncm Y /\ exists q, q < p /\ At tr q (BStart j j)
       | BCommit j => j < ngot Y /\ exists q, q < p /\ At tr q (BFin j)
       | ACancel _ | BAbort _ => False
       end) /\
    (forall j, j < ncm Y -> exists p, At tr p (ACommit j)) /\
    (forall j, j < ncm Y -> exists p, At tr p (BStart j j)) /\
    (forall j, j < ncm Y -> exists p, At tr p (BFin j)) /\
    (forall j, j < ngot Y -> exists p, At tr p (BCommit j)).

  Lemma at_app1 tr e p d : At tr p e -> At (tr ++ d) p e.
  Proof. unfold At. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.

  Lemma at_lt tr p e : At tr p e -> p < length tr.
  Proof. unfold At. intros E. apply nth_error_Some. congruence. Qed.

  Theorem chain_inv Y h : ReachH X init step Y h -> (forall Z, In Z (h ++ [Y]) -> ngot Z <= ncm Z) -> CInv (ctrace h Y) Y.
  Proof.
    induction 1 as [|Y Y' h H IH St]; intros Bd.
    - destruct Init as [E1 E2]. unfold ctrace. cbn. split; [intros p e E; destruct p; discriminate E|].
      rewrite E1, E2. repeat split; intros j L; lia.
    - assert (Bd' : forall Z, In Z (h ++ [Y]) -> ngot Z <= ncm Z) by (intros Z Hz; apply Bd; rewrite <- app_assoc;
        apply in_app_or in Hz as [Hz|Hz]; apply in_or_app; [left; exact Hz|right; destruct Hz as [<-|[]]; left; reflexivity]).
      destruct (IH Bd') as (I1 & IA & IS & IF & IC).
      assert (BY' : ngot Y' <= ncm Y') by (apply Bd; apply in_or_app; right; left; reflexivity).
      rewrite ctrace_snoc. set (tr := ctrace h Y) in *.
      assert (Mono : ncm Y <= ncm Y' /\ ngot Y <= ngot Y') by (destruct (StepK Y Y' St) as [[E L]|[E L]]; lia).
      set (T := flat_map triple (seq (ncm Y) (ncm Y' - ncm Y))). set (C := map BCommit (seq (ngot Y) (ngot Y' - ngot Y))).
      assert (LT : length T = 3 * (ncm Y' - ncm Y)) by apply length_flat3.
      unfold stepev. fold T C.
      assert (AtT : forall k r e, k < ncm Y' - ncm Y -> r < 3 -> nth_error (triple (ncm Y + k)) r = Some e ->
                      At (tr ++ T ++ C) (length tr + (3 * k + r)) e).
      { intros k r e Lk Lr E. unfold At. rewrite nth_error_app2 by lia. replace (length tr + (3 * k + r) - length tr) with (3 * k + r) by lia.
        rewrite nth_error_app1 by lia. unfold T. rewrite flat3_at by assumption. exact E. }
      split; [|split; [|split; [|split]]].
      + intros p e E. destruct (Nat.lt_ge_cases p (length tr)) as [Lp|Lp].
        * unfold At in E. rewrite nth_error_app1 in E by exact Lp. specialize (I1 p e E).
          destruct e; try exact I1.
          -- lia.
          -- destruct I1 as (-> & L & q & Lq & Aq). split; [reflexivity|]. split; [lia|]. exists q. split; [lia|apply at_app1, Aq].
          -- destruct I1 as (L & q & Lq & Aq). split; [lia|]. exists q. split; [lia|apply at_app1, Aq].
          -- destruct I1 as (L & q & Lq & Aq). split; [lia|]. exists q. split; [lia|apply at_app1, Aq].
        * unfold At in E. rewrite nth_error_app2 in E by exact Lp. destruct (Nat.lt_ge_cases (p - length tr) (length T)) as [Lq|Lq].
          -- rewrite nth_error_app1 in E by exact Lq. unfold T in E. destruct (flat3_nth _ _ _ _ E) as (k & r & Lk & Lr & Ep & Et).
             destruct r as [|[|[|r]]]; cbn in Et; try lia; injection Et as <-.
             ++ lia.
             ++ split; [reflexivity|]. split; [lia|]. exists (length tr + (3 * k + 0)). split; [lia|]. apply (AtT k 0); [lia|lia|reflexivity].
             ++ split; [lia|]. exists (length tr + (3 * k + 1)). split; [lia|]. apply (AtT k 1); [lia|lia|reflexivity].
          -- rewrite nth_error_app2 in E by exact Lq. unfold C in E. rewrite nth_error_map in E.
             destruct (nth_error (seq (ngot Y) (ngot Y' - ngot Y)) (p - length tr - length T)) as [j|] eqn:Ej; [|discriminate E].
             injection E as <-. rewrite nth_error_seq in Ej.
             destruct (Nat.ltb_spec (p - length tr - length T) (ngot Y' - ngot Y)) as [Lj|]; [|discriminate Ej]. injection Ej as <-.
             split; [lia|].
             (* a back-end commit: the step is a back step, so it is below the old front count *)
             destruct (StepK Y Y' St) as [[E _]|[E _]]; [lia|].
             destruct (IF (ngot Y + (p - length tr - length T))) as (q & Aq); [lia|]. exists q. split; [pose proof (at_lt _ _ _ Aq); lia|].
             apply at_app1, Aq.
      + intros j Lj. destruct (Nat.lt_ge_cases j (ncm Y)) as [L|L]; [destruct (IA j L) as (q & Aq); exists q; apply at_app1, Aq|].
        exists (length tr + (3 * (j - ncm Y) + 0)). apply AtT; [lia|lia|]. replace (ncm Y + (j - ncm Y)) with j by lia. reflexivity.
      + intros j Lj. destruct (Nat.lt_ge_cases j (ncm Y)) as [L|L]; [destruct (IS j L) as (q & Aq); exists q; apply at_app1, Aq|].
        exists (length tr + (3 * (j - ncm Y) + 1)). apply AtT; [lia|lia|]. replace (ncm Y + (j - ncm Y)) with j by lia. reflexivity.
      + intros j Lj. destruct (Nat.lt_ge_cases j (ncm Y)) as [L|L]; [destruct (IF j L) as (q & Aq); exists q; apply at_app1, Aq|].
        exists (length tr + (3 * (j - ncm Y) + 2)). apply AtT; [lia|lia|]. replace (ncm Y + (j - ncm Y)) with j by lia. reflexivity.
      + intros j Lj. destruct (Nat.lt_ge_cases j (ngot Y)) as [L|L]; [destruct (IC j L) as (q & Aq); exists q; apply at_app1, Aq|].
        exists (length tr + length T + (j - ngot Y)). unfold At. rewrite nth_error_app2 by lia.
        rewrite nth_error_app2 by lia. replace (length tr + length T + (j - ngot Y) - length tr - length T) with (j - ngot Y) by lia.
        unfold C. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec (j - ngot Y) (ngot Y' - ngot Y)); [|lia].
        cbn. f_equal. f_equal. lia.
  Qed.

  Theorem chain_life Y h : ReachH X init step Y h -> (forall Z, In Z (h ++ [Y]) -> ngot Z <= ncm Z) ->
    LifeSafe (ctrace h Y) /\ SFProfile (ctrace h Y) /\ BReaderOK (ctrace h Y) /\ BWF (ctrace h Y) /\ StartUnique (ctrace h Y) /\
    (forall p j, At (ctrace h Y) p (ACommit j) -> j < ncm Y) /\
    (forall p j i, At (ctrace h Y) p (BStart j i) -> i = j /\ j < ncm Y) /\
    (forall p j, At (ctrace h Y) p (BCommit j) -> j < ngot Y) /\
    (forall j, j < ncm Y -> exists p, At (ctrace h Y) p (BStart j j)) /\
    (forall j, j < ngot Y -> exists p, At (ctrace h Y) p (BCommit j)).
  Proof.
    intros H Bd. destruct (chain_inv Y h H Bd) as (I1 & IA & IS & IF & IC). set (tr := ctrace h Y) in *.
    assert (SF : SFProfile tr) by (intros q j i E; destruct (I1 q _ E) as (-> & _ & q' & L & A); exists q'; auto).
    assert (RO : BReaderOK tr).
    { intros p j E. destruct (I1 p _ E) as (_ & q & L & A). exists q. split; [exact L|]. split; [exact A|].
      intros r _ Ar. exact (I1 r _ Ar). }
    assert (WF : BWF tr) by (intros q j E; destruct (I1 q _ E) as (_ & q0 & L & A); exists j, q0; auto).
    assert (SU : StartUnique tr).
    { intros q q' j i i' E E'. destruct (I1 q _ E) as (-> & _). destruct (I1 q' _ E') as (-> & _). reflexivity. }
    split; [exact (sf_life tr RO WF SF)|]. split; [exact SF|]. split; [exact RO|]. split; [exact WF|]. split; [exact SU|].
    split; [intros p j E; exact (I1 p _ E)|].
    split; [intros p j i E; destruct (I1 p _ E) as (-> & L & _); auto|].
    split; [intros p j E; exact (proj1 (I1 p _ E))|]. auto.
  Qed.
End Chain.
