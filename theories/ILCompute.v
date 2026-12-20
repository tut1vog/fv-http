(** * Computational boundaries of online realizability (IL51–IL60)

    Abstract, as [ILCode] to [ILResidual]; nothing about HTTP (bytes
    appear only as an instance of a finite alphabet).  See
    docs/il-v6.md.

    - IL51: finite alphabets ([FinAlph]; [byte_fin]); words shorter
      than [N] ([upto]).
    - IL52: a state reached without a commitment is reached so by a word
      shorter than the number of states ([shorten]).
    - IL53: a finite-state realizing decoder gives a residual table
      ([table], [table_ok]), by a bounded search for representatives.
    - IL54: over a finite alphabet, finite-state realizable iff the code
      conditions and a residual table ([finite_state_iff]).
    - IL55: offline realizability is closed under sublanguages
      ([offline_downward]).
    - IL56: [{0^n 1 | P n}] is offline realizable for every [P], and
      online realizable iff [P] is decidable ([lp_offline],
      [lp_online]); an unconditional separation in this family is
      exactly an undecidable predicate ([separation_iff]).
    - IL57: prompt rejection ([PromptRealizes]: running exactly on
      [Viable] inputs).
    - IL58: a prompt decoder decides [Extendable] on non-empty prefixes
      ([prompt_ext_dec]).
    - IL59: prompt realizable iff online realizable and [Extendable]
      decidable on non-empty prefixes ([prompt_char]);
      [{0^n 1 0^m 1 | Q n m}] is online realizable for every boolean
      [Q], prompt realizable only if [exists m, Q n m] is decidable
      ([lq_online], [lq_prompt_dec], [lq_separation]).
    - IL60: [realizability_hierarchy]. *)

From Stdlib Require Import List Arith Lia Strings.Byte.
From FvHttp Require Import ILCode ILOnline ILFinite ILResidual.
Import ListNotations.

(** ** IL51: finite alphabets *)

Definition FinAlph {A} (alph : list A) : Prop := forall a, In a alph.

(** Bytes form a finite alphabet. *)
Definition all_bytes : list Byte.byte :=
  flat_map (fun n => match Byte.of_nat n with Some b => [b] | None => [] end) (seq 0 256).

Lemma byte_fin : FinAlph all_bytes.
Proof.
  intros b. apply in_flat_map. exists (Byte.to_nat b). split.
  - apply in_seq. pose proof (Byte.to_nat_bounded b). lia.
  - rewrite Byte.of_to_nat. left. reflexivity.
Qed.

Section Enum.
  Variables (A : Type) (alph : list A).

  (** The words of length [n]. *)
  Fixpoint words (n : nat) : list (list A) :=
    match n with 0 => [[]] | S n => flat_map (fun a => map (cons a) (words n)) alph end.

  (** The words of length below [N], shortest first. *)
  Definition upto (N : nat) : list (list A) := flat_map words (seq 0 N).

  Lemma words_in : FinAlph alph -> forall y, In y (words (length y)).
  Proof.
    intros H. induction y as [|a y IH]; [left; reflexivity|]. cbn. apply in_flat_map.
    exists a. split; [apply H|]. apply in_map, IH.
  Qed.

  Lemma upto_in : FinAlph alph -> forall N y, length y < N -> In y (upto N).
  Proof. intros H N y Hy. apply in_flat_map. exists (length y). split; [apply in_seq; lia|apply words_in, H]. Qed.

  Lemma upto_head N : upto (S N) = [] :: flat_map words (seq 1 N).
  Proof. reflexivity. Qed.
End Enum.

Section Compute.
  Variables (A V W : Type) (enc : W -> list A) (view : W -> V) (L : W -> Prop).

  Notation odc := (odec A V).
  Notation OR := (OnlineRealizes A V W enc view).
  Notation Res := (Res A V W enc view L).
  Notation RtabOk := (RtabOk A V W enc view L).

  Lemma quiet_prefix (D : odc) s0 p q s : run D s0 (p ++ q) = ([], SRun s) -> exists s', run D s0 p = ([], SRun s').
  Proof.
    intros H. rewrite run_app in H. destruct (run D s0 p) as [o [s'|]]; cbn in H; [|discriminate H].
    destruct (run D s' q) as [o' st]. injection H as Ho _. apply app_eq_nil in Ho as [-> _]. exists s'. reflexivity.
  Qed.

  (** ** IL52: a quietly reachable state is reached by a word shorter
      than the number of states *)

  Section Explore.
    Variables (D : odc) (N : nat) (idx : ost D -> nat).
    Hypothesis Hb : forall s, Reach A V D s -> idx s < N.
    Hypothesis Hi : forall s1 s2, Reach A V D s1 -> Reach A V D s2 -> idx s1 = idx s2 -> s1 = s2.

    Lemma shorten : forall n x s, length x <= n -> run D (oinit D) x = ([], SRun s) ->
      exists y, length y < N /\ run D (oinit D) y = ([], SRun s).
    Proof.
      induction n as [|n IH]; intros x s Hl R.
      - destruct x; [|cbn in Hl; lia]. exists []. split; [|exact R].
        pose proof (Hb s ltac:(exists [], []; exact R)). cbn; lia.
      - destruct (Nat.lt_ge_cases (length x) N) as [Hx|Hx]; [exists x; auto|].
        assert (Q : forall k, k <= length x -> exists sk, run D (oinit D) (firstn k x) = ([], SRun sk)).
        { intros k _. apply (quiet_prefix D _ _ (skipn k x) s). rewrite firstn_skipn. exact R. }
        set (g := fun k => match snd (run D (oinit D) (firstn k x)) with SRun s => idx s | SRej => 0 end).
        assert (G : forall k, k <= N -> g k < N).
        { intros k Hk. destruct (Q k ltac:(lia)) as (sk & Rk). unfold g. rewrite Rk. apply Hb. exists (firstn k x), []. exact Rk. }
        destruct (php N g G) as (i & j & Hij & E).
        destruct (Q i ltac:(lia)) as (si & Ri). destruct (Q j ltac:(lia)) as (sj & Rj).
        unfold g in E. rewrite Ri, Rj in E. cbn in E.
        assert (Es : si = sj) by (apply Hi; [exists (firstn i x), []; exact Ri|exists (firstn j x), []; exact Rj|exact E]).
        subst sj.
        assert (Ry : run D (oinit D) (firstn i x ++ skipn j x) = ([], SRun s)).
        { rewrite (ILResidual.run_after A V D _ _ _ si Ri). rewrite <- (ILResidual.run_after A V D _ _ _ si Rj).
          rewrite firstn_skipn. exact R. }
        apply (IH (firstn i x ++ skipn j x) s); [|exact Ry]. rewrite length_app, length_firstn, length_skipn. lia.
    Qed.
  End Explore.

  (** ** IL53: from a finite-state decoder to a residual table *)

  Section ToTable.
    Variables (alph : list A) (Halph : FinAlph alph).
    Variables (D : odc) (N : nat) (idx : ost D -> nat).
    Hypothesis H : OR D L.
    Hypothesis Hb : forall s, Reach A V D s -> idx s < N.
    Hypothesis Hi : forall s1 s2, Reach A V D s1 -> Reach A V D s2 -> idx s1 = idx s2 -> s1 = s2.

    (** Renumber so that the initial state is [0]. *)
    Definition idx0 (s : ost D) : nat :=
      if idx s =? idx (oinit D) then 0 else if idx s =? 0 then idx (oinit D) else idx s.

    Lemma idx0_init : idx0 (oinit D) = 0.
    Proof. unfold idx0. rewrite Nat.eqb_refl. reflexivity. Qed.

    Lemma reach_init' : Reach A V D (oinit D).
    Proof. exists [], []. reflexivity. Qed.

    Lemma idx0_bound s : Reach A V D s -> idx0 s < N.
    Proof.
      intros R. pose proof (Hb s R). pose proof (Hb _ reach_init'). unfold idx0.
      destruct (Nat.eqb_spec (idx s) (idx (oinit D))); [lia|]. destruct (Nat.eqb_spec (idx s) 0); lia.
    Qed.

    Lemma idx0_inj s1 s2 : Reach A V D s1 -> Reach A V D s2 -> idx0 s1 = idx0 s2 -> s1 = s2.
    Proof.
      intros R1 R2 E. apply Hi; [exact R1|exact R2|]. unfold idx0 in E.
      destruct (Nat.eqb_spec (idx s1) (idx (oinit D))), (Nat.eqb_spec (idx s2) (idx (oinit D)));
        try destruct (Nat.eqb_spec (idx s1) 0); try destruct (Nat.eqb_spec (idx s2) 0); lia.
    Qed.

    (** The state reached by [w], if [w] is read without a commitment. *)
    Definition stof (w : list A) : option (ost D) :=
      match run D (oinit D) w with
      | ([], SRun s) => Some s
      | _ => None
      end.

    Lemma stof_spec w s : stof w = Some s <-> run D (oinit D) w = ([], SRun s).
    Proof.
      unfold stof. destruct (run D (oinit D) w) as [[|v o] [s'|]]; split; intros E; try discriminate E;
        injection E as ->; reflexivity.
    Qed.

    Definition hit (j : nat) (w : list A) : bool :=
      match stof w with Some s => idx0 s =? j | None => false end.

    Definition trep (j : nat) : list A :=
      match find (hit j) (upto A alph N) with Some w => w | None => [] end.

    Definition tst (j : nat) : ost D :=
      match stof (trep j) with Some s => s | None => oinit D end.

    Lemma tst_spec j : run D (oinit D) (trep j) = ([], SRun (tst j)).
    Proof.
      unfold tst, trep. destruct (find (hit j) (upto A alph N)) as [w|] eqn:F.
      - apply find_some in F as [_ Hh]. unfold hit in Hh. destruct (stof w) as [s|] eqn:S; [|discriminate Hh].
        apply stof_spec, S.
      - reflexivity.
    Qed.

    Lemma tst_hit x s : run D (oinit D) x = ([], SRun s) -> tst (idx0 s) = s.
    Proof.
      intros R. destruct (shorten D N idx Hb Hi (length x) x s (le_n _) R) as (y & Hy & Ry).
      assert (Iy : In y (upto A alph N)) by (apply upto_in; assumption).
      assert (Hy' : hit (idx0 s) y = true) by (unfold hit; rewrite (proj2 (stof_spec y s) Ry); apply Nat.eqb_refl).
      unfold tst, trep. destruct (find (hit (idx0 s)) (upto A alph N)) as [w|] eqn:F.
      - apply find_some in F as [_ Hh]. unfold hit in Hh. destruct (stof w) as [s'|] eqn:S; [|discriminate Hh].
        apply Nat.eqb_eq in Hh. apply stof_spec in S as Rw.
        apply idx0_inj; [exists w, []; exact Rw|exists x, []; exact R|exact Hh].
      - rewrite (find_none _ _ F y Iy) in Hy'. discriminate Hy'.
    Qed.

    Definition tr (r : ores V (ost D)) : ores V nat :=
      match r with RNeed s' => RNeed (idx0 s') | RCommit v _ => RCommit v 0 | RReject => RReject end.

    Definition table : rtab A V := mkRtab A V N (fun j a => tr (ostep D (tst j) a)) trep.

    Theorem table_ok : RtabOk table.
    Proof.
      pose proof (Hb _ reach_init') as HN. split; [cbn; lia|split].
      - cbn [rrep table]. unfold trep. destruct N as [|N']; [lia|]. rewrite upto_head. cbn [find].
        unfold hit. cbn [stof run]. rewrite idx0_init. reflexivity.
      - intros i a _. cbn [rstep table rrep]. pose proof (tst_spec i) as Ri.
        pose proof (state_res A V W enc view L D (trep i) (tst i) H Ri) as RS.
        destruct (ostep D (tst i) a) as [s'|v s'|] eqn:E; cbn [tr].
        + assert (Ra : run D (oinit D) (trep i ++ [a]) = ([], SRun s')).
          { rewrite (ILResidual.run_after A V D _ _ _ _ Ri). cbn. rewrite E. reflexivity. }
          split; [apply idx0_bound; exists (trep i ++ [a]), []; exact Ra|split].
          * intros v Hr. apply RS in Hr. cbn in Hr. rewrite E in Hr. discriminate Hr.
          * intros z v. rewrite RS. pose proof (tst_spec (idx0 s')) as Rj.
            rewrite (state_res A V W enc view L D _ _ H Rj), (tst_hit _ _ Ra). cbn. rewrite E. tauto.
        + split; [reflexivity|]. apply RS. cbn. rewrite E. reflexivity.
        + intros z v Hr. apply RS in Hr. cbn in Hr. rewrite E in Hr. discriminate Hr.
    Qed.
  End ToTable.
End Compute.

Section Char.
  Variables (A V W : Type) (enc : W -> list A) (view : W -> V) (L : W -> Prop).

  Notation odc := (odec A V).
  Notation OR := (OnlineRealizes A V W enc view).

  (** ** IL54: finite-state realizability is having a residual table,
      over a finite alphabet *)

  Theorem finite_state_iff (alph : list A) : FinAlph alph ->
    (exists D : odc, OR D L /\ FiniteState A V D) <->
    NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L /\ exists t, RtabOk A V W enc view L t.
  Proof.
    intros Ha. split.
    - intros (D & H & N & idx & Hb & Hi).
      destruct (proj1 (online_char A V W enc view L) (ex_intro _ D H)) as (H1 & H2 & H3 & _).
      repeat split; auto. exists (table A V alph D N idx).
      exact (table_ok A V W enc view L alph Ha D N idx H Hb Hi).
    - intros (H1 & H2 & H3 & t & Ht). exists (rdec A V t).
      split; [exact (rt_realizes A V W enc view L t Ht H1 H2 H3)|exact (rt_finite A V W enc view L t Ht)].
  Qed.

  (** ** IL57: prompt rejection *)

  (** [p] can still be completed to a codeword (possibly [p] itself). *)
  Definition Extendable (p : list A) : Prop := exists w z, L w /\ enc w = p ++ z.

  (** [x] is a sequence of codewords followed by a prefix of a codeword. *)
  Definition Viable (x : list A) : Prop :=
    exists ws q, Forall L ws /\ x = encs enc ws ++ q /\ (q = [] \/ Extendable q).

  (** The decoder is running exactly on viable inputs: it rejects as soon
      as the input stops being viable. *)
  Definition PromptRealizes (D : odc) : Prop :=
    OR D L /\ forall x, (exists o s, run D (oinit D) x = (o, SRun s)) <-> Viable x.

  Lemma commit_first (D : odc) w rest : OR D L -> L w ->
    exists o, fst (run D (oinit D) (enc w ++ rest)) = view w :: o.
  Proof.
    intros (Hc & _) Hw. rewrite run_app, (Hc w Hw). cbn. destruct (run D (oinit D) rest) as [o st].
    exists o. reflexivity.
  Qed.

  (** ** IL58: prompt rejection decides extendability of non-empty
      prefixes *)

  Theorem prompt_ext_dec (D : odc) : PromptRealizes D ->
    exists f : list A -> bool, forall p, p <> [] -> (Extendable p <-> f p = true).
  Proof.
    intros (H & Hp).
    pose proof (online_exact_table A V W enc view D L H) as T.
    exists (fun p => match tbl_of A V D p with
                     | Some _ => true
                     | None => match run D (oinit D) p with ([], SRun _) => true | _ => false end
                     end).
    intros p Hne. split.
    - intros (w & z & Hw & E). destruct (tbl_of A V D p) as [v|] eqn:Tp; [reflexivity|].
      destruct z as [|c z].
      + rewrite app_nil_r in E. assert (Tw : tbl_of A V D p = Some (view w)) by (apply T; exists w; auto).
        congruence.
      + destruct (running_of_ext A V W enc view L D p H) as (s & R).
        { exists (c :: z), (view w). split; [discriminate|exists w; auto]. }
        rewrite R. reflexivity.
    - destruct (tbl_of A V D p) as [v|] eqn:Tp.
      + intros _. apply T in Tp as (w & Hw & E & _). exists w, []. rewrite app_nil_r. auto.
      + destruct (run D (oinit D) p) as [[|v o] [s|]] eqn:R; try discriminate. intros _.
        destruct (proj1 (Hp p) (ex_intro _ [] (ex_intro _ s R))) as (ws & q & F & E & Hq).
        destruct ws as [|w ws].
        * cbn in E. subst q. destruct Hq as [Hq|Hq]; [contradiction|exact Hq].
        * exfalso. destruct (commit_first D w (encs enc ws ++ q) H (Forall_inv F)) as (o & Ho).
          change (encs enc (w :: ws)) with (enc w ++ encs enc ws) in E. rewrite <- app_assoc in E.
          rewrite <- E, R in Ho. discriminate Ho.
  Qed.

  (** ** IL59: prompt realizability *)

  Lemma pf_cmp w1 w2 r1 r2 : PrefixFree enc L -> L w1 -> L w2 -> enc w1 ++ r1 = enc w2 ++ r2 ->
    enc w1 = enc w2 /\ r1 = r2.
  Proof.
    intros PF H1 H2 E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
    - pose proof (PF w2 w1 l H2 H1 (eq_sym E1)) as ->. rewrite app_nil_r in E1. cbn in E2. split; [exact E1|exact (eq_sym E2)].
    - pose proof (PF w1 w2 l H1 H2 (eq_sym E1)) as ->. rewrite app_nil_r in E1. cbn in E2. split; [exact (eq_sym E1)|exact E2].
  Qed.

  Section Prompt.
    Variables (tbl : list A -> option V) (f : list A -> bool).
    Hypotheses (NE : NonEmpty enc L) (PF : PrefixFree enc L) (Coh : Coherent enc view L).
    Hypothesis Ht : ExactTable A V W enc view L tbl.
    Hypothesis Hf : forall p, p <> [] -> (Extendable p <-> f p = true).

    Definition pext (p : list A) : bool := match p with [] => true | _ => f p end.
    Definition pdec : odc := odec_of tbl pext.

    Lemma pext_ne p : p <> [] -> pext p = f p.
    Proof. destruct p; [congruence|reflexivity]. Qed.

    Lemma snoc_ne (b : list A) a : b ++ [a] <> [].
    Proof. destruct b; discriminate. Qed.

    Lemma pdec_or : OR pdec L.
    Proof.
      apply odec_realizes; auto. intros w p q Hw E Hq. destruct p as [|c p]; [reflexivity|].
      apply Hf; [discriminate|]. exists w, q. auto.
    Qed.

    Definition PInv (b : list A) : Prop := b = [] \/ exists w z, L w /\ enc w = b ++ z /\ z <> [].

    Lemma pdec_run : forall x b, PInv b -> ((exists o s, run pdec b x = (o, SRun s)) <-> Viable (b ++ x)).
    Proof.
      induction x as [|a x IH]; intros b Ib.
      - rewrite app_nil_r. split; [intros _|intros _; exists [], b; reflexivity].
        exists [], b. split; [constructor|split; [reflexivity|]].
        destruct Ib as [->|(w & z & Hw & E & _)]; [left; reflexivity|right; exists w, z; auto].
      - cbn [run pdec odec_of ostep]. destruct (tbl (b ++ [a])) as [v|] eqn:T.
        + apply Ht in T as (w0 & H0 & E0 & _).
          destruct (run pdec [] x) as [o st] eqn:R.
          pose proof (IH [] (or_introl eq_refl)) as IH0. cbn [app] in IH0.
          rewrite R in IH0.
          assert (Hs : (exists o' s, (v :: o, st) = (o', SRun s)) <-> exists o' s, (o, st) = (o', SRun s)).
          { split; intros (o' & s & E); injection E as _ ->; [exists o, s|exists (v :: o), s]; reflexivity. }
          apply (iff_trans Hs), (iff_trans IH0). split.
          * intros (ws & q & F & E & Hq). exists (w0 :: ws), q. split; [constructor; assumption|split; [|exact Hq]].
            change (encs enc (w0 :: ws)) with (enc w0 ++ encs enc ws). rewrite E0, E, <- !app_assoc. reflexivity.
          * intros (ws & q & F & E & Hq). destruct ws as [|w1 ws].
            -- cbn in E. subst q. destruct Hq as [Hq|(w2 & z & H2 & E2)]; [exfalso; destruct b; discriminate Hq|].
               rewrite <- app_assoc in E2. cbn in E2.
               assert (E3 : enc w0 ++ (x ++ z) = enc w2 ++ []) by (rewrite E0, app_nil_r, E2, <- app_assoc; reflexivity).
               destruct (pf_cmp _ _ _ _ PF H0 H2 E3) as [_ E4]. apply app_eq_nil in E4 as [-> _].
               exists [], []. split; [constructor|split; [reflexivity|left; reflexivity]].
            -- change (encs enc (w1 :: ws)) with (enc w1 ++ encs enc ws) in E.
               assert (E3 : enc w1 ++ (encs enc ws ++ q) = enc w0 ++ x) by (rewrite E0, app_assoc, <- E, <- app_assoc; reflexivity).
               destruct (pf_cmp _ _ _ _ PF (Forall_inv F) H0 E3) as [_ E4].
               exists ws, q. split; [exact (Forall_inv_tail F)|split; [exact (eq_sym E4)|exact Hq]].
        + rewrite (pext_ne _ (snoc_ne b a)). destruct (f (b ++ [a])) eqn:X.
          * assert (Ib' : PInv (b ++ [a])).
            { right. apply (Hf _ (snoc_ne b a)) in X as (w & z & Hw & E). exists w, z. split; [exact Hw|split; [exact E|]].
              intros ->. rewrite app_nil_r in E. assert (Tw : tbl (b ++ [a]) = Some (view w)) by (apply Ht; exists w; auto).
              congruence. }
            rewrite (IH _ Ib'), <- app_assoc. reflexivity.
          * split; [intros (o & s & E); discriminate E|]. intros (ws & q & F & E & Hq). exfalso.
            assert (Nx : ~ Extendable (b ++ [a])) by (intros Hx; apply (Hf _ (snoc_ne b a)) in Hx; congruence).
            destruct ws as [|w1 ws].
            -- cbn in E. subst q. destruct Hq as [Hq|(w2 & z & H2 & E2)]; [destruct b; discriminate Hq|].
               apply Nx. exists w2, (x ++ z). split; [exact H2|]. rewrite E2, <- !app_assoc. reflexivity.
            -- change (encs enc (w1 :: ws)) with (enc w1 ++ encs enc ws) in E.
               assert (E' : (b ++ [a]) ++ x = enc w1 ++ (encs enc ws ++ q)) by (rewrite <- !app_assoc in E |- *; exact E).
               apply app_eq_app in E' as (l & [[E1 E2]|[E1 E2]]).
               ++ (* the codeword is a prefix of [b ++ [a]] *)
                  destruct l as [|c l] using rev_ind.
                  ** rewrite app_nil_r in E1. assert (Tw : tbl (b ++ [a]) = Some (view w1)) by (apply Ht; exists w1; split; [exact (Forall_inv F)|auto]).
                     congruence.
                  ** clear IHl. rewrite app_assoc in E1. apply app_inj_tail in E1 as [E1 _].
                     destruct Ib as [->|(w & z & Hw & Ew & Hz)].
                     --- symmetry in E1. apply app_eq_nil in E1 as [E1 _]. exact (NE w1 (Forall_inv F) E1).
                     --- rewrite E1, <- app_assoc in Ew.
                         pose proof (PF w1 w (l ++ z) (Forall_inv F) Hw (eq_sym Ew)) as E5.
                         apply app_eq_nil in E5 as [_ ->]. apply Hz. reflexivity.
               ++ apply Nx. exists w1, l. split; [exact (Forall_inv F)|exact E1].
    Qed.

    Theorem pdec_prompt : PromptRealizes pdec.
    Proof.
      split; [exact pdec_or|]. intros x. exact (pdec_run x [] (or_introl eq_refl)).
    Qed.
  End Prompt.

  Theorem prompt_char :
    (exists D, PromptRealizes D) <->
    (exists D, OR D L) /\ exists f : list A -> bool, forall p, p <> [] -> (Extendable p <-> f p = true).
  Proof.
    split.
    - intros (D & HD). split; [exists D; exact (proj1 HD)|exact (prompt_ext_dec D HD)].
    - intros (HO & f & Hf).
      destruct (proj1 (online_char A V W enc view L) HO) as (NE & PF & Coh & tbl & Ht).
      exists (pdec tbl f). exact (pdec_prompt tbl f NE PF Coh Ht Hf).
  Qed.
End Char.

(** ** IL55: offline realizability is closed under sublanguages *)

Theorem offline_downward {A V W} (enc : W -> list A) (view : W -> V) (L L' : W -> Prop) D :
  (forall w, L' w -> L w) -> Realizes enc view D L -> Realizes enc view D L'.
Proof. intros S (H0 & H). split; [exact H0|intros w Hw; apply H, S, Hw]. Qed.

(** ** IL56: offline versus online *)

Definition Decidable (P : nat -> Prop) : Prop := exists f : nat -> bool, forall n, P n <-> f n = true.

(** [L_P = {0^n 1 | P n}], constant observation: [enc2], [view2] of
    [ILFinite], with [P] as the language. *)
Theorem lp_offline (P : nat -> Prop) : exists D, Realizes enc2 view2 D P.
Proof.
  exists (offline_of nat unit d2). apply (offline_downward enc2 view2 L2 P); [intros; exact I|].
  exact (online_offline nat unit nat enc2 view2 d2 L2 (proj1 l2_finite)).
Qed.

Lemma enc2_inj m n : enc2 m = enc2 n -> m = n.
Proof.
  unfold enc2. intros E. apply app_inj_tail in E as [E _]. apply (f_equal (@length nat)) in E.
  rewrite !repeat_length in E. exact E.
Qed.

Theorem lp_online (P : nat -> Prop) : (exists D, OnlineRealizes nat unit nat enc2 view2 D P) <-> Decidable P.
Proof.
  split.
  - intros HO. destruct (proj1 (online_char nat unit nat enc2 view2 P) HO) as (_ & _ & _ & tbl & Ht).
    exists (fun n => match tbl (enc2 n) with Some _ => true | None => false end). intros n. split.
    + intros Hn. rewrite (proj2 (Ht (enc2 n) tt) (ex_intro _ n (conj Hn (conj eq_refl eq_refl)))). reflexivity.
    + destruct (tbl (enc2 n)) as [v|] eqn:T; [|discriminate]. intros _.
      apply Ht in T as (w & Hw & E & _). rewrite <- (enc2_inj _ _ E). exact Hw.
  - intros (f & Hf). apply (proj2 (online_char nat unit nat enc2 view2 P)).
    destruct l3_code as (NE & PF & _).
    split; [intros w _; exact (NE w I)|split; [intros w1 w2 s _ _; exact (PF w1 w2 s I I)|split]].
    + intros w1 w2 _ _ _. reflexivity.
    + exists (fun x => let '(k, r) := split0 x in
                       if list_eq_dec Nat.eq_dec r [1] then if f k then Some tt else None else None).
      intros x v. split.
      * destruct (split0 x) as [k r] eqn:S. pose proof (split0_spec x) as Sx. rewrite S in Sx. cbn in Sx.
        destruct (list_eq_dec Nat.eq_dec r [1]) as [->|]; [|discriminate].
        destruct (f k) eqn:Fk; [|discriminate]. intros Ev. exists k.
        split; [apply Hf, Fk|split; [unfold enc2; rewrite Sx; reflexivity|destruct v; reflexivity]].
      * intros (n & Hn & <- & <-). unfold enc2. rewrite split0_app by discriminate.
        destruct (list_eq_dec Nat.eq_dec _ _) as [_|Ne]; [|exfalso; apply Ne; reflexivity].
        rewrite (proj1 (Hf n) Hn). reflexivity.
Qed.

Theorem lp_separation (P : nat -> Prop) : ~ Decidable P ->
  (exists D, Realizes enc2 view2 D P) /\ ~ exists D, OnlineRealizes nat unit nat enc2 view2 D P.
Proof. intros Hn. split; [apply lp_offline|intros HO; apply Hn, lp_online, HO]. Qed.

(** An unconditional separation inside this family is exactly an
    undecidable predicate. *)
Theorem separation_iff :
  (exists P : nat -> Prop, (exists D, Realizes enc2 view2 D P) /\ ~ exists D, OnlineRealizes nat unit nat enc2 view2 D P) <->
  exists P : nat -> Prop, ~ Decidable P.
Proof.
  split.
  - intros (P & _ & Hn). exists P. intros Hd. apply Hn, lp_online, Hd.
  - intros (P & Hn). exists P. exact (lp_separation P Hn).
Qed.

(** ** Online versus prompt: [L_Q = {0^n 1 0^m 1 | Q n m}] *)

Definition encq (w : nat * nat) : list nat := repeat 0 (fst w) ++ 1 :: repeat 0 (snd w) ++ [1].
Definition viewq (_ : nat * nat) : unit := tt.
Definition LQ (Q : nat -> nat -> bool) (w : nat * nat) : Prop := Q (fst w) (snd w) = true.

Definition tblq (Q : nat -> nat -> bool) (x : list nat) : option unit :=
  let '(n, r) := split0 x in
  match r with
  | 1 :: r' => let '(m, r'') := split0 r' in
               if list_eq_dec Nat.eq_dec r'' [1] then if Q n m then Some tt else None else None
  | _ => None
  end.

Lemma lq_code Q : NonEmpty encq (LQ Q) /\ PrefixFree encq (LQ Q) /\ Coherent encq viewq (LQ Q) /\
  ExactTable nat unit (nat * nat) encq viewq (LQ Q) (tblq Q).
Proof.
  split; [|split; [|split]].
  - intros [n m] _ E. unfold encq in E. destruct n; discriminate.
  - intros [n m] [n' m'] s _ _ E. unfold encq in E. cbn in E. rewrite <- !app_assoc in E. cbn in E.
    destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ E) as [_ E'].
    rewrite <- app_assoc in E'. cbn in E'.
    destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ E') as [_ E'']. exact E''.
  - intros w1 w2 _ _ _. reflexivity.
  - intros x v. split.
    + unfold tblq. destruct (split0 x) as [n r] eqn:S. pose proof (split0_spec x) as Sx. rewrite S in Sx. cbn in Sx.
      destruct r as [|[|[|c]] r']; try discriminate.
      destruct (split0 r') as [m r''] eqn:S'. pose proof (split0_spec r') as Sr. rewrite S' in Sr. cbn in Sr.
      destruct (list_eq_dec Nat.eq_dec r'' [1]) as [->|]; [|discriminate].
      destruct (Q n m) eqn:Qnm; [|discriminate]. intros Ev. exists (n, m).
      split; [exact Qnm|split; [unfold encq; cbn; rewrite Sx, Sr; reflexivity|destruct v; reflexivity]].
    + intros ([n m] & Hw & <- & <-). unfold tblq, encq. cbn [fst snd]. rewrite split0_app by discriminate.
      rewrite split0_app by discriminate.
      destruct (list_eq_dec Nat.eq_dec _ _) as [_|Ne]; [|exfalso; apply Ne; reflexivity].
      unfold LQ in Hw. cbn in Hw. rewrite Hw. reflexivity.
Qed.

Theorem lq_online Q : exists D, OnlineRealizes nat unit (nat * nat) encq viewq D (LQ Q).
Proof.
  destruct (lq_code Q) as (H1 & H2 & H3 & H4).
  apply (proj2 (online_char nat unit (nat * nat) encq viewq (LQ Q))). repeat split; auto. exists (tblq Q). exact H4.
Qed.

Lemma lq_ext Q n : Extendable nat (nat * nat) encq (LQ Q) (repeat 0 n ++ [1]) <-> exists m, Q n m = true.
Proof.
  split.
  - intros ([n' m] & z & Hw & E). unfold encq in E. cbn in E. rewrite <- app_assoc in E. cbn in E.
    destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ E) as [-> _]. exists m. exact Hw.
  - intros (m & Hm). exists (n, m), (repeat 0 m ++ [1]). split; [exact Hm|].
    unfold encq. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Theorem lq_prompt_dec Q :
  (exists D, PromptRealizes nat unit (nat * nat) encq viewq (LQ Q) D) -> Decidable (fun n => exists m, Q n m = true).
Proof.
  intros (D & HD). destruct (prompt_ext_dec nat unit (nat * nat) encq viewq (LQ Q) D HD) as (f & Hf).
  exists (fun n => f (repeat 0 n ++ [1])). intros n. rewrite <- lq_ext.
  apply Hf. destruct n; discriminate.
Qed.

Theorem lq_separation Q : ~ Decidable (fun n => exists m, Q n m = true) ->
  (exists D, OnlineRealizes nat unit (nat * nat) encq viewq D (LQ Q)) /\
  ~ exists D, PromptRealizes nat unit (nat * nat) encq viewq (LQ Q) D.
Proof. intros Hn. split; [apply lq_online|intros HP; apply Hn, lq_prompt_dec, HP]. Qed.

(** ** IL60: the IL-III realizability hierarchy *)

Theorem realizability_hierarchy :
  (* prompt => online => offline *)
  (forall A V W (enc : W -> list A) (view : W -> V) L (D : odec A V),
     PromptRealizes A V W enc view L D -> OnlineRealizes A V W enc view D L) /\
  (forall A V W (enc : W -> list A) (view : W -> V) L (D : odec A V),
     OnlineRealizes A V W enc view D L -> Realizes enc view (offline_of A V D) L) /\
  (* online: code conditions and an exact table *)
  (forall A V W (enc : W -> list A) (view : W -> V) L,
     (exists D, OnlineRealizes A V W enc view D L) <->
     NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L /\ exists tbl, ExactTable A V W enc view L tbl) /\
  (* finite-state, over a finite alphabet: code conditions and a residual table *)
  (forall A V W (enc : W -> list A) (view : W -> V) L (alph : list A), FinAlph alph ->
     (exists D, OnlineRealizes A V W enc view D L /\ FiniteState A V D) <->
     NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L /\ exists t, RtabOk A V W enc view L t) /\
  (* prompt: online and decidable extendability of non-empty prefixes *)
  (forall A V W (enc : W -> list A) (view : W -> V) L,
     (exists D, PromptRealizes A V W enc view L D) <->
     (exists D, OnlineRealizes A V W enc view D L) /\
     exists f : list A -> bool, forall p, p <> [] -> (Extendable A W enc L p <-> f p = true)) /\
  (* strictness *)
  ((exists P : nat -> Prop, (exists D, Realizes enc2 view2 D P) /\ ~ exists D, OnlineRealizes nat unit nat enc2 view2 D P) <->
   exists P : nat -> Prop, ~ Decidable P) /\
  (forall Q, ~ Decidable (fun n => exists m, Q n m = true) ->
     (exists D, OnlineRealizes nat unit (nat * nat) encq viewq D (LQ Q)) /\
     ~ exists D, PromptRealizes nat unit (nat * nat) encq viewq (LQ Q) D) /\
  ((exists D, OnlineRealizes nat unit nat enc1 view1 D L1) /\
   forall D, OnlineRealizes nat unit nat enc1 view1 D L1 -> ~ FiniteState nat unit D) /\
  ((forall ws : list nat, exists n, L2 n /\ ~ In n ws) /\
   OnlineRealizes nat unit nat enc2 view2 d2 L2 /\ FiniteState nat unit d2).
Proof.
  split; [intros A V W enc view L D H; exact (proj1 H)|].
  split; [intros A V W enc view L D H; exact (online_offline A V W enc view D L H)|].
  split; [exact online_char|].
  split; [intros A V W enc view L alph Ha; exact (finite_state_iff A V W enc view L alph Ha)|].
  split; [exact prompt_char|].
  split; [exact separation_iff|].
  split; [exact lq_separation|].
  split; [split; [exact l1_online|exact l1_not_finite]|].
  split; [exact l2_infinite|exact l2_finite].
Qed.
