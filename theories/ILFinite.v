(** * General online characterization and finite resources (IL31–IL40)

    Abstract, as [ILCode] and [ILOnline]; nothing about HTTP.

    - IL31: an online decoder realizing [L] yields an exact table
      ([tbl_of], [online_exact_table]): [tbl_of D x] is the observation
      committed first, if that commitment happens exactly at the last
      symbol of [x].  The proof uses the soundness clause of
      [OnlineRealizes] on every input, which the offline [Realizes] of
      IL-II does not have.
    - IL32: for every language, online realizable iff non-empty,
      prefix-free, coherent and some exact table exists
      ([online_char]).
    - IL33: reachable states ([Reach]); [FiniteState]: the reachable
      states embed injectively into [{0, ..., N-1}].
    - IL34: the buffer of [fin_odec] is always empty or a non-empty
      proper prefix of a codeword ([fin_reach_inv]); no code property is
      needed for this.
    - IL35: its length is at most [M - 1], [M] the longest codeword
      ([fin_buffer_bound]); before a step it can reach [M]
      ([fin_step_bound]).
    - IL36: the reachable states lie in [[] :: P], [P] the non-empty
      proper prefixes of codewords without repetition, so there are at
      most [1 + |P|] of them ([fin_state_bound], [fin_finite_state]).
    - IL37: [fsd], a decoder whose state type is [Fin.t (1 + |P|)],
      simulates [fin_odec] ([fsd_sim]) and realizes every finite
      non-empty coherent prefix code ([fsd_realizes]); its carrier is
      enumerated by [fin_all].
    - IL38: [fin_odec] rejects at a step exactly when no codeword starts
      with the pending symbols ([fin_prompt_reject]).
    - IL39: separations, with alphabet [nat]:
      * recognition: [{0^n 1^n 2 | n >= 1}] with a constant observation
        is a non-empty coherent prefix code with an exact table, so it is
        online realizable, but no finite-state decoder realizes it
        ([l1_online], [l1_not_finite]);
      * framing versus observation: [{0^n 1}] ([l2_infinite]) with a constant
        observation has a one-state decoder ([l2_finite]), but the same
        codewords observed as [n] have none with finitely many states
        ([l3_online], [l3_not_finite]): the boundaries are finite-state,
        the observations are not.
    - IL40: summary in [finite_resource_char]. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Fin.
From FvHttp Require Import ILCode ILOnline.
Import ListNotations.

Arguments RNeed {V S}.
Arguments RCommit {V S}.
Arguments RReject {V S}.
Arguments SRun {S}.
Arguments SRej {S}.
Arguments mkOdec {A V}.
Arguments ost {A V}.
Arguments oinit {A V}.
Arguments ostep {A V}.
Arguments run {A V}.
Arguments first_commit {A V}.
Arguments odec_of {A V}.

(** ** Pigeonhole on [nat] *)

Lemma bsearch (P : nat -> bool) N : (exists i, i <= N /\ P i = true) \/ (forall i, i <= N -> P i = false).
Proof.
  induction N as [|N IH].
  - destruct (P 0) eqn:E; [left; exists 0; auto|right; intros i Hi; replace i with 0 by lia; exact E].
  - destruct IH as [(i & Hi & E)|H]; [left; exists i; split; [lia|exact E]|].
    destruct (P (S N)) eqn:E; [left; exists (S N); auto|right].
    intros i Hi. destruct (Nat.eq_dec i (S N)) as [->|Ne]; [exact E|apply H; lia].
Qed.

Lemma php N : forall g : nat -> nat, (forall n, n <= N -> g n < N) -> exists i j, i < j <= N /\ g i = g j.
Proof.
  induction N as [|N IH]; intros g Hg; [specialize (Hg 0 (le_n 0)); lia|].
  set (c := g (S N)).
  destruct (bsearch (fun i => Nat.eqb (g i) c) N) as [(i & Hi & E)|H].
  - apply Nat.eqb_eq in E. exists i, (S N). split; [lia|exact E].
  - set (g' := fun n => if g n <? c then g n else g n - 1).
    assert (Hc : c < S N) by (apply Hg; lia).
    assert (Hg' : forall n, n <= N -> g' n < N).
    { intros n Hn. specialize (H n Hn). apply Nat.eqb_neq in H. specialize (Hg n ltac:(lia)).
      unfold g'. destruct (Nat.ltb_spec (g n) c); lia. }
    destruct (IH g' Hg') as (i & j & Hij & E). exists i, j. split; [lia|].
    pose proof (H i ltac:(lia)) as Hi. pose proof (H j ltac:(lia)) as Hj.
    apply Nat.eqb_neq in Hi, Hj. unfold g' in E.
    destruct (Nat.ltb_spec (g i) c), (Nat.ltb_spec (g j) c); lia.
Qed.

Section Finite.
  Variables (A V W : Type) (enc : W -> list A) (view : W -> V).

  Notation odc := (odec A V).
  Notation OR := (OnlineRealizes A V W enc view).
  Notation ET := (ExactTable A V W enc view).

  (** ** IL31: an online decoder gives an exact table *)

  (** The first commitment, if it happens exactly at the last symbol. *)
  Fixpoint fc_end (D : odc) (s : ost D) (x : list A) : option V :=
    match x with
    | [] => None
    | a :: x' =>
        match ostep D s a with
        | RNeed s' => fc_end D s' x'
        | RCommit v _ => match x' with [] => Some v | _ => None end
        | RReject => None
        end
    end.

  Definition tbl_of (D : odc) : list A -> option V := fc_end D (oinit D).

  Lemma fc_end_first (D : odc) : forall x s v, fc_end D s x = Some v <-> first_commit D s x = Some (v, []).
  Proof.
    induction x as [|a x IH]; intros s v; cbn; [split; discriminate|].
    destruct (ostep D s a) as [s'|v' s'|]; [apply IH| |split; discriminate].
    destruct x; split; intros E; try discriminate; injection E as <-; reflexivity.
  Qed.

  (** Where the first commitment happens. *)
  Lemma first_commit_split (D : odc) : forall x s v r, first_commit D s x = Some (v, r) ->
    exists p a s1 s2, x = p ++ a :: r /\ run D s p = ([], SRun s1) /\ ostep D s1 a = RCommit v s2.
  Proof.
    induction x as [|a x IH]; intros s v r E; cbn in E; [discriminate|].
    destruct (ostep D s a) as [s'|v' s'|] eqn:S; [|injection E as <- <-|discriminate].
    - destruct (IH s' v r E) as (p & b & s1 & s2 & -> & R & T).
      exists (a :: p), b, s1, s2. split; [reflexivity|]. split; [cbn; rewrite S; exact R|exact T].
    - exists [], a, s, s'. auto.
  Qed.

  Theorem online_exact_table D L : OR D L -> ET L (tbl_of D).
  Proof.
    intros H x v. pose proof H as (Hc & Hn & Hs). unfold tbl_of. rewrite fc_end_first. split.
    - intros E. destruct (first_commit_split D x (oinit D) v [] E) as (p & a & s1 & s2 & Ex & Rp & St).
      assert (Out : fst (run D (oinit D) x) = [v]).
      { rewrite Ex, run_app, Rp. cbn. rewrite St. cbn. reflexivity. }
      destruct (Hs x) as (ws & z & F & Ev & Ez). rewrite Out in Ev.
      destruct ws as [|w [|w' ws]]; try discriminate.
      pose proof (Forall_inv F) as Hw. exists w. split; [exact Hw|split; [|cbn in Ev; congruence]].
      change (encs enc [w]) with (enc w ++ []) in Ez. rewrite app_nil_r in Ez.
      destruct z as [|b z] using rev_ind; [rewrite app_nil_r in Ez; auto|clear IHz].
      exfalso. rewrite Ex, app_assoc in Ez. apply app_inj_tail in Ez as [Ez _].
      (* [enc w] is a prefix of [p], so something is committed inside [p] *)
      pose proof (output_monotone A V D (oinit D) (enc w) z) as (o & Mo).
      rewrite <- Ez, Rp, (Hc w Hw) in Mo. discriminate Mo.
    - intros (w & Hw & <- & <-). pose proof (online_offline A V W enc view D L H) as [_ Hp].
      specialize (Hp w Hw []). unfold offline_of in Hp. rewrite app_nil_r in Hp. exact Hp.
  Qed.

  (** ** IL32: general characterization *)

  Theorem online_char L :
    (exists D, OR D L) <->
    NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L /\ exists tbl, ET L tbl.
  Proof.
    split.
    - intros (D & H). destruct (online_code A V W enc view D L H) as (H1 & H2 & H3).
      split; [exact H1|split; [exact H2|split; [exact H3|]]]. exists (tbl_of D). apply online_exact_table, H.
    - intros (H1 & H2 & H3 & tbl & H4). exact (proj2 (online_table_char A V W enc view L) tbl H1 H2 H3 H4).
  Qed.

  (** ** IL33: reachable states, finite state *)

  Definition Reach (D : odc) (s : ost D) : Prop := exists x o, run D (oinit D) x = (o, SRun s).

  Definition FiniteState (D : odc) : Prop :=
    exists N (idx : ost D -> nat),
      (forall s, Reach D s -> idx s < N) /\
      (forall s1 s2, Reach D s1 -> Reach D s2 -> idx s1 = idx s2 -> s1 = s2).

  Lemma reach_init D : Reach D (oinit D).
  Proof. exists [], []. reflexivity. Qed.

  Lemma reach_run D s x o s' : Reach D s -> run D s x = (o, SRun s') -> Reach D s'.
  Proof.
    intros (x0 & o0 & R0) R. exists (x0 ++ x), (o0 ++ o). rewrite run_app, R0. cbn. rewrite R. reflexivity.
  Qed.

  (** ** IL34–IL38: the finite decoder *)

  Variable eqA : forall a b : A, {a = b} + {a <> b}.
  Variable ws : list W.

  Notation fin := (fin_odec A V W enc view eqA ws).
  Notation ftb := (ftbl A V W enc view eqA ws).
  Notation fxt := (fext A W enc eqA ws).

  Lemma ftbl_some w : In w ws -> ftb (enc w) <> None.
  Proof.
    unfold ILOnline.ftbl. induction ws as [|w0 ws0 IH]; intros I; [destruct I|]. cbn.
    destruct (cstrip A eqA (enc w0) (enc w)) as [[|b r]|] eqn:S; [discriminate| |];
      (destruct I as [<-|I]; [rewrite <- (app_nil_r (enc w0)) in S at 2; rewrite cstrip_app in S; discriminate|apply IH, I]).
  Qed.

  Lemma ftbl_sound x v : ftb x = Some v -> exists w, In w ws /\ enc w = x.
  Proof.
    unfold ILOnline.ftbl. induction ws as [|w0 ws0 IH]; intros E; [discriminate|]. cbn in E.
    destruct (cstrip A eqA (enc w0) x) as [[|b r]|] eqn:S.
    - apply (cstrip_some A eqA) in S. rewrite app_nil_r in S. exists w0. split; [left; reflexivity|auto].
    - destruct (IH E) as (w & I & Ew). exists w. split; [right; exact I|exact Ew].
    - destruct (IH E) as (w & I & Ew). exists w. split; [right; exact I|exact Ew].
  Qed.

  (** The step of [fin_odec], unfolded. *)
  Lemma fin_step buf a : ostep fin buf a =
    match ftb (buf ++ [a]) with
    | Some v => RCommit v []
    | None => if fxt (buf ++ [a]) then RNeed (buf ++ [a]) else RReject
    end.
  Proof. reflexivity. Qed.

  Definition Inv (buf : list A) : Prop :=
    buf = [] \/ (buf <> [] /\ exists w q, In w ws /\ enc w = buf ++ q /\ q <> []).

  Lemma fin_step_inv buf a b : ostep fin buf a = RNeed b -> b = buf ++ [a] /\ Inv b.
  Proof.
    rewrite fin_step. destruct (ftb (buf ++ [a])) as [v|] eqn:T; [discriminate|].
    destruct (fxt (buf ++ [a])) eqn:X; [|discriminate]. intros E. injection E as <-. split; [reflexivity|].
    right. split; [destruct buf; discriminate|].
    apply (fext_exact A W enc eqA ws) in X as (w & q & I & E).
    exists w, q. split; [exact I|split; [exact E|]]. intros ->. rewrite app_nil_r in E.
    apply (ftbl_some w I). rewrite E. exact T.
  Qed.

  Lemma fin_step_commit buf a v s : ostep fin buf a = RCommit v s -> s = [].
  Proof.
    rewrite fin_step. destruct (ftb (buf ++ [a])); [congruence|].
    destruct (fxt (buf ++ [a])); discriminate.
  Qed.

  Lemma fin_run_inv : forall x buf o s, Inv buf -> run fin buf x = (o, SRun s) -> Inv s.
  Proof.
    induction x as [|a x IH]; intros buf o s Hi R; cbn [run] in R; [injection R as _ <-; exact Hi|].
    destruct (ostep fin buf a) as [b|v b|] eqn:S.
    - exact (IH b o s (proj2 (fin_step_inv buf a b S)) R).
    - apply fin_step_commit in S. subst b. destruct (run fin [] x) as [o' st] eqn:R'.
      injection R as _ ->. exact (IH [] o' s (or_introl eq_refl) R').
    - discriminate.
  Qed.

  (** IL34 *)
  Theorem fin_reach_inv s : Reach fin s -> Inv s.
  Proof. intros (x & o & R). exact (fin_run_inv x [] o s (or_introl eq_refl) R). Qed.

  (** IL35 *)
  Definition M : nat := list_max (map (fun w => length (enc w)) ws).

  Lemma len_le_M w : In w ws -> length (enc w) <= M.
  Proof.
    intros I. unfold M. pose proof (proj1 (list_max_le (map (fun w => length (enc w)) ws) _) (le_n _)) as F.
    rewrite Forall_forall in F. apply F, (in_map (fun w => length (enc w))), I.
  Qed.

  Theorem fin_buffer_bound s : Reach fin s -> length s <= M - 1.
  Proof.
    intros R. destruct (fin_reach_inv s R) as [->|(_ & w & q & I & E & Hq)]; [cbn; lia|].
    pose proof (len_le_M w I) as L. rewrite E, length_app in L. destruct q; [congruence|cbn in L; lia].
  Qed.

  (** The buffer after appending a symbol, when the step does not reject,
      is at most [M]. *)
  Theorem fin_step_bound s a r : Reach fin s -> ostep fin s a = r -> r <> RReject -> length (s ++ [a]) <= M.
  Proof.
    intros R E Nr. rewrite fin_step in E.
    destruct (ftb (s ++ [a])) as [v|] eqn:T.
    - destruct (ftbl_sound _ _ T) as (w & I & Ew). rewrite <- Ew. apply len_le_M, I.
    - destruct (fxt (s ++ [a])) eqn:X; [|subst r; congruence].
      apply (fext_exact A W enc eqA ws) in X as (w & q & I & Ew).
      pose proof (len_le_M w I) as L. rewrite Ew, length_app in L. lia.
  Qed.

  (** IL36: the reachable states are among the non-empty proper prefixes. *)
  Definition pfx (c : list A) : list (list A) := map (fun k => firstn k c) (seq 1 (length c - 1)).
  Definition P : list (list A) := nodup (list_eq_dec eqA) (flat_map (fun w => pfx (enc w)) ws).
  Definition Sts : list (list A) := [] :: P.

  Lemma inv_in_sts b : Inv b -> In b Sts.
  Proof.
    intros [->|(Hb & w & q & I & E & Hq)]; [left; reflexivity|right].
    unfold P. apply nodup_In, in_flat_map. exists w. split; [exact I|].
    unfold pfx. apply in_map_iff. exists (length b). split.
    - rewrite E, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
    - apply in_seq. rewrite E, length_app. destruct b; [congruence|]. destruct q; [congruence|]. cbn. lia.
  Qed.

  Lemma sts_inv b : In b Sts -> Inv b.
  Proof.
    intros [<-|I]; [left; reflexivity|right].
    unfold P in I. apply nodup_In, in_flat_map in I as (w & Iw & Ib).
    unfold pfx in Ib. apply in_map_iff in Ib as (k & <- & Ik). apply in_seq in Ik.
    split.
    - intros E. apply (f_equal (@length A)) in E. rewrite length_firstn in E. cbn in E. lia.
    - exists w, (skipn k (enc w)). split; [exact Iw|]. split; [symmetry; apply firstn_skipn|].
      intros E. apply (f_equal (@length A)) in E. rewrite length_skipn in E. cbn in E. lia.
  Qed.

  Theorem fin_state_bound s : Reach fin s -> In s Sts.
  Proof. intros R. apply inv_in_sts, fin_reach_inv, R. Qed.

  Fixpoint idx_of (b : list A) (l : list (list A)) : option nat :=
    match l with
    | [] => None
    | c :: l' => if list_eq_dec eqA b c then Some 0 else option_map S (idx_of b l')
    end.

  Lemma idx_of_nth b : forall l j, idx_of b l = Some j -> nth j l [] = b /\ j < length l.
  Proof.
    induction l as [|c l IH]; intros j E; [discriminate|]. cbn in E.
    destruct (list_eq_dec eqA b c) as [->|]; [injection E as <-; cbn; split; [reflexivity|lia]|].
    destruct (idx_of b l) as [j'|] eqn:E'; [|discriminate]. injection E as <-.
    destruct (IH j' eq_refl). cbn. split; [assumption|lia].
  Qed.

  Lemma idx_of_in b : forall l, In b l -> exists j, idx_of b l = Some j.
  Proof.
    induction l as [|c l IH]; intros I; [destruct I|]. cbn.
    destruct (list_eq_dec eqA b c) as [->|Ne]; [eexists; reflexivity|].
    destruct I as [->|I]; [congruence|]. destruct (IH I) as (j & ->). eexists. reflexivity.
  Qed.

  (** The reachable states of [fin_odec] number at most [1 + |P|]. *)
  Theorem fin_finite_state : FiniteState fin.
  Proof.
    exists (length Sts), (fun b => match idx_of b Sts with Some j => j | None => 0 end). split.
    - intros s R. destruct (idx_of_in s Sts (fin_state_bound s R)) as (j & E). rewrite E.
      exact (proj2 (idx_of_nth s Sts j E)).
    - intros s1 s2 R1 R2. destruct (idx_of_in s1 Sts (fin_state_bound s1 R1)) as (j1 & E1).
      destruct (idx_of_in s2 Sts (fin_state_bound s2 R2)) as (j2 & E2). rewrite E1, E2. intros ->.
      rewrite <- (proj1 (idx_of_nth s1 Sts j2 E1)), <- (proj1 (idx_of_nth s2 Sts j2 E2)). reflexivity.
  Qed.

  Corollary fin_state_count : length Sts = 1 + length P.
  Proof. reflexivity. Qed.

  (** IL38: prompt rejection. *)
  Theorem fin_prompt_reject buf a :
    ostep fin buf a = RReject <-> ~ exists w q, In w ws /\ enc w = (buf ++ [a]) ++ q.
  Proof.
    rewrite fin_step. split.
    - intros E (w & q & I & Ew). destruct (ftb (buf ++ [a])) eqn:T; [discriminate|].
      destruct (fxt (buf ++ [a])) eqn:X; [discriminate|].
      assert (X' : fxt (buf ++ [a]) = true) by (apply (fext_exact A W enc eqA ws); exists w, q; auto). congruence.
    - intros N. destruct (ftb (buf ++ [a])) as [v|] eqn:T.
      + exfalso. destruct (ftbl_sound _ _ T) as (w & I & Ew). apply N. exists w, []. rewrite app_nil_r. auto.
      + destruct (fxt (buf ++ [a])) eqn:X; [|reflexivity].
        exfalso. apply (fext_exact A W enc eqA ws) in X. exact (N X).
  Qed.

  (** ** IL37: an explicit finite carrier *)

  Fixpoint fin_all (n : nat) : list (Fin.t n) :=
    match n with 0 => [] | S n' => Fin.F1 :: map Fin.FS (fin_all n') end.

  Lemma fin_all_in n (i : Fin.t n) : In i (fin_all n).
  Proof. induction i as [n|n i IH]; cbn; [left; reflexivity|right; apply in_map, IH]. Qed.

  Lemma of_nat_to p : forall n f, Fin.of_nat p n = inleft f -> proj1_sig (Fin.to_nat f) = p.
  Proof.
    induction p as [|p IH]; intros [|n] f E; cbn in E; try discriminate.
    - injection E as <-. reflexivity.
    - destruct (Fin.of_nat p n) as [f0|] eqn:E0; [|discriminate]. injection E as <-. cbn.
      specialize (IH n f0 E0). destruct (Fin.to_nat f0). cbn in *. congruence.
  Qed.

  Lemma of_nat_some p : forall n, p < n -> exists f, Fin.of_nat p n = inleft f.
  Proof.
    induction p as [|p IH]; intros [|n] H; try lia; cbn; [eexists; reflexivity|].
    destruct (IH n ltac:(lia)) as (f & ->). eexists. reflexivity.
  Qed.

  Definition n : nat := S (length P).

  Definition dec_st (f : Fin.t n) : list A := nth (proj1_sig (Fin.to_nat f)) Sts [].

  Definition enc_st (b : list A) : option (Fin.t n) :=
    match idx_of b Sts with
    | Some j => match Fin.of_nat j n with inleft f => Some f | inright _ => None end
    | None => None
    end.

  Lemma enc_st_dec b f : enc_st b = Some f -> dec_st f = b.
  Proof.
    unfold enc_st, dec_st. destruct (idx_of b Sts) as [j|] eqn:E; [|discriminate].
    destruct (Fin.of_nat j n) as [g|] eqn:G; [|discriminate]. intros H. injection H as <-.
    rewrite (of_nat_to j n g G). apply (idx_of_nth b Sts j E).
  Qed.

  Lemma enc_st_in b : In b Sts -> exists f, enc_st b = Some f.
  Proof.
    intros I. destruct (idx_of_in b Sts I) as (j & E). destruct (idx_of_nth b Sts j E) as [_ Hj].
    destruct (of_nat_some j n Hj) as (f & G). exists f. unfold enc_st. rewrite E, G. reflexivity.
  Qed.

  Lemma dec_st_in f : In (dec_st f) Sts.
  Proof. unfold dec_st. apply nth_In. destruct (Fin.to_nat f) as [i Hi]. cbn. exact Hi. Qed.

  Lemma dec_st_F1 : dec_st Fin.F1 = [].
  Proof. reflexivity. Qed.

  Definition fsd : odc :=
    mkOdec (Fin.t n) Fin.F1 (fun f a =>
      match ostep fin (dec_st f) a with
      | RNeed b => match enc_st b with Some g => RNeed g | None => RReject end
      | RCommit v _ => RCommit v Fin.F1
      | RReject => RReject
      end).

  Definition stR (s1 : status (Fin.t n)) (s2 : status (list A)) : Prop :=
    match s1, s2 with
    | SRun g, SRun b => dec_st g = b /\ (b = [] -> g = Fin.F1)
    | SRej, SRej => True
    | _, _ => False
    end.

  Theorem fsd_sim : forall x f, (dec_st f = [] -> f = Fin.F1) ->
    fst (run fsd f x) = fst (run fin (dec_st f) x) /\ stR (snd (run fsd f x)) (snd (run fin (dec_st f) x)).
  Proof.
    induction x as [|a x IH]; intros f Hf; [cbn; auto|].
    cbn [run]. change (ostep fsd f a) with
      (match ostep fin (dec_st f) a with
       | RNeed b => match enc_st b with Some g => RNeed g | None => RReject end
       | RCommit v _ => RCommit v Fin.F1
       | RReject => RReject
       end).
    destruct (ostep fin (dec_st f) a) as [b|v b|] eqn:S.
    - destruct (fin_step_inv _ _ _ S) as (Eb & Ib).
      destruct (enc_st_in b (inv_in_sts b Ib)) as (g & G). rewrite G.
      pose proof (enc_st_dec b g G) as Dg.
      assert (Hg : dec_st g = [] -> g = Fin.F1) by (intros E; exfalso; rewrite Dg, Eb in E; destruct (dec_st f); discriminate).
      rewrite <- Dg. exact (IH g Hg).
    - apply fin_step_commit in S. subst b.
      destruct (IH Fin.F1 (fun _ => eq_refl)) as [E1 E2]. rewrite dec_st_F1 in E1, E2.
      destruct (run fsd Fin.F1 x) as [o1 s1], (run fin [] x) as [o2 s2]. cbn in *. subst o2. auto.
    - cbn. auto.
  Qed.

  Theorem fsd_realizes :
    let L := fun w => In w ws in
    NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> OR fsd L.
  Proof.
    intros L H1 H2 H3. destruct (fin_odec_realizes A V W enc view eqA ws H1 H2 H3) as (Hc & Hn & Hs).
    pose proof (fun x => fsd_sim x Fin.F1 (fun _ => eq_refl)) as Sim.
    unfold OnlineRealizes. change (oinit fsd) with (@Fin.F1 (length P)).
    split; [|split].
    - intros w Hw. specialize (Hc w Hw). destruct (Sim (enc w)) as [E1 E2].
      rewrite dec_st_F1 in E1, E2. change (oinit fin) with (@nil A) in Hc. rewrite Hc in E1, E2.
      destruct (run fsd Fin.F1 (enc w)) as [o [g|]]; cbn in E1, E2; [|destruct E2].
      destruct E2 as [_ G]. rewrite E1, (G eq_refl). reflexivity.
    - intros w p q Hw E Hq. destruct (Sim p) as [E1 _]. rewrite E1, dec_st_F1. exact (Hn w p q Hw E Hq).
    - intros x. destruct (Hs x) as (ws' & z & F & Ev & Ex). destruct (Sim x) as [E1 _].
      exists ws', z. split; [exact F|split; [rewrite E1, dec_st_F1; exact Ev|exact Ex]].
  Qed.

  (** Every state of the carrier is listed, and there are [1 + |P|]. *)
  Theorem fsd_carrier : (forall f : ost fsd, In f (fin_all n)) /\ length (fin_all n) = 1 + length P.
  Proof.
    split; [intros f; apply fin_all_in|]. unfold n. generalize (length P) as k.
    induction k as [|k IH]; [reflexivity|]. cbn. rewrite length_map. cbn in IH. rewrite IH. reflexivity.
  Qed.

  Theorem fsd_finite_state : FiniteState fsd.
  Proof.
    exists n, (fun f => proj1_sig (Fin.to_nat f)). split.
    - intros f _. exact (proj2_sig (Fin.to_nat f)).
    - intros f g _ _ E. apply Fin.to_nat_inj, E.
  Qed.
End Finite.

(** ** IL39: separations *)

Section Witness.

  (** A finite-state decoder cannot tell apart the states reached after
      [0^i] and [0^j] for some [1 <= i < j <= N + 1]. *)
  Lemma pump_states {V} (D : odec nat V) N (idx : ost D -> nat) :
    (forall s, Reach nat V D s -> idx s < N) ->
    (forall s1 s2, Reach nat V D s1 -> Reach nat V D s2 -> idx s1 = idx s2 -> s1 = s2) ->
    (forall k, 1 <= k -> exists s, run D (oinit D) (repeat 0 k) = ([], SRun s)) ->
    exists i j s, 1 <= i < j /\ run D (oinit D) (repeat 0 i) = ([], SRun s) /\ run D (oinit D) (repeat 0 j) = ([], SRun s).
  Proof.
    intros Hb Hi Hk.
    set (st := fun k => match snd (run D (oinit D) (repeat 0 (S k))) with SRun s => idx s | SRej => 0 end).
    assert (G : forall k, k <= N -> st k < N).
    { intros k _. unfold st. destruct (Hk (S k) ltac:(lia)) as (s & R). rewrite R. cbn.
      apply Hb. exists (repeat 0 (S k)), []. exact R. }
    destruct (php N st G) as (i & j & Hij & E). unfold st in E.
    destruct (Hk (S i) ltac:(lia)) as (si & Ri). destruct (Hk (S j) ltac:(lia)) as (sj & Rj).
    rewrite Ri, Rj in E. cbn in E.
    assert (Es : si = sj) by (apply Hi; [exists (repeat 0 (S i)), []; exact Ri|exists (repeat 0 (S j)), []; exact Rj|exact E]).
    subst sj. exists (S i), (S j), si. split; [lia|auto].
  Qed.

  Lemma run_after {V} (D : odec nat V) s0 p t s : run D s0 p = ([], SRun s) -> run D s0 (p ++ t) = run D s t.
  Proof. intros H. rewrite run_app, H. cbn. destruct (run D s t). reflexivity. Qed.

  (** A proper prefix of a codeword leaves the decoder running, with
      nothing committed. *)
  Lemma prefix_running {V W} (enc : W -> list nat) (view : W -> V) (L : W -> Prop) (D : odec nat V) w p q :
    OnlineRealizes nat V W enc view D L -> L w -> enc w = p ++ q -> q <> [] ->
    exists s, run D (oinit D) p = ([], SRun s).
  Proof.
    intros (Hc & Hn & _) Hw E Hq. pose proof (Hn w p q Hw E Hq) as Hp.
    destruct (run D (oinit D) p) as [o [s|]] eqn:R; cbn in Hp; subst o; [exists s; reflexivity|].
    exfalso. pose proof (Hc w Hw) as Hf. rewrite E, run_app, R in Hf. discriminate Hf.
  Qed.

  Lemma rep_eq (a b : nat) : a <> b -> forall m i z z', repeat a m ++ b :: z = repeat a i ++ b :: z' -> m = i /\ z = z'.
  Proof.
    intros Hab. induction m as [|m IH]; intros [|i] z z' E; cbn in E.
    - injection E as ->. auto.
    - injection E as E _. congruence.
    - injection E as E _. congruence.
    - injection E as E. destruct (IH i z z' E) as [-> ->]. auto.
  Qed.

  Lemma repeat_snoc (a : nat) k x : repeat a k ++ a :: x = repeat a (S k) ++ x.
  Proof. induction k as [|k IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.

  (** Leading zeros. *)
  Fixpoint split0 (x : list nat) : nat * list nat :=
    match x with
    | 0 :: x' => let '(k, r) := split0 x' in (S k, r)
    | _ => (0, x)
    end.

  Lemma split0_spec x : x = repeat 0 (fst (split0 x)) ++ snd (split0 x).
  Proof.
    induction x as [|[|b] x IH]; [reflexivity| |reflexivity]. cbn.
    destruct (split0 x) as [k r]. cbn in *. f_equal. exact IH.
  Qed.

  Lemma split0_app k b r : b <> 0 -> split0 (repeat 0 k ++ b :: r) = (k, b :: r).
  Proof.
    intros Hb. induction k as [|k IH]; cbn; [destruct b; [congruence|reflexivity]|]. rewrite IH. reflexivity.
  Qed.

  (** *** Recognition: [{0^n 1^n 2 | n >= 1}] *)

  Definition enc1 (n : nat) : list nat := repeat 0 n ++ repeat 1 n ++ [2].
  Definition view1 (_ : nat) : unit := tt.
  Definition L1 (n : nat) : Prop := 1 <= n.

  Definition tbl1 (x : list nat) : option unit :=
    let '(k, r) := split0 x in
    if Nat.leb 1 k then if list_eq_dec Nat.eq_dec r (repeat 1 k ++ [2]) then Some tt else None else None.

  Lemma l1_code : NonEmpty enc1 L1 /\ PrefixFree enc1 L1 /\ Coherent enc1 view1 L1 /\ ExactTable nat unit nat enc1 view1 L1 tbl1.
  Proof.
    split; [|split; [|split]].
    - intros m _ E. apply (f_equal (@length nat)) in E. unfold enc1 in E.
      rewrite !length_app in E. cbn in E. lia.
    - intros m i s Hm Hi E. destruct m as [|m]; [unfold L1 in Hm; lia|]. destruct i as [|i]; [unfold L1 in Hi; lia|].
      unfold enc1 in E. cbn [repeat] in E. rewrite <- !app_assoc in E. cbn in E. injection E as E.
      destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ E) as [-> E'].
      destruct (rep_eq 1 2 ltac:(discriminate) _ _ _ _ E') as [_ E'']. exact E''.
    - intros w1 w2 _ _ _. reflexivity.
    - intros x v. split.
      + unfold tbl1. destruct (split0 x) as [k r] eqn:S.
        pose proof (split0_spec x) as Sx. rewrite S in Sx. cbn in Sx.
        destruct (Nat.leb_spec 1 k) as [Hk|]; [|discriminate].
        destruct (list_eq_dec Nat.eq_dec r (repeat 1 k ++ [2])) as [->|]; [|discriminate].
        intros _. exists k. split; [exact Hk|]. split; [unfold enc1; rewrite Sx; reflexivity|destruct v; reflexivity].
      + intros (n & Hn & <- & <-). unfold tbl1, enc1. destruct n as [|n]; [unfold L1 in Hn; lia|].
        change (repeat 1 (S n) ++ [2]) with (1 :: (repeat 1 n ++ [2])).
        rewrite split0_app by discriminate. cbn [Nat.leb].
        destruct (list_eq_dec Nat.eq_dec _ _) as [_|Ne]; [reflexivity|exfalso; apply Ne; reflexivity].
  Qed.

  Theorem l1_online : exists D, OnlineRealizes nat unit nat enc1 view1 D L1.
  Proof.
    destruct l1_code as (H1 & H2 & H3 & H4).
    apply (proj2 (online_char nat unit nat enc1 view1 L1)). repeat split; auto. exists tbl1. exact H4.
  Qed.

  Theorem l1_not_finite D : OnlineRealizes nat unit nat enc1 view1 D L1 -> ~ FiniteState nat unit D.
  Proof.
    intros H (N & idx & Hb & Hi). pose proof H as (Hc & _ & Hs).
    assert (Hk : forall k, 1 <= k -> exists s, run D (oinit D) (repeat 0 k) = ([], SRun s)).
    { intros k Hk. apply (prefix_running enc1 view1 L1 D k (repeat 0 k) (repeat 1 k ++ [2]) H Hk); [reflexivity|].
      destruct k; discriminate. }
    destruct (pump_states D N idx Hb Hi Hk) as (i & j & s & Hij & Ri & Rj).
    assert (Ci : run D s (repeat 1 i ++ [2]) = ([tt], SRun (oinit D))).
    { rewrite <- (run_after D (oinit D) (repeat 0 i) _ s Ri). exact (Hc i ltac:(unfold L1; lia)). }
    assert (Cj : fst (run D (oinit D) (repeat 0 j ++ repeat 1 i ++ [2])) = [tt]).
    { rewrite (run_after D (oinit D) (repeat 0 j) _ s Rj), Ci. reflexivity. }
    destruct (Hs (repeat 0 j ++ repeat 1 i ++ [2])) as (ws & z & F & Ev & Ex). rewrite Cj in Ev.
    destruct ws as [|w [|w' ws]]; try discriminate. pose proof (Forall_inv F) as Hw.
    change (encs enc1 [w]) with (enc1 w ++ []) in Ex. rewrite app_nil_r in Ex.
    unfold enc1, L1 in *. destruct w as [|w]; [lia|]. destruct i as [|i]; [lia|].
    change (repeat 1 (S i)) with (1 :: repeat 1 i) in Ex. change (repeat 1 (S w)) with (1 :: repeat 1 w) in Ex.
    rewrite <- !app_assoc in Ex. cbn in Ex.
    change (0 :: repeat 0 w ++ 1 :: repeat 1 w ++ 2 :: z) with (repeat 0 (S w) ++ 1 :: repeat 1 w ++ 2 :: z) in Ex.
    destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ Ex) as [Ej Ex'].
    destruct (rep_eq 1 2 ltac:(discriminate) _ _ _ _ Ex') as [Ei _]. lia.
  Qed.

  (** *** Framing versus observation: [{0^n 1}] *)

  Definition enc2 (n : nat) : list nat := repeat 0 n ++ [1].
  Definition L2 (_ : nat) : Prop := True.
  Definition view2 (_ : nat) : unit := tt.
  Definition view3 (n : nat) : nat := n.

  (** One state: read zeros, commit on [1], reject anything else. *)
  Definition d2 : odec nat unit :=
    mkOdec unit tt (fun _ a => match a with 0 => RNeed tt | 1 => RCommit tt tt | _ => RReject end).

  Lemma d2_zeros k t : run d2 tt (repeat 0 k ++ t) = run d2 tt t.
  Proof. induction k as [|k IH]; [reflexivity|]. exact IH. Qed.

  Lemma d2_sound : forall x k, exists ws z, Forall L2 ws /\ map view2 ws = fst (run d2 tt x) /\
    (ws = [] \/ repeat 0 k ++ x = encs enc2 ws ++ z).
  Proof.
    induction x as [|a x IH]; intros k; [exists [], []; cbn; auto|].
    destruct a as [|[|a]].
    - destruct (IH (S k)) as (ws & z & F & Ev & Ex). exists ws, z. split; [exact F|]. split; [exact Ev|].
      destruct Ex as [->|Ex]; [left; reflexivity|right]. rewrite repeat_snoc. exact Ex.
    - destruct (IH 0) as (ws & z & F & Ev & Ex). cbn [run ostep d2].
      destruct (run d2 tt x) as [o st] eqn:R. cbn in Ev |- *.
      destruct Ex as [->|Ex].
      + exists [k], x. split; [repeat constructor|]. split; [cbn in Ev |- *; rewrite <- Ev; reflexivity|].
        right. unfold encs, enc2. cbn. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
      + exists (k :: ws), z. split; [constructor; [exact I|exact F]|]. split; [cbn; f_equal; exact Ev|].
        right. cbn in Ex. rewrite Ex. change (encs enc2 (k :: ws)) with (enc2 k ++ encs enc2 ws). unfold enc2.
        rewrite <- !app_assoc. reflexivity.
    - exists [], []. cbn. auto.
  Qed.

  Lemma d2_quiet p : ~ In 1 p -> fst (run d2 tt p) = [].
  Proof.
    induction p as [|a p IH]; intros Hn; [reflexivity|]. destruct a as [|[|a]].
    - cbn [run ostep d2]. destruct (run d2 tt p) eqn:R. cbn in *. apply IH. intros H. apply Hn. right. exact H.
    - exfalso. apply Hn. left. reflexivity.
    - reflexivity.
  Qed.

  Theorem l2_finite : OnlineRealizes nat unit nat enc2 view2 d2 L2 /\ FiniteState nat unit d2.
  Proof.
    split; [split; [|split]|].
    - intros n _. cbn [oinit d2]. unfold enc2. rewrite d2_zeros. reflexivity.
    - intros n p q _ E Hq. cbn [oinit d2].
      destruct (exists_last Hq) as (q' & b & ->). unfold enc2 in E. rewrite app_assoc in E.
      apply app_inj_tail in E as [E _].
      apply d2_quiet. intros Hin. pose proof (repeat_spec n 0 1) as R. rewrite E in R.
      discriminate (R (in_or_app _ _ _ (or_introl Hin))).
    - intros x. destruct (d2_sound x 0) as (ws & z & F & Ev & [->|Ex]); [exists [], x; auto|exists ws, z; auto].
    - exists 1, (fun _ => 0). split; [intros; lia|]. intros [] [] _ _ _. reflexivity.
  Qed.

  (** Same codewords, but the observation is the whole length [n]. *)
  Definition tbl3 (x : list nat) : option nat :=
    let '(k, r) := split0 x in if list_eq_dec Nat.eq_dec r [1] then Some k else None.

  Lemma l3_code : NonEmpty enc2 L2 /\ PrefixFree enc2 L2 /\ Coherent enc2 view3 L2 /\ ExactTable nat nat nat enc2 view3 L2 tbl3.
  Proof.
    split; [|split; [|split]].
    - intros m _ E. apply (f_equal (@length nat)) in E. unfold enc2 in E. rewrite length_app in E. cbn in E. lia.
    - intros m i s _ _ E. unfold enc2 in E. rewrite <- app_assoc in E. cbn in E.
      destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ E) as [_ E']. exact E'.
    - intros m i _ _ E. unfold enc2 in E. apply app_inj_tail in E as [E _].
      apply (f_equal (@length nat)) in E. rewrite !repeat_length in E. exact E.
    - intros x v. split.
      + unfold tbl3. destruct (split0 x) as [k r] eqn:S.
        pose proof (split0_spec x) as Sx. rewrite S in Sx. cbn in Sx.
        destruct (list_eq_dec Nat.eq_dec r [1]) as [->|]; [|discriminate].
        intros Ev. exists k. split; [exact I|]. split; [unfold enc2; rewrite Sx; reflexivity|unfold view3; congruence].
      + intros (n & _ & <- & <-). unfold tbl3, enc2. rewrite split0_app by discriminate.
        destruct (list_eq_dec Nat.eq_dec _ _) as [_|Ne]; [reflexivity|exfalso; apply Ne; reflexivity].
  Qed.

  Theorem l3_online : exists D, OnlineRealizes nat nat nat enc2 view3 D L2.
  Proof.
    destruct l3_code as (H1 & H2 & H3 & H4).
    apply (proj2 (online_char nat nat nat enc2 view3 L2)). repeat split; auto. exists tbl3. exact H4.
  Qed.

  (** The framing is the same regular language as in [l2_finite]; the
      observation alone forces unboundedly many states. *)
  Theorem l3_not_finite D : OnlineRealizes nat nat nat enc2 view3 D L2 -> ~ FiniteState nat nat D.
  Proof.
    intros H (N & idx & Hb & Hi). pose proof H as (Hc & _ & _).
    assert (Hk : forall k, 1 <= k -> exists s, run D (oinit D) (repeat 0 k) = ([], SRun s)).
    { intros k _. apply (prefix_running enc2 view3 L2 D k (repeat 0 k) [1] H I); [reflexivity|discriminate]. }
    destruct (pump_states D N idx Hb Hi Hk) as (i & j & s & Hij & Ri & Rj).
    pose proof (Hc i I) as Ci. pose proof (Hc j I) as Cj. unfold enc2 in Ci, Cj.
    rewrite (run_after D (oinit D) (repeat 0 i) _ s Ri) in Ci.
    rewrite (run_after D (oinit D) (repeat 0 j) _ s Rj) in Cj.
    rewrite Ci in Cj. cbn in Cj. injection Cj as E. unfold view3 in E. lia.
  Qed.

End Witness.

(** [{0^n 1}] is an infinite language. *)
Lemma l2_infinite : forall ws : list nat, exists n, L2 n /\ ~ In n ws.
Proof.
  intros ws. exists (S (list_max ws)). split; [exact I|]. intros Hin.
  pose proof (proj1 (list_max_le ws (list_max ws)) (le_n _)) as F.
  rewrite Forall_forall in F. specialize (F _ Hin). lia.
Qed.

(** ** IL40: resource characterization *)

Theorem finite_resource_char :
  (* online realizability of an arbitrary language *)
  (forall A V W (enc : W -> list A) (view : W -> V) L,
      (exists D, OnlineRealizes A V W enc view D L) <->
      NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L /\ exists tbl, ExactTable A V W enc view L tbl) /\
  (* finite languages: an explicitly finite carrier, and a bounded buffer *)
  (forall A V W (enc : W -> list A) (view : W -> V) eqA ws,
      let L := fun w => In w ws in
      NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L ->
      OnlineRealizes A V W enc view (fsd A V W enc view eqA ws) L /\
      FiniteState A V (fsd A V W enc view eqA ws) /\
      (forall s, Reach A V (fin_odec A V W enc view eqA ws) s -> length s <= M A W enc ws - 1)) /\
  (* recognition: online but never finite-state *)
  ((exists D, OnlineRealizes nat unit nat enc1 view1 D L1) /\
   (forall D, OnlineRealizes nat unit nat enc1 view1 D L1 -> ~ FiniteState nat unit D)) /\
  (* framing: an infinite language with a finite-state decoder *)
  ((forall ws : list nat, exists n, L2 n /\ ~ In n ws) /\
   OnlineRealizes nat unit nat enc2 view2 d2 L2 /\ FiniteState nat unit d2) /\
  (* observation: the same framing, an unbounded observation *)
  ((exists D, OnlineRealizes nat nat nat enc2 view3 D L2) /\
   (forall D, OnlineRealizes nat nat nat enc2 view3 D L2 -> ~ FiniteState nat nat D)).
Proof.
  split; [exact online_char|]. split.
  { intros A V W enc view eqA ws L H1 H2 H3. split; [exact (fsd_realizes A V W enc view eqA ws H1 H2 H3)|].
    split; [exact (fsd_finite_state A V W enc view eqA ws)|]. exact (fin_buffer_bound A V W enc view eqA ws). }
  split; [split; [exact l1_online|exact l1_not_finite]|].
  split; [split; [exact l2_infinite|exact l2_finite]|].
  split; [exact l3_online|exact l3_not_finite].
Qed.
