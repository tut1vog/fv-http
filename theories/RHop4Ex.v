(** * SD-II-R-IV (R76–R95): controls of the per-instance candidate [RHop4]

    All on the fixed core observation [RHop4.cview].

    - F169 and R87–R91, the five rows of the review: 100 and 200 both
      relayed ([t_relay_100], Safe); the proxy asked for the 100 itself and
      omits it ([t_own_100], Safe); the two merged into one ([t_merge],
      Viol); the final response given to the next transaction ([t_next],
      Viol); the source record missing ([t_src_missing], Gap).  Two more:
      a 100 the proxy did not ask for, omitted ([t_omit_not_own], Viol),
      and the final response omitted once the proxy ended the transaction
      ([t_omit_final], Viol); before that it is a normal prefix ([t_pending],
      Safe).  F170: an incomplete relay record missing an entry is a gap
      ([t_partial_relay]); a merge or a mismatch it holds is a violation
      ([t_merge_partial], [t_next_partial]).
    - F166: dangling references ([t_dangle_conn], [t_dangle_req],
      [t_dangle_fo]) and one upstream request both the proxy's own and
      forwarded ([t_fo_fq]) are ill-formed.
    - R82–R86: a component that did not record its target choice gives a
      gap, not a safe verdict ([t_coarse]); different target choices are a
      violation (PH-13 and PH-54, [ph13_c], [ph54_c]), the same choice is
      safe ([n_target_c]).
    - R92–R95: local response, shared fetch and retry stay safe
      ([t_local4], [t_shared4], [t_retry4]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFUri RHccI RHop4.
From FvHttp Require RHccIEx RHop3.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition vq : cview := CV (Some (B "GET")) (Some (B "a/")) (Some [B "host"]) (Some 4).

Lemma fwdc_refl a : fwdc a a.
Proof. repeat split; intros x y E E'; rewrite E in E'; injection E' as <-; reflexivity. Qed.

Lemma vq_full : cfull vq.
Proof. repeat split; discriminate. Qed.

Ltac inn := cbn; repeat (first [left; reflexivity | right]).
Ltac inl2 := cbn in *; repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end; try subst;
  repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros; subst end;
  try (match goal with H : _ = _ |- _ => discriminate H end).
Ltac refa := split; [cbn; lia|intros ? ? ? N Ew; cbn in N; injection N as <- <-; cbn in Ew; injection Ew as <-; cbn; lia].
Ltac refk := intros ? Ew; cbn in Ew; injection Ew as <-; cbn; lia.
Ltac viewst := split; intros x X; cbn in X; repeat (destruct X as [X|X]; [subst x; exact vq_full|]); destruct X.
Ltac conn1 P := intros c ? ? N; destruct c as [|[|c]]; cbn in N; [injection N as <- <-; P|injection N as <- <-; P|destruct c; discriminate N]
  || (intros c ? ? N; destruct c as [|c]; cbn in N; [injection N as <- <-; P|destruct c; discriminate N]).

Lemma x_of (o : @iobs cview) : ObsWF o -> HCCI cok o -> XObsWF o [] /\ HCCIx cok o [].
Proof. intros W S. split; [split; [exact W|constructor]|apply hccix_nil; exact S]. Qed.

(** One request answered by one response; by 100 then 200; by 100 only so far. *)
Definition w1 : list (span * cview) := [((0, 4), vq)].
Definition co1 : @iobs cview := IObs (Some w1) w1 None [((0, 4), Some 0)] [(0, (0, 4))].
Definition co2 : @iobs cview := IObs (Some w1) w1 None [((0, 2), Some 0); ((2, 6), Some 0)] [(0, (0, 2)); (0, (2, 6))].
Definition co100 : @iobs cview := IObs (Some w1) w1 None [((0, 2), Some 0)] [(0, (0, 2))].
Definition u100 : @iobs cview := co2.
Definition up0 : @iobs cview := IObs (Some []) [] None [] [].
Definition ust100 : list ((nat * nat) * nat) := [((0, 0), 100); ((0, 1), 200)].

Lemma co1_x : XObsWF co1 [] /\ HCCIx cok co1 [].
Proof.
  destruct (RHccIEx.safe_by cok co1 w1 eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply cok_refl) ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (W & _ & S).
  exact (x_of _ W S).
Qed.

Lemma co2_x : XObsWF co2 [] /\ HCCIx cok co2 [].
Proof.
  destruct (RHccIEx.safe_by cok co2 w1 eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply cok_refl) ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (W & _ & S).
  exact (x_of _ W S).
Qed.

Lemma co100_x : XObsWF co100 [] /\ HCCIx cok co100 [].
Proof.
  destruct (RHccIEx.safe_by cok co100 w1 eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply cok_refl) ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (W & _ & S).
  exact (x_of _ W S).
Qed.

Lemma up0_x : XObsWF up0 [] /\ HCCIx cok up0 [].
Proof.
  assert (W : ObsWF up0) by RHccIEx.obswf. assert (K : Known up0 []) by RHccIEx.knownt.
  apply (x_of _ W). apply (hcci_local cok up0 [] eq_refl W K). split; [split; [intros j sp v N; destruct j; discriminate|intros sp E; discriminate E]|].
  split; [intros j sp v sp0 v0 N; destruct j; discriminate|intros i L; cbn in L; lia].
Qed.

Ltac cinstt := intros _ c i m L; unfold cinst in L; destruct c as [|[|c]]; cbn in L; try (destruct c; cbn in L; lia);
  destruct i as [|i]; cbn in L; try lia; destruct m as [|[|m]]; try lia.

(** ** F169 *)
Definition fq1 : list ((nat * nat) * nat) := [((0, 0), 0)].

Theorem t_relay_100 : CSafe (Hop4 [(co2, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 1, (0, 1))] [] [] ust100 true true []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co2_x))|split; [exact (proj1 co2_x)|split]].
    + intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
    + split; [cinstt; left; eexists; inn|].
      split; [intros a k I; inl2; (split; [refa|refk])|].
      split; [intros k []|].
      split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
      split; [intros a []|split; [intros k []|]].
      split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a []]].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia; left; eexists; inn.
  - split; [conn1 ltac:(exact (proj2 co2_x))|split; [exact (proj2 co2_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia; left; eexists; inn|].
    split; [intros a m s I J; inl2|].
    intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

(** The proxy added [Expect: 100-continue] itself ([pexp]): it need not
    forward the 100 (RFC 9110 §15.2). *)
Theorem t_own_100 : CSafe (Hop4 [(co1, [])] u100 [] fq1 [] [((0, 0), 0, (0, 1))] [] [0] ust100 true true []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 co2_x)|split]].
    + intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
    + split; [cinstt; left; eexists; inn|].
      split; [intros a k I; inl2; (split; [refa|refk])|].
      split; [intros k []|].
      split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
      split; [intros a []|split; [intros k I; inl2; refk|]].
      split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a []]].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia; [right; exists 100; inn|left; eexists; inn].
  - split; [conn1 ltac:(exact (proj2 co1_x))|split; [exact (proj2 co2_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia;
      [right; split; [left; reflexivity|intros st S; inl2; reflexivity]|left; eexists; inn]|].
    split; [intros a m s I J; inl2|].
    intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

Lemma wf_one (fr0 : list ((nat * nat) * nat * (nat * nat))) (px : list nat) :
  (forall m, m < 1 -> exists s, In ((0, 0), m, s) fr0) ->
  (forall a m k n, In (a, m, (k, n)) fr0 -> a = (0, 0) /\ m = 0 /\ k = 0 /\ n < 2) ->
  (forall k, In k px -> k = 0) ->
  WF4 (Hop4 [(co1, [])] u100 [] fq1 [] fr0 [] px ust100 true true []).
Proof.
  intros Fm Fr Px. split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 co2_x)|split]].
  - intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
  - split; [cinstt; left; apply Fm; lia|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; destruct (Fr _ _ _ _ I) as (-> & -> & -> & L); split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]]|].
    split; [intros a []|split; [intros k I; rewrite (Px k I); refk|]].
    split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a []]].
Qed.

Theorem t_merge : CViol (Hop4 [(co1, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 0, (0, 1))] [] [] ust100 true true []).
Proof.
  apply (relay_merge cok cok fwdc _ (0, 0) 0 (0, 0) (0, 1)); [|inn|inn|discriminate].
  apply wf_one; [intros m L; destruct m; [|lia]; eexists; inn|intros a m k n I; inl2; repeat split; lia|intros k []].
Qed.

Theorem t_omit_not_own : CViol (Hop4 [(co1, [])] u100 [] fq1 [] [((0, 0), 0, (0, 1))] [] [] ust100 true true []).
Proof.
  apply (relay_drop cok cok fwdc _ (0, 0) 0 0 1 0); [|reflexivity|inn|unfold uinst; cbn; lia|left; exists 0, 1; split; [inn|lia]|intros m' I; inl2|left; intros []].
  apply wf_one; [intros m L; destruct m; [|lia]; eexists; inn|intros a m k n I; inl2; repeat split; lia|intros k []].
Qed.

(** F171: the proxy has the final response and has not relayed it yet.
    A prefix of a normal run: safe; its continuation is [t_relay_100]. *)
Lemma co100_wf (fe0 : list (nat * nat)) : (forall a, In a fe0 -> a = (0, 0)) ->
  WF4 (Hop4 [(co100, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0))] [] [0] ust100 true true fe0).
Proof.
  intros Fe. split; [conn1 ltac:(exact (proj1 co100_x))|split; [exact (proj1 co2_x)|split]].
  - intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
  - split; [cinstt; left; eexists; inn|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k I; inl2; refk|]].
    split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a I; rewrite (Fe a I); refa]].
Qed.

Theorem t_pending : CSafe (Hop4 [(co100, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0))] [] [0] ust100 true true []).
Proof.
  split; [apply co100_wf; intros a []|split].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia; [left; eexists; inn|right; exists 200; inn].
  - split; [conn1 ltac:(exact (proj2 co100_x))|split; [exact (proj2 co2_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [|split; [intros a m s I J; inl2|intros a m k n sp v I N; inl2; injection N as <- <-; left; eexists; reflexivity]].
    intros _ a m k n I n' L En. inl2; unfold uinst in L; cbn in L.
    destruct n' as [|[|n']]; try lia; [left; eexists; inn|exfalso].
    destruct En as [(m' & n'' & I' & Ln)|[[]|(i' & Li & Ne)]]; [inl2; lia|].
    apply Ne. unfold cinst. cbn. destruct i' as [|i']; [lia|reflexivity].
Qed.

(** The same records, the proxy having ended the client's transaction
    ([fe]): the final response it took is now dropped. *)
Theorem t_omit_final : CViol (Hop4 [(co100, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0))] [] [0] ust100 true true [(0, 0)]).
Proof.
  apply (relay_drop cok cok fwdc _ (0, 0) 0 0 0 1); [|reflexivity|inn|unfold uinst; cbn; lia|right; left; inn|intros m' I; inl2|right; exists 200; split; [inn|discriminate]].
  apply co100_wf. intros a I. inl2. reflexivity.
Qed.

(** F170: the relay record is not claimed complete.  The 100 was relayed
    but not recorded: a gap, not a drop. *)
Theorem t_partial_relay : CGap (Hop4 [(co2, [])] u100 [] fq1 [] [((0, 0), 1, (0, 1))] [] [] ust100 true false []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co2_x))|split; [exact (proj1 co2_x)|split]].
    + intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
    + split; [intros E; discriminate E|].
      split; [intros a k I; inl2; (split; [refa|refk])|].
      split; [intros k []|].
      split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
      split; [intros a []|split; [intros k []|]].
      split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a []]].
  - intros (_ & _ & _ & _ & E & _). discriminate E.
  - split; [conn1 ltac:(exact (proj2 co2_x))|split; [exact (proj2 co2_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [intros Q; discriminate Q|].
    split; [intros a m s I J; inl2|].
    intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

(** An incomplete relay record that already holds a merge is a violation. *)
Theorem t_merge_partial : CViol (Hop4 [(co1, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 0, (0, 1))] [] [] ust100 true false []).
Proof.
  apply (relay_merge cok cok fwdc _ (0, 0) 0 (0, 0) (0, 1)); [|inn|inn|discriminate].
  split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 co2_x)|split]].
  - intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
  - split; [intros E; discriminate E|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|]].
    split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a []]].
Qed.

Theorem t_src_missing : CGap (Hop4 [(co2, [])] u100 [] fq1 [] [] [] [] ust100 true false []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co2_x))|split; [exact (proj1 co2_x)|split]].
    + intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
    + split; [intros E; discriminate E|].
      split; [intros a k I; inl2; (split; [refa|refk])|].
      split; [intros k []|split; [intros a m k n []|split; [intros a []|split; [intros k []|]]]].
      split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros x s1 s2 I J; inl2; congruence|intros a []]].
  - intros (_ & _ & _ & _ & E & _). discriminate E.
  - split; [conn1 ltac:(exact (proj2 co2_x))|split; [exact (proj2 co2_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n []|split; [intros a m s s' []|split; [intros a m m' s []|split; [intros a m m' k n k' n' []|]]]].
    split; [intros _ a m k n []|split; [intros a m s []|intros a m k n sp v []]].
Qed.

(** The final response of the first transaction given to the next one. *)
Definition w2 : list (span * cview) := [((0, 4), vq); ((4, 8), vq)].
Definition u2r : @iobs cview :=
  IObs (Some w2) w2 None [((0, 2), Some 0); ((2, 6), Some 0); ((6, 10), Some 1)] [(0, (0, 2)); (0, (2, 6)); (1, (6, 10))].

Lemma u2r_x : XObsWF u2r [] /\ HCCIx cok u2r [].
Proof.
  destruct (RHccIEx.safe_by cok u2r w2 eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply cok_refl) ltac:(intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]))) as (W & _ & S).
  exact (x_of _ W S).
Qed.

Definition fq2 : list ((nat * nat) * nat) := [((0, 0), 0); ((1, 0), 1)].

Theorem t_next : CViol (Hop4 [(co1, []); (co1, [])] u2r [] fq2 [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (0, 1))] [] [] [] true true []).
Proof.
  refine (relay_unforwarded4 cok cok fwdc (Hop4 [(co1, []); (co1, [])] u2r [] fq2 [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (0, 1))] [] [] [] true true []) (1, 0) 0 0 1 _ eq_refl ltac:(inn) ltac:(intros I; inl2; lia)).
  split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 u2r_x)|split]].
  - intros _ k L. cbn in L. destruct k as [|[|k]]; [right; exists (0, 0); inn|right; exists (1, 0); inn|lia].
  - split; [cinstt; left; eexists; inn|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|]].
    split; [intros k n st []|split; [intros x s1 s2 []|intros a []]].
Qed.

(** The same mismatch on an incomplete relay record: still a violation. *)
Theorem t_next_partial : CViol (Hop4 [(co1, []); (co1, [])] u2r [] fq2 [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (0, 1))] [] [] [] true false []).
Proof.
  refine (relay_unforwarded4 cok cok fwdc (Hop4 [(co1, []); (co1, [])] u2r [] fq2 [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (0, 1))] [] [] [] true false []) (1, 0) 0 0 1 _ eq_refl ltac:(inn) ltac:(intros I; inl2; lia)).
  split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 u2r_x)|split]].
  - intros _ k L. cbn in L. destruct k as [|[|k]]; [right; exists (0, 0); inn|right; exists (1, 0); inn|lia].
  - split; [intros E; discriminate E|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|]].
    split; [intros k n st []|split; [intros x s1 s2 []|intros a []]].
Qed.

(** ** F166 *)
Definition e_ok fq0 fo0 : hop4 := Hop4 [(co2, [])] u100 [] fq0 fo0 [((0, 0), 0, (0, 0)); ((0, 0), 1, (0, 1))] [] [] ust100 true true [].

Theorem t_dangle_conn : CIll (e_ok [((5, 0), 0)] []).
Proof. exact (fq_dangling_conn (e_ok [((5, 0), 0)] []) 5 0 0 ltac:(inn) ltac:(cbn; lia)). Qed.

Theorem t_dangle_req : CIll (e_ok [((0, 3), 0)] []).
Proof. exact (fq_dangling_req (e_ok [((0, 3), 0)] []) 0 3 0 co2 [] w1 ltac:(inn) eq_refl eq_refl ltac:(cbn; lia)). Qed.

Theorem t_dangle_fo : CIll (e_ok fq1 [7]).
Proof. exact (fo_dangling (e_ok fq1 [7]) 7 w1 ltac:(inn) eq_refl ltac:(cbn; lia)). Qed.

Theorem t_fo_fq : CIll (e_ok fq1 [0]).
Proof. exact (fo_and_fq (e_ok fq1 [0]) (0, 0) 0 ltac:(inn) ltac:(inn)). Qed.

(** ** R82–R86: the core observation *)
Definition vt (t : option bytes) : cview := CV (Some (B "GET")) t (Some [B "host"]) (Some 4).
Definition ot (x y : option bytes) : @iobs cview := IObs (Some [((0, 4), vt x)]) [((0, 4), vt y)] None [((0, 4), Some 0)] [(0, (0, 4))].

Lemma ot_wf x y : XObsWF (ot x y) [].
Proof. split; [RHccIEx.obswf|constructor]. Qed.

Lemma ot_hcci x y : cok (vt x) (vt y) -> HCCIx cok (ot x y) [].
Proof.
  intros C. apply hccix_nil.
  destruct (RHccIEx.safe_by cok (ot x y) [((0, 4), vt x)] eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; exact C) ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (_ & _ & S).
  exact S.
Qed.

Lemma ot_not x y : x <> y -> x <> None -> y <> None -> ~ HCCIx cok (ot x y) [].
Proof.
  intros N Nx Ny Hc. apply hccix_nil in Hc. destruct (proj1 (hcci_local cok (ot x y) [((0, 4), vt x)] eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt)) Hc) as (_ & S & _).
  destruct (S 0 (0, 4) (vt y) (0, 4) (vt x) eq_refl eq_refl) as (_ & T & _).
  destruct x as [x|]; [|exact (Nx eq_refl)]. destruct y as [y|]; [|exact (Ny eq_refl)].
  apply N. f_equal. exact (T x y eq_refl eq_refl).
Qed.

(** The reader did not record its target choice: an incomplete
    observation, a gap; [RHop3Ex.coarse_safe] judged the like safe. *)
Theorem t_coarse : CGap (single4 (ot (Some (B "a")) None) []) /\ ~ CSafe (single4 (ot (Some (B "a")) None) []).
Proof.
  assert (G : CGap (single4 (ot (Some (B "a")) None) [])).
  { split; [apply single4_wf, ot_wf|split; [|apply single4_cons, ot_hcci; repeat split; intros x y Ex Ey; cbn in Ex, Ey; first [discriminate Ey|congruence]]].
    intros C. apply single4_complete in C as (_ & _ & Vr). destruct (Vr _ (or_introl eq_refl)) as (_ & T & _). exact (T eq_refl). }
  split; [exact G|]. intros S. exact (proj1 (proj2 (verdicts4_disjoint cok cok fwdc cfull _)) (conj S G)).
Qed.

(** PH-13: the cache took the first Host, the origin the last.  PH-54:
    Varnish took the Host field, NGINX the host of the absolute-form
    target (RFC 9112 §3.2.2 makes the latter the target). *)
Theorem ph13_c : CViol (single4 (ot (Some (B "a")) (Some (B "b"))) []).
Proof. apply (proj2 (proj1 (proj2 (single4_verdicts cok cok fwdc cfull _ [])))). split; [apply ot_wf|apply ot_not; discriminate]. Qed.

Theorem ph54_c : CViol (single4 (ot (Some (B "evil/")) (Some (B "a/"))) []).
Proof. apply (proj2 (proj1 (proj2 (single4_verdicts cok cok fwdc cfull _ [])))). split; [apply ot_wf|apply ot_not; discriminate]. Qed.

Theorem n_target_c : CSafe (single4 (ot (Some (B "a/")) (Some (B "a/"))) []).
Proof.
  apply (proj2 (proj1 (single4_verdicts cok cok fwdc cfull _ []))). split; [split; [apply ot_wf|split; [eexists; reflexivity|apply ot_hcci, cok_refl]]|].
  split; intros x X; cbn in X; destruct X as [<-|[]]; repeat split; discriminate.
Qed.

(** ** R92–R95: normal proxy behaviour stays safe *)
Theorem t_local4 : CSafe (Hop4 [(co1, [])] up0 [] [] [] [] [(0, 0)] [] [] true true []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 up0_x)|split]].
    + intros _ k L. cbn in L. lia.
    + split; [cinstt; right; left; reflexivity|].
      split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
      split; [intros a I; inl2; refa|split; [intros k []|split; [intros k n st []|split; [intros x s1 s2 []|intros a []]]]].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' [].
  - split; [conn1 ltac:(exact (proj2 co1_x))|split; [exact (proj2 up0_x)|]].
    split; [intros c i k v v' []|split; [intros _ a m k n []|split; [intros a m s s' []|split; [intros a m m' s []|]]]].
    split; [intros a m m' k n k' n' []|split; [intros _ a m k n []|split; [intros a m s []|intros a m k n sp v []]]].
Qed.

(** Two client requests answered from one upstream fetch. *)
Definition u1 : @iobs cview := co1.

Theorem t_shared4 : CSafe (Hop4 [(co1, []); (co1, [])] u1 [] [((0, 0), 0); ((1, 0), 0)] [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (0, 0))] [] [] [] true true []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 co1_x)|split]].
    + intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
    + split; [cinstt; left; eexists; inn|].
      split; [intros a k I; inl2; (split; [refa|refk])|].
      split; [intros k []|].
      split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
      split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros x s1 s2 []|intros a []]]]].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn.
  - split; [conn1 ltac:(exact (proj2 co1_x))|split; [exact (proj2 co1_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn|].
    split; [intros a m s I J; inl2|].
    intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

(** A retry: the first attempt's answer is not relayed, the second's is. *)
Definition ur : @iobs cview := IObs (Some w2) w2 None [((0, 4), Some 0); ((4, 8), Some 1)] [(0, (0, 4)); (1, (4, 8))].

Lemma ur_x : XObsWF ur [] /\ HCCIx cok ur [].
Proof.
  destruct (RHccIEx.safe_by cok ur w2 eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply cok_refl) ltac:(intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]))) as (W & _ & S).
  exact (x_of _ W S).
Qed.

Theorem t_retry4 : CSafe (Hop4 [(co1, [])] ur [] [((0, 0), 0); ((0, 0), 1)] [] [((0, 0), 0, (1, 0))] [] [] [] true true []).
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 ur_x)|split]].
    + intros _ k L. cbn in L. destruct k as [|[|k]]; [right; exists (0, 0); inn|right; exists (0, 0); inn|lia].
    + split; [cinstt; left; eexists; inn|].
      split; [intros a k I; inl2; (split; [refa|refk])|].
      split; [intros k []|].
      split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
      split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros x s1 s2 []|intros a []]]]].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn.
  - split; [conn1 ltac:(exact (proj2 co1_x))|split; [exact (proj2 ur_x)|]].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn|].
    split; [intros a m s I J; inl2|].
    intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.
