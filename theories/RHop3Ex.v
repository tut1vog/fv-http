(** * SD-II-R-III (R51–R65): controls of the unified verdict [RHop3]

    - F158, the five rows of the review: a local response ([t_local],
      Safe), forwarding and relay ([t_pipe], Safe), a recorded mismatch
      ([t_swap], Viol), an unknown relay source ([t_unknown], Gap; claimed
      complete it is ill-formed, [t_unknown_claimed]), an incomplete record
      that already holds a mismatch ([t_partial], Viol); F164, the forwarding
      record missing and not claimed complete ([t_unfwd], Gap).
    - F161: a retry ([t_retry]), a shared fetch ([t_shared]), a
      revalidation the proxy starts itself ([t_reval]), an early response
      to a partly forwarded request ([t_early_fwd]): all Safe.  A relay
      from a request the origin never read is a violation ([v_noproc]).
    - F163: F-026 in the unified verdict ([t_f026]): the client
      connections are safe, the upstream connection is not.
    - F162: the request event predicates on [HCCI] ([v_si_i],
      [v_str_i], [v_tio_i]); PH-03 in the unified verdict ([ph03_u]);
      PH-24 by role ([v_role_i]); PH-39: normal HEAD, a reading in
      progress and the over-read ([n_head_i], [n_reading_i], [v_cross_i]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHccIEx RHop3.
From FvHttp Require SLHist SNSource RHop2Ex.
Import ListNotations.

Definition u0 : @iobs fv := RHop2Ex.u0.
Definition up2 : @iobs fv := RHop2Ex.up2.
Definition up0 : @iobs fv := RHop2Ex.up0.

Lemma x_of (o : @iobs fv) : ObsWF o -> HCCI eq o -> XObsWF o [] /\ HCCIx eq o [].
Proof. intros W S. split; [split; [exact W|constructor]|apply hccix_nil; exact S]. Qed.

Lemma u0_x : XObsWF u0 [] /\ HCCIx eq u0 [].
Proof. destruct RHop2Ex.u0_safe as (W & _ & S). exact (x_of _ W S). Qed.
Lemma up2_x : XObsWF up2 [] /\ HCCIx eq up2 [].
Proof. destruct RHop2Ex.up2_safe as (W & _ & S). exact (x_of _ W S). Qed.
Lemma up0_x : XObsWF up0 [] /\ HCCIx eq up0 [].
Proof. destruct RHop2Ex.up0_ok as (W & _ & S). exact (x_of _ W S). Qed.

Ltac conn P := intros c ? ? N; destruct c as [|[|c]]; cbn in N; [injection N as <- <-; P|injection N as <- <-; P|destruct c; discriminate N]
  || (intros c ? ? N; destruct c as [|c]; cbn in N; [injection N as <- <-; P|destruct c; discriminate N]).
Ltac inl := cbn in *; repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end;
  try (match goal with H : (_, _) = (_, _) |- _ => injection H; intros; subst end).
Ltac inst0 i := destruct i as [|i]; [|cbn; intros N; exfalso; apply N; reflexivity].

(** A connection, upstream or the client's, carrying values [va] only. *)
Lemma vals (o : @iobs fv) i v : option_map snd (nth_error (RHop3.wof o) i) = Some v ->
  (forall x, In x (match iw o with Some w => w | None => [] end) -> snd x = va) -> v = va.
Proof.
  unfold RHop3.wof. intros N A. destruct (nth_error _ i) as [x|] eqn:E; [|discriminate]. cbn in N. injection N as <-.
  apply A. exact (nth_error_In _ _ E).
Qed.

Ltac allva := let x0 := fresh in let X0 := fresh in intros x0 X0; cbn in X0;
  repeat (destruct X0 as [X0|X0]; [subst x0; reflexivity|]); destruct X0.
Ltac valt := intros c i k o xs v v' I N Ev Ev'; unfold pval in Ev';
  destruct c as [|[|c]]; cbn in N; try (destruct c; discriminate N); try discriminate N; injection N as <- <-;
  rewrite (vals _ i v Ev ltac:(allva)), (vals _ k v' Ev' ltac:(allva)); reflexivity.

(** ** F158 *)
Definition f2 : list ((nat * nat) * nat) := [((0, 0), 0); ((1, 0), 1)].
Definition sw : list ((nat * nat) * nat) := [((0, 0), 1); ((1, 0), 0)].

Theorem t_local : Safe3 eq eq eq (Hop3 [(u0, [])] up0 [] [] [] [] [(0, 0)] true true).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 up0_x)|split]].
    + intros _ k L. cbn in L. lia.
    + intros _ c i o xs N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inst0 i. intros _. right. left. reflexivity.
  - split; [conn ltac:(eexists; reflexivity)|split; [eexists; reflexivity|split; reflexivity]].
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 up0_x)|]].
    split; [intros c i k o xs v v' []|split; [intros a k []|split; [intros c i k o xs []|split; [intros a k []|intros a k sp v []]]]].
Qed.

Lemma pipe_wf (r : list ((nat * nat) * nat)) : (forall c i o xs, nth_error [(u0, @nil cobs); (u0, @nil cobs)] c = Some (o, xs) -> inst_at (ig o) i <> [] -> exists k, In ((c, i), k) r) ->
  WF3 (Hop3 [(u0, []); (u0, [])] up2 [] f2 [] r [] true true).
Proof.
  intros P. split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 up2_x)|split]].
  - intros _ [|[|k]] L; cbn in L; [right; exists (0, 0); left; reflexivity|right; exists (1, 0); right; left; reflexivity|lia].
  - intros _ c i o xs N Ne. left. exact (P c i o xs N Ne).
Qed.

Lemma pipe_src (r : list ((nat * nat) * nat)) : (forall c, c < 2 -> exists k, In ((c, 0), k) r) ->
  forall c i o xs, nth_error [(u0, @nil cobs); (u0, @nil cobs)] c = Some (o, xs) -> inst_at (ig o) i <> [] -> exists k, In ((c, i), k) r.
Proof.
  intros P c i o xs N. destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N];
    inst0 i; intros _; apply P; lia.
Qed.

Theorem t_pipe : Safe3 eq eq eq (Hop3 [(u0, []); (u0, [])] up2 [] f2 [] f2 [] true true).
Proof.
  split; [apply pipe_wf, pipe_src; intros [|[|c]] L; [exists 0; left; reflexivity|exists 1; right; left; reflexivity|lia]|split].
  - split; [conn ltac:(eexists; reflexivity)|split; [eexists; reflexivity|split; reflexivity]].
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 up2_x)|]].
    split; [valt|split; [intros a k I _; exact I|split; [|split; [|]]]].
    + intros c i k o xs I N. inl; cbn in N; injection N as <- <-; reflexivity.
    + intros a k I L. inl; discriminate.
    + intros a k sp v I Nw. inl; cbn in Nw; injection Nw as <- <-; left; eexists; reflexivity.
Qed.

Theorem t_swap : Viol3 eq eq eq (Hop3 [(u0, []); (u0, [])] up2 [] f2 [] sw [] true true).
Proof.
  apply (relay_unforwarded eq eq eq _ (0, 0) 1); [| reflexivity | |].
  - apply pipe_wf, pipe_src. intros [|[|c]] L; [exists 1; left; reflexivity|exists 0; right; left; reflexivity|lia].
  - left. reflexivity.
  - intros I. inl; discriminate.
Qed.

Theorem t_unknown : Gap3 eq eq eq (Hop3 [(u0, []); (u0, [])] up2 [] f2 [] [] [] true false).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 up2_x)|split]].
    + intros _ [|[|k]] L; cbn in L; [right; exists (0, 0); left; reflexivity|right; exists (1, 0); right; left; reflexivity|lia].
    + intros E. discriminate E.
  - intros (_ & _ & _ & E). discriminate E.
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 up2_x)|]].
    split; [valt|split; [intros a k []|split; [intros c i k o xs []|split; [intros a k []|intros a k sp v []]]]].
Qed.

Theorem t_unknown_claimed : Ill3 (Hop3 [(u0, []); (u0, [])] up2 [] f2 [] [] [] true true).
Proof.
  intros (_ & _ & _ & P). destruct (P eq_refl 0 0 u0 [] eq_refl ltac:(cbn; discriminate)) as [(k & [])|[]].
Qed.

Theorem t_partial : Viol3 eq eq eq (Hop3 [(u0, []); (u0, [])] up2 [] f2 [] [((0, 0), 1)] [] true false).
Proof.
  apply (relay_unforwarded eq eq eq _ (0, 0) 1); [|reflexivity|left; reflexivity|intros I; inl; discriminate].
  split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 up2_x)|split]].
  - intros _ [|[|k]] L; cbn in L; [right; exists (0, 0); left; reflexivity|right; exists (1, 0); right; left; reflexivity|lia].
  - intros E. discriminate E.
Qed.

(** F164: the other direction.  The proxy forwarded and relayed as in
    [t_pipe]; the relay record is complete, the forwarding record is
    missing and not claimed complete.  Missing evidence: a gap, not a
    violation.  Claimed complete, the same records are ill-formed
    ([t_unfwd_claimed]), and a complete forwarding record that names
    another request is a violation ([t_swap]). *)
Theorem t_unfwd : Gap3 eq eq eq (Hop3 [(u0, []); (u0, [])] up2 [] [] [] f2 [] false true).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 up2_x)|split]].
    + intros E. discriminate E.
    + intros _ c i o xs N Ne. left. refine (pipe_src f2 _ c i o xs N Ne). intros [|[|c']] L; [exists 0; left; reflexivity|exists 1; right; left; reflexivity|lia].
  - intros (_ & _ & E & _). discriminate E.
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 up2_x)|]].
    split; [intros c i k o xs v v' []|split; [intros a k _ E; discriminate E|split; [|split; [|]]]].
    + intros c i k o xs I N. inl; cbn in N; injection N as <- <-; reflexivity.
    + intros a k I L. inl; discriminate.
    + intros a k sp v I Nw. inl; cbn in Nw; injection Nw as <- <-; left; eexists; reflexivity.
Qed.

Theorem t_unfwd_claimed : Ill3 (Hop3 [(u0, []); (u0, [])] up2 [] [] [] f2 [] true true).
Proof.
  intros (_ & _ & P & _). destruct (P eq_refl 0 ltac:(cbn; lia)) as [[]|(a & [])].
Qed.

(** ** F161 *)
Theorem t_retry : Safe3 eq eq eq (Hop3 [(u0, [])] up2 [] [((0, 0), 0); ((0, 0), 1)] [] [((0, 0), 1)] [] true true).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 up2_x)|split]].
    + intros _ [|[|k]] L; cbn in L; [right; exists (0, 0); left; reflexivity|right; exists (0, 0); right; left; reflexivity|lia].
    + intros _ c i o xs N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inst0 i. intros _. left. exists 1. left. reflexivity.
  - split; [conn ltac:(eexists; reflexivity)|split; [eexists; reflexivity|split; reflexivity]].
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 up2_x)|]].
    split; [valt|split; [intros a k I _; inl; right; left; reflexivity|split; [|split]]].
    + intros c i k o xs I N. inl; cbn in N; injection N as <- <-; reflexivity.
    + intros a k I L. inl; destruct L.
    + intros a k sp v I Nw. inl; cbn in Nw; injection Nw as <- <-; left; eexists; reflexivity.
Qed.

Theorem t_shared : Safe3 eq eq eq (Hop3 [(u0, []); (u0, [])] u0 [] [((0, 0), 0); ((1, 0), 0)] [] [((0, 0), 0); ((1, 0), 0)] [] true true).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 u0_x)|split]].
    + intros _ [|k] L; cbn in L; [right; exists (0, 0); left; reflexivity|lia].
    + intros _ c i o xs N. destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N];
        inst0 i; intros _; left; exists 0; [left|right; left]; reflexivity.
  - split; [conn ltac:(eexists; reflexivity)|split; [eexists; reflexivity|split; reflexivity]].
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 u0_x)|]].
    split; [valt|split; [intros a k I _; exact I|split; [|split]]].
    + intros c i k o xs I N. inl; cbn in N; injection N as <- <-; reflexivity.
    + intros a k I L. destruct L.
    + intros a k sp v I Nw. inl; cbn in Nw; injection Nw as <- <-; left; eexists; reflexivity.
Qed.

Theorem t_reval : Safe3 eq eq eq (Hop3 [(u0, [])] u0 [] [] [0] [] [(0, 0)] true true).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 u0_x)|split]].
    + intros _ [|k] L; cbn in L; [left; left; reflexivity|lia].
    + intros _ c i o xs N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inst0 i. intros _. right. left. reflexivity.
  - split; [conn ltac:(eexists; reflexivity)|split; [eexists; reflexivity|split; reflexivity]].
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 u0_x)|]].
    split; [intros c i k o xs v v' []|split; [intros a k []|split; [intros c i k o xs []|split; [intros a k []|intros a k sp v []]]]].
Qed.

(** The origin read the start of the forwarded request and answered
    early; the proxy relays that response. *)
Definition upp : @iobs fv := IObs (Some [((0, 4), va)]) [] (Some (0, 2)) [((0, 5), Some 0)] [(0, (0, 5))].

Lemma upp_x : XObsWF upp [] /\ HCCIx eq upp [].
Proof.
  apply x_of; [obswf|]. apply (hcci_local eq upp [((0, 4), va)] eq_refl); [obswf|knownt|].
  split; [split; [intros j sp v N; destruct j; discriminate|intros sp E; injection E as <-; exists (0, 4), va; cbn; split; [reflexivity|lia]]|].
  split; [intros j sp v sp0 v0 N; destruct j; discriminate|].
  intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia].
Qed.

Theorem t_early_fwd : Safe3 eq eq eq (Hop3 [(u0, [])] upp [] [((0, 0), 0)] [] [((0, 0), 0)] [] true true).
Proof.
  split; [|split].
  - split; [conn ltac:(exact (proj1 u0_x))|split; [exact (proj1 upp_x)|split]].
    + intros _ [|k] L; cbn in L; [right; exists (0, 0); left; reflexivity|lia].
    + intros _ c i o xs N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inst0 i. intros _. left. exists 0. left. reflexivity.
  - split; [conn ltac:(eexists; reflexivity)|split; [eexists; reflexivity|split; reflexivity]].
  - split; [conn ltac:(exact (proj2 u0_x))|split; [exact (proj2 upp_x)|]].
    split; [valt|split; [intros a k I _; exact I|split; [|split]]].
    + intros c i k o xs I N. inl; cbn in N; injection N as <- <-; reflexivity.
    + intros a k I L. destruct L.
    + intros a k sp v I Nw. inl; cbn in Nw; injection Nw as <- <-. right. split; [reflexivity|exists (0, 2); split; reflexivity].
Qed.

Definition upn : @iobs fv := IObs (Some [((0, 4), va)]) [] None [((0, 5), Some 0)] [(0, (0, 5))].

Theorem v_noproc : Viol3 eq eq eq (Hop3 [(u0, [])] upn [] [((0, 0), 0)] [] [((0, 0), 0)] [] true true).
Proof.
  split.
  - split; [conn ltac:(exact (proj1 u0_x))|split; [split; [obswf|constructor]|split]].
    + intros _ [|k] L; cbn in L; [right; exists (0, 0); left; reflexivity|lia].
    + intros _ c i o xs N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inst0 i. intros _. left. exists 0. left. reflexivity.
  - intros (_ & _ & _ & _ & _ & _ & P). destruct (P (0, 0) 0 (0, 4) va (or_introl eq_refl) eq_refl) as [(v & N)|(_ & p & Ep & _)]; [discriminate N|discriminate Ep].
Qed.

(** ** F163: F-026 in the unified verdict *)
Definition up23 : @iobs fv := RHop2Ex.up23.

Theorem t_f026 : XSafe eq u0 [] /\ Viol3 eq eq eq (Hop3 [(u0, []); (u0, [])] up23 [] f2 [] f2 [] true true).
Proof.
  split; [split; [exact (proj1 u0_x)|split; [eexists; reflexivity|exact (proj2 u0_x)]]|].
  split.
  - split; [conn ltac:(exact (proj1 u0_x))|split; [split; [obswf|constructor]|split]].
    + intros _ [|[|k]] L; cbn in L; [right; exists (0, 0); left; reflexivity|right; exists (1, 0); right; left; reflexivity|lia].
    + intros _ c i o xs N Ne. left. exact (pipe_src f2 ltac:(intros [|[|c']] L; [exists 0; left; reflexivity|exists 1; right; left; reflexivity|lia]) c i o xs N Ne).
  - intros (_ & U & _). apply hccix_nil in U. refine (hcci_no_two_in_one eq up23 _ eq_refl U _).
    exists 0, 0, 1. vm_compute. lia.
Qed.

(** ** F162: the historical units on the instance-level candidate *)
Definition w24 : list (span * fv) := RHccIEx.w24.

Theorem v_si_i : IViol eq (IObs (Some w24) [((0, 1), va); ((1, 4), va)] None [] []).
Proof. split; [obswf|]. intros S. refine (hcci_no_start_inside eq (IObs (Some w24) [((0, 1), va); ((1, 4), va)] None [] []) w24 eq_refl S _). exists 1, 0. vm_compute. lia. Qed.

Theorem v_str_i : IViol eq (IObs (Some w24) [((0, 3), va)] None [] []).
Proof. split; [obswf|]. intros S. refine (hcci_no_straddles eq (IObs (Some w24) [((0, 3), va)] None [] []) w24 eq_refl S _). exists 0, 1. vm_compute. lia. Qed.

Theorem v_tio_i : IViol eq (IObs (Some w24) [((0, 1), va); ((1, 2), va)] None [] []).
Proof. split; [obswf|]. intros S. refine (hcci_no_two_in_one eq (IObs (Some w24) [((0, 1), va); ((1, 2), va)] None [] []) w24 eq_refl S _). exists 0, 0, 1. vm_compute. lia. Qed.

(** PH-03 in the unified verdict: a gap on the base observation, a
    violation with the firewall's division. *)
Theorem ph03_u : Gap3 eq eq eq (single o3 []) /\ Viol3 eq eq eq (single o3 [CObs [(0, 6)] true true]).
Proof.
  destruct (single_verdicts eq eq eq o3 []) as (_ & _ & (_ & G) & _).
  destruct (single_verdicts eq eq eq o3 [CObs [(0, 6)] true true]) as (_ & (_ & Vi) & _).
  destruct ph03_x as ((Wf & N & S) & X & _). split; [apply G; split; [split; [exact Wf|constructor]|split; [exact N|apply hccix_nil; exact S]]|exact (Vi X)].
Qed.

(** PH-24 (F-035): each side's own content start, from its own framing. *)
Theorem v_role_i : IViol eq (IObs (Some [((0, 20), 6)]) [((0, 20), 10)] None [] []).
Proof. split; [obswf|]. eapply sem_not_hcci; [reflexivity|reflexivity|discriminate]. Qed.

(** PH-39: a HEAD response and the next one; still reading; the over-read. *)
Definition gh : list (span * option nat) := [((0, 5), Some 0); ((5, 9), Some 1)].

Theorem n_head_i : ISafe eq (IObs (Some w24) w24 None gh [(0, (0, 5)); (1, (5, 9))]).
Proof.
  eapply safe_by; [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]).
Qed.

Theorem n_reading_i : ISafe eq (IObs (Some w24) w24 None gh []) /\ ISafe eq (IObs (Some w24) w24 None gh [(0, (0, 5))]).
Proof.
  split; (eapply safe_by; [reflexivity|obswf|knownt|alignt|semt; reflexivity|]);
    intros [|[|i]] L; cbn in L; try lia; split; try reflexivity; intros k s I Lk; inl; lia.
Qed.

Theorem v_cross_i : IViol eq (IObs (Some w24) w24 None gh [(0, (0, 7))]).
Proof. split; [obswf|mismatch 0]. Qed.

(** ** R74–R75: the limits of the candidate

    Question 4: the verdict is relative to the interpretations recorded.
    With an interpretation domain that cannot tell the two Host choices of
    PH-13 apart, the same exchange is safe. *)
Theorem coarse_safe : ISafe (@eq unit) (IObs (Some [((0, 4), tt)]) [((0, 4), tt)] None [] []).
Proof.
  eapply safe_by; [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|i] L; cbn in L; [split; [reflexivity|intros k s []]|lia].
Qed.

(** Question 5: a proxy may drop a 1xx response for an HTTP/1.0 client
    (RFC 9110 §15.2); the relay count of [Cons3] then misjudges it. *)
Definition up100 : @iobs fv := IObs (Some [((0, 4), va)]) [((0, 4), va)] None [((0, 2), Some 0); ((2, 6), Some 0)] [(0, (0, 2)); (0, (2, 6))].

Theorem t_drop_1xx : Viol3 eq eq eq (Hop3 [(u0, [])] up100 [] [((0, 0), 0)] [] [((0, 0), 0)] [] true true).
Proof.
  split.
  - split; [conn ltac:(exact (proj1 u0_x))|split; [split; [obswf|constructor]|split]].
    + intros _ [|k] L; cbn in L; [right; exists (0, 0); left; reflexivity|lia].
    + intros _ c i o xs N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inst0 i. intros _. left. exists 0. left. reflexivity.
  - intros (_ & _ & _ & _ & Rn & _). specialize (Rn 0 0 0 u0 [] (or_introl eq_refl) eq_refl). vm_compute in Rn. discriminate Rn.
Qed.
