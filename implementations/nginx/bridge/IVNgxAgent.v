(** * IV-F11: the values that nginx's header caller stores

    The contract of [ngx_http_process_user_agent] asks two things of the
    value: a NUL follows it, and it does not end in a space (the function
    reads [msie + 7] up to a [;] or a space, ngx_http_request.c).  The
    first is written by the caller; the second is a property of the
    parser: [ngx_http_parse_header_line] sets [header_end] at the first of
    the spaces that end the value (states [sw_value],
    [sw_space_after_value]).  Until IV-II-C1 neither was stated of the
    lines of the connection model.

    [value_clean]: every line that a run of the header caller
    ([SpecHeaderCaller.HStar]: any reads, waits, buffer moves) stores has
    a value that does not end in a space and has no NUL.  So the premise
    [StateMem.trimmed] of the User-Agent contract holds of every line
    that the caller hands to a handler, and the NUL that the caller writes
    is the first one: the value the handler reads is the line's value.
    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import List ZArith Lia Bool.
From NginxFV Require SpecHeader SpecHeaderCaller.
Import ListNotations.
Local Open Scope Z_scope.

Module C := NginxFV.SpecHeader.
Module HSC := NginxFV.SpecHeaderCaller.

Definition Clean (v : list Z) : Prop := last v 0 <> 32 /\ ~ In 0 v.

(** The byte at an offset; 1 outside. *)
Definition get (s : list Z) (i : Z) : Z := nth (Z.to_nat i) s 1.

Lemma get_app s z i : 0 <= i < HSC.blen s -> get (s ++ z) i = get s i.
Proof. unfold get, HSC.blen. intros H. apply app_nth1. lia. Qed.

Lemma get_skip s a i : 0 <= a -> 0 <= i -> get (skipn (Z.to_nat a) s) i = get s (i + a).
Proof. unfold get. intros A I. rewrite nth_skipn. f_equal. lia. Qed.

Lemma slice_clean s v t : 0 <= v <= t -> t <= HSC.blen s -> (v < t -> get s (t - 1) <> 32) -> (forall i, v <= i < t -> get s i <> 0) ->
  Clean (C.slice s v (t - v)).
Proof.
  intros V T E N. unfold C.slice, HSC.blen in *. set (n := Z.to_nat (t - v)). set (u := firstn n (skipn (Z.to_nat v) s)).
  assert (Lu : length u = n) by (unfold u; rewrite length_firstn, length_skipn; lia).
  assert (Nth : forall i, (i < n)%nat -> nth i u 1 = get s (v + Z.of_nat i)).
  { intros i Hi. unfold u, get. rewrite nth_firstn. replace (i <? n)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hi).
    rewrite nth_skipn. f_equal. lia. }
  split.
  - destruct (Nat.eq_dec n 0) as [Z0|Z0]; [destruct u; [discriminate|cbn in Lu; lia]|].
    assert (L : last u 0 = nth (n - 1) u 1).
    { destruct u as [|b w] using rev_ind; [cbn in Lu; lia|]. rewrite last_last, app_nth2; rewrite length_app in Lu; cbn in Lu; [|lia].
      replace (n - 1 - length w)%nat with 0%nat by lia. reflexivity. }
    rewrite L, Nth by lia. replace (v + Z.of_nat (n - 1)) with (t - 1) by lia. apply E. lia.
  - intros I. apply (In_nth _ _ 1) in I as (i & Hi & E0). rewrite Lu in Hi. rewrite Nth in E0 by exact Hi. apply (N (v + Z.of_nat i)); [lia|exact E0].
Qed.

(** ** One call of the parser *)

(** [v], [t]: [header_start] and [header_end]; [k]: the next byte. *)
Definition Ended (s : list Z) (k v t : Z) : Prop :=
  0 <= v <= t /\ t <= k /\ (v < t -> get s (t - 1) <> 32) /\ (forall i, v <= i < t -> get s i <> 0).

Definition VI (s : list Z) (k : Z) (m : C.pm) : Prop :=
  match C.st m with
  | C.SStart => True
  | C.SIgnore => False (* only for upstream responses *)
  | C.SName | C.SSpBefore | C.SHAlmost => exists a, C.hns m = Some a /\ 0 <= a <= k
  | C.SValue => exists a v, C.hns m = Some a /\ C.hvs m = Some v /\ 0 <= a <= v /\ v < k /\ get s (k - 1) <> 32 /\ (forall i, v <= i < k -> get s i <> 0)
  | C.SSpAfter => exists a v t, C.hns m = Some a /\ C.hvs m = Some v /\ C.hve m = Some t /\ 0 <= a <= v /\ Ended s k v t /\ v < k /\
      (forall i, v <= i < k -> get s i <> 0)
  | C.SAlmost => exists a v t, C.hns m = Some a /\ C.hvs m = Some v /\ C.hve m = Some t /\ 0 <= a <= v /\ Ended s k v t
  end.

Definition Done (s : list Z) (k : Z) (m : C.pm) : Prop := exists v t, C.hvs m = Some v /\ C.hve m = Some t /\ Ended s k v t.

Lemma step_vi s k m : VI s k m -> 0 <= k ->
  match C.step false false s k (get s k) m with
  | C.RCont m' => VI s (k + 1) m'
  | C.RDone m' => Done s k m'
  | _ => True
  end.
Proof.
  intros H K. unfold VI in H. unfold C.step. rewrite !andb_false_r. cbn [andb].
  assert (Nz : forall v, (forall i, v <= i < k -> get s i <> 0) -> get s k <> 0 -> forall i, v <= i < k + 1 -> get s i <> 0).
  { intros v A B i Hi. destruct (Z.eq_dec i k) as [->|]; [exact B|apply A; lia]. }
  destruct (C.st m) eqn:Q.
  - repeat match goal with |- context [if ?e then _ else _] => destruct e end; try exact I; unfold VI; cbn; try exact I; exists k; split; (reflexivity || lia).
  - destruct H as (a & H1 & H2).
    repeat match goal with |- context [if ?e then _ else _] => destruct e end; try exact I; unfold VI; cbn; rewrite ?Q; exists a; split; (assumption || lia).
  - destruct H as (a & H1 & H2). destruct (Z.eqb_spec (get s k) 32) as [E1|E1]; [unfold VI; rewrite Q; exists a; split; [exact H1|lia]|].
    destruct (Z.eqb_spec (get s k) 13) as [E2|E2].
    { unfold VI. cbn. exists a, k, k. repeat split; (assumption || lia). }
    destruct (Z.eqb_spec (get s k) 10) as [E3|E3].
    { unfold Done. cbn. exists k, k. repeat split; lia. }
    destruct (Z.eqb_spec (get s k) 0) as [E4|E4]; [exact I|].
    unfold VI. cbn. exists a, k. repeat split; try (assumption || lia).
    + replace (k + 1 - 1) with k by lia. exact E1.
    + intros i Hi. replace i with k by lia. exact E4.
  - destruct H as (a & v & H1 & H2 & H3 & H4 & H5 & H6). 
    assert (En : Ended s k v k) by (repeat split; try lia; auto).
    destruct (Z.eqb_spec (get s k) 32) as [E1|E1].
    { unfold VI. cbn. exists a, v, k. split; [exact H1|]. split; [exact H2|]. split; [reflexivity|]. split; [exact H3|]. split; [|split; [lia|]].
      - destruct En as (A & B & C' & D). repeat split; try lia; auto.
      - apply Nz; [exact H6|rewrite E1; discriminate]. }
    destruct (Z.eqb_spec (get s k) 13) as [E2|E2].
    { unfold VI. cbn. exists a, v, k. split; [exact H1|]. split; [exact H2|]. split; [reflexivity|]. split; [exact H3|].
      destruct En as (A & B & C' & D). repeat split; try lia; auto. }
    destruct (Z.eqb_spec (get s k) 10) as [E3|E3]; [unfold Done; cbn; exists v, k; auto|].
    destruct (Z.eqb_spec (get s k) 0) as [E4|E4]; [exact I|].
    unfold VI. rewrite Q. exists a, v. repeat split; try (assumption || lia).
    + replace (k + 1 - 1) with k by lia. exact E1.
    + apply Nz; assumption.
  - destruct H as (a & v & t & H1 & H2 & H3 & H4 & (A & B & C' & D) & H6 & H7).
    destruct (Z.eqb_spec (get s k) 32) as [E1|E1].
    { unfold VI. rewrite Q. exists a, v, t. repeat split; try (assumption || lia). apply Nz; [exact H7|rewrite E1; discriminate]. }
    destruct (Z.eqb_spec (get s k) 13) as [E2|E2]; [unfold VI; cbn; exists a, v, t; repeat split; try (assumption || lia)|].
    destruct (Z.eqb_spec (get s k) 10) as [E3|E3]; [unfold Done; exists v, t; repeat split; try (assumption || lia)|].
    destruct (Z.eqb_spec (get s k) 0) as [E4|E4]; [exact I|].
    unfold VI. cbn. exists a, v. repeat split; try (assumption || lia).
    + replace (k + 1 - 1) with k by lia. exact E1.
    + apply Nz; assumption.
  - destruct H.
  - destruct H as (a & v & t & H1 & H2 & H3 & H4 & (A & B & C' & D)).
    destruct (get s k =? 10); [unfold Done; exists v, t; repeat split; try (assumption || lia)|].
    destruct (get s k =? 13); [|exact I]. unfold VI. rewrite Q. exists a, v, t. repeat split; try (assumption || lia).
  - destruct (get s k =? 10); exact I.
Qed.

Lemma run_vi s : forall l k m, l = skipn (Z.to_nat k) s -> 0 <= k <= HSC.blen s -> VI s k m ->
  match C.run false false s k l m with
  | C.OAgain m1 => VI s (HSC.blen s) m1
  | C.ODone k1 m1 => Done s k1 m1 /\ k <= k1 < HSC.blen s
  | _ => True
  end.
Proof.
  induction l as [|c l IH]; intros k m E K H; cbn [C.run].
  - replace (HSC.blen s) with k; [exact H|]. apply (f_equal (@length _)) in E. rewrite length_skipn in E. unfold HSC.blen in *. cbn in E. lia.
  - assert (K' : k < HSC.blen s) by (apply (f_equal (@length _)) in E; rewrite length_skipn in E; unfold HSC.blen in *; cbn in E; lia).
    assert (Ec : c = get s k) by (unfold get; pose proof (nth_skipn (Z.to_nat k) s 0 1) as N; rewrite <- E, Nat.add_0_r in N; exact N).
    assert (El : l = skipn (Z.to_nat (k + 1)) s).
    { replace (Z.to_nat (k + 1)) with (1 + Z.to_nat k)%nat by lia. rewrite <- skipn_skipn, <- E. reflexivity. }
    pose proof (step_vi s k m H (proj1 K)) as St. rewrite <- Ec in St.
    destruct (C.step false false s k c m) as [m'|m'|m'|m']; try exact I.
    + specialize (IH (k + 1) m' El ltac:(lia) St). destruct (C.run false false s (k + 1) l m'); try exact I; [exact IH|]. split; [apply IH|lia].
    + split; [exact St|lia].
Qed.

(** ** A run of the header caller *)

Record HI (c : HSC.hcfg) : Prop := mkHI {
  hi_d : 0 <= HSC.h_d c <= HSC.blen (HSC.h_w c);
  hi_pos : 0 <= HSC.h_pos c <= HSC.blen (HSC.hbuf c);
  hi_m : VI (HSC.hbuf c) (HSC.h_pos c) (HSC.h_m c);
  hi_fs : Forall (fun f => Clean (snd f)) (HSC.h_fs c) }.

Lemma ended_ext s z k v t : k <= HSC.blen s -> Ended s k v t -> Ended (s ++ z) k v t.
Proof.
  intros K (A & B & C' & D). repeat split; try lia.
  - intros L. rewrite get_app by lia. exact (C' L).
  - intros i Hi. rewrite get_app by lia. exact (D i Hi).
Qed.

Lemma vi_ext s z k m : k <= HSC.blen s -> VI s k m -> VI (s ++ z) k m.
Proof.
  intros K. unfold VI. destruct (C.st m); try (intros H; exact H).
  - intros (a & v & H1 & H2 & H3 & H4 & H5 & H6). exists a, v. repeat split; try (assumption || lia).
    + rewrite get_app by lia. exact H5.
    + intros i Hi. rewrite get_app by lia. exact (H6 i Hi).
  - intros (a & v & t & H1 & H2 & H3 & H4 & H5 & H6 & H7). exists a, v, t. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    split; [exact (ended_ext s z k v t K H5)|]. split; [exact H6|]. intros i Hi. rewrite get_app by lia. exact (H7 i Hi).
  - intros (a & v & t & H1 & H2 & H3 & H4 & H5). exists a, v, t. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    exact (ended_ext s z k v t K H5).
Qed.

Lemma ended_shift s k v t a : 0 <= a <= v -> Ended s k v t -> Ended (skipn (Z.to_nat a) s) (k - a) (v - a) (t - a).
Proof.
  intros A (B & C' & D & E). repeat split; try lia.
  - intros L. rewrite get_skip by lia. replace (t - a - 1 + a) with (t - 1) by lia. apply D. lia.
  - intros i Hi. rewrite get_skip by lia. apply E. lia.
Qed.

Lemma vi_shift s k m a : C.hns m = Some a -> C.st m <> C.SStart -> VI s k m -> 0 <= k ->
  VI (skipn (Z.to_nat a) s) (k - a) (HSC.shiftm a m).
Proof.
  intros Ha Ns H K. unfold VI in *. cbn [HSC.shiftm C.st C.hns C.hvs C.hve]. rewrite Ha. destruct (C.st m); try exact I; try contradiction.
  - destruct H as (b & H1 & H2). exists (b - a). assert (b = a) by congruence. subst b. split; [reflexivity|lia].
  - destruct H as (b & H1 & H2). exists (b - a). assert (b = a) by congruence. subst b. split; [reflexivity|lia].
  - destruct H as (b & v & H1 & H2 & H3 & H4 & H5 & H6). assert (b = a) by congruence. subst b. rewrite H2. exists (a - a), (v - a).
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split.
    + rewrite get_skip by lia. replace (k - a - 1 + a) with (k - 1) by lia. exact H5.
    + intros i Hi. rewrite get_skip by lia. apply H6. lia.
  - destruct H as (b & v & t & H1 & H2 & H3 & H4 & H5 & H6 & H7). assert (b = a) by congruence. subst b. rewrite H2, H3. exists (a - a), (v - a), (t - a).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [exact (ended_shift _ _ _ _ _ H4 H5)|]. split; [lia|].
    intros i Hi. rewrite get_skip by lia. apply H7. lia.
  - destruct H as (b & v & t & H1 & H2 & H3 & H4 & H5). assert (b = a) by congruence. subst b. rewrite H2, H3. exists (a - a), (v - a), (t - a).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. exact (ended_shift _ _ _ _ _ H4 H5).
  - destruct H as (b & H1 & H2). exists (b - a). assert (b = a) by congruence. subst b. split; [reflexivity|lia].
Qed.

Lemma hbuf_app c z : 0 <= HSC.h_d c <= HSC.blen (HSC.h_w c) -> skipn (Z.to_nat (HSC.h_d c)) (HSC.h_w c ++ z) = HSC.hbuf c ++ z.
Proof.
  intros H. unfold HSC.hbuf, HSC.blen in *. rewrite skipn_app. replace (_ - _)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma hbuf_len c : 0 <= HSC.h_d c <= HSC.blen (HSC.h_w c) -> HSC.blen (HSC.hbuf c) = HSC.blen (HSC.h_w c) - HSC.h_d c.
Proof. intros H. unfold HSC.hbuf, HSC.blen in *. rewrite length_skipn. lia. Qed.

Lemma vi_hns s k m a : VI s k m -> C.hns m = Some a -> C.st m <> C.SStart -> 0 <= a <= k.
Proof.
  unfold VI. intros H E N1. destruct (C.st m); try congruence; try contradiction.
  - destruct H as (b & H1 & H2). assert (b = a) by congruence. lia.
  - destruct H as (b & H1 & H2). assert (b = a) by congruence. lia.
  - destruct H as (b & v & H1 & H2 & H3 & H4 & _). assert (b = a) by congruence. lia.
  - destruct H as (b & v & t & H1 & _ & _ & H4 & _ & H6 & _). assert (b = a) by congruence. lia.
  - destruct H as (b & v & t & H1 & _ & _ & H4 & (A & B & _)). assert (b = a) by congruence. lia.
  - destruct H as (b & H1 & H2). assert (b = a) by congruence. lia.
Qed.

Theorem hstep_clean c c' : HSC.HStep c c' -> HI c -> HI c'.
Proof.
  intros S [D P M F]. destruct S as [c more|c m1 E|c E1 E2|c a E1 E2 E3|c k m1 E Fi].
  - split; cbn; [| | |exact F].
    + unfold HSC.blen in *. rewrite length_app. lia.
    + unfold HSC.hbuf. cbn. rewrite (hbuf_app c more D). unfold HSC.blen in *. rewrite length_app. lia.
    + unfold HSC.hbuf. cbn. rewrite (hbuf_app c more D). apply vi_ext; [apply P|exact M].
  - pose proof (run_vi (HSC.hbuf c) _ _ _ eq_refl P M) as R. unfold C.parse in E. rewrite E in R.
    split; cbn; [exact D|unfold HSC.hbuf, HSC.blen in *; cbn; lia|exact R|exact F].
  - pose proof (hbuf_len c D) as L. split; cbn; [lia|unfold HSC.blen; lia| |exact F]. unfold VI. rewrite E2. exact I.
  - pose proof (hbuf_len c D) as L. pose proof (vi_hns _ _ _ _ M E3 E2) as A.
    assert (B : HSC.hbuf (HSC.HC (HSC.h_w c) (HSC.h_d c + a) 0 (HSC.h_pos c - a) (HSC.shiftm a (HSC.h_m c)) (HSC.h_n c) (HSC.h_fs c)) =
      skipn (Z.to_nat a) (HSC.hbuf c)).
    { unfold HSC.hbuf. cbn. rewrite skipn_skipn. f_equal. lia. }
    split; [cbn; lia| | |exact F].
    + rewrite B. cbn. unfold HSC.blen in *. rewrite length_skipn. lia.
    + rewrite B. cbn [HSC.h_pos HSC.h_m]. apply vi_shift; [exact E3|exact E2|exact M|apply P].
  - pose proof (run_vi (HSC.hbuf c) _ _ _ eq_refl P M) as R. unfold C.parse in E. rewrite E in R. destruct R as ((v & t & H1 & H2 & (A1 & A2 & A3 & A4)) & K).
    split; cbn; [exact D|unfold HSC.hbuf in *; cbn; lia|exact I|]. apply Forall_app. split; [exact F|].
    unfold HSC.field. rewrite H1, H2. destruct (C.hns m1), (C.hne m1), (C.inv m1); try constructor. destruct (_ =? 0); [|constructor]. constructor; [|constructor]. cbn [snd].
    apply (slice_clean (HSC.hbuf c) v t A1); [lia|exact A3|exact A4].
Qed.

(** IV-F11: from a buffer whose next byte [p] starts a line. *)
Theorem value_clean w p c : 0 <= p <= HSC.blen w -> HSC.HStar (HSC.HC w 0 p p C.fresh 0 []) c -> Forall (fun f => Clean (snd f)) (HSC.h_fs c).
Proof.
  intros P S. assert (H : HI c); [|exact (hi_fs c H)].
  assert (H0 : HI (HSC.HC w 0 p p C.fresh 0 [])) by (split; cbn; [unfold HSC.blen; lia|exact P|exact I|constructor]).
  revert H0. induction S as [c|c c' c'' St _ IH]; intros H0; [exact H0|exact (IH (hstep_clean _ _ St H0))].
Qed.

(** The value the handler reads, up to the first NUL, is the value. *)
Theorem nul_first v i : Clean v -> 0 <= i < HSC.blen v -> nth (Z.to_nat i) (v ++ [0]) 0 <> 0.
Proof.
  intros [_ N] Hi E. unfold HSC.blen in Hi. rewrite app_nth1 in E by lia. apply N. rewrite <- E. apply nth_In. lia.
Qed.

(** The premise is not empty of content: with a trailing space in the
    message the stored value has none; a NUL in it is refused. *)
Example clean_example :
  exists c, HSC.HStar (HSC.HC (C.str ("X:  v  w  " ++ C.LF)%string) 0 0 0 C.fresh 0 []) c /\ HSC.h_fs c = [(C.str "X", C.str "v  w")].
Proof.
  eexists. split; [eapply HSC.HS1; [eapply HSC.HLine; [vm_compute; reflexivity|vm_compute; repeat eexists]|apply HSC.HS0]|].
  vm_compute. reflexivity.
Qed.
