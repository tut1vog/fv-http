(** * IV1294, IV1295 (file LineSeen): what nginx's parser has of the first line
      of any request that a client may write

    [LineRead] is about a line that nginx's parser takes whole.  A client of
    RFC 9112 may write others: a method in small letters, or a target that
    nginx does not know.  Such a line is refused, at one of its octets.

    The line is "m SP t SP HTTP/ ...", and in [m] and [t] there is no SP, CR
    or LF.  That is all that is used of it.

    - [method_seen] (IV1294): wherever the parser stops, at the end of the
      octets that it has or at an octet that it refuses, [r->method] is HEAD
      just if [m] is.  Only where it waits with four octets or less it may not
      know yet;
    - [never_nine] (IV1295): the whole line is never one in the form of
      HTTP/0.9: a version that the parser finds is 1000 or more, and the
      status of [RL.INVALID_09_METHOD] does not come.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine SpecRequestLineProps.
Import ListNotations.
Local Open Scope Z_scope.

Definition blank (c : Z) : bool := (c =? 32) || (c =? 13) || (c =? 10).
Definition HEAD : list Z := str "HEAD"%string.
Lemma head_only l : mval l = M_HEAD <-> l = HEAD.
Proof.
  unfold mval, method_of. split; [|intros ->; reflexivity]. unfold methods. cbn [lookup].
  repeat match goal with |- context [if leqb l ?n then _ else _] => let E := fresh in destruct (leqb l n) eqn:E; [apply leqb_eq in E; subst l; first [reflexivity|discriminate]|] end. discriminate.
Qed.

Section LINE.
(** [bs]: what the parser has; [a]: where the method ends, if it is there. *)
Variables (bs M : list Z).
Local Abbreviation a := (blen M).
Hypotheses (Ma : 1 <= a) (Mb : forall i, 0 <= i < a -> blank (B M i) = false).
Hypotheses (Bm : forall i, 0 <= i < a -> i < blen bs -> B bs i = B M i) (Bs : a < blen bs -> B bs a = 32).
Lemma no_lines p : 0 <= p -> p <= blen bs -> allb (fun c => (c =? 13) || (c =? 10)) bs 0 p -> p = 0.
Proof.
  intros P0 Pl A. destruct (Z.eq_dec p 0) as [|N]; [assumption|exfalso]. specialize (A 0 ltac:(lia)). cbv beta in A. rewrite Bm in A by lia. specialize (Mb 0 ltac:(lia)). unfold blank in Mb. rewrite <- orb_assoc, A, orb_true_r in Mb. discriminate Mb.
Qed.
Lemma mchar_not c : is_mchar c = true -> c <> 32.
Proof. intros H ->. discriminate H. Qed.
(** Where the method is behind. *)
Lemma past_method s k : blen bs < k \/ k <= blen bs -> s_q s <> QStart -> s_q s <> QMethod -> k <= blen bs -> Ia bs 0 k s -> s_method s = mval M.
Proof.
  intros _ N1 N2 Kl I.
  assert (G : exists b e, s_rs s = PAt b /\ s_me s = PAt e /\ 0 <= b <= e /\ e + 1 < k /\ allb is_mchar bs b (e + 1) /\ B bs (e + 1) = 32 /\ s_method s = mval (sub bs b (e + 1)) /\ allb (fun c => (c =? 13) || (c =? 10)) bs 0 b)
    by (unfold Ia in I; destruct (s_q s); try contradiction; try congruence; exact I).
  destruct G as (b & e & _ & _ & L & Lk & Al & Sp & -> & Cr). apply no_lines in Cr; [|lia|lia]. subst b.
  assert (Q : e + 1 = a).
  { destruct (Z.lt_trichotomy (e + 1) a) as [X|[X|X]]; [exfalso|exact X|exfalso].
    - rewrite Bm in Sp by lia. specialize (Mb (e + 1) ltac:(lia)). rewrite Sp in Mb. discriminate Mb.
    - specialize (Al a ltac:(lia)). rewrite Bs in Al by lia. discriminate Al. }
  f_equal. rewrite Q. unfold sub. rewrite Z.sub_0_r. cbn [Z.to_nat skipn]. unfold blen in *. rewrite Nat2Z.id.
  apply (nth_ext _ _ 0 0); [rewrite length_firstn; lia|]. intros n Ln. rewrite length_firstn in Ln. specialize (Bm (Z.of_nat n) ltac:(lia) ltac:(lia)). unfold B in Bm. rewrite Nat2Z.id in Bm. rewrite nth_firstn. destruct (Nat.ltb_spec n (length M)); [exact Bm|lia].
Qed.
Lemma heads_past s k : s_q s <> QStart -> s_q s <> QMethod -> k <= blen bs -> Ia bs 0 k s -> (s_method s = M_HEAD <-> M = HEAD).
Proof. intros N1 N2 K I. rewrite (past_method s k ltac:(lia) N1 N2 K I). apply head_only. Qed.
Lemma err_keeps k s c rc s' : step bs k s c = RErr rc s' -> s_method s' = s_method s.
Proof. unfold_step. intros S. destruct (s_q s); step_cases S; try discriminate S; injection S as _ <-; reflexivity. Qed.
Lemma done_keeps k s c s' : step bs k s c = RDone s' -> s_method s' = s_method s /\ s_q s <> QStart /\ s_q s <> QMethod.
Proof. unfold_step. intros S. destruct (s_q s) eqn:Q; step_cases S; try discriminate S; injection S as <-; repeat split; discriminate. Qed.
(** IV1294 *)
Theorem method_seen : let r := parse bs 0 fresh in (r_rc r = NGX_AGAIN -> s_q (r_st r) <> QStart /\ 5 <= blen bs) -> (s_method (r_st r) = M_HEAD <-> M = HEAD).
Proof.
  cbv zeta. unfold parse. cbn [Z.to_nat skipn]. pose proof (Zle_0_nat (length bs)) as Bz. fold (blen bs) in Bz.
  pose proof (run_inv bs (Ia bs 0) (fun k s s' Hk H S => step_Ia bs 0 k s s' Hk H S) (Z.to_nat (blen bs)) 0 fresh ltac:(f_equal; lia) ltac:(lia) ltac:(split; [lia|]; split; [reflexivity|apply allb_nil])) as I.
  cbn [Z.to_nat skipn] in I. destruct (run bs 0 bs fresh) as [k s|k s|rc s]; cbn [finish r_rc r_st]; intros Ag.
  - destruct I as (-> & I). destruct (Ag eq_refl) as (Ns & L5). destruct (s_q s) eqn:Q; try (apply (heads_past s (blen bs)); [rewrite Q; discriminate|rewrite Q; discriminate|lia|exact I]); [congruence|].
    unfold Ia in I. rewrite Q in I. destruct I as (b & _ & Lb & Al & Me & Cr). apply no_lines in Cr; [|lia|lia]. subst b. rewrite Me. split; [discriminate|]. intros Em. exfalso.
    assert (Ea : a = 4) by (rewrite Em; reflexivity). specialize (Al 4 ltac:(lia)). rewrite <- Ea, Bs in Al by lia. discriminate Al.
  - destruct I as (s1 & Lk & I & S). destruct (done_keeps _ _ _ _ S) as (Me & N1 & N2). assert (Q : s_method (set_q match s_re s with PNull => set_re s (PAt k) | _ => s end QStart) = s_method s1) by (destruct (s_re s); exact Me). rewrite Q. exact (heads_past s1 k N1 N2 ltac:(lia) I).
  - destruct I as (k & s1 & Lk & I & S). rewrite (err_keeps _ _ _ _ _ S). destruct (s_q s1) eqn:Q; try (apply (heads_past s1 k); [rewrite Q; discriminate|rewrite Q; discriminate|lia|exact I]); unfold Ia in I; rewrite Q in I.
    + destruct I as (_ & Me & Cr). apply no_lines in Cr; [|lia|lia]. subst k. rewrite Me. split; [discriminate|]. intros Em. exfalso.
      rewrite Bm in S by lia. rewrite Em in S. unfold step in S. rewrite Q in S. discriminate S.
    + destruct I as (b & _ & Lb & Al & Me & Cr). apply no_lines in Cr; [|lia|lia]. subst b. rewrite Me. split; [discriminate|]. intros Em. exfalso.
      assert (Ea : a = 4) by (rewrite Em; reflexivity). assert (K4 : k <= 4) by (destruct (Z.le_gt_cases k 4) as [|G]; [assumption|]; specialize (Al 4 ltac:(lia)); rewrite <- Ea, Bs in Al by lia; discriminate Al).
      unfold step in S. rewrite Q in S. destruct (Z.eq_dec k 4) as [->|N4].
      * rewrite <- Ea, Bs in S by lia. cbn [Z.eqb Pos.eqb] in S. destruct (method_of _); discriminate S.
      * rewrite Bm in S by lia. rewrite Em in S. assert (Ck : k = 1 \/ k = 2 \/ k = 3) by lia. destruct Ck as [->|[->| ->]]; discriminate S.
Qed.

(** ** The version *)
Variable b : Z.
Hypotheses (Tb : a + 1 < b) (Bt : forall i, a < i < b -> blank (B bs i) = false) (Be : B bs b = 32) (Bh : B bs (b + 1) = 72) (Lb : b + 1 < blen bs).
Definition Iv (k : Z) (s : st) : Prop := 0 <= s_minor s /\ match s_q s with
  | QStart => k = 0 | QMethod => 0 < k <= a | QSpUri | QSpHost => k = a + 1 | QHttp09 => k = b + 1
  | QH | QHT | QHTT | QHTTP | QFirstMajor => b + 1 < k
  | QMajor | QFirstMinor | QMinor | QSpAfterDigit | QAlmost => b + 1 < k /\ s_major s = 1
  | _ => a + 1 < k <= b end.
Lemma not_blank c : blank c = false -> (c =? 32) = false /\ (c =? 13) = false /\ (c =? 10) = false.
Proof. unfold blank. rewrite !orb_false_iff. tauto. Qed.
Lemma digit_pos c : is_digit c = true -> 0 <= c - 48. Proof. unfold is_digit. intros H. zb. lia. Qed.
Lemma major_one x c : x = 1 -> is_digit c = true -> (1 <? (x * 10 + (c - 48)) mod 65536) = true.
Proof. intros -> H. unfold is_digit in H. zb. rewrite Z.mod_small by lia. apply Z.ltb_lt. lia. Qed.
Lemma places k : 0 <= k < blen bs -> (k < a /\ blank (B bs k) = false) \/ (k = a /\ B bs k = 32) \/ (a < k < b /\ blank (B bs k) = false) \/ (k = b /\ B bs k = 32) \/ (k = b + 1 /\ B bs k = 72) \/ b + 1 < k.
Proof.
  intros K. destruct (Z.lt_trichotomy k a) as [L|[->|L]]; [left; split; [exact L|rewrite Bm by lia; apply Mb; lia]|right; left; split; [reflexivity|apply Bs; lia]|]. right. right.
  destruct (Z.lt_trichotomy k b) as [L1|[->|L1]]; [left; split; [lia|apply Bt; lia]|right; left; auto|]. right. right. destruct (Z.eq_dec k (b + 1)) as [->|]; [left; auto|right; lia].
Qed.
Ltac at_place P := destruct P as [(? & P)|[(? & P)|[(? & P)|[(? & P)|[(? & P)|P]]]]]; try lia; try (apply not_blank in P; destruct P as (? & ? & ?)).
Lemma step_Iv k s s' : 0 <= k < blen bs -> Iv k s -> step bs k s (B bs k) = RCont s' -> Iv (k + 1) s'.
Proof.
  intros K (Mi & I) S. pose proof (places k K) as P. set (c := B bs k) in *. clearbody c. unfold Iv.
  destruct (s_q s) eqn:Q; at_place P; revert S; unfold_step; rewrite Q; intros S; try (subst c; cbn in S); step_cases S; try discriminate S; injection S as <-; st_simpl; rewrite ?Q;
    repeat match goal with H : (c =? ?x) = false, H' : (c =? ?x) = true |- _ => rewrite H in H'; discriminate H' | H : (c =? ?x) = false, H' : (c =? ?x) || _ = true |- _ => rewrite H in H'; cbn [orb] in H' end; try congruence;
    try (match goal with E : Z.odd _ = true |- _ => vm_compute in E; discriminate E end);
    repeat match goal with H : negb _ = false |- _ => apply negb_false_iff in H end; try (match goal with H : is_digit c = true |- _ => pose proof (digit_pos c H) end);
    try (match goal with H : (1 <? (s_major s * 10 + _) mod 65536) = false |- _ => rewrite (major_one _ c (proj2 I)) in H by assumption; discriminate H end); zb; try (split; [lia|]); try lia.
Qed.
(** IV1295 *)
Theorem never_nine : let r := parse bs 0 fresh in r_rc r <> INVALID_09_METHOD /\ forall v, r_version r = Some v -> 1000 <= v.
Proof.
  cbv zeta. unfold parse. cbn [Z.to_nat skipn]. pose proof (Zle_0_nat (length bs)) as Bz. fold (blen bs) in Bz.
  pose proof (run_inv bs Iv (fun k s s' Hk H S => step_Iv k s s' Hk H S) (Z.to_nat (blen bs)) 0 fresh ltac:(f_equal; lia) ltac:(lia) ltac:(split; [cbn; lia|reflexivity])) as I.
  cbn [Z.to_nat skipn] in I. destruct (run bs 0 bs fresh) as [k s|k s|rc s]; cbn [finish r_rc r_version].
  - split; [discriminate|intros v Q; discriminate Q].
  - destruct I as (s1 & Lk & (Mi & I) & S). assert (V : 1000 <= s_major s * 1000 + s_minor s).
    { pose proof (places k ltac:(lia)) as P. pose proof (done_lf _ _ _ _ S) as C. destruct P as [(? & P)|[(? & P)|[(? & P)|[(? & P)|[(? & P)|P]]]]]; try (rewrite C in P; discriminate P).
      revert S. unfold_step. destruct (s_q s1) eqn:Q; try lia; intros S; step_cases S; try discriminate S; injection S as <-; st_simpl; lia. }
    split; [|intros v [= <-]; exact V]. destruct (Z.eqb_spec (s_major s * 1000 + s_minor s) 9); [lia|discriminate].
  - destruct I as (k & s1 & _ & _ & S). split; [|discriminate]. revert S. unfold_step. intros S. destruct (s_q s1); step_cases S; try discriminate S; injection S as <- _; discriminate.
Qed.
End LINE.
