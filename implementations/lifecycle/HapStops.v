(** * The reference stages stop at the empty line, too

    [cf_stops]: [HeadStop.HeadStops] for the stages [HapHFConn.CF] that the
    witnesses run.  CF waits only where the reference decoder [head_dec]
    has not come to a decision, and with an empty line in the buffer it
    always has.  (For the machine of h1.c the same is proved in
    implementations/haproxy/h1, theorem [MachStop.mach_stops].)  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HapReqLine HapHeaders HapReq PCHapStage.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc.
From FvHapBridge Require Import IVHapCand HeadStop HapNext.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapServerWit HapPartial.
Import ListNotations.

(** ** The header lines *)
Fixpoint last_of (k : hstep_res) : option hst := match k with HNx st => Some st | HEmit _ k' => last_of k' | _ => None end.
Lemma hgo_more tlr f x k : forall s acc, hgo tlr f x k s acc = HMore -> exists st s' acc', last_of k = Some st /\ hrun tlr f st s' acc' x = HMore.
Proof.
  induction k as [st| | |fl k IH]; intros s acc E; cbn [hgo last_of] in *; try discriminate E; [eauto|]. destruct (index tlr s fl) as [[s' o]|]; [exact (IH _ _ E)|discriminate E].
Qed.
Lemma hrun_more tlr f st s acc c x : hrun tlr (S f) st s acc (c :: x) = HMore -> exists st' s' acc', last_of (hstep st c) = Some st' /\ hrun tlr f st' s' acc' x = HMore.
Proof. rewrite hrun_cons. apply hgo_more. Qed.
Definition ended (st : hst) : Prop := match st with HFirst | HL1Lws _ | HL2Lws _ _ => True | _ => False end.
Lemma step_lf st st' : last_of (hstep st LF) = Some st' -> ended st'.
Proof. destruct st; cbn; intros E; try discriminate E; injection E as <-; exact I. Qed.
Lemma step_cr st st' : ended st -> last_of (hstep st CR) = Some st' -> st' = HLastLf.
Proof. destruct st; cbn; intros N E; try contradiction; try discriminate E; injection E as <-; reflexivity. Qed.
Lemma tail_done tlr f st s acc y : ended st -> 2 <= f -> hrun tlr f st s acc (CR :: LF :: y) <> HMore.
Proof.
  intros N L E. destruct f as [|[|f]]; try lia. apply hrun_more in E as (st1 & s1 & a1 & E1 & E). rewrite (step_cr _ _ N E1) in E. apply hrun_more in E as (st2 & s2 & a2 & E2 & _). discriminate E2.
Qed.
Lemma lines_done tlr y x : forall f st s acc, length (x ++ lf_cr_lf ++ y) <= f -> hrun tlr f st s acc (x ++ lf_cr_lf ++ y) <> HMore.
Proof.
  induction x as [|c x IH]; intros f st s acc L E; (destruct f as [|f]; [exfalso; revert L; rewrite ?length_app; cbn; lia|]).
  - cbn [app lf_cr_lf] in *. apply hrun_more in E as (st1 & s1 & a1 & E1 & E). refine (tail_done _ _ _ _ _ _ (step_lf _ _ E1) _ E). cbn in L. lia.
  - cbn [app] in *. apply hrun_more in E as (st1 & s1 & a1 & _ & E). refine (IH _ _ _ _ _ E). cbn [length] in L. lia.
Qed.

(** ** The request line *)
Definition begun_q (st : qst) : Prop := match st with QBefore | QBeforeCR => False | _ => True end.
Lemma qstep_cases st c : begun_q st -> match qstep st c with QNext st' => begun_q st' /\ c <> LF | QLine _ _ _ => c = LF | QInv => True end.
Proof. destruct st; try contradiction; intros _; destruct c; cbn; auto; try (split; [exact I|discriminate]). Qed.
Definition Tail (y r : bytes) : Prop := r = CR :: LF :: y \/ exists x, r = x ++ lf_cr_lf ++ y.
Lemma qrun_done y x : forall f st, begun_q st -> length (x ++ lf_cr_lf ++ y) <= f -> match qrun f st (x ++ lf_cr_lf ++ y) with QMore => False | QErr => True | QDone _ r => Tail y r end.
Proof.
  induction x as [|c x IH]; intros f st B L; (destruct f as [|f]; [exfalso; revert L; rewrite ?length_app; cbn; lia|]).
  - cbn [app lf_cr_lf]. rewrite qrun_cons. pose proof (qstep_cases st x0a B) as S. destruct (qstep st x0a); [exfalso; apply (proj2 S); reflexivity|left; reflexivity|exact I].
  - cbn [app] in *. rewrite qrun_cons. pose proof (qstep_cases st c B) as S. destruct (qstep st c); [apply IH; [exact (proj1 S)|cbn [length] in L; lia]|right; exists x; reflexivity|exact I].
Qed.
Lemma first_done c h x y : c <> CR -> c <> LF -> c :: h = x ++ lf_cr_lf ++ y -> match hap_reqline (c :: h) with QMore => False | QErr => True | QDone _ r => Tail y r end.
Proof.
  intros N1 N2 E. unfold hap_reqline. destruct x as [|c0 x]; [injection E as -> _; destruct (N2 eq_refl)|]. injection E as <- ->. rewrite qrun_cons.
  pose proof (qrun_done y x (length (c :: x ++ lf_cr_lf ++ y))) as D.
  assert (S : match qstep QBefore c with QNext st => begun_q st | QLine _ _ _ => False | QInv => True end) by (destruct c; cbn; auto; try (apply N1; reflexivity); apply N2; reflexivity).
  destruct (qstep QBefore c); [apply D; [exact S|cbn [length]; lia]|destruct S|exact I].
Qed.
Theorem decided c h x y : c <> CR -> c <> LF -> c :: h = x ++ lf_cr_lf ++ y -> head_dec (c :: h) <> HdMore.
Proof.
  intros N1 N2 E. pose proof (first_done c h x y N1 N2 E) as Q. unfold head_dec. destruct (hap_reqline (c :: h)) as [[[m u] v] r| |]; [|discriminate|destruct Q].
  assert (H : hap_headers false ix0 r <> HMore).
  { unfold hap_headers. destruct Q as [->|(x' & ->)]; [apply tail_done; [exact I|cbn; lia]|apply lines_done; lia]. }
  destruct (hap_headers false ix0 r) as [s fs x2| |]; [|discriminate|destruct (H eq_refl)].
  cbv zeta. repeat match goal with |- context [match ?b with _ => _ end] => destruct b end; discriminate.
Qed.
Lemma wait_open c h k n x y : c <> CR -> c <> LF -> c :: h = x ++ lf_cr_lf ++ y -> ~ cand_head (c :: h) (HrWait k n).
Proof. intros N1 N2 E H. unfold cand_head in H. pose proof (decided c h x y N1 N2 E) as D. destruct (head_dec (c :: h)); auto. Qed.
Theorem cf_stops : HeadStops unit CF top.
Proof.
  intros h s c r X Y Qh. revert c r X Y. induction Qh as [b|h s d Q IH|h s s' Q IH W _]; intros c r X Y E N1 N2 Eb.
  - cbn. lia.
  - destruct (Nat.lt_ge_cases (sv_next unit s) (length X + 3)) as [L|L]; [exact L|]. exfalso.
    pose proof (quiet_next _ _ _ _ _ cf_ok cf_init 1024 _ _ Q) as Ln. assert (Eh : h = X ++ lf_cr_lf ++ firstn (length h - length X - 3) Y).
    { apply (f_equal (firstn (length h))) in Eb. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Eb. rewrite Eb at 1. rewrite app_assoc, firstn_app, firstn_all2 by (rewrite length_app; cbn; lia). rewrite <- app_assoc. do 3 f_equal. rewrite length_app. cbn [lf_cr_lf length]. lia. }
    destruct h as [|c0 r0]; [cbn in Ln; lia|]. injection E as <- _. pose proof (IH _ _ _ _ eq_refl N1 N2 Eh). lia.
  - destruct W as (Hc & _). subst h. exfalso. exact (wait_open _ _ _ _ _ _ N1 N2 Eb Hc).
Qed.
