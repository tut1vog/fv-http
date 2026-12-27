(** * The text of Content-Length that HAProxy accepts (IV465, IV466)

    A strict grammar reads "05" as five; [http_parse_cont_len_header], as
    [HapHeaders.cl_parse] has it, refuses a leading zero
    (HTTP_HRD_REJ_CL_LEAD_ZERO).  So a value that it accepts is the decimal
    text of its number ([parse_dec]), and the field of a request that
    HAProxy sends has the canonical text [HFProxy.canon_length], stronger
    than the right number that [HFProxy.fq_length] asks for
    ([length_text]).  No axiom. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import HapReqLine HapHeaders HapReq HapFwd.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser.
From IVHF Require HapHF.
From IVLife Require Import HapOutput HapForward HapOptions.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma digits_fuel f : forall g n, n < f -> n < g -> digits f n = digits g n.
Proof.
  induction f as [|f IH]; intros [|g] n Lf Lg; try lia. cbn [digits]. destruct (n <? 10) eqn:E; [reflexivity|]. apply Nat.ltb_ge in E.
  assert (n / 10 < n) by (apply Nat.div_lt; lia). f_equal. apply IH; lia.
Qed.
Lemma digit_back c : is_dig c = true -> Byte.of_nat (48 + (bnat c - 48)) = Some c /\ bnat c - 48 < 10.
Proof. intros H. destruct c; vm_compute in H; try discriminate H; (split; [reflexivity|vm_compute; lia]). Qed.
Lemma dec_snoc n c : 0 < n -> is_dig c = true -> dec (n * 10 + (bnat c - 48)) = dec n ++ [c].
Proof.
  intros P H. destruct (digit_back c H) as (B & L). set (d := bnat c - 48) in *. unfold dec at 1. cbn [digits].
  rewrite <- (Nat.div_unique (n * 10 + d) 10 n d L ltac:(lia)), <- (Nat.mod_unique (n * 10 + d) 10 n d L ltac:(lia)), B.
  replace (n * 10 + d <? 10) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. apply digits_fuel; lia.
Qed.
Lemma dec_one c : is_dig c = true -> dec (bnat c - 48) = [c].
Proof. intros H. destruct c; vm_compute in H; try discriminate H; reflexivity. Qed.
Lemma dval_nat c : N.to_nat (dval c) = bnat c - 48. Proof. unfold dval. rewrite N2Nat.inj_sub, Nat2N.id. reflexivity. Qed.

Lemma digits_text f : forall cl w x cl' w' r, rev w = dec (N.to_nat cl) -> cl_digits f false cl w x = Some (cl', w', r) -> w' = dec (N.to_nat cl').
Proof.
  induction f as [|f IH]; intros cl w x cl' w' r I H; [discriminate|]. cbn [cl_digits] in H. destruct x as [|c x]; [injection H as <- <- _; exact I|]. destruct (is_dig c) eqn:D; [|injection H as <- <- _; exact I].
  destruct (cl =? 0)%N eqn:Z; [discriminate|]. apply N.eqb_neq in Z. cbn [negb andb] in H. destruct (_ <? cl)%N; [discriminate|]. destruct (_ <? _)%N; [discriminate|]. refine (IH _ _ _ _ _ _ _ H).
  cbn [rev]. rewrite I, N2Nat.inj_add, N2Nat.inj_mul, dval_nat. change (N.to_nat 10) with 10. symmetry. apply dec_snoc; [lia|exact D].
Qed.
Lemma first_text f x cl w r : cl_digits f true 0 [] x = Some (cl, w, r) -> w = dec (N.to_nat cl).
Proof.
  destruct f as [|f]; [discriminate|]. cbn [cl_digits]. destruct x as [|c x]; [discriminate|]. destruct (is_dig c) eqn:D; [|discriminate]. rewrite andb_false_r. cbn [andb].
  destruct (_ <? 0)%N; [discriminate|]. destruct (_ <? _)%N; [discriminate|]. apply digits_text. cbn [rev app]. rewrite N.mul_0_l, N.add_0_l, dval_nat. symmetry. exact (dec_one c D).
Qed.
Lemma loop_some f : forall b x, cl_loop f (Some b) x = None.
Proof.
  induction f as [|f IH]; intros b x; [reflexivity|]. cbn [cl_loop]. destruct x as [|c x]; [reflexivity|]. destruct (hap_lws c); [apply IH|]. destruct (cl_digits _ _ _ _ _) as [[[cl w] r]|]; [|reflexivity].
  destruct (cl_tail r) as [[m r']|]; [|reflexivity]. unfold rej_cl_dup. rewrite orb_true_r. reflexivity.
Qed.
Lemma loop_text f : forall x cl w, cl_loop f None x = Some (cl, w) -> w = dec (N.to_nat cl).
Proof.
  induction f as [|f IH]; intros x cl w H; [discriminate|]. cbn [cl_loop] in H. destruct x as [|c x]; [discriminate|]. destruct (hap_lws c); [exact (IH _ _ _ H)|]. destruct (cl_digits _ _ _ _ _) as [[[cl1 w1] r]|] eqn:D; [|discriminate].
  destruct (cl_tail r) as [[m r']|]; [|discriminate]. destruct m; [rewrite loop_some in H; discriminate|]. injection H as <- <-. exact (first_text _ _ _ _ _ D).
Qed.
Theorem parse_dec v cl w b : cl_parse None v = Some (cl, w, b) -> w = dec (N.to_nat cl).
Proof. unfold cl_parse. destruct (cl_loop _ _ _) as [[cl1 w1]|] eqn:E; [|discriminate]. intros H. injection H as <- <- _. exact (loop_text _ _ _ _ E). Qed.

(** The client's field, and so HAProxy's, once HAProxy has taken the
    request. *)
Theorem length_text p c q a : Sent p c q a -> field_values s_content_length (req_fields q) = [] \/ field_values s_content_length (req_fields q) = [dec (length (req_body q))].
Proof.
  intros [Ok (s & Hi) _ _ _ _ _ _ _]. pose proof (index_all_cl _ _ _ _ _ Hi) as Hc. cbn [ix0 ix_clen] in Hc. destruct Hc as [[E _]|(v & cl & w & E1 & E2 & _)]; [left; exact E|right].
  destruct (ser_parts q Ok) as (_ & _ & _ & _ & Cl & _). unfold cl_ok in Cl. rewrite E1 in Cl |- *. apply andb_true_iff in Cl as [M Cl]. apply Nat.eqb_eq in Cl. apply matchb_spec in M. destruct (digits_clean v M) as [Nv Dv].
  pose proof (HapHF.cl_parse_word v cl w Nv Dv E2) as ->. destruct (cl_parse_w _ _ _ E2) as [_ V]. rewrite (parse_dec _ _ _ _ E2) at 1. rewrite <- V, Cl. reflexivity.
Qed.
