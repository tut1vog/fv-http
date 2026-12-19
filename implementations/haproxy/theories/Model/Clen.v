(** * [HapHeaders.cl_parse] without fuel, in the order the C code reads.

    [http_parse_cont_len_header] (src/http.c:788) is modelled in
    [FvHttp.HapHeaders] by [cl_parse], [cl_loop], [cl_digits] and
    [cl_tail]; the first three carry fuel.  This file gives structural
    versions and shows they agree:

    - [dig] is [cl_digits] on any fuel larger than the input
      ([cl_digits_dig]);
    - with an earlier Content-Length ([prev = Some _]) the result is always
      [None], because [rej_cl_dup] is set ([cl_loop_some]);
    - with none, [cl_loop] is [loop0]: blanks, one word of digits, blanks,
      and the end; a comma leads to a second word, which [rej_cl_dup]
      refuses ([cl_loop_none]). *)
From Stdlib Require Import List Bool ZArith NArith Lia.
From FvHttp Require Import Bytes HapReqLine HapHeaders.
Import ListNotations.

Fixpoint dig (first : bool) (cl : N) (w : bytes) (x : bytes) : option (N * bytes * bytes) :=
  match x with
  | c :: x' =>
      if is_dig c then
        if (cl =? 0)%N && negb first && rej_cl_lead_zero then None
        else if (ullong_max / 10 <? cl)%N then None
        else if (ullong_max <? cl * 10 + dval c)%N then None
        else dig false (cl * 10 + dval c)%N (c :: w) x'
      else if first then None else Some (cl, rev w, x)
  | [] => if first then None else Some (cl, rev w, [])
  end.

Lemma cl_digits_dig f first cl w x : (length x < f)%nat ->
  cl_digits f first cl w x = dig first cl w x.
Proof.
  revert f first cl w. induction x as [|c x IH]; intros f first cl w Hf;
    destruct f as [|f]; try (cbn in Hf; lia); [reflexivity|].
  cbn [cl_digits dig]. destruct (is_dig c); [|reflexivity].
  destruct (_ && _); [reflexivity|]. destruct (_ <? _)%N; [reflexivity|].
  destruct (_ <? _)%N; [reflexivity|]. apply IH. cbn in Hf. lia.
Qed.

Fixpoint loop0 (x : bytes) : option (N * bytes) :=
  match x with
  | [] => None
  | c :: x' =>
      if hap_lws c then loop0 x'
      else match dig true 0 [] x with
           | None => None
           | Some (cl, w, r) =>
               match cl_tail r with
               | Some (false, _) => Some (cl, w)
               | _ => None
               end
           end
  end.

Lemma cl_loop_some f b x : cl_loop f (Some b) x = None.
Proof.
  revert b x. induction f as [|f IH]; intros b x; [reflexivity|].
  destruct x as [|c x]; [reflexivity|]. cbn [cl_loop].
  destruct (hap_lws c); [apply IH|].
  destruct (cl_digits _ _ _ _ _) as [[[cl w] r]|]; [|reflexivity].
  destruct (cl_tail r) as [[more r']|]; [|reflexivity].
  unfold rej_cl_dup. rewrite orb_true_r. reflexivity.
Qed.

Lemma cl_loop_none f x : (length x < f)%nat -> cl_loop f None x = loop0 x.
Proof.
  revert f. induction x as [|c x IH]; intros f Hf; destruct f as [|f]; try (cbn in Hf; lia);
    [reflexivity|].
  cbn [cl_loop loop0]. destruct (hap_lws c); [apply IH; cbn in Hf; lia|].
  rewrite cl_digits_dig by (cbn; lia).
  destruct (dig true 0 [] (c :: x)) as [[[cl w] r]|]; [|reflexivity].
  destruct (cl_tail r) as [[[|] r']|]; [|reflexivity|reflexivity].
  apply cl_loop_some.
Qed.

Lemma cl_parse_none v :
  cl_parse None v = match loop0 v with Some (cl, w) => Some (cl, w, true) | None => None end.
Proof. unfold cl_parse. rewrite cl_loop_none by lia. destruct (loop0 v) as [[]|]; reflexivity. Qed.

Lemma cl_parse_some b v : cl_parse (Some b) v = None.
Proof. unfold cl_parse. rewrite cl_loop_some. reflexivity. Qed.

(** Facts the C proof uses step by step. *)
Lemma loop0_lws c x : hap_lws c = true -> loop0 (c :: x) = loop0 x.
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Lemma loop0_word c x : hap_lws c = false ->
  loop0 (c :: x) = match dig true 0 [] (c :: x) with
                   | None => None
                   | Some (cl, w, r) => match cl_tail r with Some (false, _) => Some (cl, w) | _ => None end
                   end.
Proof. intros H. cbn [loop0]. rewrite H. reflexivity. Qed.

Lemma cl_tail_lws c x : hap_lws c = true -> cl_tail (c :: x) = cl_tail x.
Proof. intros H. cbn. rewrite H. reflexivity. Qed.
