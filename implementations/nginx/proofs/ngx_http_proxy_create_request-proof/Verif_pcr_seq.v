(** * Cutting the function body into pieces

    clightgen nests the statements of the function's block to the right:
    [Ssequence s1 (Ssequence s2 ...)], each [si] one C statement.  [spine]
    lists them; a piece of the body is [rk (piece i j) c], the statements
    [i .. j-1] followed by whatever comes after ([c]).  The main proof is
    long, so its straight-line pieces are proved as separate lemmas of the
    form [forall c R, semax Delta Q c R -> semax Delta P (rk piece c) R]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request.

Fixpoint spine (s : statement) : list statement :=
  match s with Ssequence a b => a :: spine b | _ => [s] end.

Fixpoint rk (l : list statement) (c : statement) : statement :=
  match l with [] => c | x :: l' => Ssequence x (rk l' c) end.

Definition items : list statement := spine (fn_body f_ngx_http_proxy_create_request).

(** [piece i j]: the C statements [i .. j-1] of the body, counted from 0. *)
Definition piece (i j : nat) : list statement := firstn (j - i) (skipn i items).

Lemma rk_app l1 l2 c : rk (l1 ++ l2) c = rk l1 (rk l2 c).
Proof. induction l1 as [|x l1 IH]; simpl; congruence. Qed.
