(** * Rows closed in the third requirements audit.

    [validation/results/requirements-audit-3.md] re-checks every row the
    second audit left PARTIAL, NOT CAPTURED or generator-only.  Most were
    closed by later work; this file closes two more:

    - RFC 9111 §1 / RFC 9110 §3.8: "a cache cannot be used while acting as
      a tunnel".  A tunnel starts with a 2xx to CONNECT or a 101
      (RFC 9110 §9.3.6, §7.8); neither response is ever stored
      ([tunnel_not_stored]), so nothing a cache holds comes from a tunnel.
    - RFC 9110 §14.4, §15.5.17: a 416 to a byte-range request SHOULD carry
      "Content-Range: bytes */len".  [range_answer] puts the range
      decision and the response generators together; every 416 it gives
      carries that field, readable back ([range_416_content_range]). *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Cache Origin.
Import ListNotations.

(** ** Caches and tunnels *)

Theorem tunnel_not_stored c q fs :
  (forall status, may_store c s_CONNECT status q fs = false) /\
  (forall m, may_store c m 101 q fs = false).
Proof.
  split.
  - intros status. unfold may_store.
    replace (get_or_head s_CONNECT) with false by (vm_compute; reflexivity). reflexivity.
  - intros m. unfold may_store. replace (is_1xx_c 101) with true by reflexivity.
    destruct (get_or_head m); reflexivity.
Qed.

(** ** The response to a range request *)

Definition unsat_fields (len : nat) : list field :=
  [(s_Content_Range, content_range (CRUnsat len))].

(** [bst]: the status of the response without Range; only a 200 becomes a
    206 or 416 (§14.2). *)
Definition range_answer (bst : nat) (supports honor : bool) (m : bytes) (range_vals : list bytes)
  (base : list field) (ctype : option bytes) (bnd rep : bytes) : nat * list field * bytes :=
  match range_decision (supports && (bst =? 200)) honor m range_vals (length rep) with
  | RFull => (bst, base, rep)
  | RPartial rs =>
      match resp_206 false base ctype bnd rep rs with
      | Some (fs, b) => (206, fs, b)
      | None => (416, unsat_fields (length rep), [])
      end
  | RUnsatisfiable => (416, unsat_fields (length rep), [])
  end.

Theorem range_416_content_range bst supports honor m vs base ctype bnd rep fs b :
  bst <> 416 -> range_answer bst supports honor m vs base ctype bnd rep = (416, fs, b) ->
  fs = unsat_fields (length rep) /\ b = [] /\
  parse_content_range (content_range (CRUnsat (length rep))) = Some (CRUnsat (length rep)).
Proof.
  unfold range_answer. intros Hb H.
  assert (R : parse_content_range (content_range (CRUnsat (length rep))) = Some (CRUnsat (length rep)))
    by (apply content_range_roundtrip; exact I).
  destruct (range_decision (supports && (bst =? 200)) honor m vs (length rep)) as [|rs|].
  - injection H as E. contradiction.
  - destruct (resp_206 false base ctype bnd rep rs) as [[fs' b']|].
    + injection H as E. discriminate E.
    + injection H as <- <-. auto.
  - injection H as <- <-. auto.
Qed.

(** Only the unsatisfiable decision gives 416: a satisfiable range always
    gets its 206 ([resp_206] is [None] only for no ranges). *)
Theorem range_416_only_unsat bst supports honor m vs base ctype bnd rep fs b :
  bst <> 416 -> range_answer bst supports honor m vs base ctype bnd rep = (416, fs, b) ->
  range_decision (supports && (bst =? 200)) honor m vs (length rep) = RUnsatisfiable \/
  range_decision (supports && (bst =? 200)) honor m vs (length rep) = RPartial [].
Proof.
  unfold range_answer. intros Hb H.
  destruct (range_decision (supports && (bst =? 200)) honor m vs (length rep)) as [|rs|]; [injection H as E; contradiction| |auto].
  destruct rs as [|r rs]; [auto|]. unfold resp_206 in H.
  destruct (resp_206_parts false base ctype bnd rep (r :: rs)). injection H as E. discriminate E.
Qed.

(** §14.2: Range changes nothing in a response that is not a 200. *)
Theorem range_only_on_200 bst supports honor m vs base ctype bnd rep : bst <> 200 ->
  range_answer bst supports honor m vs base ctype bnd rep = (bst, base, rep).
Proof.
  intros H. unfold range_answer, range_decision. apply Nat.eqb_neq in H. rewrite H, andb_false_r. reflexivity.
Qed.
