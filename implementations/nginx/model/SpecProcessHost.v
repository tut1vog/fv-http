(** * IV45: ngx_http_process_host, a model of its outcomes

    Independent of C, CompCert and VST, and of fv-http's reference reader.

    C contract (nginx-1.31.10, src/http/ngx_http_request.c:1866):
      ngx_int_t ngx_http_process_host(ngx_http_request_t *r,
                                      ngx_table_elt_t *h, ngx_uint_t offset);
    Six ways to end, kept apart because only two of the refusals are about
    the request: [HoDup] and [HoBad].  [HoMem] (no memory for the
    lowercased copy) and [HoVs] ([ngx_http_set_virtual_server] fails) are
    about the server.  The VST proof is
    proofs/ngx_http_process_host-proof/Verif_process_host.v. *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecHost.
Import ListNotations.
Local Open Scope Z_scope.

Inductive hout :=
| HoSet   (* accepted; [headers_in.server] and [port] become this host's *)
| HoKeep  (* accepted; the server name was set before (by the request line) and stays *)
| HoDup   (* a second Host line: 400 *)
| HoBad   (* [ngx_http_validate_host] declines: 400 *)
| HoMem   (* it found no memory: 500 *)
| HoVs.   (* no virtual server could be selected: the callee ended the request *)

(** [set]: [r->headers_in.host] is not NULL at entry; [v]: the value's
    bytes; [srv]: [r->headers_in.server.len] is not 0; [mem], [vs]: the
    allocation and [ngx_http_set_virtual_server] succeed. *)
Definition process_host (set : bool) (v : list Z) (srv mem vs : bool) : hout :=
  if set then HoDup
  else match host_model v with
       | None => HoBad
       | Some (_, _, up) =>
           if up && negb mem then HoMem
           else if srv then HoKeep
           else if vs then HoSet else HoVs
       end.

Definition ho_ok (o : hout) : bool := match o with HoSet | HoKeep => true | _ => false end.

(** The returned code: NGX_OK or NGX_ERROR. *)
Definition ho_ret (o : hout) : Z := if ho_ok o then NGX_OK else NGX_ERR.

(** The ends that are not about the request's bytes. *)
Definition ho_env (o : hout) : bool := match o with HoMem | HoVs => true | _ => false end.

(** Without those, the call accepts exactly when no Host line came before
    and the value passes the check; the server name does not matter. *)
Theorem process_host_ok set v srv mem vs : ho_env (process_host set v srv mem vs) = false ->
  ho_ok (process_host set v srv mem vs) =
  negb set && match host_model v with Some _ => true | None => false end.
Proof.
  unfold process_host. destruct set; [reflexivity|]. destruct (host_model v) as [[[h p] up]|]; [|reflexivity].
  destruct (up && negb mem); [discriminate|]. destruct srv; [reflexivity|]. destruct vs; [reflexivity|discriminate].
Qed.

(** ** The effective server name *)

Definition lowered_name (v : list Z) (h : Z) : list Z := map tolower (firstn (Z.to_nat h) v).

(** What [ngx_http_validate_host] leaves in the string: the name without
    port and final dot, in lower case. *)
Definition name_of (v : list Z) : option (list Z) :=
  match host_model v with Some (h, _, _) => Some (lowered_name v h) | None => None end.

Lemma step_bounds n i c a a' : 0 <= i < n -> 0 <= dot a -> 0 <= hl a <= n -> step i c a = Some a' ->
  0 <= dot a' /\ 0 <= hl a' <= n.
Proof.
  intros Hi Hd Hh E. unfold step, name_step, lit_step, dot_step in E.
  destruct (st a);
    repeat match type of E with
           | (if ?b then _ else _) = _ => destruct b
           end; try discriminate E; injection E as <-; cbn [dot hl set_up set_hl set_st set_dot set_port]; lia.
Qed.

Lemma run_bounds n : forall s i a a', 0 <= i -> i + Z.of_nat (length s) <= n -> 0 <= dot a -> 0 <= hl a <= n ->
  run i s a = Some a' -> 0 <= dot a' /\ 0 <= hl a' <= n.
Proof.
  induction s as [|c s IH]; intros i a a' Hi Hn Hd Hh E; cbn [run length] in *; [injection E as <-; lia|].
  destruct (step i c a) as [a1|] eqn:S1; [|discriminate].
  destruct (step_bounds n i c a a1 ltac:(lia) Hd Hh S1) as [D1 H1]. apply (IH (i + 1) a1 a'); try lia. exact E.
Qed.

Lemma run_port : forall s i a a', 0 <= port a <= 65535 -> run i s a = Some a' -> 0 <= port a' <= 65535.
Proof.
  induction s as [|c s IH]; intros i a a' H E; cbn [run] in E; [injection E as <-; exact H|].
  destruct (step i c a) as [a1|] eqn:S1; [|discriminate]. apply (IH (i + 1) a1 a'); [|exact E].
  unfold step, name_step, lit_step, dot_step, is_digit in S1.
  destruct (st a);
    repeat match type of S1 with
           | (if ?b then _ else _) = _ => let B := fresh "B" in destruct b eqn:B
           end; try discriminate S1; injection S1 as <-; cbn [port set_up set_hl set_st set_dot set_port]; try exact H.
  apply andb_true_iff in B as [B _]. apply Z.leb_le in B. apply Z.ltb_ge in B0. lia.
Qed.

Theorem host_model_port v h p u : host_model v = Some (h, p, u) -> 0 <= p <= 65535.
Proof.
  unfold host_model. destruct (run 0 v _) as [a|] eqn:R; [|discriminate].
  apply run_port in R; [|cbn; lia]. unfold finish. destruct (st a); try discriminate;
    destruct (_ =? 0); try discriminate; intros E; injection E as _ <- _; exact R.
Qed.

(** An accepted value has a name: at least one byte, inside the value. *)
Theorem host_model_pos v h p u : host_model v = Some (h, p, u) -> 0 < h <= Z.of_nat (length v).
Proof.
  unfold host_model. set (n := Z.of_nat (length v)). destruct (run 0 v (init n)) as [a|] eqn:R; [|discriminate].
  destruct (run_bounds n v 0 (init n) a ltac:(lia) ltac:(unfold n; lia) ltac:(cbn; lia) ltac:(cbn; lia) R) as [D H].
  unfold finish. destruct (st a); try discriminate;
    destruct (dot a =? hl a - 1) eqn:Ed; destruct (_ =? 0) eqn:Z0; try discriminate; intros E; injection E as <- _ _;
    apply Z.eqb_neq in Z0; try apply Z.eqb_eq in Ed; lia.
Qed.

Theorem name_nonempty v n : name_of v = Some n -> n <> [].
Proof.
  unfold name_of. destruct (host_model v) as [[[h p] u]|] eqn:E; [|discriminate]. intros H. injection H as <-.
  apply host_model_pos in E. intros H0. apply (f_equal (@length Z)) in H0. unfold lowered_name in H0.
  rewrite length_map, length_firstn in H0. cbn in H0. lia.
Qed.

(** A name without an upper-case letter is used in place: no copy is made,
    and the bytes in place are the lower-case name. *)
Lemma step_up i c a a' : step i c a = Some a' -> (up a = true -> up a' = true) /\ (is_upper c = true -> up a' = true).
Proof.
  unfold step, name_step, lit_step, dot_step, set_up, set_st, set_dot, set_hl, set_port.
  destruct (is_upper c) eqn:U.
  - unfold is_upper in U. apply andb_true_iff in U as [U1 U2]. apply Z.leb_le in U1, U2.
    repeat match goal with
    | |- context [match st a with _ => _ end] => destruct (st a)
    | |- context [if ?b then _ else _] => destruct b eqn:?
    end; try discriminate; intros H; injection H as <-; cbn; try (split; auto; fail);
    exfalso; unfold is_digit in *; rewrite ?andb_true_iff, ?Z.leb_le, ?Z.eqb_eq in *; lia.
  - repeat match goal with
    | |- context [match st a with _ => _ end] => destruct (st a)
    | |- context [if ?b then _ else _] => destruct b eqn:?
    end; try discriminate; intros H; injection H as <-; cbn; split; auto; discriminate.
Qed.

Lemma run_up s : forall i a a', run i s a = Some a' -> up a' = false -> up a = false /\ Forall (fun c => is_upper c = false) s.
Proof.
  induction s as [|c s IH]; intros i a a' H U; cbn [run] in H; [injection H as <-; auto|].
  destruct (step i c a) as [a1|] eqn:E; [|discriminate]. destruct (IH _ _ _ H U) as [U1 F].
  destruct (step_up _ _ _ _ E) as [A B]. split.
  - destruct (up a); [rewrite A in U1 by reflexivity; discriminate|reflexivity].
  - constructor; [|exact F]. destruct (is_upper c); [rewrite B in U1 by reflexivity; discriminate|reflexivity].
Qed.

Theorem name_in_place v h p : host_model v = Some (h, p, false) -> lowered_name v h = firstn (Z.to_nat h) v.
Proof.
  unfold host_model. destruct (run 0 v _) as [a|] eqn:R; [|discriminate]. intros H.
  assert (U : up a = false).
  { unfold finish in H. repeat match type of H with
    | match ?x with _ => _ end = _ => destruct x; try discriminate
    end; injection H; congruence. }
  apply run_up in R as [_ F]; [|exact U]. unfold lowered_name.
  assert (G : Forall (fun c => is_upper c = false) (firstn (Z.to_nat h) v)).
  { apply Forall_forall. intros x I. rewrite Forall_forall in F. apply F. rewrite <- (firstn_skipn (Z.to_nat h) v). apply in_or_app. left. exact I. }
  clear - G. induction G as [|c l Hc _ IH]; [reflexivity|]. cbn [map]. rewrite IH. unfold tolower. rewrite Hc. reflexivity.
Qed.

(** [r->headers_in.server] over the two places: [None] is [len = 0].  The
    request line sets it to its host; a Host line sets it only if it is
    not set. *)
Definition line_server (host : option (list Z)) : option (list Z) :=
  match host with Some v => name_of v | None => None end.
Definition host_server (srv : option (list Z)) (v : list Z) : option (list Z) :=
  match srv with Some n => Some n | None => name_of v end.

From Stdlib Require Import String.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Example ex_dup : process_host true (str "a") false true true = HoDup.              Proof. reflexivity. Qed.
Example ex_set : process_host false (str "A.example:80") false true true = HoSet.   Proof. reflexivity. Qed.
Example ex_keep : process_host false (str "b") true true false = HoKeep.            Proof. reflexivity. Qed.
Example ex_bad : process_host false (str "a/b") true true true = HoBad.             Proof. reflexivity. Qed.
Example ex_mem : process_host false (str "A") false false true = HoMem.             Proof. reflexivity. Qed.
Example ex_novs : process_host false (str "a") false false false = HoVs.            Proof. reflexivity. Qed.
Example ex_name : name_of (str "A.example.:80") = Some (str "a.example").           Proof. reflexivity. Qed.
