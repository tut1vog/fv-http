(** What the HTTP/1.1 client puts on a connection: the one request of the
    command line, whole, as often as asked and never more. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFClientConn HFClientRead RefClient RefOutbound RefTransport RefUser.
Import ListNotations.

Section Text.
Variables (w : bytes) (q : request) (total : nat).
Hypothesis C : check_q w = Some q.
Definition copies n := concat (repeat w n).
Lemma copies_more n : copies (S n) = copies n ++ w.
Proof. unfold copies. replace (S n) with (n + 1) by lia. rewrite repeat_app, concat_app. cbn. now rewrite app_nil_r. Qed.
Record texted n k : Prop := {
  tx_out : c_out k ++ c_left k = copies n;
  tx_sent : c_sent k = repeat q n }.
Lemma text_quiet n k ev : (forall x, ev <> Start x) -> texted n k -> texted n (client k ev).
Proof.
  intros N [A B]. assert (S' : c_sent (client k ev) = repeat q n) by (rewrite no_start; auto).
  split; [|exact S']. unfold client. destruct (c_mode k), ev; try exact A; try (now destruct (N u));
    try (cbn [c_out c_left]; rewrite <- app_assoc, firstn_skipn; exact A);
    try (destruct (c_end k); try destruct e; exact A);
    try (unfold poll; destruct (c_wait k); [exact A|]; destruct (client_says _ _ _ _); exact A).
Qed.
Lemma text_paced n k ev : (forall x, ev <> Start x) -> texted n k -> texted n (paced_client k ev).
Proof. intros N T. destruct ev; try (now apply text_quiet). now destruct (N u). Qed.
Lemma text_poll n k : texted n k -> texted n (fst (guarded_poll k)).
Proof.
  intros T. unfold guarded_poll. assert (P : texted n (paced_client k Poll)) by (apply text_paced; [discriminate|exact T]).
  destruct (nth_error _ _) as [[i r]|]; [|exact P]. destruct (unsafe_reuse r); [|exact P]. apply text_paced; [discriminate|exact P].
Qed.
Lemma text_start n k : texted n k -> texted n (paced_client k (Start w)) /\ c_left (paced_client k (Start w)) = c_left k \/ texted (S n) (paced_client k (Start w)).
Proof.
  intros [A B]. cbn [paced_client]. destruct (may_start k); [|left; split; [now split|reflexivity]]. unfold client.
  destruct (c_mode k) eqn:M; try (left; split; [now split|reflexivity]).
  - destruct (ready k) eqn:R; [|left; split; [now split|reflexivity]]. rewrite C. right.
    destruct (ready_ok _ R) as (_ & L & _). rewrite L, app_nil_r in A. split; cbn [enqueue c_out c_left c_sent].
    + now rewrite A, copies_more.
    + rewrite B. replace (S n) with (n + 1) by lia. now rewrite repeat_app.
  - destruct (ready k) eqn:R; [|left; split; [now split|reflexivity]]. unfold ready in R. rewrite M in R. discriminate.
Qed.
Definition stage u := exists n, texted n (u_conn u) /\ n + length (u_todo u) <= total /\ Forall (eq w) (u_todo u).
Lemma stage_receive u : stage u -> stage (snd (user_receive u)).
Proof.
  intros (n & T & L & F). unfold user_receive. assert (Ab : forall k, texted n k -> texted n (paced_client k Abort)) by (intros; apply text_paced; [discriminate|assumption]).
  destruct (u_fault u); [exists n; split; [now apply Ab|auto]|].
  destruct (c_wait (u_conn u)); [destruct (c_mode (u_conn u)); exists n; split; auto; now apply Ab|].
  pose proof (text_poll _ _ T) as P. destruct (guarded_poll (u_conn u)) as [t [[i0 r0]|]]; cbn [fst] in P; [exists n; auto|].
  destruct (c_mode t); exists n; split; auto; now apply Ab.
Qed.
Lemma stage_step u v : stage u -> UStep u v -> stage v.
Proof.
  intros G [|o].
  - unfold user_next. destruct (writable u); [|exact G]. destruct (u_todo u) as [|x rest] eqn:E; [now apply stage_receive|].
    destruct (_ || _); [|now apply stage_receive]. destruct G as (n & T & L & F). rewrite E in L, F. cbn [length] in L.
    inversion F as [|? ? X F']; subst x. cbv zeta.
    assert (Hm : exists m, texted m (paced_client (u_conn u) (Start w)) /\ m + length rest <= total).
    { destruct (text_start _ _ T) as [[T' _]|T']; [exists n|exists (S n)]; (split; [exact T'|lia]). }
    destruct Hm as (m & T' & L'). assert (Ab : texted m (paced_client (paced_client (u_conn u) (Start w)) Abort)) by (apply text_paced; [discriminate|exact T']).
    assert (An : texted n (paced_client (u_conn u) Abort)) by (apply text_paced; [discriminate|exact T]).
    destruct (writable _); [|destruct (u_fault u)]; first [exists m; cbn [snd over with_conn u_conn u_todo]; split; [assumption|split; [exact L'|exact F']]
      |exists n; cbn [snd over with_conn u_conn u_todo]; rewrite E; split; [assumption|split; [exact L|exact F]]].
  - destruct G as (n & T & L & F). exists n. destruct o as [i|y|e|]; cbn [user_did u_conn u_todo with_conn]; (split; [|auto]); try exact T; (apply text_paced; [discriminate|exact T]).
Qed.
Theorem user_text serial hold u v : user_open (repeat w total) serial hold = Some u -> URun u v ->
  exists n z, n <= total /\ c_sent (u_conn v) = repeat q n /\ c_out (u_conn v) ++ z = copies n.
Proof.
  intros O R. assert (G : stage v).
  { induction R as [|v t _ IH S]; [|eapply stage_step; eauto]. exists 0.
    assert (E : u = mkUser cfresh (repeat w total) serial hold false).
    { unfold user_open in O. destruct hold; [destruct (repeat w total) as [|? [|]]; try discriminate|]; congruence. }
    subst u. cbn [u_conn u_todo]. split; [split; reflexivity|]. rewrite repeat_length. split; [lia|]. apply Forall_forall. intros x Hx. symmetry. now apply repeat_spec in Hx. }
  destruct G as (n & [A B] & L & _). exists n, (c_left (u_conn v)). split; [lia|auto].
Qed.
End Text.
