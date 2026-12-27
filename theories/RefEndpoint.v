From Stdlib Require Import List Bool Arith.
From FvHttp Require Import HFEndpointRead RefObligations RefLife RefClient RefTransport RefOutbound.
Import ListNotations.

Lemma guarded_logs k :
  c_got (fst (guarded_poll k)) = c_got (paced_client k Poll) /\
  c_sent (fst (guarded_poll k)) = c_sent k.
Proof.
  assert (P : c_sent (paced_client k Poll) = c_sent k).
  { cbn [paced_client]. unfold client. destruct (c_mode k); try reflexivity;
      unfold poll; destruct (c_wait k); try reflexivity;
      destruct (client_says _ _ _ _); reflexivity. }
  unfold guarded_poll. rewrite <- P. remember (paced_client k Poll) as t.
  destruct (nth_error _ _) as [[i r]|]; [|split; reflexivity].
  destruct (unsafe_reuse r); [|split; reflexivity].
  cbn [fst paced_client]. unfold client. destruct (c_mode t); split; reflexivity.
Qed.

Theorem poll_checked k : SinglePoll ua k (fst (guarded_poll k)).
Proof.
  destruct (guarded_logs k) as [G S]. split.
  - split; [apply guarded_run|]. rewrite G. intros i r A B. exact (proj2 (guarded_abort _ _ _ A B)).
  - split; [exact S|]. rewrite G. destruct (poll_log k) as [H|[r E]]; eauto.
Qed.

Lemma detect_risk q : ConnectRisk q -> connect_payload q = true.
Proof.
  intros [M R]. unfold connect_payload. rewrite M.
  destruct (field_values s_transfer_encoding _) as [|a l]; [|reflexivity].
  destruct R as [X|[N X]]; [contradiction|].
  destruct (field_values s_content_length _) as [|a [|b l]]; try contradiction; try reflexivity.
  destruct (bytes_eqb a _) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst a. contradiction.
Qed.

Theorem serve_checked e x q r w n : server e x = Send (Some q) r w n ->
  EndpointServe no_limits Should e x q r w false n.
Proof.
  intros D. split.
  - pose proof (server_sound e x) as S. rewrite D in S. exact (proj1 S).
  - unfold server in D. destruct (server_says _ _ _) as [a z c|[st|]| |]; try discriminate.
    intros R. assert (A : a = q).
    { unfold dispatch in D. destruct (reply _ _) as [[b u] k]. congruence. }
    subst a. destruct (payload_stops _ z c (detect_risk _ R)) as (b & u & E & T).
    rewrite E in D. injection D as -> _ <-. auto.
Qed.

Theorem rendered_checked f e x q r w n : server e x = Send (Some q) r w n ->
  EndpointServe no_limits Should e x q (message f r) (wire f r w) false n.
Proof.
  intros E. destruct (serve_checked _ _ _ _ _ _ E) as [A R].
  split.
  - inversion A; subst. eapply SA_serve; [eassumption|apply rendered_wrote; eassumption|reflexivity|].
    intros L T. cbn [last]. rewrite same_close. eauto.
  - unfold EndpointReply. rewrite same_close,same_status. exact R.
Qed.
