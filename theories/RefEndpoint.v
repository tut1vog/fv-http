From Stdlib Require Import List Bool Arith.
From FvHttp Require Import HFH1Receive HFH1DuplexPolicy HFIngress HFIngressRun HFIngressDecision
  HFIngressReview RefObligations RefLife RefClient RefTransport RefOutbound RefIngress.
Import ListNotations.

(** What each endpoint does with a message, against the entries of HF-M2:
    [HFH1DuplexPolicy.processed] once a response is read, [decision] and
    [HFH1Receive.after_request] for a request. *)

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

(** One poll delivers at most one response. A response with faulty
    framing is delivered as incomplete ([unsafe_reuse]) and the connection
    is closed in the same step, whatever its length was read from.  This
    includes a 2xx to CONNECT: no tunnel is entered on it. *)
Definition PollOk k t :=
  KRun ua k t /\ c_sent t = c_sent k /\
  (c_got t = c_got k \/ exists s r, KRun ua k s /\ c_got s = c_got k ++ [(c_owner k,r)] /\
    c_got t = c_got s /\ processed ua s r (unsafe_reuse r) t /\
    (unsafe_reuse r = true -> c_mode t = MClosed)).

Lemma old_unsafe r : old_transfer (rsp_version r) (rsp_fields r) -> unsafe_reuse r = true.
Proof. intros [V T]. apply unsafe_suspect. rewrite V. split; [exact T|now right]. Qed.

Theorem poll_checked k : PollOk k (fst (guarded_poll k)).
Proof.
  destruct (guarded_logs k) as [G S]. split; [apply guarded_run|]. split; [exact S|].
  rewrite G. destruct (poll_log k) as [H|[r E]]; [now left|]. right.
  exists (paced_client k Poll),r.
  assert (R : KRun ua k (paced_client k Poll)).
  { destruct (client_step k Poll) as [Q|Q]; [cbn [paced_client]; rewrite Q; constructor|].
    eapply KR_step; [constructor|exact Q]. }
  split; [exact R|]. split; [exact E|]. split; [reflexivity|].
  assert (F : fst (guarded_poll k) = if unsafe_reuse r then paced_client (paced_client k Poll) Abort
                                     else paced_client k Poll).
  { unfold guarded_poll. rewrite E, nth_error_app2 by reflexivity.
    rewrite Nat.sub_diag. cbn [nth_error]. destruct (unsafe_reuse r); reflexivity. }
  assert (C : unsafe_reuse r = true -> c_mode (fst (guarded_poll k)) = MClosed).
  { intros U. exact (proj2 (guarded_abort _ _ _ E (proj1 (unsafe_suspect _) U))). }
  split; [|exact C]. split; [intros O; pose proof (old_unsafe r O); auto|].
  rewrite F. destruct (unsafe_reuse r); [|now left].
  destruct (client_step (paced_client k Poll) Abort) as [Q|Q]; [left; exact Q|right; exact Q].
Qed.

(** After such a response nothing more is sent on the connection. *)
Theorem poll_no_reuse k i r t :
  snd (guarded_poll k) = Some (i,r) -> old_transfer (rsp_version r) (rsp_fields r) ->
  KRun ua (fst (guarded_poll k)) t -> c_mode t = MClosed /\ c_sent t = c_sent k /\
    c_out t = c_out (fst (guarded_poll k)).
Proof.
  intros E O R. apply guarded_delivery in E.
  destruct (guarded_logs k) as [_ S].
  destruct (guarded_abort _ _ _ E (proj1 (unsafe_suspect _) (old_unsafe r O))) as [_ M].
  assert (P : processed ua (fst (guarded_poll k)) r true (fst (guarded_poll k))).
  { split; [intros _; auto|now left]. }
  destruct (fault_blocks_reuse _ _ _ _ _ _ O P R) as (_ & A & B & C). rewrite B, S. auto.
Qed.

(** ** The server *)

Lemma old_no_tunnel q r w : req_version q = (1,0) ->
  field_values s_transfer_encoding (req_fields q) <> [] -> reply q true <> (r,w,CTunnel).
Proof.
  intros V T E. unfold reply in E. destruct (policy q) as [p|] eqn:P; [discriminate|].
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M.
  - assert (C : connect_payload q = true).
    { unfold connect_payload. rewrite M. destruct (field_values s_transfer_encoding _); [contradiction|reflexivity]. }
    unfold policy in P. rewrite C in P. destruct (destination q); try discriminate.
    repeat match type of P with context [if ?b then Some _ else _] => destruct b; try discriminate end.
  - unfold can_upgrade in E. rewrite V in E. cbn [snd Nat.leb andb] in E. rewrite andb_false_r in E. cbn [andb] in E.
    destruct (bytes_eqb _ s_HEAD); [discriminate|]. rewrite andb_false_r in E. discriminate.
Qed.

(** The request a server answers was read by [decision], and by
    [lines_checked] with it, or it is a CONNECT that announces content
    and is refused on its head: [Stop], with "close" and a 4xx or 5xx. *)
Definition Answered e x q z r n :=
  (exists c, HFIngressDecision.decision no_limits Should e x (SRead q z c) /\
     HFIngressLines.lines_checked lenient_req (fun _ => False) no_limits Should e x (SRead q z c)) \/
  (~ compatible q /\ HeadOf x q /\ n = Stop /\ says_close (rsp_fields r) = true /\ 400 <= rsp_status r).

Definition ends n := match n with
  | Stop => HFIngressRun.Ended | Switched _ => HFIngressRun.Tunnel | _ => HFIngressRun.Open end.

Theorem serve_checked e x q r w n : server e x = Send (Some q) r w n ->
  ServerActs no_limits Should e x (Some q) [r] w false n /\
  (exists z, Answered e x q z r n) /\
  after_request q (match n with Stop => true | _ => false end) (ends n).
Proof.
  intros D. pose proof (server_sound e x) as S. rewrite D in S. destruct S as [S _].
  split; [exact S|]. unfold server in D.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as V.
  destruct (server_says reader e x) as [a z c|[st|]| |] eqn:E; try discriminate.
  assert (A : a = q /\ n = follow (connection_close a c) z (snd (reply a (connection_close a c)))).
  { unfold dispatch in D. destruct (reply _ _) as [[b u] k]. injection D as -> _ _ <-. auto. }
  destruct A as [-> N].
  assert (R : Req lenient_req x q z c) by (inversion V; assumption). split.
  - exists z. destruct (connect_payload q) eqn:P.
    + right. split; [intros C; apply payload_compatible in C; congruence|].
      split; [inversion R; subst; eexists; repeat split; eassumption|].
      destruct (payload_stops _ z c P) as (b & u & F & T). rewrite F in D.
      injection D as -> _ <-. auto.
    + left. exists c. apply payload_compatible in P.
      split; [|now apply read_checked_lines].
      pose proof (verdict_decided no_limits Should e x) as W. rewrite E in W. exact (W P).
  - intros [T F]. assert (C : c = true).
    { destruct c; [reflexivity|exfalso]. inversion R as [? m t j v fs x1 b tr ? f ? _ _ _ _ _ B K]; subst.
      cbn [req_version req_fields] in T, F. injection T as -> ->. destruct (K eq_refl) as [-> _].
      apply reqbody_framing in B.
      discriminate (suspect_forced _ _ _ _ (conj F (or_intror eq_refl)) B). }
    subst c. unfold connection_close in N. rewrite orb_true_r in N. subst n.
    destruct (reply q true) as [[a u] k] eqn:G.
    destruct (reply_good _ _ _ _ _ G) as [_ [[-> _]|[-> _]]]; [split; reflexivity|].
    destruct (old_no_tunnel q a u T F G).
Qed.

Theorem rendered_checked f e x q r w n : server e x = Send (Some q) r w n ->
  ServerActs no_limits Should e x (Some q) [message f r] (wire f r w) false n /\
  exists z, Answered e x q z (message f r) n.
Proof.
  intros E. destruct (serve_checked _ _ _ _ _ _ E) as (A & [z B] & _). split.
  - inversion A; subst. eapply SA_serve; [eassumption|apply rendered_wrote; eassumption|reflexivity|].
    intros L T. cbn [last]. rewrite same_close. eauto.
  - exists z. unfold Answered. rewrite same_close,same_status. exact B.
Qed.
