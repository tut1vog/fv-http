(** RFC 9112 §9.3. Additional obligations on the existing connection
    transitions. The write queue is checked before any bytes escape.
    Completion is separate from finite prefixes that can still drain. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFContext HFOctets
  HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn
  HFH1CoverageLifecycle HFExpectConn.
Import ListNotations.

Definition announced (c : scfg) (r : response) :=
  ServerSignal (k_persist c) (rsp_status r) (rsp_fields r).

(** Include the current early group even if it never reaches W_answer. *)
Definition signals (c : scfg) (s : sconn) :=
  Forall (Forall (announced c)) (s_said s) /\
  Forall (announced c) (map fst (s_pre s)).

Inductive server_path (c : scfg) (s : sconn) : sconn -> Prop :=
| Begin : signals c s -> server_path c s s
| Advance t u : server_path c s t -> SStep c t u -> signals c u -> server_path c s u.

Lemma server_run c s t : server_path c s t -> SRun c s t.
Proof. induction 1; [constructor|eapply SR_step; eauto]. Qed.

Theorem server_signal c s t r :
  server_path c s t -> k_persist c = false ->
  (In r (map fst (s_pre t)) \/ exists ws, In ws (s_said t) /\ In r ws) ->
  (rsp_status r < 100 \/ 200 <= rsp_status r) -> says_close (rsp_fields r) = true.
Proof.
  intros P K I B. assert (S : signals c t) by (inversion P; assumption).
  destruct S as [G E]. assert (A : announced c r).
  { destruct I as [I|(ws & W & I)].
    - exact (proj1 (Forall_forall _ _) E r I).
    - apply Forall_forall with (x:=ws) in G; auto.
      exact (proj1 (Forall_forall _ _) G r I). }
  exact (A B K).
Qed.

Corollary early_signal c s t r w :
  server_path c s t -> k_persist c = false -> In (r,w) (s_pre t) ->
  200 <= rsp_status r -> says_close (rsp_fields r) = true.
Proof.
  intros P K I B. eapply server_signal; [exact P|exact K|left|auto].
  apply in_map_iff. exists (r,w). auto.
Qed.

(** At a new start, every previously read response, including each
    informational response, must permit persistence. The test deliberately
    does not inhibit writing the current request or reading its answer. *)
Definition sendable (s : cconn) :=
  forall i r, In (i,r) (c_got s) -> RspPersists false r.
Definition client_step (c : ccfg) (s t : cconn) :=
  KStep c s t /\ (c_sent t <> c_sent s -> sendable s).
Inductive client_path (c : ccfg) (s : cconn) : cconn -> Prop :=
| Start : client_path c s s
| NextStep t u : client_path c s t -> client_step c t u -> client_path c s u.

Lemma client_run c s t : client_path c s t -> KRun c s t.
Proof. induction 1; [constructor|eapply KR_step; [eassumption|exact (proj1 H0)]]. Qed.

Lemma got_stays c s t i r :
  KRun c s t -> In (i,r) (c_got s) -> In (i,r) (c_got t).
Proof.
  intros R I. induction R as [|a b _ IH S]; auto.
  destruct S; cbn; try assumption; try (apply in_or_app; auto).
  destruct (interim_up _ _); exact IH.
Qed.

Theorem no_further_start c s t i r :
  client_path c s t -> In (i,r) (c_got s) -> ~ RspPersists false r ->
  c_sent t = c_sent s.
Proof.
  intros P I N. induction P as [|a b P IH [S G]]; auto.
  rewrite <- IH. destruct S; cbn; try reflexivity.
  - exfalso. apply N. refine (G _ i r (got_stays _ _ _ _ _ (client_run _ _ _ P) I)).
    intro E. apply (f_equal (@length request)) in E. cbn in E. rewrite length_app in E. cbn in E. lia.
  - destruct (interim_up _ _); reflexivity.
Qed.

Theorem no_more_after_10 c s t i r :
  client_path c s t -> In (i,r) (c_got s) -> rsp_version r = (1,0) ->
  keeps_alive (rsp_fields r) = false -> c_sent t = c_sent s.
Proof.
  intros P I V K. eapply no_further_start; [exact P|exact I|].
  unfold RspPersists. rewrite V. intros R. inversion R; subst; cbn in *; congruence || lia.
Qed.

Theorem may_start c s q u cl :
  c_mode s = MSend -> c_left s = [] -> c_end s = EOpen ->
  ReqOctets strict u q cl -> SaysAlways (c_persist c) (req_fields q) ->
  (c_wait s = [] -> c_in s = []) -> sendable s ->
  exists t, client_step c s t /\ c_sent t = c_sent s ++ [q].
Proof.
  intros M L E R A W G. eexists. split.
  - split; [exact (K_start c s q u cl M L E R A W)|auto].
  - reflexivity.
Qed.

(** A pending request may be accepted after a header-only read, or
    discarded after refusal. In both cases the exact input suffix must
    survive until a complete request can be consumed. *)
Definition pending (m : smode) :=
  m = Passing \/ m = Halted \/ exists q, m = Bodying q.
Definition read_body px s t :=
  (exists q cl, Req lenient_req (s_in s) q (s_in t) cl /\
                s_log t = s_log s ++ [Took q]) \/
  (s_mode s = Passing /\ s_mode t = Reading /\
    PassedBy px (s_in s) (s_in t)).
Definition draining x (t : sconn) :=
  pending (s_mode t) /\ exists more, s_in t = x ++ more.

Lemma drain_step c x s t :
  draining x s -> SStep c s t -> read_body (k_proxy c) s t \/ draining x t.
Proof.
  intros [P [more E]] S.
  destruct S as [y|e|a m z b O R D|m z O R|a ws w k cl|a ws w|q r u k cl|v u| |];
    unfold read_body, draining; cbn; try (right; split; [exact P|eauto]; fail).
  - right. split; auto. exists (more ++ y). rewrite E, app_assoc. reflexivity.
  - destruct P as [P|[P|[q P]]]; rewrite P in R; inversion R; subst.
    left. left. eauto.
  - destruct P as [P|[P|[q P]]]; rewrite P in R; inversion R; subst;
      try (right; split; [unfold pending; auto|eauto]; fail).
    left. right. auto.
  - right. split; [destruct cl; unfold pending in *; auto|eauto].
  - right. split; [unfold pending; auto|eauto].
  - right. split; [destruct cl; unfold pending in *; auto|eauto].
  - right. split; [unfold pending; auto|eauto].
Qed.

Definition consumed c s t :=
  exists a b, SRun c s a /\ draining (s_in s) a /\ SStep c a b /\
    read_body (k_proxy c) a b /\ SRun c b t.

Lemma drain_prefix c s t :
  SRun c s t -> pending (s_mode s) ->
  consumed c s t \/ draining (s_in s) t.
Proof.
  intros R P. induction R as [|a b R [D|D] S].
  - right. split; auto. exists []. now rewrite app_nil_r.
  - left. destruct D as (u & v & R1 & P1 & S1 & B & R2).
    exists u,v. repeat split; auto; try exact (SR_step _ _ _ _ R2 S); apply P1.
  - destruct (drain_step c _ _ _ D S) as [B|B]; [left|now right].
    exists a,b. split; auto. split; auto. split; auto. split; auto. constructor.
Qed.

(** Completed HTTP checkpoints. A mid-write WLast only commits to
    closing. A halted connection must actually leave that state. *)
Theorem drain_or_close c s t :
  SRun c s t -> pending (s_mode s) -> ConnSettled t ->
  consumed c s t \/ Closed t.
Proof.
  intros R P [C|[M _]]; [now right|].
  destruct (drain_prefix _ _ _ R P) as [D|[[A|[A|[q A]]] _]]; congruence || auto.
Qed.

Corollary unread_after_final c s t :
  SRun c s t -> pending (s_mode s) -> pre_final (s_pre s) = true ->
  s_left s = [] -> ConnSettled t -> ~ consumed c s t ->
  Closed t.
Proof. intros R P _ _ F N. destruct (drain_or_close _ _ _ R P F); tauto. Qed.
