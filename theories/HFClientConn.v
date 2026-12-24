(** * HF-III-C, the life of a connection at the client (HF117, HF118; RFC 9112 §9.2, §9.3, §9.6)

    The counterpart of [HFServerConn].  In a state of a run ([KStep] from
    [cfresh])

    - [c_sent] are the requests it has begun to send, their texts together
      [c_out ++ c_left]: written, and still to be written;
    - [c_wait] are those of them without a final response, in the order
      sent ([client_waits]);
    - [c_got] is what it has read, each with the number of its request;
    - [c_in] has arrived and is unused.

    It may send the next request at any time, before or after a response,
    and read while it writes.  What §9.2, §9.3 and §9.6 forbid has no step:

    - [K_start] needs [c_mode = MSend]: neither side has said "close", and
      no response has ended the connection ([client_shut], [close_sent_last],
      [close_got_shut]);
    - it needs also that nothing has come that no request had asked for: such data is dropped, or
      the connection closed ([K_extra]), but it is not read as the response
      to a request that is sent later ([unasked_not_read]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq.
Import ListNotations.

Record ccfg := mkCcfg { c_role : rrole; c_persist : bool; c_lv : level }.

(** [MQuiet]: it sends no more requests, and reads.  [MClosed]: closed.
    [MSwitched]: HTTP/1.1 is over on this connection. *)
Inductive cmode := MSend | MQuiet | MClosed | MSwitched.

Record cconn := mkCconn {
  c_all : bytes; c_in : bytes; c_end : ending;
  c_sent : list request; c_wait : list request; c_got : list (nat * response);
  c_out : bytes; c_left : bytes; c_mode : cmode }.
Definition cfresh : cconn := mkCconn [] [] EOpen [] [] [] [] [] MSend.

(** The number of the first request that waits. *)
Definition c_owner (s : cconn) : nat := length (c_sent s) - length (c_wait s).
Definition reads (s : cconn) : Prop := c_mode s = MSend \/ c_mode s = MQuiet.

(** A response that was refused, and its end ([HFClientRead.RPassed]), with
    its status: a 1xx leaves the request waiting. *)
Definition Skipped (m x : bytes) (st : nat) (x' : bytes) : Prop :=
  exists minor rs fs x1 b tr, RHead rlenient x (1, minor) st rs fs x1 /\ RBody (rp_base rlenient) false m st minor fs x1 b tr x' CKeep /\ persistent minor fs = true.

Definition after_final (q : request) (m : cmode) : cmode := if says_close (req_fields q) then MClosed else m.

Inductive KStep (c : ccfg) (s : cconn) : cconn -> Prop :=
| K_arrive y : c_end s = EOpen -> c_mode s <> MClosed ->
    KStep c s (mkCconn (c_all s ++ y) (c_in s ++ y) EOpen (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) (c_mode s))
| K_end e : c_end s = EOpen -> e <> EOpen ->
    KStep c s (mkCconn (c_all s) (c_in s) e (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) (c_mode s))
| K_start q u cl : c_mode s = MSend -> c_left s = [] -> c_end s = EOpen -> ReqOctets strict u q cl -> SaysAlways (c_persist c) (req_fields q) ->
    (c_wait s = [] -> c_in s = []) ->
    KStep c s (mkCconn (c_all s) (c_in s) (c_end s) (c_sent s ++ [q]) (c_wait s ++ [q]) (c_got s) (c_out s) u (if says_close (req_fields q) then MQuiet else MSend))
| K_write v u : reads s -> c_left s = v ++ u ->
    KStep c s (mkCconn (c_all s) (c_in s) (c_end s) (c_sent s) (c_wait s) (c_got s) (c_out s ++ v) u (c_mode s))
| K_interim q os r x' k : reads s -> c_wait s = q :: os -> ClientSays (c_role c) (c_end s) (req_method q) (c_in s) (CRead r x' k) -> is_final q r = false ->
    KStep c s (mkCconn (c_all s) x' (c_end s) (c_sent s) (c_wait s) (c_got s ++ [(c_owner s, r)]) (c_out s) (c_left s) (if says_close (rsp_fields r) then MClosed else c_mode s))
| K_final q os r x' k : reads s -> c_wait s = q :: os -> ClientSays (c_role c) (c_end s) (req_method q) (c_in s) (CRead r x' k) -> is_final q r = true ->
    KStep c s (mkCconn (c_all s) x' (c_end s) (c_sent s) os (c_got s ++ [(c_owner s, r)]) (c_out s) (c_left s)
      (match k with CKeep => after_final q (c_mode s) | CClose => MClosed | CTunnel => MSwitched end))
| K_skip q os st x' : reads s -> c_wait s = q :: os -> ClientSays (c_role c) (c_end s) (req_method q) (c_in s) CRefuse -> Skipped (req_method q) (c_in s) st x' ->
    KStep c s (if interim_up (offers_upgrade q) st
      then mkCconn (c_all s) x' (c_end s) (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) (c_mode s)
      else mkCconn (c_all s) x' (c_end s) (c_sent s) os (c_got s) (c_out s) (c_left s) (after_final q (c_mode s)))
| K_extra n : reads s -> c_wait s = [] -> Unowned (c_lv c) (c_in s) n -> n <> CStop ->
    KStep c s (mkCconn (c_all s) [] (c_end s) (c_sent s) [] (c_got s) (c_out s) (c_left s) (c_mode s))
| K_quiet : c_mode s = MSend ->
    KStep c s (mkCconn (c_all s) (c_in s) (c_end s) (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) MQuiet)
| K_close :
    KStep c s (mkCconn (c_all s) (c_in s) (c_end s) (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) MClosed).

Inductive KRun (c : ccfg) (s : cconn) : cconn -> Prop :=
| KR_here : KRun c s s
| KR_step s1 s2 : KRun c s s1 -> KStep c s1 s2 -> KRun c s s2.
Lemma krun_trans c s s1 s2 : KRun c s s1 -> KRun c s1 s2 -> KRun c s s2.
Proof. intros H. induction 1 as [|s2 s3 _ IH S1]; [exact H|exact (KR_step _ _ _ _ IH S1)]. Qed.

(** ** What holds on every run *)
Definition Owns (ro : rrole) (sent : list request) (i : nat) (r : response) : Prop :=
  exists q e x x' k, nth_error sent i = Some q /\ ClientSays ro e (req_method q) x (CRead r x' k).

Record KInv (c : ccfg) (s : cconn) : Prop := {
  ki_texts : Texts (c_sent s) (c_out s ++ c_left s);
  ki_waits : exists done, c_sent s = done ++ c_wait s;
  ki_suffix : exists u, c_all s = u ++ c_in s;
  ki_owns : forall i r, In (i, r) (c_got s) -> Owns (c_role c) (c_sent s) i r /\ i <= c_owner s;
  ki_final : forall i r q, In (i, r) (c_got s) -> nth_error (c_sent s) i = Some q -> is_final q r = true -> i < c_owner s;
  ki_close : forall i q, nth_error (c_sent s) i = Some q -> says_close (req_fields q) = true -> S i = length (c_sent s) /\ c_mode s <> MSend;
  ki_over : forall i q, nth_error (c_sent s) i = Some q -> says_close (req_fields q) = true -> i < c_owner s -> c_mode s = MClosed \/ c_mode s = MSwitched;
  ki_told : forall i r, In (i, r) (c_got s) -> says_close (rsp_fields r) = true -> c_mode s = MClosed \/ c_mode s = MSwitched
}.

Lemma owner_at s done : c_sent s = done ++ c_wait s -> c_owner s = length done.
Proof. intros E. unfold c_owner. rewrite E, length_app. lia. Qed.

Lemma kinv_mode c s m : KInv c s -> (c_mode s <> MSend -> m <> MSend) -> (c_mode s = MClosed \/ c_mode s = MSwitched -> m = MClosed \/ m = MSwitched) ->
  KInv c (mkCconn (c_all s) (c_in s) (c_end s) (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) m).
Proof.
  intros [T W X O F C V D] M1 M2. constructor; cbn; auto.
  - intros i q N E. destruct (C i q N E) as [C1 C2]. auto.
  - intros i q N E L. exact (M2 (V i q N E L)).
  - intros i r I0 E. exact (M2 (D i r I0 E)).
Qed.

(** One response read. *)
Lemma kinv_read c s q os r x' k m os' : KInv c s -> reads s -> c_wait s = q :: os -> ClientSays (c_role c) (c_end s) (req_method q) (c_in s) (CRead r x' k) ->
  (os' = q :: os /\ is_final q r = false \/ os' = os) -> (os' = os -> says_close (req_fields q) = true -> m = MClosed \/ m = MSwitched) -> (c_mode s <> MSend -> m <> MSend) -> (says_close (rsp_fields r) = true -> m = MClosed \/ m = MSwitched) ->
  KInv c (mkCconn (c_all s) x' (c_end s) (c_sent s) os' (c_got s ++ [(c_owner s, r)]) (c_out s) (c_left s) m).
Proof.
  intros [T (done & W) (u & X) O F C V D] Rd Ew H Os M0 M1 M2. pose proof (owner_at _ _ W) as Eo. rewrite Ew in W.
  assert (Nq : nth_error (c_sent s) (c_owner s) = Some q) by (rewrite Eo, W, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Eo' : length done <= length (c_sent s) - length os' /\ (os' = os -> length done < length (c_sent s) - length os')).
  { rewrite W, length_app. destruct Os as [[-> _]| ->]; cbn [length]; [split; [lia|]|split; lia]. intros E. exfalso. apply (f_equal (@length request)) in E. cbn in E. lia. }
  constructor; cbn [c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode c_owner]; auto.
  - destruct Os as [[-> _]| ->]; [exists done; exact W|exists (done ++ [q]); rewrite <- app_assoc; exact W].
  - destruct (client_reads _ _ _ _ _ _ _ H) as [(v & E & _)|(_ & _ & -> & _)]; [exists (u ++ v); rewrite <- app_assoc, <- E; exact X|exists (c_all s); symmetry; apply app_nil_r].
  - intros i r0 I0. unfold c_owner in *. cbn [c_sent c_wait] in *. apply in_app_or in I0 as [I0|[I0|[]]].
    + destruct (O i r0 I0) as [O1 O2]. split; [exact O1|lia].
    + injection I0 as <- <-. split; [exists q, (c_end s), (c_in s), x', k; auto|lia].
  - intros i r0 q0 I0 N0 F0. unfold c_owner in *. cbn [c_sent c_wait] in *. apply in_app_or in I0 as [I0|[I0|[]]].
    + pose proof (F i r0 q0 I0 N0 F0). lia.
    + injection I0 as <- <-. rewrite Nq in N0. injection N0 as <-. destruct Os as [[_ Ff]|Eos]; [congruence|]. pose proof (proj2 Eo' Eos). lia.
  - intros i q0 N0 E. destruct (C i q0 N0 E) as [C1 C2]. auto.
  - intros i q0 N0 E L. unfold c_owner in *. cbn [c_sent c_wait] in *. destruct (Nat.lt_ge_cases i (length (c_sent s) - length (c_wait s))) as [J|J].
    { destruct (V i q0 N0 E J) as [K|K]; destruct Rd; congruence. }
    destruct Os as [[Eq _]| ->]; [rewrite Eq, <- Ew in L; lia|]. assert (Ei : i = length (c_sent s) - length (c_wait s)) by (rewrite Ew in *; cbn [length] in *; lia).
    rewrite <- Ei, N0 in Nq. injection Nq as ->. exact (M0 eq_refl E).
  - intros i r0 I0 E. apply in_app_or in I0 as [I0|[I0|[]]]; [|injection I0 as _ <-; exact (M2 E)]. destruct (D i r0 I0 E) as [D1|D1]; destruct Rd; congruence.
Qed.

Lemma kstep_inv c s s' : KInv c s -> KStep c s s' -> KInv c s'.
Proof.
  intros I H. pose proof I as [T (done & W) (u0 & X) O F C V D].
  destruct H as [y E G|e E Ne|q u cl M L Ee U Sa J|v u Rd L|q os r x' k Rd Ew H Ff|q os r x' k Rd Ew H Ff|q os st x' Rd Ew H Sk|n Rd Ew U N|M|].
  - constructor; cbn; auto; [eauto|]. exists u0. rewrite X, app_assoc. reflexivity.
  - constructor; cbn; auto; eauto.
  - pose proof (owner_at _ _ W) as Eo. rewrite L, app_nil_r in T.
    assert (Eo' : length (c_sent s ++ [q]) - length (c_wait s ++ [q]) = length done) by (rewrite W, !length_app; cbn; lia).
    constructor; cbn [c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode c_owner]; auto.
    + exact (texts_app _ _ _ _ _ T U).
    + exists done. rewrite W, app_assoc. reflexivity.
    + eauto.
    + intros i r I0. unfold c_owner. cbn [c_sent c_wait]. destruct (O i r I0) as [(q0 & e & x & x' & k & N & R) O2]. split; [|lia].
      exists q0, e, x, x', k. split; [|exact R]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
    + intros i r q0 I0 N Fi. unfold c_owner. cbn [c_sent c_wait]. destruct (O i r I0) as [(q1 & e & x & x' & k & N1 & _) _].
      rewrite nth_error_app1 in N by (apply nth_error_Some; congruence). pose proof (F i r q0 I0 N Fi). lia.
    + intros i q0 N E. destruct (Nat.lt_ge_cases i (length (c_sent s))) as [I1|I1].
      * rewrite nth_error_app1 in N by exact I1. destruct (C i q0 N E) as [_ C2]. contradiction.
      * rewrite nth_error_app2 in N by exact I1. destruct (i - length (c_sent s)) as [|[|j]] eqn:J1; [|discriminate N..]. injection N as ->. rewrite length_app, E. cbn. split; [lia|discriminate].
    + intros i q0 N E. unfold c_owner. cbn [c_sent c_wait]. rewrite Eo'. intros K. rewrite nth_error_app1 in N by (rewrite W, length_app; lia).
      destruct (V i q0 N E) as [K1|K1]; [unfold c_owner in *; lia|congruence..].
    + intros i r I0 E. destruct (D i r I0 E); congruence.
  - constructor; cbn; auto; [|eauto|eauto]. rewrite <- app_assoc, <- L. exact T.
  - rewrite Ew. refine (kinv_read c s q os r x' k _ _ I Rd Ew H (or_introl (conj eq_refl Ff)) _ _ _).
    + intros E. exfalso. apply (f_equal (@length request)) in E. cbn in E. lia.
    + intros N. destruct (says_close (rsp_fields r)); [discriminate|exact N].
    + intros E. rewrite E. auto.
  - refine (kinv_read c s q os r x' k _ _ I Rd Ew H (or_intror eq_refl) _ _ _).
    + intros _ E. unfold after_final. rewrite E. destruct k; auto.
    + intros N. unfold after_final. destruct k; [destruct (says_close (req_fields q))|..]; try discriminate. exact N.
    + intros E. destruct k; auto. rewrite (close_not_kept _ _ _ _ _ _ H) in E. discriminate E.
  - pose proof (owner_at _ _ W) as Eo.
    assert (Sx : exists u, c_all s = u ++ x').
    { destruct Sk as (minor & rs & fs & x1 & b & tr & Hh & B & _). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & E & _). remember CKeep as ck eqn:Ek.
      destruct B as [? _|? _ _|? _ _ _ _|? _ _ _ _ _|? ? ? ? f _ _ _ Bd]; try discriminate Ek; [exists (u0 ++ v); rewrite <- app_assoc, <- E; exact X|].
      destruct (body_cut _ _ _ _ _ _ _ _ Bd) as (w & -> & _). exists (u0 ++ v ++ w). rewrite X, E, <- !app_assoc. reflexivity. }
    destruct (interim_up (offers_upgrade q) st); constructor; cbn [c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]; auto; try (eauto; fail).
    + exists (done ++ [q]). rewrite <- app_assoc, W, Ew. reflexivity.
    + intros i r I0. destruct (O i r I0) as [O1 O2]. split; [exact O1|]. unfold c_owner in *. cbn [c_sent c_wait]. rewrite Ew in O2. cbn [length] in O2. lia.
    + intros i r q0 I0 N Fi. pose proof (F i r q0 I0 N Fi) as K. unfold c_owner in *. cbn [c_sent c_wait]. rewrite Ew in K. cbn [length] in K. lia.
    + intros i q0 N E. destruct (C i q0 N E) as [C1 C2]. split; [exact C1|]. unfold after_final. destruct (says_close (req_fields q)); [discriminate|exact C2].
    + intros i q0 N E L. unfold c_owner in *. cbn [c_sent c_wait] in *. destruct (Nat.lt_ge_cases i (length (c_sent s) - length (c_wait s))) as [J|J].
      { destruct (V i q0 N E J) as [K|K]; destruct Rd; congruence. }
      assert (Ei : i = length done) by (rewrite Ew in *; cbn [length] in *; lia). subst i. rewrite W, Ew, nth_error_app2, Nat.sub_diag in N by lia. injection N as ->.
      unfold after_final. rewrite E. auto.
    + intros i r I0 E. destruct (D i r I0 E) as [D1|D1]; destruct Rd; congruence.
  - rewrite Ew, app_nil_r in W. constructor; cbn [c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]; auto.
    + exists done. rewrite app_nil_r. exact W.
    + exists (c_all s). symmetry. apply app_nil_r.
    + intros i r I0. destruct (O i r I0) as [O1 O2]. split; [exact O1|]. unfold c_owner in *. cbn [c_sent c_wait]. rewrite Ew in O2. exact O2.
    + intros i r q0 I0 N0 Fi. pose proof (F i r q0 I0 N0 Fi) as K. unfold c_owner in *. cbn [c_sent c_wait]. rewrite Ew in K. exact K.
    + intros i q0 N0 E L. apply (V i q0 N0 E). unfold c_owner in *. cbn [c_sent c_wait] in *. rewrite Ew. exact L.
  - apply kinv_mode; [exact I|discriminate|intros [E|E]; congruence].
  - apply kinv_mode; [exact I|discriminate|auto].
Qed.

Lemma cfresh_inv c : KInv c cfresh.
Proof. constructor; cbn; try (intros; contradiction); [apply X_none|exists []; reflexivity|exists []; reflexivity|intros [|i] q N; discriminate N|intros [|i] q N; discriminate N]. Qed.
Theorem krun_inv c s s' : KInv c s -> KRun c s s' -> KInv c s'.
Proof. intros I. induction 1 as [|s1 s2 _ IH S1]; [exact I|exact (kstep_inv _ _ _ IH S1)]. Qed.

(** What it has written is the beginning of its requests, in order. *)
Theorem client_texts c s : KRun c cfresh s -> Texts (c_sent s) (c_out s ++ c_left s).
Proof. intros R. exact (ki_texts _ _ (krun_inv _ _ _ (cfresh_inv c) R)). Qed.

(** §9.2: a response belongs to the request in whose place it was read,
    and that request was sent. *)
Theorem client_owner c s i r : KRun c cfresh s -> In (i, r) (c_got s) -> Owns (c_role c) (c_sent s) i r.
Proof. intros R I0. exact (proj1 (ki_owns _ _ (krun_inv _ _ _ (cfresh_inv c) R) i r I0)). Qed.

(** The requests that wait are those from [c_owner] on; none of them has a
    final response.  When the connection closes they are left without one
    ([HFClient.MayRetry] says which may be sent again). *)
Theorem client_waits c s : KRun c cfresh s -> c_wait s = skipn (c_owner s) (c_sent s) /\
  forall i r q, In (i, r) (c_got s) -> nth_error (c_sent s) i = Some q -> is_final q r = true -> i < c_owner s.
Proof.
  intros R. destruct (krun_inv _ _ _ (cfresh_inv c) R) as [_ (done & W) _ _ F _ _ _]. split; [|exact F]. rewrite (owner_at _ _ W), W, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** ** What has no step *)
Theorem client_shut c s s' : c_mode s <> MSend -> KRun c s s' -> c_sent s' = c_sent s /\ c_mode s' <> MSend.
Proof.
  intros M. induction 1 as [|s1 s2 _ [E M1] H]; [auto|].
  destruct H as [y ? ?|e ? ?|q u cl M2 ? ? ? ? ?|v u ? ?|q os r x' k ? ? ? ?|q os r x' k ? ? ? ?|q os st x' ? ? ? ?|n ? ? ? ?|M2|]; cbn [c_sent c_mode]; try (split; [exact E|exact M1]).
  - contradiction.
  - destruct (says_close (rsp_fields r)); split; auto; discriminate.
  - unfold after_final. destruct k; [destruct (says_close (req_fields q))|..]; split; auto; discriminate.
  - unfold after_final. destruct (interim_up (offers_upgrade q) st); [|destruct (says_close (req_fields q))]; cbn; split; auto; discriminate.
  - split; [exact E|discriminate].
  - split; [exact E|discriminate].
Qed.

(** §9.6: a request with "close" is the last one sent, and no other
    follows it. *)
Theorem close_sent_last c s i q : KRun c cfresh s -> nth_error (c_sent s) i = Some q -> says_close (req_fields q) = true -> S i = length (c_sent s) /\ c_mode s <> MSend.
Proof. intros R. exact (ki_close _ _ (krun_inv _ _ _ (cfresh_inv c) R) i q). Qed.
(** With its final response the connection is closed. *)
Theorem close_sent_closes c s i q : KRun c cfresh s -> nth_error (c_sent s) i = Some q -> says_close (req_fields q) = true -> i < c_owner s -> c_mode s = MClosed \/ c_mode s = MSwitched.
Proof. intros R. exact (ki_over _ _ (krun_inv _ _ _ (cfresh_inv c) R) i q). Qed.
(** After a response with "close", the connection is closed, whatever
    requests still wait. *)
Theorem close_got_shut c s i r : KRun c cfresh s -> In (i, r) (c_got s) -> says_close (rsp_fields r) = true -> c_mode s = MClosed \/ c_mode s = MSwitched.
Proof. intros R. exact (ki_told _ _ (krun_inv _ _ _ (cfresh_inv c) R) i r). Qed.
(** Nothing is read or sent after it has closed. *)
Theorem closed_ends c s s' : c_mode s = MClosed -> KRun c s s' -> c_got s' = c_got s /\ c_out s' = c_out s /\ c_sent s' = c_sent s /\ c_in s' = c_in s /\ c_mode s' = MClosed.
Proof.
  intros M. induction 1 as [|s1 s2 _ (E1 & E2 & E3 & E4 & M1) H]; [auto|]. unfold reads in H.
  destruct H as [y ? ?|e ? ?|q u cl ? ? ? ? ? ?|v u [?|?] ?|q os r x' k [?|?] ? ? ?|q os r x' k [?|?] ? ? ?|q os st x' [?|?] ? ? ?|n [?|?] ? ? ?|?|]; try congruence; cbn; auto 6.
Qed.

(** §9.3: without support for persistence, one request. *)
Theorem no_persist_client c s : c_persist c = false -> KRun c cfresh s -> length (c_sent s) <= 1.
Proof.
  intros P R. assert (G : c_sent s = [] \/ (length (c_sent s) = 1 /\ c_mode s <> MSend)); [|destruct G as [->|[-> _]]; cbn; lia].
  induction R as [|s1 s2 R IH H]; [left; reflexivity|].
  assert (K : c_sent s1 = [] \/ c_mode s1 <> MSend) by tauto. destruct K as [K|K].
  - destruct H as [y ? ?|e ? ?|q u cl ? ? ? ? Sa ?|v u ? ?|q os r x' k ? ? ? ?|q os r x' k ? ? ? ?|q os st x' ? ? ? ?|n ? ? ? ?|?|]; cbn [c_sent c_mode]; auto.
    + right. rewrite K, (Sa P). split; [reflexivity|discriminate].
    + destruct (interim_up (offers_upgrade q) st); auto.
  - destruct (client_shut c s1 s2 K (KR_step _ _ _ _ (KR_here _ _) H)) as [E M]. rewrite E. destruct IH as [IH|[IH _]]; auto.
Qed.

(** §9.2: what has arrived while no request waited is no part of what is
    read later: when a request is begun with none waiting, nothing is
    unused. *)
Theorem unasked_not_read c s s' : KStep c s s' -> length (c_sent s') <> length (c_sent s) -> c_wait s = [] -> c_in s' = [].
Proof.
  intros H N W. destruct H as [y ? ?|e ? ?|q u cl ? ? ? ? ? J|v u ? ?|q os r x' k ? ? ? ?|q os r x' k ? ? ? ?|q os st x' ? ? ? ?|n ? ? ? ?|?|]; cbn [c_sent] in N; try (destruct (N eq_refl)).
  - exact (J W).
  - destruct (interim_up (offers_upgrade q) st); destruct (N eq_refl).
Qed.

(** ** The readings of HF-III-A are such runs *)
Theorem answers_run c s os x l n : KRun c cfresh s -> reads s -> c_wait s = os -> c_in s = x -> Answers (c_role c) (c_end s) (c_owner s) os x l n ->
  exists s', KRun c s s' /\ c_sent s' = c_sent s /\ c_wait s' = fst n /\ c_got s' = c_got s ++ l /\ (c_all s' = c_all s /\ c_out s' = c_out s /\ c_end s' = c_end s) /\
    match snd n with
    | CNext x' => c_in s' = x' /\ (c_mode s' = c_mode s \/ (c_mode s' = MClosed /\ fst n = [] /\ exists q, In q (c_sent s) /\ says_close (req_fields q) = true))
    | CStop => c_mode s' = MClosed
    | CSwitched x' => c_in s' = x' /\ c_mode s' = MSwitched
    | CAdrift => False
    end.
Proof.
  intros R0 Rd Ew Ex A. remember (c_owner s) as k eqn:Ek. remember (c_end s) as e eqn:Ee. revert s R0 Rd Ew Ex Ek Ee.
  induction A as [k os x|k q os x r x1 ck l n H Ff NC A IH|k q os x r x1 ck H Ff Cl|k q os x r x1 l n H Ff A IH|k q os x r x1 ck n H Ff Ck T]; intros s R0 Rd Ew Ex Ek Ee; subst.
  - exists s. split; [apply KR_here|]. cbn. rewrite app_nil_r. auto 12.
  - pose proof (K_interim c s q os r x1 ck Rd Ew H Ff) as S1. rewrite NC in S1. destruct (IH _ (KR_step _ _ _ _ R0 S1)) as (s' & R & E1 & E2 & E3 & Eq & E4); try reflexivity; try assumption.
    cbn [c_sent c_got c_mode c_all c_out c_end] in *. exists s'. split; [exact (krun_trans _ _ _ _ (KR_step _ _ _ _ (KR_here _ _) S1) R)|]. split; [exact E1|]. split; [exact E2|]. split; [rewrite E3, <- app_assoc; reflexivity|split; [exact Eq|exact E4]].
  - pose proof (K_interim c s q os r x1 ck Rd Ew H Ff) as S1. rewrite Cl in S1. eexists. split; [exact (KR_step _ _ _ _ (KR_here _ _) S1)|]. cbn. rewrite Ew. auto 12.
  - pose proof (K_final c s q os r x1 CKeep Rd Ew H Ff) as S1. cbn iota in S1. unfold after_final in S1.
    pose proof (krun_inv _ _ _ (cfresh_inv c) R0) as I. destruct (ki_waits _ _ I) as (done & W). pose proof (owner_at _ _ W) as Eo.
    assert (Iq : nth_error (c_sent s) (length done) = Some q) by (rewrite W, Ew, nth_error_app2, Nat.sub_diag by lia; reflexivity).
    destruct (says_close (req_fields q)) eqn:Cq.
    + destruct (ki_close _ _ I _ _ Iq Cq) as [Last _]. rewrite W, Ew, length_app in Last. cbn [length] in Last. assert (os = []) as -> by (destruct os; [reflexivity|cbn in Last; lia]).
      destruct (no_owner _ _ _ _ _ _ A) as [-> ->]. eexists. split; [exact (KR_step _ _ _ _ (KR_here _ _) S1)|]. cbn. do 3 (split; [reflexivity|]). split; [auto|]. split; [reflexivity|]. right. do 2 (split; [reflexivity|]). exists q. split; [exact (nth_error_In _ _ Iq)|exact Cq].
    + destruct (IH _ (KR_step _ _ _ _ R0 S1)) as (s' & R & E1 & E2 & E3 & Eq & E4); try reflexivity; try assumption.
      { unfold c_owner. cbn [c_sent c_wait]. rewrite Ew, W, Ew, length_app. cbn [length]. lia. }
      cbn [c_sent c_got c_mode c_all c_out c_end] in *. exists s'. split; [exact (krun_trans _ _ _ _ (KR_step _ _ _ _ (KR_here _ _) S1) R)|]. split; [exact E1|]. split; [exact E2|]. split; [rewrite E3, <- app_assoc; reflexivity|split; [exact Eq|exact E4]].
  - pose proof (K_final c s q os r x1 ck Rd Ew H Ff) as S1. eexists. split; [exact (KR_step _ _ _ _ (KR_here _ _) S1)|]. cbn. do 3 (split; [reflexivity|]). split; [auto|]. destruct ck; [contradiction|..]; inversion T; subst; try reflexivity; auto;
      match goal with X : _ = _ \/ _ |- _ => destruct X as [X|[X|X]]; discriminate X end.
Qed.

(** ** After the end of the input (HF-F67)

    Once the client knows that nothing more will come ([c_end] is not
    [EOpen]), it may still read what is already in ([K_interim],
    [K_final], [K_skip], [K_extra]) and finish writing what it began
    ([K_write]), but it starts no new request: a response to it could not
    come. *)
Lemma kstep_ended c k k' : KStep c k k' -> c_end k <> EOpen -> c_end k' = c_end k /\ c_sent k' = c_sent k.
Proof.
  destruct 1 as [y E0 _|e E0 _|q u cl _ _ Ee _ _ _| | | |q os st x' _ _ _ _| | |]; intros N; cbn; try (split; reflexivity); try contradiction.
  destruct (interim_up _ _); cbn; auto.
Qed.
Theorem ended_no_start c k k' : KRun c k k' -> c_end k <> EOpen -> c_end k' = c_end k /\ c_sent k' = c_sent k.
Proof.
  induction 1 as [|k1 k2 _ IH H]; intros N; [auto|]. destruct (IH N) as [E1 S1]. rewrite <- E1 in N. destruct (kstep_ended _ _ _ H N) as [E2 S2].
  split; congruence.
Qed.

(** ** What came while no request waited stays unread (§9.2, HF-F69)

    Each step either appends to what is in, or uses up a beginning of it. *)
Lemma kstep_in c k k' : KStep c k k' ->
  (exists y, c_all k' = c_all k ++ y /\ c_in k' = c_in k ++ y) \/ (c_all k' = c_all k /\ exists w, c_in k = w ++ c_in k').
Proof.
  destruct 1 as [y _ _|e _ _|q u cl _ _ _ _ _ _|v u _ _|q os r x' k0 Rd Ew H Ff|q os r x' k0 Rd Ew H Ff|q os st x' Rd Ew H Sk|n _ _ _ _|_|]; cbn [c_all c_in];
    try (right; split; [reflexivity|exists []; reflexivity]).
  - left. exists y. auto.
  - right. split; [reflexivity|]. destruct (client_reads _ _ _ _ _ _ _ H) as [(v & E & _)|(_ & _ & -> & _)]; [exists v; exact E|exists (c_in k); symmetry; apply app_nil_r].
  - right. split; [reflexivity|]. destruct (client_reads _ _ _ _ _ _ _ H) as [(v & E & _)|(_ & _ & -> & _)]; [exists v; exact E|exists (c_in k); symmetry; apply app_nil_r].
  - assert (Sx : exists w, c_in k = w ++ x').
    { destruct Sk as (minor & rs & fs & x1 & b & tr & Hh & B & _). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & E & _). remember CKeep as ck eqn:Ek.
      destruct B as [? _|? _ _|? _ _ _ _|? _ _ _ _ _|? ? ? ? f _ _ _ Bd]; try discriminate Ek; [exists v; exact E|].
      destruct (body_cut _ _ _ _ _ _ _ _ Bd) as (w & -> & _). exists (v ++ w). rewrite E, <- app_assoc. reflexivity. }
    destruct (interim_up (offers_upgrade q) st); cbn [c_all c_in]; right; auto.
  - right. split; [reflexivity|]. exists (c_in k). symmetry. apply app_nil_r.
Qed.

(** Once a request is started after a moment when none waited, what is in
    has all come after that moment: the octets that no request owned then
    are not read as a response to it, nor to any later one.  This holds
    however the octets come, whether they were blank lines or were
    dropped, and whether the connection then closed. *)
Theorem unasked_dropped c k k' : KRun c k k' -> c_wait k = [] -> length (c_sent k) < length (c_sent k') ->
  exists v v0, c_all k' = c_all k ++ v /\ v = v0 ++ c_in k'.
Proof.
  intros R W. assert (G : exists v, c_all k' = c_all k ++ v /\ ((c_sent k' = c_sent k /\ c_wait k' = []) \/ exists v0, v = v0 ++ c_in k')).
  { induction R as [|k1 k2 _ IH H]; [exists []; split; [symmetry; apply app_nil_r|left; auto]|].
    destruct IH as (v & A1 & D). destruct D as [(S1 & W1)|(v0 & V0)].
    - pose proof H as H0. destruct H as [y _ _|e _ _|q u cl _ _ _ _ _ J|v1 u _ _|q os r x' k0 _ Ew _ _|q os r x' k0 _ Ew _ _|q os st x' _ Ew _ _|n _ _ _ _|_|];
        cbn [c_all c_in c_sent c_wait]; try (rewrite W1 in Ew; discriminate Ew).
      + exists (v ++ y). split; [rewrite A1, app_assoc; reflexivity|left; auto].
      + exists v. auto.
      + exists v. split; [exact A1|right]. exists v. rewrite (J W1), app_nil_r. reflexivity.
      + exists v. auto.
      + exists v. auto.
      + exists v. auto.
      + exists v. auto.
    - destruct (kstep_in _ _ _ H) as [(y & A2 & I2)|(A2 & w & I2)].
      + exists (v ++ y). split; [rewrite A2, A1, app_assoc; reflexivity|right]. exists v0. rewrite I2, V0, app_assoc. reflexivity.
      + exists v. split; [rewrite A2; exact A1|right]. exists (v0 ++ w). rewrite V0, I2, app_assoc. reflexivity. }
  intros L. destruct G as (v & A & [(S & _)|(v0 & V0)]); [rewrite S in L; lia|]. exists v, v0. auto.
Qed.
