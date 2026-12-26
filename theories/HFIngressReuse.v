(** RFC 9112 §§9.3, 9.6. A permission at a completed position of a
    connection. Later pipelined requests may already be in either log. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response SpRun Mono Server HFContext
  HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq
  HFServerConn HFClientConn HFConn HFExpectConn HFMulti HFH1Detail HFIngress HFIngressRun
  HFIngressDecision HFIngressDecisionRun HFIngressReview.
Import ListNotations.

Lemma keep_frame px x q rest c :
  FramedRequest lenient_req x q rest c -> ReqPersists px q ->
  ~ Suspect (snd (req_version q)) (req_fields q) ->
  FramedRequest lenient_req x q rest false.
Proof.
  intros F P N. apply persists_iff in P as [P _].
  destruct F as [x m t v n fs y b tr z f cl H V T O C B _].
  econstructor; try eassumption. intro. split; [|exact P].
  exact (not_suspect_free _ _ _ _ N (Body_framing _ _ _ _ _ _ _ _ B)).
Qed.

(** As in HFClientRead.may_keep, here for strict octets at either EOF. *)
Lemma keep_wire m u r h :
  RspOctets rstrict m u r h -> MayKeep m r -> RspOctets rstrict m u r CKeep.
Proof.
  intros W (T & P & D). destruct (W false) as [N R]. specialize (R []).
  assert (K0 : Resp rstrict false m (u ++ []) r [] CKeep).
  {
  inversion R as [? maj minor st rs fs x1 b tr ? c0 ? H M B K]; subst.
  cbn [rsp_status rsp_version rsp_fields snd] in T, P, D.
  eapply Rs_intro with (c0:=CKeep); [exact H|reflexivity| |right; auto].
  inversion B as [| | | |? ? ? ? f T' N' I Bd]; subst; try congruence; try assumption.
  destruct D as [D|D]; [congruence|].
  rewrite (not_suspect_free _ _ _ _ D (Body_framing _ _ _ _ _ _ _ _ Bd)) in *. exact B.
  } destruct (proj1 (rsp_octets _ _ _ _ _ _) K0) as (v&E&V).
  apply app_inv_tail in E. now subst v.
Qed.

Lemma final_bytes m up ws w d h :
  Wrote m up ws w d h -> d = false -> MayKeep m (last ws none_yet) ->
  exists pre u, w = pre ++ u /\ RspOctets rstrict m u (last ws none_yet) CKeep.
Proof.
  induction 1 as [r u k W _ _|r u W|r u k0 ws w d k _ _ _ W IH]; intros E P.
  - exists [], u. split; [reflexivity|exact (keep_wire _ _ _ _ W P)].
  - discriminate.
  - destruct (wrote_last _ _ _ _ _ _ W) as (l&f&L&_).
    assert (A : last (r :: ws) none_yet = last ws none_yet).
    { rewrite L. change (r :: l ++ [f]) with ((r :: l) ++ [f]). now rewrite !last_last. }
    rewrite A in P |- *. destruct (IH E P) as (v&t&->&U).
    exists (u++v), t. split; [apply app_assoc|exact U].
Qed.

Section Position.
Variable c : ccfg.
Variable d : scfg.
Variable k : cconn.
Variable s : sconn.
Variable i : nat.
Variable allow : nat -> request -> handling -> response -> Prop.

Definition permit q how r :=
  Steady c d (k,s) /\ Framings k s /\ i < c_owner k /\ i < s_done s /\
  c_mode k = MSend /\ c_end k = EOpen /\ s_write s = WOpen /\
  nth_error (s_log s) i = Some (Took q) /\
  (exists ws, nth_error (s_said s) i = Some ws /\ last ws none_yet = r) /\
  compatible q /\ ReqPersists (k_proxy d) q /\
  ~ Suspect (snd (req_version q)) (req_fields q) /\
  MayKeep (req_method q) r /\ allow i q how r.

Definition bound q how := exists r, permit q how r.

Theorem position q how r : permit q how r ->
  exists a x rest ws v pre u tail,
    s_all s = a ++ x /\ Texts (firstn i (c_sent k)) a /\
    nth_error (s_said s) i = Some ws /\ last ws none_yet = r /\
    Forall2 SentAs ws (got_of i (c_got k)) /\
    GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v /\
    c_all k = v ++ (pre ++ u) ++ tail ++ c_in k /\
    kept_exchange (k_proxy d) x q rest false r u.
Proof.
  intros (S&F&L&D&M&_&_&Q&(ws&N&E)&C&P&B&K&A).
  destruct (conn_exchange _ _ _ _ _ S F L D)
    as (q0&e&gs&w&h&a&x&T&U&V&Y&X&_&R&Sim&_&G).
  rewrite Q in U. injection U as <-. rewrite N in V. injection V as <-.
  destruct R as (rest&cl&R). pose proof (proj1 (Sim q eq_refl)) as Z.
  destruct (group_interval _ _ _ _ _ S F (or_introl M) L D)
    as (v&b&t&t'&p&e&gs&j&j'&I&_&J&_&T'&_&N'&W&_).
  rewrite T in T'. injection T' as <-. rewrite N in N'. injection N' as <-.
  rewrite Z in W. subst r.
  destruct (final_bytes _ _ _ _ _ _ W eq_refl K) as (pre&u&->&H).
  exists a,x,rest,ws,v,pre,u,t. do 7 (split; [auto|]).
  split; [exact (keep_frame _ _ _ _ _ (proj2 (common _ _ _ _ _ C) R) P B)|].
  split; [split; [now split|eapply kept_rsp; exact K]|exact H].
Qed.

Theorem no_close q how r : permit q how r ->
  says_close (req_fields q) = false /\ says_close (rsp_fields r) = false.
Proof.
  intro H. destruct (position _ _ _ H) as (a&x&z&ws&v&p&u&t&_&_&_&_&_&_&_&_&G&_).
  exact (neither_close _ _ _ _ G).
Qed.

(** The permission is for this cursor position only. Do not use [bound]
    as a global policy for a run containing repeated identical requests. *)
Theorem cursor decode refuse established by_head old q how r :
  map (fun z : HFIngress.record => Took (fst z)) old = firstn i (s_log s) ->
  permit q how r -> eligible decode refuse q how ->
  length old = i /\ exists a x rest, s_all s = a ++ x /\ Texts (firstn i (c_sent k)) a /\
    forall m, m = Open \/ m = Ended ->
    move decode bound (k_proxy d) refuse established (k_lim d) (k_lv d) by_head
      (State (s_all s) old x Open) (Process q how)
      (State (s_all s) (old++[(q,how)]) rest m).
Proof.
  intros O H E. split.
  { pose proof H as (_&_&_&_&_&_&_&N&_).
    assert (L : i < length (s_log s)) by (apply nth_error_Some; congruence).
    apply (f_equal (@length entry)) in O. rewrite length_map, length_firstn in O. lia. }
  destruct (position _ _ _ H) as (a&x&z&ws&v&p&u&t&Y&T&_&_&_&_&_&F&[G _]&_).
  exists a,x,z. split; [exact Y|]. split; [exact T|].
  intros m M. eapply Handle with (e:=EOpen) (c:=false).
  - now apply Read.
  - exact E.
  - destruct M as [->| ->]; [split; [exact G|now exists r]|exact I].
  - destruct M as [->| ->]; discriminate.
Qed.
End Position.

(** A reply carrying close stops further server replies even when later
    requests had already arrived. The client cannot start another request
    once it has received that response. *)
Theorem reply_close c d k s i ws r :
  Steady c d (k,s) -> Framings k s -> i < c_owner k -> i < s_done s ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  S i = s_done s /\ s_mode s = Halted /\ (Closing (s_write s) \/ s_write s = WSwitched) /\
  (forall s', SRun d s s' -> s_log s' = s_log s) /\
  forall k', KRun c k k' -> c_sent k' = c_sent k.
Proof.
  intros Y F L D N I C.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Y)) as (K&R&_).
  destruct (close_said_closes _ _ _ _ _ R N I C) as (A&B&H).
  destruct (conn_exchange _ _ _ _ _ Y F L D) as (q&e&gs&w&h&a&x&_&_&V&_&_&_&_&_&_&G).
  rewrite N in V. injection V as <-.
  apply in_split in I as (l&b&->).
  apply Forall2_app_inv_l in G as (before&after&_&G&E).
  inversion G as [|? r2 ? rs S2 _]; subst.
  destruct S2 as (_&_&_&Sim&_).
  assert (J : In r2 (got_of i (c_got k))) by (rewrite E; apply in_or_app; right; now left).
  apply in_got_of in J.
  rewrite (says_close_sim _ _ Sim) in C.
  pose proof (close_got_shut _ _ _ _ K J C) as Z.
  split; [exact A|]. split; [exact B|]. split; [exact H|].
  split; [intros s' U; exact (proj1 (server_shut _ _ _ B U))|].
  intros k' U. exact (proj1 (client_shut c k k' ltac:(destruct Z; congruence) U)).
Qed.

Theorem request_close c d k s i q :
  JRun c d jfresh (k,s) -> nth_error (s_log s) i = Some (Took q) ->
  says_close (req_fields q) = true -> i < c_owner k -> i < s_done s ->
  (Closing (s_write s) \/ s_write s = WSwitched) /\
  (c_mode k = MClosed \/ c_mode k = MSwitched) /\
  (forall s', SRun d s s' -> s_log s' = s_log s) /\
  (forall k', KRun c k k' -> c_sent k' = c_sent k).
Proof.
  intros R N C L D.
  destruct (conn_request_close _ _ _ _ _ _ R N C) as (_&M&Z&H&A).
  destruct (conn_ends _ _ _ _ R) as (K&S&_).
  destruct (conn_requests _ _ _ _ _ _ R N) as (p&T&(_&_&_&V&_)&_).
  pose proof (pre_current _ _ S) as [B _].
  split; [apply A; lia|]. split.
  - eapply close_sent_closes; [exact K|exact T| |exact L].
    now rewrite (says_close_sim _ _ V).
  - split; intros t U; [exact (proj1 (server_shut _ _ _ H U))|
      exact (proj1 (client_shut _ _ _ M U))].
Qed.
