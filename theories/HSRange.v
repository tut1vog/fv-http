(** * HS-V-C, HS561-HS565 (file HSRange): the status range, answered by HF

    HS-F235 asked the HF line three questions about final status codes.
    The answers, and the proofs below, are that line's review work,
    handed over for this line to keep: HF's definitions do not change.

    - [no101_before], [client_101_last]: 101 never stands in a group
      another one follows, and a client that reads a 101 as final has
      switched or closed.  So [st <> 101] can be discharged for the
      earlier requests, which is what [HSResolve.finalok_of_run] needs,
      once its premise is narrowed from every group to [j < i].
    - [session_range]: the role entry [HFIngressTransaction.session]
      sends a final response only in 200-599.  So the range is HF's
      protocol obligation at that layer, not an omission.
    - [final_from_range]: with [100 <= st] and [st <> 101], a
      non-interim status is at least 200.

    What stays open is where [100 <= st] comes from: the connection layer
    does not check it, so [HSBoth.DomBoth] does not give it.  See
    [theories/HSStatus.v] for the two runs that show this. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFMulti HFIngressExpect HFIngressTransaction HFIngressDecisionRun.
Import ListNotations.

(* Q3, server: a 101 never stands in a group that another one follows *)
Lemma wrote_keep_no101 m up ws w d k : Wrote m up ws w d k -> k = CKeep ->
  forall r, In r ws -> rsp_status r <> 101.
Proof.
  induction 1 as [r u k W I0 U|r u W|r u k0 ws w d k W I0 _ _ IH]; intros K r' J.
  - destruct J as [<-|[]]. intros S. pose proof (rsp101_tunnel' _ _ _ _ _ W S). congruence.
  - discriminate K.
  - destruct J as [<-|J]; [|exact (IH K _ J)]. intros S. rewrite S in I0. discriminate I0.
Qed.
Theorem no101_before c s i ws r : SRun c sfresh s -> nth_error (s_said s) i = Some ws ->
  S i < s_done s -> In r ws -> rsp_status r <> 101.
Proof.
  intros R N L J. destruct (server_reply _ _ _ _ R N) as (a & w & k & _ & Rp & K). specialize (K L).
  destruct a as [q|st m|m]; [destruct Rp as (d & W)|destruct Rp as (r0 & d & -> & _ & W)|destruct Rp as (r0 & d & -> & _ & W)];
    exact (wrote_keep_no101 _ _ _ _ _ _ W K _ J).
Qed.

(* Q3, client: once it has read a 101 it takes as final, no exchange follows *)
Lemma says101 ro e m x r x' k : ClientSays ro e m x (CRead r x' k) -> rsp_status r = 101 -> k = CTunnel.
Proof.
  intros H S. destruct (client_reads _ _ _ _ _ _ _ H) as [(u & _ & W)|(_ & B & _)].
  - exact (rsp101_tunnel' _ _ _ _ _ W S).
  - destruct B as (minor & st & rs & fs & h & _ & _ & _ & E & T & _). rewrite E in S. cbn in S. subst st.
    unfold tunnel in T. rewrite orb_true_r in T. discriminate T.
Qed.
Definition Over (k : cconn) := c_mode k = MClosed \/ c_mode k = MSwitched.
Theorem client_101_last c k i r q : KRun c cfresh k -> In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q ->
  is_final q r = true -> rsp_status r = 101 -> Over k /\ Datatypes.S i = c_owner k.
Proof.
  intros R. revert i r q. induction R as [|k k' R IH H]; intros i r q J N F St; [destruct J|].
  pose proof (krun_inv _ _ _ (cfresh_inv c) R) as V.
  assert (Lt : In (i, r) (c_got k) -> i < length (c_sent k)).
  { intros X. destruct (proj1 (ki_owns _ _ V _ _ X)) as (q0 & _ & _ & _ & _ & N0 & _). apply nth_error_Some. congruence. }
  assert (Old : In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q -> Over k /\ S i = c_owner k)
    by (intros J0 N0; exact (IH _ _ _ J0 N0 F St)).
  assert (Now : c_mode k = MSend \/ c_mode k = MQuiet -> In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q -> False)
    by (intros M J0 N0; destruct (Old J0 N0) as [[O|O] _]; destruct M; congruence).
  assert (Ow : forall q0 os, c_wait k = q0 :: os -> nth_error (c_sent k) (c_owner k) = Some q0 /\ length (c_sent k) - length os = Datatypes.S (c_owner k)).
  { intros q0 os Ew. destruct (ki_waits _ _ V) as (done & W). rewrite (owner_at _ _ W), W, Ew.
    rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. rewrite length_app. cbn [length]. lia. }
  destruct H as [y E M|e E Ne|q0 u cl M L E W0 Sa Ei|v u Rd L|q0 os r0 x' kk Rd Ew Cs Ff|q0 os r0 x' kk Rd Ew Cs Ff|q0 os st x' Rd Ew Cs Sk|n Rd Ew Un Nn|M|];
    unfold reads in *.
  - exact (Old J N).
  - exact (Old J N).
  - exfalso. cbn [c_got c_sent] in *. rewrite nth_error_app1 in N by exact (Lt J). exact (Now (or_introl M) J N).
  - exact (Old J N).
  - exfalso. cbn [c_got c_sent] in *. apply in_app_or in J as [J|[J|[]]]; [exact (Now Rd J N)|].
    injection J as <- <-. rewrite (proj1 (Ow _ _ Ew)) in N. congruence.
  - cbn [c_got c_sent] in *. apply in_app_or in J as [J|[J|[]]]; [destruct (Now Rd J N)|].
    injection J as <- <-. rewrite (says101 _ _ _ _ _ _ _ Cs St). split; [right; reflexivity|].
    unfold c_owner at 2. cbn [c_sent c_wait]. symmetry. exact (proj2 (Ow _ _ Ew)).
  - exfalso. destruct (interim_up _ _); exact (Now Rd J N).
  - exfalso. exact (Now Rd J N).
  - exfalso. exact (Now (or_introl M) J N).
  - split; [left; reflexivity|]. exact (proj2 (Old J N)).
Qed.

(* Q1, role level *)
Theorem session_range decode stays refuse declines lim lv who old by_head s es t a r i n :
  session decode stays refuse declines lim lv who old by_head s es t ->
  In a es -> In (SendFinal r i n) (ticks a) -> 200 <= status r < 600.
Proof.
  intros H I0 J. induction H as [s|s a0 t rest u C _ IH]; [destruct I0|].
  destruct I0 as [<-|I0]; [|exact (IH I0)].
  inversion C as [s0 a1 m P Cp Pm]; subst. destruct Cp as (_ & [Hs _] & _).
  apply in_split in J as (h1 & h2 & E). rewrite E in Hs.
  exact (proj1 (proj2 (proj2 (at_event _ _ _ _ _ _ _ _ _ Hs)))).
Qed.

Lemma final_from_range st : 100 <= st -> st <> 101 -> interim st = false -> 200 <= st.
Proof.
  unfold interim. intros A B C. destruct (Nat.leb_spec 100 st); [|lia]. destruct (Nat.ltb_spec st 200); [|lia].
  destruct (Nat.eqb_spec st 101); [congruence|discriminate].
Qed.
Print Assumptions no101_before. Print Assumptions client_101_last. Print Assumptions session_range.
