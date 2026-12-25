(** * HF-III-H1: the life of a request on a connection

    HF-R3 (HF-III-D review): the interval of the group the client reads
    in the step that ends its reading, when that step also ends the
    connection or switches it.  [HFMulti.interval_kept] starts from a
    state where the client still reads and the group is read; the step
    that reads a final response that closes ([after_final]) or switches
    ([CTunnel]) goes straight to [MClosed] or [MSwitched].  For a final
    response that ends by itself, the group is written out at that step
    already, and what both ends hold of it is kept on every later state
    ([final_kept]).  A final response that ends with the connection
    ([CClose]) keeps the exception of [HFMulti.final_interval].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex
  HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti.
Import ListNotations.

(** The group of the final response the client is about to read is all
    written when that response ends by itself. *)
Lemma final_written c d k s q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true -> ck <> CClose ->
  exists V0 w ws h, c_all k = V0 ++ w ++ x' /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (s_said s)) V0 /\
    nth_error (s_said s) (c_owner k) = Some ws /\ nth_error (c_sent k) (c_owner k) = Some q /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s (c_owner k).
Proof.
  intros Sy F Rk Wq Hr Fi Nc. pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)).
  destruct (final_interval _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi) as (V0 & pre & ws & Ca & Gt & Nw & Nq & [(u & h & Ec & W)|(_ & X & _)]); [|destruct (Nc X)].
  exists V0, (pre ++ u), ws, h. rewrite Ec in Ca. rewrite <- !app_assoc. split; [exact Ca|]. split; [exact Gt|]. split; [exact Nw|]. split; [exact Nq|]. split; [exact W|].
  pose proof (steady_done _ _ _ _ Sy) as Dn. pose proof (said_done _ _ R2) as Ls.
  assert (Lt : c_owner k < s_done s) by (rewrite <- Ls; apply nth_error_Some; congruence).
  unfold Written. destruct (Nat.lt_ge_cases (S (c_owner k)) (s_done s)) as [L|L]; [left; exact L|right]. split; [lia|].
  pose proof (run_inv _ _ _ (fresh_inv d) R2) as I. destruct (si_said _ _ I) as (kk & P & _). pose proof (si_done _ _ I) as Dl.
  destruct (nth_error (s_log s) (c_owner k)) as [a|] eqn:Na; [|apply nth_error_None in Na; lia].
  assert (Ed : s_done s = S (c_owner k)) by lia.
  assert (Es : s_said s = firstn (c_owner k) (s_said s) ++ [ws]).
  { rewrite <- (firstn_S_nth _ _ _ Nw), <- Ed, <- Ls, firstn_all. reflexivity. }
  rewrite Ed, (firstn_S_nth _ _ _ Na), Es in P. destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w' & Eo & P' & Rp).
  pose proof (replies_gtexts _ _ _ _ (c_owner k) _ R F ltac:(lia) Dn P') as G1.
  destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Nq Rp) as (dd & W1).
  rewrite Eb, Ca, <- !app_assoc in Eo.
  assert (Ev : V0 = v') by exact (gtexts_unique _ _ _ _ _ _ Gt G1 Eo). subst v'. apply app_inv_head in Eo.
  assert (Ew : pre ++ u = w') by exact (wrote_unique _ _ _ _ _ _ _ _ (x' ++ b0 ++ s_left s) [] W W1 ltac:(rewrite app_nil_r, <- Eo, <- !app_assoc; reflexivity)).
  rewrite <- Ew in Eo. assert (E2 : (pre ++ u) ++ (x' ++ b0 ++ s_left s) = (pre ++ u) ++ []) by (rewrite app_nil_r, <- app_assoc; exact Eo).
  apply app_inv_head in E2. apply app_eq_nil in E2 as [_ E2]. apply app_eq_nil in E2 as [_ E2]. exact E2.
Qed.

(** HF-R3: what the step that reads such a final response, and every
    later step, keeps of its group, whatever the client does with the
    connection at that step (it may close it, [after_final], or switch,
    [CTunnel]): the client's received octets and the server's written
    octets begin with the texts of the earlier groups and then exactly
    the text of this one, and the group stays written. *)
Theorem final_kept c d k s k' s' q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true -> ck <> CClose -> JRun c d (k, s) (k', s') ->
  exists V0 w t t' ws h, c_all k' = V0 ++ w ++ t /\ s_out s' = V0 ++ w ++ t' /\
    GTexts (firstn (c_owner k) (c_sent k')) (firstn (c_owner k) (s_said s')) V0 /\
    nth_error (c_sent k') (c_owner k) = Some q /\ nth_error (s_said s') (c_owner k) = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s' (c_owner k).
Proof.
  intros Sy F Rk Wq Hr Fi Nc R. destruct (final_written _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi Nc) as (V0 & w & ws & h & Ca & G & Nw & Nq & W & Wn).
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & _ & _ & (b0 & Eb)).
  destruct (jrun_streams _ _ _ _ R) as ((t1 & E1) & (t2 & E2) & Wm). destruct (completed_kept _ _ _ _ R) as ((t3 & E3) & (t4 & E4) & (t5 & E5) & _). cbn [fst snd] in *.
  assert (Li : c_owner k < length (s_said s)) by (apply nth_error_Some; congruence).
  assert (Lq : c_owner k < length (c_sent k)) by (apply nth_error_Some; congruence).
  exists V0, w, (x' ++ t1), (x' ++ b0 ++ t2), ws, h. rewrite E1, E2, E4, E5, Eb, Ca, !firstn_app_le by lia. rewrite <- !app_assoc.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact G|].
  rewrite !nth_error_app1 by lia. split; [exact Nq|]. split; [exact Nw|]. split; [exact W|]. exact (Wm _ Wn).
Qed.
