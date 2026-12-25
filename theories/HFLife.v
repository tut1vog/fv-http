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
    ([ByClose]) is the one exception ([final_written_cases]).

    HF-R4: the group may be one the server answered early ([W_early]),
    before it read the request's content; it is then in
    [HFMulti.vgroups] and not yet in [s_said].  A final response that
    ends by itself and then closes ([ck = CClose]) is covered as well
    ([final_written_closed], [final_kept_closed]): what decides is how
    the response is delimited, not whether the connection goes on.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex
  HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti.
Import ListNotations.

(** A group the client has consumed all of, from where the earlier
    groups end, is all written. *)
Lemma written_at c d k s i V0 w rest ws q h : Steady c d (k, s) -> Framings k s -> i < vdone s ->
  GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) V0 -> nth_error (vgroups s) i = Some ws -> nth_error (c_sent k) i = Some q ->
  Wrote (req_method q) (offers_upgrade q) ws w false h -> c_all k = V0 ++ w ++ rest -> Written s i.
Proof.
  intros Sy F Li Gt Nw Nq W Ca. pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)).
  pose proof (steady_done _ _ _ _ Sy) as Dn. pose proof (said_done _ _ R2) as Ls.
  pose proof (run_inv _ _ _ (fresh_inv d) R2) as I. destruct (si_said _ _ I) as (kk & u & U & P & K). pose proof (si_done _ _ I) as Dl.
  destruct (steady_minv _ _ _ Sy F) as (_ & Po & _). cbn [fst snd] in Po.
  unfold Written. destruct (Nat.lt_ge_cases (S i) (vdone s)) as [L|L]; [left; exact L|right]. split; [lia|].
  destruct (vopen s) as [|e es] eqn:Ev; [left|right; discriminate].
  destruct (Nat.lt_ge_cases i (s_done s)) as [Lt|Ge].
  - (* a group the server has logged *)
    assert (Pf : pre_final (s_pre s) = false) by (unfold vdone in L; destruct (pre_final (s_pre s)); [lia|reflexivity]).
    assert (Ed : s_done s = S i) by (rewrite (vdone_open _ Pf) in L; lia).
    rewrite (vopen_open _ Pf) in Ev. rewrite Ev in U. cbn in U. rewrite app_nil_r in U.
    rewrite (vgroups_below _ _ Ls Lt) in Nw. rewrite (firstn_vgroups s i Ls ltac:(lia)) in Gt.
    destruct (nth_error (s_log s) i) as [a|] eqn:Na; [|apply nth_error_None in Na; lia].
    assert (Es : s_said s = firstn i (s_said s) ++ [ws]) by (rewrite <- (firstn_S_nth _ _ _ Nw), <- Ed, <- Ls, firstn_all; reflexivity).
    rewrite Ed, (firstn_S_nth _ _ _ Na), Es in P. destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w' & Eo & P' & Rp).
    pose proof (replies_gtexts _ _ _ _ i _ R F ltac:(lia) Dn P') as G1.
    destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Nq Rp) as (dd & W1).
    rewrite Eo, Eb, Ca, <- !app_assoc in U.
    assert (Ev0 : V0 = v') by exact (gtexts_unique _ _ _ _ _ _ Gt G1 U). subst v'. apply app_inv_head in U.
    assert (Ew : w = w') by exact (wrote_unique _ _ _ _ _ _ _ _ (rest ++ b0 ++ s_left s) [] W W1 ltac:(rewrite app_nil_r; exact U)). rewrite <- Ew in U.
    rewrite <- (app_nil_r w) in U at 2. apply app_inv_head in U. apply app_eq_nil in U as [_ U1]. apply app_eq_nil in U1 as [_ U2]. exact U2.
  - (* the group the server answered early: not logged yet *)
    assert (Pf : pre_final (s_pre s) = true) by (unfold vdone in Li; destruct (pre_final (s_pre s)); [reflexivity|lia]).
    assert (Ei : i = s_done s) by (unfold vdone in Li; rewrite Pf in Li; cbn in Li; lia). subst i.
    assert (Np : s_pre s <> []) by (intros X; rewrite X in Pf; discriminate Pf).
    rewrite (K (or_intror Np)) in P.
    assert (Nw' : nth_error (vgroups s) (s_done s) = Some (map fst (s_pre s))).
    { unfold vgroups. destruct (s_pre s) as [|e0 l0]; [contradiction|]. rewrite nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
    rewrite Nw in Nw'. injection Nw' as ->.
    destruct (Po Np) as (q0 & Q0 & W0). rewrite Nq in Q0. injection Q0 as <-.
    destruct (prewell_last _ _ W0 Pf) as (l & r & t & k0 & Ep & Fo & Ur & Ir & N1).
    pose proof (open_wrote _ (offers_upgrade q) _ _ _ _ Fo Ur Ir N1) as W2.
    rewrite Ep, map_app in W. cbn [map fst] in W. rewrite Ep, pre_text_snoc in U.
    assert (P' : Replies (firstn (s_done s) (s_log s)) (firstn (s_done s) (s_said s)) u CKeep) by (rewrite <- Ls at 2; rewrite firstn_all; exact P).
    pose proof (replies_gtexts _ _ _ _ (s_done s) _ R F (Nat.le_refl _) Dn P') as G1.
    rewrite (firstn_vgroups s (s_done s) Ls (Nat.le_refl _)) in Gt.
    rewrite Eb, Ca, <- !app_assoc in U.
    assert (Ev0 : V0 = u) by exact (gtexts_unique _ _ _ _ _ _ Gt G1 U). subst u.
    apply app_inv_head in U.
    assert (Ew : w = pre_text l ++ t) by exact (wrote_unique _ _ _ _ _ _ _ _ (rest ++ b0 ++ s_left s) [] W W2 ltac:(rewrite app_nil_r; exact U)). rewrite Ew in U.
    rewrite <- (app_nil_r (pre_text l ++ t)) in U at 2. apply app_inv_head in U. apply app_eq_nil in U as [_ U1]. apply app_eq_nil in U1 as [_ U2]. exact U2.
Qed.

(** The group of the final response the client is about to read:
    either that response ends by itself, and the group is all written
    and the client consumed exactly its text; or it ends with the
    connection, and what the server wrote for it may go on past what
    has arrived. *)
Theorem final_written_cases c d k s q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true ->
  (exists V0 w ws h, c_all k = V0 ++ w ++ x' /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    nth_error (vgroups s) (c_owner k) = Some ws /\ nth_error (c_sent k) (c_owner k) = Some q /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s (c_owner k)) \/
  (x' = [] /\ ck = CClose /\ exists V0 pre ws bb, c_all k = V0 ++ pre ++ c_in k /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    nth_error (vgroups s) (c_owner k) = Some ws /\ s_out s ++ s_left s = V0 ++ pre ++ c_in k ++ bb /\
    Wrote (req_method q) (offers_upgrade q) ws (pre ++ c_in k ++ bb) true CClose).
Proof.
  intros Sy F Rk Wq Hr Fi.
  destruct (final_interval _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi) as (Lt & V0 & pre & ws & Ca & Gt & Nw & Nq & [(u & h & Ec & W)|(Ex & Ck & bb & Eo & W)]).
  - left. exists V0, (pre ++ u), ws, h. rewrite Ec in Ca. rewrite <- !app_assoc. split; [exact Ca|]. split; [exact Gt|]. split; [exact Nw|]. split; [exact Nq|]. split; [exact W|].
    apply (written_at _ _ _ _ _ V0 (pre ++ u) x' ws q h Sy F Lt Gt Nw Nq W). rewrite <- app_assoc. exact Ca.
  - right. split; [exact Ex|]. split; [exact Ck|]. exists V0, pre, ws, bb. auto.
Qed.

(** HF-R3: the group of a final response that does not close. *)
Corollary final_written c d k s q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true -> ck <> CClose ->
  exists V0 w ws h, c_all k = V0 ++ w ++ x' /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    nth_error (vgroups s) (c_owner k) = Some ws /\ nth_error (c_sent k) (c_owner k) = Some q /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s (c_owner k).
Proof. intros Sy F Rk Wq Hr Fi Nc. destruct (final_written_cases _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi) as [X|(_ & X & _)]; [exact X|contradiction]. Qed.

(** HF-R3, the case HS asks for: the group the server decided on does
    not end with the connection; the final response may still close it
    ([ck = CClose]). *)
Corollary final_written_closed c d k s q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true ->
  (forall ws w h, nth_error (vgroups s) (c_owner k) = Some ws -> ~ Wrote (req_method q) (offers_upgrade q) ws w true h) ->
  exists V0 w ws h, c_all k = V0 ++ w ++ x' /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    nth_error (vgroups s) (c_owner k) = Some ws /\ nth_error (c_sent k) (c_owner k) = Some q /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s (c_owner k).
Proof.
  intros Sy F Rk Wq Hr Fi Nb. destruct (final_written_cases _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi) as [X|(_ & _ & V0 & pre & ws & bb & _ & _ & Nw & _ & W)];
    [exact X|destruct (Nb _ _ _ Nw W)].
Qed.

Lemma firstn_nth_eq {A : Type} n (l l' : list A) : (forall j, j < n -> nth_error l' j = nth_error l j) -> firstn n l' = firstn n l.
Proof. intros E. apply nth_error_ext. intros j. rewrite !nth_error_firstn. destruct (Nat.ltb_spec j n); [apply E; lia|reflexivity]. Qed.

(** What every later state keeps of such a group. *)
Lemma written_kept c d k s k' s' V0 w x' ws q h : Steady c d (k, s) -> JRun c d (k, s) (k', s') ->
  c_all k = V0 ++ w ++ x' -> GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 ->
  nth_error (vgroups s) (c_owner k) = Some ws -> nth_error (c_sent k) (c_owner k) = Some q -> Wrote (req_method q) (offers_upgrade q) ws w false h -> Written s (c_owner k) ->
  exists t t', c_all k' = V0 ++ w ++ t /\ s_out s' = V0 ++ w ++ t' /\
    GTexts (firstn (c_owner k) (c_sent k')) (firstn (c_owner k) (vgroups s')) V0 /\
    nth_error (c_sent k') (c_owner k) = Some q /\ nth_error (vgroups s') (c_owner k) = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s' (c_owner k).
Proof.
  intros Sy R Ca G Nw Nq W Wn. pose proof (steady_run _ _ _ Sy) as R0. destruct (conn_ends _ _ _ _ R0) as (_ & _ & _ & (b0 & Eb)).
  destruct (jrun_streams _ _ _ _ R) as ((t1 & E1) & (t2 & E2) & Wm). destruct (completed_kept _ _ _ _ R) as (_ & _ & (t5 & E5) & _). cbn [fst snd] in *.
  destruct (jrun_vstable _ _ _ _ _ R0 R) as [_ Ev]. cbn [snd] in Ev.
  assert (Lo : c_owner k < vdone s) by (destruct Wn as [X|[X _]]; lia).
  assert (Lq : c_owner k < length (c_sent k)) by (apply nth_error_Some; congruence).
  exists (x' ++ t1), (x' ++ b0 ++ t2). rewrite E1, E2, E5, Eb, Ca, !firstn_app_le by lia. rewrite <- !app_assoc.
  split; [reflexivity|]. split; [reflexivity|]. split; [rewrite (firstn_nth_eq (c_owner k) (vgroups s) (vgroups s')); [exact G|intros j Lj; apply Ev; lia]|].
  rewrite nth_error_app1 by lia. split; [exact Nq|]. split; [rewrite Ev by exact Lo; exact Nw|]. split; [exact W|exact (Wm _ Wn)].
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
    GTexts (firstn (c_owner k) (c_sent k')) (firstn (c_owner k) (vgroups s')) V0 /\
    nth_error (c_sent k') (c_owner k) = Some q /\ nth_error (vgroups s') (c_owner k) = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s' (c_owner k).
Proof.
  intros Sy F Rk Wq Hr Fi Nc R. destruct (final_written _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi Nc) as (V0 & w & ws & h & Ca & G & Nw & Nq & W & Wn).
  destruct (written_kept _ _ _ _ _ _ _ _ _ _ _ _ Sy R Ca G Nw Nq W Wn) as (t & t' & X). exists V0, w, t, t', ws, h. exact X.
Qed.
Theorem final_kept_closed c d k s k' s' q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true ->
  (forall ws w h, nth_error (vgroups s) (c_owner k) = Some ws -> ~ Wrote (req_method q) (offers_upgrade q) ws w true h) -> JRun c d (k, s) (k', s') ->
  exists V0 w t t' ws h, c_all k' = V0 ++ w ++ t /\ s_out s' = V0 ++ w ++ t' /\
    GTexts (firstn (c_owner k) (c_sent k')) (firstn (c_owner k) (vgroups s')) V0 /\
    nth_error (c_sent k') (c_owner k) = Some q /\ nth_error (vgroups s') (c_owner k) = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Written s' (c_owner k).
Proof.
  intros Sy F Rk Wq Hr Fi Nb R. destruct (final_written_closed _ _ _ _ _ _ _ _ _ Sy F Rk Wq Hr Fi Nb) as (V0 & w & ws & h & Ca & G & Nw & Nq & W & Wn).
  destruct (written_kept _ _ _ _ _ _ _ _ _ _ _ _ Sy R Ca G Nw Nq W Wn) as (t & t' & X). exists V0, w, t, t', ws, h. exact X.
Qed.
