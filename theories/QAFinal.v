(** * QA-I, QA06 (file QAFinal): that an exchange is given one final
      response at most is a fact of HF-X's execution

    [final_once]: in every execution, two responses that the server
    generated in one place and that are both final are the same instance.
    The place, the order in it, the octets and how many of them were
    written ([HFXOctets.outs]) are all in the execution.  So the fact
    that the revised core of SD-TR asks for (one final response instance
    to an exchange) is kept by HF-X; the domain of [TRJointRun] is where
    the number of octets written is lost, not HF-X. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Response HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst.
Import ListNotations.
Set Default Goal Selector "!".

Definition last_only (ws : list response) : Prop := forall n r, nth_error ws n = Some r -> interim (rsp_status r) = false -> S n = length ws.
Lemma one_last r : last_only [r].
Proof. intros [|[|n]] r' N _; try discriminate N. reflexivity. Qed.
Lemma wrote_last m up ws w d k : Wrote m up ws w d k -> last_only ws.
Proof.
  induction 1 as [r u k _ _ _|r u _|r u k0 ws w d k _ I _ _ IH]; [apply one_last|apply one_last|]. intros [|n] r' N F; cbn in N; [injection N as <-; congruence|]. cbn. f_equal. exact (IH _ _ N F).
Qed.
Lemma replied_last a ws w k : Replied a ws w k -> last_only ws.
Proof. destruct a as [q|st m|m]; [intros (d & W); exact (wrote_last _ _ _ _ _ _ W)|intros (r & d & -> & _); apply one_last|intros (r & d & -> & _); apply one_last]. Qed.
(** Of the responses given before the request is taken, too. *)
Lemma pre_last d s : SRun d sfresh s -> last_only (map fst (s_pre s)).
Proof.
  induction 1 as [|s1 s2 _ IH S]; [intros [|n] r N; discriminate N|]. destruct S; cbn [s_pre]; try exact IH; try (intros [|n] ? N; discriminate N).
  match goal with P : pre_final _ = false |- _ => rename P into Pf end. rewrite map_app. intros n r0 N F.
  destruct (Nat.lt_ge_cases n (length (map fst (s_pre s1)))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. rewrite nth_error_map in N. destruct (nth_error (s_pre s1) n) as [x|] eqn:X; [|discriminate N]. injection N as <-.
    assert (T : pre_final (s_pre s1) = true) by (apply existsb_exists; exists x; split; [exact (nth_error_In _ _ X)|rewrite F; reflexivity]). congruence.
  - assert (n < length (map fst (s_pre s1) ++ map fst [(r, t)])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. lia.
Qed.
Theorem final_once c d t b g g' : XRun c d t b -> In g (gens t) -> In g' (gens t) -> ri_group g = ri_group g' ->
  interim (rsp_status (ri_rsp g)) = false -> interim (rsp_status (ri_rsp g')) = false -> g = g'.
Proof.
  destruct b as [k s]. intros R I I' E F F'. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _).
  destruct (proj1 (gens_place _ _ _ _ _ R) _ I) as (ws & N & No). destruct (proj1 (gens_place _ _ _ _ _ R) _ I') as (ws' & N' & No').
  rewrite <- E, N in N'. injection N' as <-.
  assert (L : last_only ws).
  { unfold vgroups in N. destruct (Nat.lt_ge_cases (ri_group g) (length (s_said s))) as [Lt|Ge].
    - rewrite nth_error_app1 in N by exact Lt. destruct (server_reply _ _ _ _ Rs N) as (a & w & h & _ & Rp & _). exact (replied_last _ _ _ _ Rp).
    - rewrite nth_error_app2 in N by exact Ge. pose proof (pre_last _ _ Rs) as P. destruct (s_pre s) as [|x p]; [destruct (ri_group g - length (s_said s)); discriminate N|].
      destruct (ri_group g - length (s_said s)) as [|[|j]]; try discriminate N. injection N as <-. exact P. }
  pose proof (L _ _ No F). pose proof (L _ _ No' F'). refine (gens_one _ _ _ _ _ _ _ R I I' E _). lia.
Qed.
