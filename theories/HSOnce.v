(** * HS-V-C, HS561-HS565 (file HSOnce): the prefix condition is automatic

    The second route to attribution ([HSBrief.brief_attrib],
    [HSPath.recs_p_brief]) carries [HFMulti.NoIdled] on the prefix, and
    HS-F239's third row asks whether the prefix this line cuts satisfies
    it by itself.  It does.

    [HFServerConn.idled_closes] says a connection that has logged its own
    408 is [Halted], and [HFServerConn.server_shut] says a halted server's
    log never grows again.  So a log cannot hold two such entries: once
    the prefix before the last one held one, the log could not have gained
    that last one.  [noidled_before_idle] is that argument, and
    [idle_prefix_invs_auto] and [idle_prefix_recs_auto] are the two
    results of the second route with the premise dropped.

    What this leaves open from that row: nothing.  [RefRefusals.plainly]
    and [HFMulti.Steady], the other two rows, are untouched here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFOctets HFSeq HFServerConn HFClientRead HFClientConn HFConn HFDuplex HFMulti HFLimits HSRefuse HSIdle SORead SOResp HSProjRead HSSplit RefRefusals HSBrief HSPath.
Import ListNotations.

(** ** The server's own steps between two states of a run *)

Lemma jrun_srun c d a b : JRun c d a b -> SRun d (snd a) (snd b).
Proof.
  induction 1 as [|x y R IH H]; [apply SR_here|].
  destruct H as [k k' s S1 B1 F1|k s s' S1 B1 F1]; cbn [snd] in *; [exact IH|].
  exact (SR_step d (snd a) s s' IH S1).
Qed.

(** ** A log holds at most one connection-level 408 *)

Theorem noidled_before_idle c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> NoIdled lg.
Proof.
  intros T E i a Ni.
  destruct (run_split_before_idle c d l b lg m T E) as (l0 & b0 & T0 & E0 & R0).
  assert (R1 : JRun c d jfresh (fst b0, snd b0)) by (destruct b0; exact (steady_run c d _ (strun_steady c d l0 _ T0))).
  destruct (conn_ends c d (fst b0) (snd b0) R1) as (_ & R2 & _).
  assert (Ia : In (Idled a) (s_log (snd b0))) by (rewrite E0; exact (nth_error_In lg i Ni)).
  destruct (idled_closes d (snd b0) a R2 Ia) as (Hm & _ & _ & _).
  destruct (server_shut d (snd b0) (snd b) Hm (jrun_srun c d b0 b R0)) as (Eq & _).
  rewrite E, E0 in Eq.
  assert (L : length (lg ++ [Idled m]) = length lg) by (rewrite Eq; reflexivity).
  rewrite length_app in L. cbn [length] in L. lia.
Qed.

(** ** The second route, with that premise dropped *)

Corollary idle_prefix_invs_auto c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> plainly (snd b) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    MInv (fst b0) (snd b0) /\ XInv (fst b0) (snd b0).
Proof.
  intros T E Pl.
  exact (idle_prefix_invs c d l b lg m T E (noidled_before_idle c d l b lg m T E) Pl).
Qed.

Corollary idle_prefix_recs_auto c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> plainly (snd b) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    (reads (fst b0) -> forall i n a e, nth_error (recs_at i l0) n = Some (a, e) -> RecP (fst b0) (snd b0) i n a e).
Proof.
  intros T E Pl.
  exact (idle_prefix_recs c d l b lg m T E Pl (noidled_before_idle c d l b lg m T E)).
Qed.

(** ** Where the other premise of that route is free

    [RefRefusals.plainly] says each limit refusal is answered by one
    response with no body.  It is vacuous on a run that refused nothing
    ([HSBrief.plainly_no_refusal]), which is the case a generous limit
    configuration gives ([HFLimits.no_limits_ok]).  On such a run the
    second route needs no premise beyond the execution itself. *)

Corollary idle_prefix_invs_norefusal c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] ->
  (forall i st a, nth_error (s_log (snd b)) i <> Some (Refused st a)) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    MInv (fst b0) (snd b0) /\ XInv (fst b0) (snd b0).
Proof.
  intros T E Nr.
  exact (idle_prefix_invs_auto c d l b lg m T E (plainly_no_refusal (snd b) Nr)).
Qed.

Corollary idle_prefix_recs_norefusal c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] ->
  (forall i st a, nth_error (s_log (snd b)) i <> Some (Refused st a)) ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    (reads (fst b0) -> forall i n a e, nth_error (recs_at i l0) n = Some (a, e) -> RecP (fst b0) (snd b0) i n a e).
Proof.
  intros T E Nr.
  exact (idle_prefix_recs_auto c d l b lg m T E (plainly_no_refusal (snd b) Nr)).
Qed.
