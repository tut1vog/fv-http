(** * HSD-II-A: HTTP/1.1 runs of HS under the frozen SD 2.0

    The execution domains of HS for HTTP/1.1 are runs of HF
    ([HFConn.JRun] from [HFConn.jfresh]), with obligations on the steps
    ([HSHccFix.ExecRfc], [HSBoth.DomBoth], [HSFixed.DomKeep],
    [HSFixed.DomShould]).  The frozen definition of SD 2.0 is on events.
    This file brings the one to the other, with theorems that are there
    already; it proves no new fact of the protocol.

    - [events]: every run of HF has a list of events that is an execution
      of it ([HFXRun.xlift]); [std_run]: such a list is an execution under
      the read rule of HF ([QARead.run_std]), which is [Solid]
      ([QABound.solid_std]).
    - [Src1], [Desync1]: the facts and the desync of SD 2.0 on one
      HTTP/1.1 connection.  They take the pledges of the receiver
      ([TRPledge.Wire_], [TRPledge.deeds_]), and the units of no message
      in the way the frozen nine pairs take them on HTTP/1.1
      ([TRFreePair.took_dn], [TRFreePair.unsent_dn]): there are none to
      take.  [Desync1] is [TRUnits.Desync_u].
    - [one_core]: on every execution of HF, the core holds exactly where
      there is no such desync ([TRPledge.pledged_core] and
      [TRUnits.units_core]).
    - [one_sourced], [one_asked]: why there are no units of no message to
      take: what the client takes for a part of an answer is within a
      message that the server put ([TRUnits1.sourced1]), and what the server
      begins to take is within a request that was begun
      ([TRUnits1.asked1]).  The first is over all the deeds, the pledges
      too: a pledge is a [Got], not a [Used].
    - [rfc_core], [both_core], [keep_core], [should_core]: the same on each
      execution domain of HS for HTTP/1.1.

    What this does not say: that there is no desync on any of them.  It
    says which proposition the answer YES or NO is about. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec HFSeq HFServerConn HFClientConn HFConn HFXRun QARead QABound TRCommon TRBook TRDesync TRShape TRUnits1 TRUnits.
From FvHttp Require TRPledge HSClose HSHccFix HSBoth HSFixed.
Import ListNotations.
Set Default Goal Selector "!".

Section One.
Variables (c : ccfg) (d : scfg).

(** ** The events of a run *)
Theorem events b : JRun c d jfresh b -> exists t, XRun c d t b.
Proof. exact (xlift c d b). Qed.
Lemma std_run t b : XRun c d t b -> QARead.Run (std d) c d t b.
Proof. exact (proj2 (run_std c d t b)). Qed.
Lemma one_shape t b : XRun c d t b -> Shape t.
Proof. intros X. exact (run_shape _ _ _ _ _ (solid_std d) (std_run _ _ X)). Qed.

(** ** The frozen definition on one connection *)
Definition Took1 (_ : bool) (_ _ : nat) : Prop := False.
Definition Unsent1 (_ : bool) (_ : nat) : Prop := False.
Lemma took1_one l p n n' : Took1 l p n -> Took1 l p n' -> n = n'.
Proof. intros []. Qed.
Definition Src1 (t : list xev) := With_units (TRPledge.Wire_ (std d) c d t) Took1 Unsent1.
Definition Desync1 (t : list xev) : Prop := Desync_u (TRPledge.deeds_ (std d) c d t) Took1 Unsent1.

Theorem one_core t b : XRun c d t b -> (Core (Src1 t) <-> ~ Desync1 t).
Proof.
  intros X. apply (units_core _ _ _ _ took1_one).
  exact (TRPledge.pledged_core _ _ _ (solid_std d) t b (std_run _ _ X)).
Qed.

(** ** Why no unit is taken that was in no message *)
Theorem one_sourced t b p n : XRun c d t b -> TRPledge.deeds_ (std d) c d t (Used (false, p) n) ->
  exists a z, TRPledge.deeds_ (std d) c d t (Put false a z Open_) /\ a <= p < z.
Proof.
  intros X [U|(a & m & _ & E)]; [|discriminate E].
  destruct (sourced1 _ _ _ (one_shape _ _ X) U) as (a & z & P & L). exists a, z. split; [left; exact P|exact L].
Qed.
Theorem one_asked t b a z v : XRun c d t b -> deeds1 t (Got true a z v) -> exists i, Of_req t a i.
Proof. intros X G. exact (asked1 _ _ _ _ (one_shape _ _ X) G). Qed.
Lemma unsourced1_none : ~ @D_unsourced nat bool Took1 Unsent1.
Proof. intros (l & p & n & [] & _). Qed.
Corollary desync1_is t : Desync1 t <-> Desync (TRPledge.deeds_ (std d) c d t).
Proof. unfold Desync1. rewrite desync_u_is. pose proof unsourced1_none. tauto. Qed.

(** ** On the execution domains of HS *)
Theorem run_core b : JRun c d jfresh b -> exists t, XRun c d t b /\ (Core (Src1 t) <-> ~ Desync1 t).
Proof. intros J. destruct (events _ J) as (t & X). exists t. split; [exact X|exact (one_core _ _ X)]. Qed.
Corollary rfc_core b ss : HSHccFix.ExecRfc c d b ss -> exists t, XRun c d t b /\ (Core (Src1 t) <-> ~ Desync1 t).
Proof. intros (_ & G). exact (run_core _ (HSClose.jpathg_jrun _ _ _ _ _ _ G)). Qed.
Corollary both_core b ss : HSBoth.DomBoth c d b ss -> exists t, XRun c d t b /\ (Core (Src1 t) <-> ~ Desync1 t).
Proof. intros (E & _). exact (rfc_core _ _ E). Qed.
Corollary keep_core b ss : HSFixed.DomKeep c d b ss -> exists t, XRun c d t b /\ (Core (Src1 t) <-> ~ Desync1 t).
Proof. intros (_ & G). exact (run_core _ (HSClose.jpathg_jrun _ _ _ _ _ _ G)). Qed.
Corollary should_core b ss : HSFixed.DomShould c d b ss -> exists t, XRun c d t b /\ (Core (Src1 t) <-> ~ Desync1 t).
Proof. intros (K & _). exact (keep_core _ _ K). Qed.
End One.
