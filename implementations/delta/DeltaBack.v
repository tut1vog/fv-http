(** * QA-IV (file DeltaBack): SD-2.0's account of an exchange, on the base's
      executions ([TRPairs.GivenBack])

    [DeltaTwo.Straight] is what the delta asks of an execution of the
    intermediary.  It gives SD-2.0's condition that what is written back was
    read for a request sent for that exchange.  So the executions of
    [DeltaFinal.state_cover] and [DeltaAwait.await_cover] have it, the
    second with a request that is there in part. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops QARead QAPair TRPairs.
From IVDelta Require Import DeltaTwo.
Import ListNotations.
Set Default Goal Selector "!".
Section Back.
Variables (cd cu : ccfg) (sd su : scfg) (G : program (h1_front cd sd)) (own : nat).
Theorem straight_back t s : PRun G cu su jfresh t s -> Straight cd sd t -> GivenBack cd sd own t.
Proof.
  intros R [S1 S2 S3 S4] x src h n r (t1 & y & t2 & E & I & _) Rd. assert (I' : In (x, src) (gives t)) by (rewrite E; unfold gives; rewrite flat_map_app; apply in_or_app; left; exact I).
  destruct (S3 x src I') as (k & h0 & n0 & r0 & -> & Nk & C0 & Vw & (sn & k' & v & Is & Cs & Qs & Ks & Hs)). cbn [read_of] in Rd. rewrite Nk, Vw in Rd. injection Rd as <- <- <-.
  exists sn. rewrite C0. split; [|unfold for_whom; rewrite Ks, Hs; reflexivity].
  assert (Rj : QAPair.Pair (std sd) (std su) cd sd cu su G t s) by (apply qa_pair_std; exact R). destruct (qa_pair_ids _ _ _ _ _ _ _ _ _ 0 Rj) as (Nm & _).
  set (l := filter (fun y0 => sd_conn y0 =? 0) (sends t)) in *. assert (B : map sd_inst l = begun (up_ev 0 t)) by exact (sends_begun _ _ _ _ _ _ _ 0 R). rewrite <- B, map_map in Nm.
  assert (Il : In sn l) by (apply filter_In; split; [exact Is|rewrite Cs; reflexivity]). apply In_nth_error in Il as (i & Ni). pose proof (map_nth_error (fun z => qi_num (sd_inst z)) _ _ Ni) as Q. rewrite Nm in Q.
  assert (Li : i < length l) by (apply nth_error_Some; congruence). rewrite (nth_error_nth' _ 0) in Q by (rewrite length_seq, length_map; exact Li). rewrite seq_nth in Q by (rewrite length_map; exact Li). injection Q as Q. rewrite <- Qs, <- Q. exact Ni.
Qed.
End Back.
