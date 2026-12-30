(** * HSD-II-C: HTTP/2 executions of HS under the frozen SD 2.0

    The execution domain of HS for one HTTP/2 connection is
    [HSH2Origin.H2Normal]: an execution [HFXH2Free.IRun] of HF's events,
    each end keeping to HF's machine ([HFXH2Into.Behaves]).  The frozen
    definition of SD 2.0 for one HTTP/2 connection is on those same
    events: [TRUnits2.Src2] and [TRUnits2.Desync2], which is
    [TRUnits.Desync_u] on [TRFreeRun.free_deeds], with the units of no
    message.  [TRUnits2.src2_core] holds of every list of events.

    - [h2_core]: so it holds on every execution of the domain.  Nothing is
      new; it is the frozen equivalence, put where HS can use it.  It does
      not go through the nine pairs of an intermediary
      ([TRFreePair.nine_units_core]) nor through [HFXH2Into.into_run].
    - [h2_unsourced_written]: on such an execution, a unit that a reader
      took was written by its peer ([TRUnits2.took_written2]); whether it
      was in a message is what [Desync2] asks.

    What this does not say: whether [Desync2] can happen there. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Front TRCommon TRFreeTwo TRFreeRun TRUnits TRUnits2 HSH2Origin.
From FvHttp Require HFHpack.
Set Default Goal Selector "!".

Section Two.
Variables (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z).

Theorem h2_core t s L : H2Normal pol limit t s L -> (Core (Src2 t) <-> ~ Desync2 t).
Proof. intros _. exact (src2_core t). Qed.

Theorem h2_unsourced_written t s L l p n : H2Normal pol limit t s L -> Took2 t l p n ->
  p < List.length (octets (isaid (from_ (snd l)) t)).
Proof. intros (R & _) T. exact (took_written2 t s l p n R T). Qed.
End Two.
