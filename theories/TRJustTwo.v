(** * SD-2.0: grounds for what is held to be whole, HTTP/2 (SD2-F36)

    Here too no act declares a message to be all there: an end holds one to
    be whole when the last frame that it has read of it carries the end.
    The end is in what it reads, and there is no second notice to wait for.

    - [flagged]: a final message that is held whole has its last frame so
      marked, whatever the events are, and so its grounds;
    - [ended2]: in every execution its sender had by then written that same
      message, whole. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes HFH2Push HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFXH2Front XOneH2 HSH2Proj HSH2Src HSH2Core TRCommon TRStreams.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Theorem flagged ans us a f z h : In (f, z, true, h) (spans ans a us) -> h = EndsStream us /\ (h = true -> exists v u, us = v ++ [u] /\ fin_of (u_item u) = true).
Proof.
  intros I. assert (E : h = EndsStream us).
  { revert a I. induction us as [|u us IH]; intros a; [intros []|]. cbn [spans]. destruct (ans && interim_unit u) eqn:Q; [|intros [[= _ _ <-]|[]]; reflexivity]. intros [I|I]; [discriminate I|]. rewrite (IH _ I). destruct us as [|v us]; [destruct I|].
    unfold EndsStream. cbn [rev]. destruct (rev us ++ [v]) as [|x l] eqn:R; [destruct (rev us); discriminate R|]. reflexivity. }
  split; [exact E|]. intros ->. symmetry in E. destruct us as [|u v _] using rev_ind; [discriminate E|]. exists v, u. split; [reflexivity|]. unfold EndsStream in E. rewrite rev_app_distr in E. exact E.
Qed.
Lemma whole_stays ans v w : (EndsStream v = true -> w = []) -> forall a f z l, In (f, z, l, true) (spans ans a v) -> In (f, z, l, true) (spans ans a (v ++ w)).
Proof.
  induction v as [|u v IH]; intros H a f z l; [intros []|]. cbn [app spans]. destruct (ans && interim_unit u) eqn:Q.
  - intros [I|I]; [now left|right]. apply IH; [|exact I]. intros E. apply H. destruct v as [|v0 v]; [discriminate E|]. unfold EndsStream in *. cbn [rev] in *. destruct (rev v ++ [v0]) as [|x l0] eqn:R; [discriminate E|exact E].
  - intros [[= <- <- <- E]|[]]. rewrite (H E), app_nil_r, E. now left.
Qed.
Section Run.
Variables (pol : HFHpack.policy) (limit : Z).
Theorem ended2 t1 t2 s up i f z l : WRun pol limit (t1 ++ t2) s -> In (f, z, l, true) (spans (negb up) 0 (kept_units (other (sender up)) i t1)) -> In (f, z, l, true) (spans (negb up) 0 (said_units (sender up) i t1)).
Proof.
  intros R I. assert (R1 : exists s1, WRun pol limit t1 s1).
  { clear I. revert s R. induction t2 as [|e t2 IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (wrun_last _ _ _ _ _ R) as (s0 & R0 & _). eauto. }
  destruct R1 as (s1 & R1). destruct (kept_said _ _ _ _ (other (sender up)) i R1) as (x & X). assert (Oo : other (other (sender up)) = sender up) by (now destruct up). rewrite Oo in X. rewrite X. apply whole_stays; [|exact I]. intros E. exact (ends_all _ _ _ _ _ _ _ _ R1 X E).
Qed.
End Run.
