(** * SD55: the structural definition of request smuggling (K3), stated once

    Scope: one hop, HTTP/1.1 byte carrier, request direction.  [cs] are the
    ends of the requests the upstream wrote, [ce] the downstream
    consumption ends (message [j] starts at [ms ce j = prev ce j]), [me] the
    downstream message ends.

    - [SmugglingFree]: every committed message is interval-clean.
    - [smuggling_free_iff]: on well-formed configurations, that is: every
      message starts where some written request starts, and does not run
      past that request's end.
    - [smuggling_iff]: request smuggling is [MsgViolation] (K3), the
      negation of [SmugglingFree].
    - [exec_smuggling_free]: every execution of a faithful, stable reader
      that reports message ends faithfully ([MsgFaithful]; no head
      contract) is smuggling free, when no write is empty. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import CompSpec CompStream CompTrace SDExecution SDCorrespondence SDLayers SDCarrier SDH1 SDMsg
  SDSyntax SDContract SDPoint SDSynObs SDControls SDCausal.
Import ListNotations.

Definition SmugglingFree (cs ce me : list nat) : Prop := forall j, j < length me -> MClean cs ce me j.

Theorem smuggling_free_iff cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (SmugglingFree cs ce me <->
   forall j, j < length me -> exists i, i < length cs /\ ms ce j = prev cs i /\ nth j me 0 <= nth i cs 0).
Proof.
  intros U D Hr. split.
  - intros H j Lj. apply (mclean_iff cs hs ce me gs j U D Hr Lj), H, Lj.
  - intros H j Lj. apply (mclean_iff cs hs ce me gs j U D Hr Lj), H, Lj.
Qed.

Theorem smuggling_iff cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (MsgViolation cs ce me <-> ~ SmugglingFree cs ce me).
Proof.
  intros U D Hr. split.
  - intros (j & Lj & N) H. exact (N (H j Lj)).
  - intros N. destruct (bounded_dec (fun j => j < length me /\ ~ MClean cs ce me j) (length me)) as [(j & _ & Lj & M)|M].
    + intros j. destruct (lt_dec j (length me)) as [l|l]; [|right; tauto].
      destruct (mclean_dec cs hs ce me gs j U D Hr l) as [a|a]; [right; tauto|left; tauto].
    + exists j. split; [exact Lj|exact M].
    + exfalso. apply N. intros j Lj. destruct (mclean_dec cs hs ce me gs j U D Hr Lj) as [a|a]; [exact a|].
      exfalso. apply M. exists j. split; [exact Lj|split; [exact Lj|exact a]].
Qed.

Section Exec.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).
  Variable me : list A -> nat.
  Hypothesis Hmf : MsgFaithful A W Q' wbytes P mr me.

  (** Only the message-end contract is needed: K3 does not look at heads. *)
  Theorem exec_smuggling_free s t : (forall w, P w -> wbytes w <> []) -> Exec A W Q' wbytes P mr (s :: t) ->
    SmugglingFree (ends A W wbytes (s_fwd A W Q' s)) (recf A W Q' (s :: t)) (recm A W Q' wbytes me (s :: t)).
  Proof.
    intros Ne X j Lj.
    pose proof (exec_reach _ _ _ _ _ _ s t X) as Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lgf. rewrite length_map in Lgf.
    destruct (exec_ends_nms _ _ _ _ wbytes view R P mr Hf Hs me Hmf _ X s t eq_refl) as (Lm & Lf & HE).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ _ _ _ _ _ _ X s t eq_refl)) as (_ & RI).
    rewrite Lm in Lj.
    assert (Lw : j < length (s_fwd A W Q' s)) by lia.
    apply (aligned_clean _ _ _ j j (ends_incr _ _ wbytes P _ Ne F)); [rewrite length_ends; exact Lw| |].
    - unfold ms. rewrite (prev_ends _ _ wbytes _ j Lw). destruct j as [|k]; [reflexivity|].
      cbn [prev]. apply RI; [lia|left; lia].
    - rewrite (proj1 (HE j Lj)), (nth_ends _ _ wbytes _ j Lw). lia.
  Qed.
End Exec.
