(** * HSD-F18: the answer-time NO keeps H₁

    [HSDLate.at_counter] shows that [S₂], judged when the server answers
    ([ZRuleAt]) rather than when it decides to idle, admits a frozen
    desync on a lax client.  That theorem did not carry [H₁].  The run
    [HSDLate.late_] asks with GET, so both duties of [H₁] hold of it
    vacuously:

    - [late_h1]: [H1 late_].
    - [at_h1_counter]: at every level, [S₂] at the response with [H₁] and
      a lax client admits a frozen desync.

    The strict client at the response is not decided here.  The level of
    the NO is that of [HSDLate]: the message fields the model leaves to
    review (HSD-F05) still bound it. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Grammar HFMultiEx HFXRun HFXInst TRDesync HSDOne HSDInterp HSDZero HSDLate HSDH1.
Import ListNotations.
Set Default Goal Selector "!".

Theorem late_h1 : H1 late_.
Proof.
  split; intros g q I N M; vm_compute in I; destruct I as [<-|[]]; vm_compute in N; injection N as <-; vm_compute in M; discriminate M.
Qed.

Corollary at_h1_counter L : exists c d t, AdmitAt L ZNone Lax c d t /\ H1 t /\ D c d t.
Proof. exists cl2, origin_idle, late_. split; [apply late_admit_at|split; [exact late_h1|exact late_desync1]]. Qed.
