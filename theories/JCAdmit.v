(** * TD-F08 (file JCAdmit): the joint observation, split for admission

    docs/jdc-closure-v1.md, the review by JDC of [TDJoint.joint] (TD-II-B,
    TD28) under the criteria of TI-04: obtained independently, of use in
    more than one setting, not dependent on the expected answer.

    - [joint_split]: on legal executions the joint observation is exactly
      the two answers paired with the rest ([snd (joint e)]); it holds
      nothing else.
    - [rest_ext]: the rest is continued on its own: after one more message
      read it is a function of the old rest and the message, without the
      flags.
    - [flags_ext]: the flags are continued by adding, to the old flags,
      the two target conditions ([TDJoint.fits], [TDJoint.off]) checked
      on the old rest; they are the answers computed step by step.

    No axiom. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import PSRealize MTSufficiency JDDomain JCOrder JCLocal TDJoint.
Import ListNotations.

Theorem joint_split e : Legal e -> joint e = ((qcrossb e, qendb e), snd (joint e)).
Proof. intros L. rewrite (joint_spec e L). reflexivity. Qed.

Theorem rest_ext e m c : snd (joint (ext e (m, c))) = drop c (snd (joint e)).
Proof. rewrite joint_ext. destruct (joint e) as ((vc, ve), l). reflexivity. Qed.

Theorem flags_ext e m c : fst (joint (ext e (m, c))) =
  (fst (fst (joint e)) || negb (fits m (snd (joint e))), snd (fst (joint e)) || off m (snd (joint e))).
Proof. rewrite joint_ext. destruct (joint e) as ((vc, ve), l). reflexivity. Qed.
