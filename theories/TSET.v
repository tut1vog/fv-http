(** * TD-Σ v0.4: the ET-VERDICT entry on the evaluator's records (TDS-F30)

    The evaluator of ET-VERDICT gives an execution as a writer's messages
    and a reader's messages [s, m): it does not keep where a read stopped
    consuming.  Its own projection to D1 ([lift] in scripts/check-jd.py,
    JD-F10) shifts the record to 0 and takes the next start as the end of
    consumption, and the end of the message for the last read.  This
    module shows that the candidate's verdict does not depend on that
    choice:

    - [exec_verdict]: on a legal execution, the verdict of the execution
      entry is MT1's answer, [t1_judge q (t1_obs e)];
    - [verdict_pairs]: two legal executions with the same writer and the
      same reads [(s, m)] get the same verdict, whatever their ends of
      consumption.  So the ends that [lift] fills in, which the record
      does not have, do not change the verdict; they only make the
      execution legal.

    No axiom. *)

From Stdlib Require Import List.
From FvHttp Require JDDomain JCLocal TSEval TSOut.
Import ListNotations.

Import TSEval.D1.

Theorem exec_verdict e q : JDDomain.Legal e ->
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec e q) = Some (TSOut.Out.V_ANSWER (t1_judge q (JCLocal.t1_obs e))).
Proof.
  intros L. unfold TSOut.Out.explain_exec. destruct (TSOut.legal_dec e) as [L'|N]; [|contradiction].
  cbn [option_map]. f_equal. apply (proj2 (proj2 (TSOut.Out.explain_iff _ _))).
  apply (answer_by E_T1); [left; reflexivity|reflexivity|]. cbn. reflexivity.
Qed.

Definition pairs (r : list (nat * nat * nat)) : list (nat * nat) := map fst r.

Theorem verdict_pairs e e' q : JDDomain.Legal e -> JDDomain.Legal e' ->
  JDDomain.wr e = JDDomain.wr e' -> pairs (JDDomain.rd e) = pairs (JDDomain.rd e') ->
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec e q) = option_map TSOut.Out.v_all (TSOut.Out.explain_exec e' q).
Proof.
  intros L L' W P. rewrite (exec_verdict e q L), (exec_verdict e' q L'). unfold JCLocal.t1_obs, JCLocal.marks.
  unfold pairs in P. rewrite W, P. reflexivity.
Qed.
