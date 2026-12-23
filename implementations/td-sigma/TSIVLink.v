(** * TD-Σ v0.5 (TDS72, TDS73): IV's readers in the candidate, in one kernel

    The consumer side of IV's interfaces.  IV's files
    (implementations/interfaces/IVBoth.v, IVConsume.v, IVSettled.v) import
    nothing of the candidate; this file imports both, and is compiled with
    both on the load path (scripts/check-td-sigma-iv.sh), so IV's theorems
    are used here as they are, not restated.  [TSIV.Leaves],
    [TSIV.Settled] and [TSIV.Consumes] have the text of IV's definitions,
    so IV's proofs are proofs of them by conversion: the kernel checks it.

    For a reader whose acceptances are IV's:

    - nginx ([ngx_chain]): [IVBoth.ngx_leaves], [IVConsume.ngx_consumes]
      and [IVSettled.ngx_settled] (premise: the calls, [Calls]);
    - HAProxy ([hap_chain]): [IVBoth.hap_leaves], [IVBoth.hap_settled] and
      [IVConsume.hap_quiet_consumes], on the runs of [QuietReports]
      (premises: [IncOk], [QuietOk]);

    a chain of acceptances that reads a stream to its end
    ([TSIV.Accepted]) is a record of [TSIV.Reads] whose reads are the
    acceptances on the stream ([TSIV.reads_bytes]); it is the only complete
    record of that stream ([TSIV.reads_unique]); with a writer that wrote
    the stream as consecutive messages ([TSIV.Writes]) the execution entry
    takes it, and its verdict is MT1's answer ([TSET.exec_verdict]).

    What is not here: that such a chain exists for a stream (IV describes
    one request; that the next one is read from what is left is the
    hypothesis [TSIV.Accepted], not a theorem of IV); where the writer's
    boundaries come from ([TSIV.Writes] is a premise; MI-3 S0 is not used
    here); that the writer's octets are the reader's.  No axiom. *)

From Stdlib Require Import List ZArith.
From IVClients Require IVBoth IVConsume IVSettled.
From HapFV Require HapInc HapFinal.
From FvHttp Require JDDomain JCLocal TSEval TSOut TSIV TSET.
Import ListNotations.

(** What the three results give, for any reader [R] that has them. *)
Theorem chain A X (R : list A -> X -> list A -> Prop) w xs rds wr q :
  TSIV.Leaves R -> TSIV.Consumes R -> TSIV.Settled R ->
  TSIV.Accepted A X R 0 w xs rds -> TSIV.Writes (length w) wr ->
  (forall i s m c x, nth_error rds i = Some (s, m, c) -> nth_error xs i = Some x -> R (skipn s w) x (skipn c w)) /\
  (forall xs' rds', TSIV.Reads A X R 0 w xs' rds' -> xs' = xs /\ rds' = rds) /\
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex wr rds) q) =
    Some (TSOut.Out.V_ANSWER (TSEval.D1.t1_judge q (JCLocal.t1_obs (JDDomain.Ex wr rds)))).
Proof.
  intros L K S H W. pose proof (TSIV.consumes_reads A X R 0 w xs rds K H) as Rd.
  split; [exact (TSIV.reads_bytes A X R w xs rds L Rd)|split].
  - intros xs' rds' H'. exact (TSIV.reads_unique A X R 0 w xs' rds' xs rds S H' Rd).
  - exact (TSET.exec_verdict _ q (TSIV.reads_legal A X R w xs rds wr Rd W)).
Qed.

(** ** nginx *)
Section NGINX.
Variables (on : IVSettled.S.guard -> bool) (C : IVBoth.Q.conf) (Srv : IVBoth.Q.srvR) (V : list Z -> bool -> Prop)
  (Call : IVSettled.S.CallR) (Disp : IVSettled.S.DispR)
  (PCall : NginxFV.SpecPrhHeader.prh_in -> NginxFV.SpecPrhHeader.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop)
  (KR : NginxFV.SpecKeepalive.ka_in -> Z -> Prop).
Hypothesis CS : FvNgxBridge.IVNgxSemCall.Calls on V Call Disp PCall TgtR KR.

Definition ngx := IVBoth.ngx_accepts C Srv V Call Disp PCall TgtR KR.

Theorem ngx_leaves : TSIV.Leaves ngx.
Proof. exact (IVBoth.ngx_leaves C Srv V Call Disp PCall TgtR KR). Qed.
Theorem ngx_consumes : TSIV.Consumes ngx.
Proof. exact (IVConsume.ngx_consumes C Srv V Call Disp PCall TgtR KR). Qed.
Theorem ngx_settled : TSIV.Settled ngx.
Proof. exact (IVSettled.ngx_settled on C Srv V Call Disp PCall TgtR KR CS). Qed.

Theorem ngx_chain w xs rds wr q :
  TSIV.Accepted _ _ ngx 0 w xs rds -> TSIV.Writes (length w) wr ->
  (forall i s m c x, nth_error rds i = Some (s, m, c) -> nth_error xs i = Some x -> ngx (skipn s w) x (skipn c w)) /\
  (forall xs' rds', TSIV.Reads _ _ ngx 0 w xs' rds' -> xs' = xs /\ rds' = rds) /\
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex wr rds) q) =
    Some (TSOut.Out.V_ANSWER (TSEval.D1.t1_judge q (JCLocal.t1_obs (JDDomain.Ex wr rds)))).
Proof. exact (chain _ _ ngx w xs rds wr q ngx_leaves ngx_consumes ngx_settled). Qed.
End NGINX.

(** ** HAProxy, on the runs of [QuietReports] *)
Section HAPROXY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapFV.HapInc.istages K) (cap : nat).
Hypothesis OK : HapFV.HapInc.IncOk K Kok C.
Hypothesis QOK : HapFV.HapInc.QuietOk K Kok C Kq.

Definition hap := HapFV.HapFinal.QuietReports K Kq C cap.

Theorem hap_leaves : TSIV.Leaves hap.
Proof. exact (IVBoth.hap_leaves K Kok Kq C cap OK QOK). Qed.
Theorem hap_consumes : TSIV.Consumes hap.
Proof. exact (IVConsume.hap_quiet_consumes K Kok Kq C cap OK). Qed.
Theorem hap_settled : TSIV.Settled hap.
Proof. exact (IVBoth.hap_settled K Kok Kq C cap OK QOK). Qed.

Theorem hap_chain w xs rds wr q :
  TSIV.Accepted _ _ hap 0 w xs rds -> TSIV.Writes (length w) wr ->
  (forall i s m c x, nth_error rds i = Some (s, m, c) -> nth_error xs i = Some x -> hap (skipn s w) x (skipn c w)) /\
  (forall xs' rds', TSIV.Reads _ _ hap 0 w xs' rds' -> xs' = xs /\ rds' = rds) /\
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex wr rds) q) =
    Some (TSOut.Out.V_ANSWER (TSEval.D1.t1_judge q (JCLocal.t1_obs (JDDomain.Ex wr rds)))).
Proof. exact (chain _ _ hap w xs rds wr q hap_leaves hap_consumes hap_settled). Qed.
End HAPROXY.
