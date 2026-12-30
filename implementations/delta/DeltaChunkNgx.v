(** * IV1056, IV1057 (file DeltaChunkNgx): nginx holds a chunked request of HAProxy
      whole only when HAProxy has decided its end, and at that place

    The two programs together, for one request.  HAProxy has written
    [chunk_head] and the octets of a run of [cstep], so far; [x] is what has
    come to nginx of it, a front part, cut anywhere.  [Accepts x]: a run of the
    caller model of nginx on [x], from any split into reads, that takes a
    request.  This is the model that holds the contracts of the C functions,
    chunked bodies included; it is not a new one.

    - [ngx_done]: if nginx takes a request, then HAProxy is at [XDone], all it
      wrote has come, nothing is left over, and what nginx holds is the
      request that HAProxy wrote, with the content that it passed on;
    - [ngx_not_yet]: so while HAProxy has not decided the end, or some octet
      has not come, nginx has not taken the request whole.
    - [ngx_then]: with more octets behind the message, they are left over.

    It is the boundary part of [DeltaPend.lg_took] for this request.  Nothing
    is said of a request that nginx refuses: a body over
    client_max_body_size, for one.  [Short]: less than nginx's largest chunk
    size, 2^63 or so.  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HSSend HFOctets HapReqLine HapReq SpRun.
From FvHttp Require NgxReq NgxFull NgxNgx.
From HapFV Require Import HapOct HapState HapDemux.
From FvHapBridge Require Import HapHtx HapEmit.
From IVLife Require Import HapOutput.
From FvNgxBridge Require ReqLineStep IVNgxSemCall IVNgxSemObs IVNgxReqState.
From IVHF Require Import NgxHF.
From IVDelta Require Import DeltaChunkOut DeltaChunkMsg DeltaChunkHead.
Import ListNotations.
Local Open Scope list_scope.
Set Default Goal Selector "!".

Section NGX.
Variables (on : SC.S.guard -> bool) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : SC.S.CallR) (Disp : SC.S.DispR)
  (PCall : SC.P.prh_in -> SC.P.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : SC.K.ka_in -> Z -> Prop).
Hypothesis CS : SC.Calls on V Call Disp PCall TgtR KR.
Local Abbreviation Takes_ := (Accepts Srv V Call Disp PCall TgtR KR).

(** Of any message in the strict sense: no reader needs more than all of it,
    and none ends before. *)
Lemma ngx_front u q c x w r body rest : ReqOctets strict u q c -> u = x ++ w -> Short x -> Takes_ x r body rest -> w = [] /\ rest = [] /\ Corresponds q (ngx_reads r body).
Proof.
  intros O E Sh A. destruct (read_by_model on Srv V Call Disp PCall TgtR KR CS x r body rest Sh A) as (m & t & v & fs & b & y & c' & N & _ & _ & _ & _ & _ & Er).
  pose proof (NgxNgx.ngx_req_ext _ _ _ _ _ _ _ _ _ w N) as N'. rewrite <- E in N'. pose proof (proj2 O []) as R. rewrite app_nil_r in R.
  destruct (NgxFull.ngx_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ strict_reader N' R) as (_ & _ & _ & Z & _). symmetry in Z. apply app_eq_nil in Z as (-> & ->).
  rewrite app_nil_r in E. subst x. split; [reflexivity|]. split; [exact Er|]. exact (proj1 (request_same on Srv V Call Disp PCall TgtR KR CS _ _ _ _ _ _ _ _ strict_reader Sh R A)).
Qed.

Section ONE.
Variables (p : phi) (r : hrec).
Hypotheses (Gl : forallb xfield_ok (hr_hdrs r) = true) (S : Sound r) (Nc : hl_m (hr_line r) <> s_CONNECT).
Variables (o d : bytes) (t : list field) (s : xst).
Hypothesis R : crun XSize o d t s.
Definition passed_on : request := mkRequest (hl_m (hr_line r)) (hl_u (hr_line r)) (1, 1)%nat (map trimf (chunk_lines p r)) d (map trimf t).
Theorem ngx_done x w a body rest : chunk_head p r ++ o = x ++ w -> Short x -> Takes_ x a body rest -> s = XDone /\ w = [] /\ rest = [] /\ Corresponds passed_on (ngx_reads a body).
Proof.
  intros E Sh A. assert (Q : s = XDone \/ s <> XDone) by (destruct s; first [left; reflexivity|right; discriminate]). destruct Q as [Q|N].
  - split; [exact Q|]. exact (ngx_front _ _ _ _ _ _ _ _ (proj1 (chunk_message p r Gl S Nc _ _ _ _ R) Q) E Sh A).
  - exfalso. destruct (out_on s (live_run _ _ _ _ _ R ltac:(discriminate)) N) as (o' & d' & No & R').
    pose proof (proj1 (chunk_message p r Gl S Nc _ _ _ _ (crun_app _ _ _ _ _ R _ _ _ _ R')) eq_refl) as O. rewrite app_assoc, E, <- app_assoc in O.
    destruct (ngx_front _ _ _ _ _ _ _ _ O eq_refl Sh A) as (Z & _). apply app_eq_nil in Z as (_ & Z). exact (No Z).
Qed.
Theorem ngx_not_yet x w : chunk_head p r ++ o = x ++ w -> Short x -> s <> XDone \/ w <> [] -> forall a body rest, ~ Takes_ x a body rest.
Proof. intros E Sh H a body rest A. destruct (ngx_done _ _ _ _ _ E Sh A) as (Q & W & _). destruct H; contradiction. Qed.
Theorem ngx_then z a body rest : s = XDone -> Short ((chunk_head p r ++ o) ++ z) -> Takes_ ((chunk_head p r ++ o) ++ z) a body rest -> rest = ReqLineStep.zs z /\ Corresponds passed_on (ngx_reads a body).
Proof.
  intros Q Sh A. pose proof (proj2 (proj1 (chunk_message p r Gl S Nc _ _ _ _ R) Q) z) as O.
  destruct (request_same on Srv V Call Disp PCall TgtR KR CS _ _ _ _ _ _ _ _ strict_reader Sh O A) as (C & E). auto.
Qed.
End ONE.
End NGX.
