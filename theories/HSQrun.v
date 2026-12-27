(** * HS483–HS484: HCC v1's request consistency on HF's own runs

    HS474 built the candidate's request view from a request and settled
    what HF's guarantee gives on it: with the compared values normal
    ([HSQview.QN]) the two sides hold the same request, hence
    [RField5.qok].  That was a statement about a pair of requests, not
    about an execution.  This file puts it on the execution: for a joint
    run with a request projection, the request the server read at index
    [j] and the one the client wrote at index [j] are the **same
    request** under [QN] ([run_req_eq]), so the two components' views of
    it are literally the same view ([run_qview_eq]) and the candidate's
    connection-level request consistency holds at every index
    ([run_qok], [run_qok_all]).

    What is left is exactly [QN].  HF's own guarantee between the two
    sides is [SpRun.req_sim], which equates field values only up to runs
    of SP, because a recipient that unfolds obs-fold, or that replaces
    NUL with SP, chooses how many SP to put there ([Spec.fvalue],
    [Main.spec_complete]).  HCC v1 compares a non-list field octet for
    octet, so such a pair is separated ([HSQview.sim_not_qok]).  Whether
    an HF run can realize that difference is not decided here: it needs
    the determinism of the parse on inputs with no obs-fold and no NUL,
    which lives in the specification core, not in HS.  Until it is
    settled, the positive results of this line carry [QN]. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  RCore5 RField5 HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSFixed HSHccFix HSProjReq HSQview.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** The two sides hold the same request. *)
Theorem run_req_eq c d k s o j sp v sp0 v0 : JRun c d jfresh (k, s) -> ReqProj k s o ->
  nth_error (RHccI.ir o) j = Some (sp, v) -> nth_error (iw_of k) j = Some (sp0, v0) ->
  QN v0 -> QN v -> v0 = v.
Proof.
  intros R P N Nw Q0 Q.
  exact (req_sim_eq _ _ (proj_sem c d k s o R P j sp v sp0 v0 N Nw) Q0 Q).
Qed.

(** Hence the same view, however the content start is read off the
    request: both components read it off the same request. *)
Theorem run_qview_eq c d k s o j sp v sp0 v0 (cx : HFTargetUri.inbound) (f : request -> nat) :
  JRun c d jfresh (k, s) -> ReqProj k s o ->
  nth_error (RHccI.ir o) j = Some (sp, v) -> nth_error (iw_of k) j = Some (sp0, v0) ->
  QN v0 -> QN v -> qv_of cx (f v0) v0 = qv_of cx (f v) v.
Proof.
  intros R P N Nw Q0 Q. rewrite (run_req_eq c d k s o j sp v sp0 v0 R P N Nw Q0 Q). reflexivity.
Qed.

(** HCC v1's request consistency on one connection, at one index. *)
Theorem run_qok c d k s o j sp v sp0 v0 (cx : HFTargetUri.inbound) (f : request -> nat) :
  JRun c d jfresh (k, s) -> ReqProj k s o ->
  nth_error (RHccI.ir o) j = Some (sp, v) -> nth_error (iw_of k) j = Some (sp0, v0) ->
  QN v0 -> QN v -> qok (qv_of cx (f v0) v0) (qv_of cx (f v) v).
Proof.
  intros R P N Nw Q0 Q.
  rewrite (run_qview_eq c d k s o j sp v sp0 v0 cx f R P N Nw Q0 Q). apply qok_refl.
Qed.

(** At every index of the run at once. *)
Corollary run_qok_all c d k s o (cx : HFTargetUri.inbound) (f : request -> nat) :
  JRun c d jfresh (k, s) -> ReqProj k s o ->
  (forall q, In q (c_sent k) -> QN q) -> (forall q, In q (took_prefix (s_log s)) -> QN q) ->
  forall j sp v sp0 v0, nth_error (RHccI.ir o) j = Some (sp, v) -> nth_error (iw_of k) j = Some (sp0, v0) ->
    v0 = v /\ qok (qv_of cx (f v0) v0) (qv_of cx (f v) v).
Proof.
  intros R P Qa Qb j sp v sp0 v0 N Nw.
  assert (Q0 : QN v0).
  { pose proof Nw as Nw'. rewrite (iw_of_nth k j) in Nw'.
    destruct (nth_error (c_sent k) j) as [q0|] eqn:Nq; [|discriminate Nw'].
    cbn [option_map] in Nw'. injection Nw' as _ Ev. rewrite <- Ev.
    exact (Qa q0 (nth_error_In _ _ Nq)). }
  assert (Q : QN v).
  { pose proof N as N'. destruct P as (Pa & Pb & Eir & Pd).
    rewrite Eir, (ir_of_nth k s j) in N'.
    destruct (nth_error (took_prefix (s_log s)) j) as [q1|] eqn:Nt; [|discriminate N'].
    cbn [option_map] in N'. injection N' as _ Ev. rewrite <- Ev.
    exact (Qb q1 (nth_error_In _ _ Nt)). }
  pose proof (run_req_eq c d k s o j sp v sp0 v0 R P N Nw Q0 Q) as E.
  split; [exact E|rewrite E; apply qok_refl].
Qed.

(** The premise is syntactic: a request whose field values hold no SP at
    all is normal, so the results above are not about an empty class. *)
Lemma nosp_qn q :
  Forall (fun f => ~ In SP (snd f)) (req_fields q) ->
  Forall (fun f => ~ In SP (snd f)) (req_trailers q) -> QN q.
Proof.
  intros Hf Ht. split; unfold FsN.
  - apply (Forall_impl _ (fun f H => nosp_sqn (snd f) H) Hf).
  - apply (Forall_impl _ (fun f H => nosp_sqn (snd f) H) Ht).
Qed.

(** ** One side is enough when it holds no SP at all

    [QN] is asked of both sides above because normality of one side does
    not pin the other: [sq u = sq v] with [u] free of SP **runs** still
    allows [v] to have a run where [u] has one SP.  If the client's value
    holds no SP at all, the reader's value is forced ([SpRun.sq_eq_nosp]),
    so the premise falls on the client's own request alone and nothing is
    assumed about how the server read it. *)
Definition NoSP (q : request) : Prop :=
  Forall (fun f => ~ In SP (snd f)) (req_fields q) /\
  Forall (fun f => ~ In SP (snd f)) (req_trailers q).

Lemma fsim_nosp f g : fsim f g -> ~ In SP (snd f) -> g = f.
Proof.
  intros (E & S) H. destruct f as [n u], g as [n' v]. cbn in *. subst n'.
  f_equal. exact (sq_eq_nosp u u v H S eq_refl).
Qed.

Lemma fs_sim_nosp fs gs : fs_sim fs gs -> Forall (fun f => ~ In SP (snd f)) fs -> gs = fs.
Proof.
  induction 1 as [|f g fs gs Hf _ IH]; intros Hn; [reflexivity|].
  inversion Hn as [|? ? H1 H2]; subst. rewrite (fsim_nosp f g Hf H1), (IH H2). reflexivity.
Qed.

Theorem req_sim_nosp q q' : req_sim q q' -> NoSP q -> q' = q.
Proof.
  intros (M & T & V & F & B & R) (Nf & Nt).
  destruct q as [m t v fs b tr]. destruct q' as [m' t' v' fs' b' tr']. cbn in *.
  rewrite (fs_sim_nosp fs fs' F Nf), (fs_sim_nosp tr tr' R Nt).
  rewrite M, T, V, B. reflexivity.
Qed.

Lemma nosp_qn' q : NoSP q -> QN q.
Proof. intros (Hf & Ht). exact (nosp_qn q Hf Ht). Qed.

(** The run-level form: only the request the client sent is constrained. *)
Theorem run_req_eq_nosp c d k s o j sp v sp0 v0 : JRun c d jfresh (k, s) -> ReqProj k s o ->
  nth_error (RHccI.ir o) j = Some (sp, v) -> nth_error (iw_of k) j = Some (sp0, v0) ->
  NoSP v0 -> v0 = v.
Proof.
  intros R P N Nw Q0.
  exact (eq_sym (req_sim_nosp v0 v (proj_sem c d k s o R P j sp v sp0 v0 N Nw) Q0)).
Qed.

Theorem run_qok_nosp c d k s o j sp v sp0 v0 (cx : HFTargetUri.inbound) (f : request -> nat) :
  JRun c d jfresh (k, s) -> ReqProj k s o ->
  nth_error (RHccI.ir o) j = Some (sp, v) -> nth_error (iw_of k) j = Some (sp0, v0) ->
  NoSP v0 -> qok (qv_of cx (f v0) v0) (qv_of cx (f v) v).
Proof.
  intros R P N Nw Q0.
  rewrite (run_req_eq_nosp c d k s o j sp v sp0 v0 R P N Nw Q0). apply qok_refl.
Qed.
