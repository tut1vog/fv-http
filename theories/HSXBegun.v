(** * The connection's own 408 can come before any request

    The question the user left with HS: does [HSFinal.DomRange] together
    with [HFXRun.XRun] give [HXRead.GenAfterBegun]?  The answer is no,
    and the counterexample is the simplest legal thing a server can do.

    RFC 9110 15.5.9 lets a server answer 408 on a connection it has
    received nothing on.  Then the connection's own 408 is the server's
    log entry 0, so its group is 0, and the client has begun no request
    at all: [GenAfterBegun t 0] asks for [0 < length (begun t1)] and gets
    [0 < 0].

    Nothing in the domain rules that run out.  [HSFinal.DomRange] is
    [HSBoth.DomBoth] plus the status range, and [DomBoth] is
    [HSHccFix.ExecRfc], which is a path of HF's own joint steps whose
    refusal entries are the ones the request fixes
    ([HFLimits.RefusalEntry], which says nothing of an [Idled] entry).
    The counting condition that would exclude the run - the server has
    answered no more messages than the client has sent - belongs to
    [SORead.STRun], not to the domain.

    So [GenAfterBegun] is not derivable: it is a condition that excludes
    legal executions, and HF-X is right to carry it rather than drop it.
    What it constrains directly is the order of two events - a response
    is generated only once the request it is registered under has begun;
    this run is one legal execution it excludes.  Whether the runs it
    excludes are exactly those where a connection-level response comes
    first is not proved here, and claiming it would need an equivalence
    of its own (HS-F263).

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Early SpRun Response RRole H1Ser RSer Server HFTargetUri HFContext HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti
  HFDuplexEx HFMultiEx RCore5 RField5 RResolve RHcc RHop5 RResp5 HCCv1 HSQview HSRview HSHcc1 HSOne HSRok HSRefuse HSAnswer HSIdle HSClose HSProjReq HSProjRead
  SORead SOResp HSDomRun HSBoth HSAfter HSPrefix HSResolve HSStatus HSFinal HSLayout HSSeam HSPre HSNoViol HSConverge HFXRun HFXInst HXRead HXTail.
From FvHttp Require RHccI.
Import ListNotations.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** The 408 the server wrote for no request at all. *)
Definition g408 : rinst := mkRinst 0 0 HFMultiEx.r408 HFMultiEx.t408 0.

(** With nothing received, the marker the idle clause carries is the
    empty method: [HFDuplex.AnswersFor] of no bytes at all. *)
Lemma answers_nil : AnswersFor [] [].
Proof.
  split.
  - intros m' t' v' x1 R.
    destruct (head_pre_complete _ _ _ _ R (S (length ([] : bytes))) ltac:(cbn; lia)) as (f & E & _).
    vm_compute in E. discriminate E.
  - intros _. left. split; discriminate.
Qed.

Lemma u408 : RspOctets rstrict [] HFMultiEx.t408 HFMultiEx.r408 CClose.
Proof.
  pose proof (resp_exec_sound rstrict false 200 ([] : bytes) HFMultiEx.t408 HFMultiEx.r408 [] CClose
                ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.

Definition tbegun : list xev :=
  [XsTake 0 (Idled []) 0 0 Halted true; XsAnswer 0 [g408] true].

Theorem begun_run : exists b, XRun cl2 origin_idle tbegun b.
Proof.
  pose proof answers_nil as Am.
  eexists.
  refine (XR_step cl2 origin_idle [XsTake 0 (Idled []) 0 0 Halted true] _ (XsAnswer 0 [g408] true) _ _ _).
  - refine (XR_step cl2 origin_idle [] jfresh (XsTake 0 (Idled []) 0 0 Halted true) _ (XR_here _ _) _).
    split; [|split; [reflexivity|]].
    + split; [|split].
      * split; [reflexivity|].
        split; [exact (R1_idle _ _ _ [] [] eq_refl)|].
        exact (E_idle origin_idle EOpen [] [] eq_refl I Am).
      * exists []. reflexivity.
      * apply fin_same.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|lia].
  - split; [|split; [reflexivity|]].
    + split; [|split].
      * split; [reflexivity|]. split; [reflexivity|].
        exists (Idled []), CClose. split; [reflexivity|].
        split.
        { exists HFMultiEx.r408, false. split; [vm_compute; reflexivity|].
          split; [vm_compute; reflexivity|]. apply bare_refusal. cbn [In]. tauto. }
        split; [discriminate|].
        split; [intros _; reflexivity|].
        split; [intros _ _; reflexivity|].
        split; [first [vm_compute; reflexivity | auto | tauto]|].
        split; [first [vm_compute; reflexivity | auto | tauto]|].
        intros E. discriminate E.
      * exists []. reflexivity.
      * apply fin_same.
    + split; [reflexivity|]. split; [reflexivity|].
      split; [vm_compute; reflexivity|].
      exists (Idled []). split; [reflexivity|].
      exact (Cut_cons [] HFMultiEx.r408 HFMultiEx.t408 CClose [] [] u408 (Cut_nil [])).
Qed.

(** ** The run is in the domain

    Nothing in [HSFinal.DomRange] rules it out: the server declares no
    limit, the one entry it takes is [Idled] rather than [Refused], both
    sides obey the SHOULDs, and the only response it writes is a 408. *)
Theorem begun_refusals : HXRead.RefusalsT tbegun.
Proof.
  intros t1 i st f a e m due t2 E. exfalso. unfold tbegun in E. revert E.
  destruct t1 as [|x1 [|x2 t1]]; cbn [app]; intros E; [inversion E|inversion E|].
  apply (f_equal (@length _)) in E. cbn [length] in E. rewrite length_app in E. cbn [length] in E. lia.
Qed.

Theorem begun_status : forall x, In x (gens tbegun) -> 100 <= rsp_status (ri_rsp x) <= 599.
Proof.
  intros x I. unfold gens, tbegun in I. cbn [flat_map ev_gens app] in I.
  destruct I as [<-|[]]. vm_compute. lia.
Qed.

Theorem begun_dom : exists b, XRun cl2 origin_idle tbegun b /\ DomRange cl2 origin_idle b (HXRead.spath tbegun).
Proof.
  destruct begun_run as (b & R). exists b. split; [exact R|].
  exact (HXTail.own_dom_range _ _ _ _ R no_limits_ok begun_refusals I I begun_status).
Qed.

(** The 408 is filed under group 0 and the client has begun nothing. *)
Theorem not_genafter : ~ HXRead.GenAfterBegun tbegun 0.
Proof.
  intros H.
  pose proof (H [XsTake 0 (Idled []) 0 0 Halted true] (XsAnswer 0 [g408] true) [] eq_refl
                (ex_intro _ g408 (conj (or_introl eq_refl) eq_refl))) as L.
  cbn [begun flat_map ev_begun app length] in L. lia.
Qed.

(** ** The verdict

    [HSFinal.DomRange] and [HFXRun.XRun] do not give
    [HXRead.GenAfterBegun]: here is one execution that has both and not
    the conclusion.  So the condition cannot be discharged from the
    domain; it excludes a legal execution instead. *)
Theorem dom_run_not_genafter : exists t b,
  XRun cl2 origin_idle t b /\ DomRange cl2 origin_idle b (HXRead.spath t) /\ ~ HXRead.GenAfterBegun t 0.
Proof.
  destruct begun_dom as (b & R & D). exists tbegun, b. split; [exact R|]. split; [exact D|]. exact not_genafter.
Qed.
