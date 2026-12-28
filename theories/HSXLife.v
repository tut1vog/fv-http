(** * HS625: the lifecycle clauses of HCC-X

    When a connection cannot go on, which of the candidate's clauses
    decides the verdict?  The results here are general: each one names
    the clause that a lifecycle shape trips, for any observation of that
    shape, so a concrete execution of that shape needs only to be shown
    to have the shape.

    - A partial take, on either direction, is a request not fully
      written or a response not fully read: [XOneH1B.HFinished] asks for
      none, so such an observation is never [XOneH1B.HSafe], and with no
      conflict it is [XOneH1B.HGap] ([part_q_gap], [part_r_gap]).
    - A request written and never read, with the exchange neither
      aborted nor resolved by the 408 clause, fails
      [XOneH1B.TakenQ] ([unread_q_not_complete]); the same for a
      response written and never read, on a connection that did not
      close ([unread_r_not_complete]).
    - An exchange still [Going] fails [XOne.Closed] ([going_not_complete]).
    - A protocol switch leaves the reader no boundary at all: by RFC
      9112 6.3 item 2 the message is not delimited as HTTP/1.1, so
      [HSRview.bnd_of] is [None] and the view is not
      [XOneH1B.hfull] ([switch_not_full], [switch_take_not_complete]).
      Completeness failing is not a verdict on its own (HS-F262): under
      that take [XOneH1B.HSafe] does not hold ([switch_take_not_safe]),
      and the observation is [XOneH1B.HGap] once it is well formed and
      free of conflict ([switch_take_gap]).

    What the candidate cannot see is the order of events across the two
    directions: a response written before the request was read sits in a
    different byte stream, and no clause of [XOneH1B.HConflict0] or
    [XOneH1B.HComplete] relates an interval of one direction to an
    interval of the other.  An early response is therefore not a shape
    of the observation at all; it is a fact of the event history, and
    HF-X is where it lives.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews HSXHead.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
From FvHttp Require Import HSXHead.

Set Default Goal Selector "!".

(** ** A partial take: a request not fully written, or a response not
       fully read *)

Theorem part_q_not_complete (o : XOneH1B.hobs) :
  XOneH1B.bp (XOneH1B.hq o) <> None -> ~ XOneH1B.HComplete o.
Proof. intros Np (_ & _ & (_ & _ & _ & _ & _ & _ & Ep & _)). exact (Np Ep). Qed.

Theorem part_r_not_complete (o : XOneH1B.hobs) :
  XOneH1B.bp (XOneH1B.hr o) <> None -> ~ XOneH1B.HComplete o.
Proof. intros Np (_ & _ & (_ & _ & _ & _ & _ & _ & _ & Ep)). exact (Np Ep). Qed.

Theorem part_q_gap (o : XOneH1B.hobs) :
  XOneH1B.HWF o -> ~ XOneH1B.HConflict o -> XOneH1B.bp (XOneH1B.hq o) <> None -> XOneH1B.HGap o.
Proof. intros W Nc Np. split; [exact W|split; [exact Nc|exact (part_q_not_complete o Np)]]. Qed.

Theorem part_r_gap (o : XOneH1B.hobs) :
  XOneH1B.HWF o -> ~ XOneH1B.HConflict o -> XOneH1B.bp (XOneH1B.hr o) <> None -> XOneH1B.HGap o.
Proof. intros W Nc Np. split; [exact W|split; [exact Nc|exact (part_r_not_complete o Np)]]. Qed.

(** ** Written and never read *)

Theorem unread_q_not_complete (o : XOneH1B.hobs) y k :
  In y (XOne.w (XOne.rqs (XOneH1B.xone o))) -> XOne.wk y = Some k ->
  (forall x, In x (XOne.r (XOne.rqs (XOneH1B.xone o))) -> XOne.rs x <> Some (XOne.wi y)) ->
  XOne.lookup (XOneH1B.hcq o) k <> Some XOne.Aborted ->
  XOne.lookup (XOneH1B.hsq o) k <> Some XOne.Aborted ->
  ~ XOneH1B.Res408 o k ->
  ~ XOneH1B.HComplete o.
Proof.
  intros Iy Ek Nt Nc Ns Nr (_ & _ & (_ & _ & _ & Tq & _)).
  destruct (Tq y Iy) as [(x & Ix & Es) | (j & Ej & D)].
  - exact (Nt x Ix Es).
  - rewrite Ek in Ej. injection Ej as <-.
    destruct D as [D | [D | D]]; [exact (Nc D)|exact (Ns D)|exact (Nr D)].
Qed.

Theorem unread_r_not_complete (o : XOneH1B.hobs) y :
  In y (XOne.w (XOne.rsp (XOneH1B.xone o))) ->
  (forall x, In x (XOne.r (XOne.rsp (XOneH1B.xone o))) -> XOne.rs x <> Some (XOne.wi y)) ->
  (forall k, XOne.wk y = Some k ->
     XOne.lookup (XOneH1B.hsr o) k <> Some XOne.Aborted /\
     XOne.lookup (XOneH1B.hcr o) k <> Some XOne.Aborted) ->
  (XOne.wk y = None -> XOneH1B.hclose o = false) ->
  ~ XOneH1B.HComplete o.
Proof.
  intros Iy Nt Na Ncl (_ & _ & (_ & _ & _ & _ & Tr & _)).
  destruct (Tr y Iy) as [(x & Ix & Es) | [(k & Ek & D) | (Ek & Ecl)]].
  - exact (Nt x Ix Es).
  - destruct (Na k Ek) as (N1 & N2). destruct D as [D | D]; [exact (N1 D)|exact (N2 D)].
  - rewrite (Ncl Ek) in Ecl. discriminate Ecl.
Qed.

(** ** An exchange still going *)

Theorem going_not_complete (o : XOneH1B.hobs) k :
  In k (XOne.wkeys (XOne.rqs (XOneH1B.xone o))) ->
  XOne.lookup (XOneH1B.hcq o) k = Some XOne.Going ->
  ~ XOneH1B.HComplete o.
Proof.
  intros Ik Eg (_ & _ & (Cq & _)).
  destruct (Cq k Ik) as (s & Es & Ec). cbn [XOneH1B.xone XOne.cq] in Es.
  rewrite Eg in Es. injection Es as <-. discriminate Ec.
Qed.

(** ** A protocol switch leaves no boundary

    [HSRview.bnd_of] is [None] exactly where HF's own [rsp_kind] says
    the message is no longer delimited as HTTP/1.1 ([KSwitch]) or is
    ill-framed ([KFault]); the view built from such a response is not
    [XOneH1B.hfull], so a connection whose records hold one is never
    [XOneH1B.HSafe]. *)

Theorem switch_no_bnd (m : bytes) (r : response) :
  rsp_kind m (rsp_status r) (rsp_fields r) = KSwitch -> bnd_of m r = None.
Proof. intros E. unfold bnd_of. rewrite E. reflexivity. Qed.

Theorem switch_not_full (m : bytes) (r : response) (cl : bool) :
  bnd_of m r = None -> ~ XOneH1B.hfull (rsp_hv_known m r cl).
Proof.
  intros Eb (_ & _ & _ & _ & _ & _ & H).
  cbn [rsp_hv_known XOneH1B.h1k] in H.
  destruct (H ltac:(destruct (interim (rsp_status r)); discriminate)) as (Nb & _).
  cbn [rsp_hv_known XOneH1B.h1bd] in Nb. exact (Nb Eb).
Qed.

Theorem switch_take_not_complete (o : XOneH1B.hobs) x m r cl :
  In x (XOne.r (XOne.rsp (XOneH1B.xone o))) -> XOne.rv x = rsp_hv_known m r cl ->
  bnd_of m r = None -> ~ XOneH1B.HComplete o.
Proof.
  intros Ix Ev Eb ((_ & _ & _ & _ & _ & _ & _ & _ & (_ & Fr)) & _).
  pose proof (Fr x Ix) as Hf. rewrite Ev in Hf. exact (switch_not_full m r cl Eb Hf).
Qed.

(** HS-F262: failing completeness is not by itself a verdict.  Under the
    given take, what is proved is that [XOneH1B.HSafe] does not hold;
    the observation is [XOneH1B.HGap] once it is well formed and free of
    conflict, and that is what this states. *)
Theorem switch_take_not_safe (o : XOneH1B.hobs) x m r cl :
  In x (XOne.r (XOne.rsp (XOneH1B.xone o))) -> XOne.rv x = rsp_hv_known m r cl ->
  bnd_of m r = None -> ~ XOneH1B.HSafe o.
Proof. intros Ix Ev Eb (_ & _ & Hc). exact (switch_take_not_complete o x m r cl Ix Ev Eb Hc). Qed.

Theorem switch_take_gap (o : XOneH1B.hobs) x m r cl :
  XOneH1B.HWF o -> ~ XOneH1B.HConflict o ->
  In x (XOne.r (XOne.rsp (XOneH1B.xone o))) -> XOne.rv x = rsp_hv_known m r cl ->
  bnd_of m r = None -> XOneH1B.HGap o.
Proof.
  intros W Nc Ix Ev Eb.
  split; [exact W|split; [exact Nc|exact (switch_take_not_complete o x m r cl Ix Ev Eb)]].
Qed.

(** The 101 of a protocol switch is such a response: it is interim, and
    RFC 9112 6.3 item 2 takes it out of HTTP/1.1 framing. *)
Theorem switch_101_no_bnd (m : bytes) (r : response) :
  rsp_status r = 101 -> bnd_of m r = None.
Proof.
  intros Es. apply switch_no_bnd. unfold rsp_kind, tunnel. rewrite Es.
  rewrite Bool.orb_true_r. reflexivity.
Qed.

(** ** The method a take interprets by is the method of that very
       request (SD-II F263)

    [HSXObs.cmeth] reads the method off the client's own list of sent
    requests, at the index the take is filed under, so the consistency
    SD-II's candidate [MethCons] asks for holds of every record HS
    builds, by construction rather than by assumption. *)

Theorem cl_takes_meth_cons (k : cconn) (l : list jev) x i q :
  In x (cl_takes_full k l) -> XOneH1B.bkey x = Some i ->
  nth_error (c_sent k) i = Some q ->
  XOneH1B.h1me (XOneH1B.bval x) = Some (req_method q).
Proof.
  intros Ix Ek Eq. unfold cl_takes_full, takes_of in Ix.
  apply in_map_iff in Ix as (p & <- & _).
  cbn [XOneH1B.bkey XOneH1B.bval fst snd] in Ek |- *.
  injection Ek as <-. cbn [rsp_hv_known XOneH1B.h1me].
  unfold cmeth. rewrite Eq. reflexivity.
Qed.

Theorem head_meth_cons cx g x :
  In x (XOneH1B.br (XOneH1B.hr (head_xf cx g))) -> XOneH1B.bkey x = Some 1 ->
  XOneH1B.h1me (XOneH1B.bval x) = Some (req_method hq).
Proof.
  intros Ix Ek. refine (cl_takes_meth_cons bk8 l_after x 1 hq _ Ek eq_refl).
  cbn [XOneH1B.hr XOneH1B.br head_xf] in Ix. exact Ix.
Qed.
