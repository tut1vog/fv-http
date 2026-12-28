(** * SD-II F260 (file UHead): the candidates on HS's HEAD execution

    [HSXHead.head_run] is a real HTTP/1.1 run in which the server times
    out and writes its connection-level 408 by its own fields
    ([Content-Length: 0], [Len 0]) and the client, waiting on a HEAD,
    reads the same octets with [NoBody] (RFC 9112 6.3 item 1).  On the
    frozen v0.1 the 408 clause does not apply and the verdict is
    [XOneH1B.HViol] ([HSXHead.head_viol]).  HS left the candidate verdict
    to SD-II; it is proved here on HS's own observation [head_xf]:

    - [head_res408C]: V-C8's clause [UViewC.Res408C] holds on the run:
      the two views agree in every component but the boundary reading
      ([HSXHead.head_agree_but_bnd]);
    - [head_noconflict]: the observation without the excused take is
      consistent, so [head_consistentC]: no [UViewC.HConflictC];
    - [head_completeC]: complete under V-C8, when both requests' targets
      are determined ([HSOne.TargetDet], the condition HS's GET run
      carries too, now for the HEAD request as well);
    - [head_f260]: v0.1 Viol, V-C8 Safe and the integrated v0.2 candidate
      Safe ([UV02.QSafe []]); [after_f260]: HS516's run with a GET is Safe
      on all three.  The two runs differ only in the method of the
      pending request, so the verdicts differ only by V-C8.

    The proofs follow HS's [HSXViews] proofs for the GET run (HS620 to
    HS623) with [Res408C] for [Res408].  The observation is still HS's
    hand-assembled one over the run's final state ("可达执行及其手工装配观察",
    HS-F260), not a uniform projection. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
From FvHttp Require Import HSXViews HSXHead.
From FvHttp Require UViewC UV02.

Set Default Goal Selector "!".

Local Notation xrow := (span * option nat * XOneH1B.hv)%type.

Theorem head_res408C cx g : UViewC.Res408C (head_xf cx g) 1.
Proof.
  exists [(sp200, Some 0, rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false)],
         (sp408, Some 1, rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true),
         [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)],
         (sp408, None, rsp_hv_conn HFMultiEx.r408 true).
  split; [exact (head_br cx g)|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact (head_bw cx g)|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [right; vm_compute; reflexivity|].
  split; [reflexivity|].
  split.
  { cbn [XOneH1B.bval snd]. rewrite (proj2 head_cmeth). exact head_agree_but_bnd. }
  split; [intros x [<-|[]]; vm_compute; discriminate|].
  split.
  { exists (hsq1, Some 1, XOneH1B.HQ (qvf cx g hq)). split; [|reflexivity].
    rewrite (head_hq_bw cx g). right. left. reflexivity. }
  split; [reflexivity|].
  split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [intros x [<-|[]]; cbn [XOneH1B.bkey fst snd]; discriminate|].
  intros j Lj. assert (j = 0) as -> by lia.
  exists (sp200, Some 0, rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false).
  split; [left; reflexivity|].
  split; [reflexivity|].
  vm_compute. reflexivity.
Qed.

Lemma strip_head_rsp cx g :
  XOne.r (XOneH1B.xdir (XOneH1B.hr (XOneH1B.strip (head_xf cx g)))) =
  [XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false)].
Proof.
  cbn [XOneH1B.strip XOneH1B.hr XOneH1B.br XOneH1B.bw XOneH1B.bp].
  rewrite (head_br cx g), (head_bw cx g). vm_compute. reflexivity.
Qed.

Lemma strip_head_rsp_w cx g :
  XOne.w (XOneH1B.xdir (XOneH1B.hr (XOneH1B.strip (head_xf cx g)))) =
  [XOne.Wr (0, 0) (Some 0) (rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false);
   XOne.Wr (0, 1) None (rsp_hv_conn HFMultiEx.r408 true)].
Proof.
  cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bw]. rewrite (head_bw cx g). vm_compute. reflexivity.
Qed.

Lemma head_rqs_r cx g :
  XOne.r (XOneH1B.xdir (XOneH1B.hq (head_xf cx g))) =
  [XOne.Rd 0 (Some 0) (Some (0, 0)) (XOneH1B.HQ (qvf cx g gq))].
Proof.
  cbn [XOneH1B.xdir XOne.r]. rewrite (head_hq_br cx g), (head_hq_bw cx g).
  cbn [XOne.indexed List.seq length combine map XOneH1B.bkey XOneH1B.bval XOneH1B.bsp fst snd XOneH1B.bp].
  replace (XOneH1B.srcof [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (hsq1, Some 1, XOneH1B.HQ (qvf cx g hq))] sq0)
    with (Some ((0, 0) : XOne.iid)) by (vm_compute; reflexivity).
  destruct (XOneH1B.bp (XOneH1B.hq (head_xf cx g))) eqn:E; [discriminate E|reflexivity].
Qed.

Lemma head_rqs_w cx g :
  XOne.w (XOneH1B.xdir (XOneH1B.hq (head_xf cx g))) =
  [XOne.Wr (0, 0) (Some 0) (XOneH1B.HQ (qvf cx g gq)); XOne.Wr (0, 1) (Some 1) (XOneH1B.HQ (qvf cx g hq))].
Proof.
  cbn [XOneH1B.xdir XOne.w]. rewrite (head_hq_bw cx g).
  cbn [XOne.indexed List.seq length combine map XOneH1B.bkey XOneH1B.bval fst snd]. reflexivity.
Qed.

Lemma strip_head_br cx g :
  XOneH1B.br (XOneH1B.hr (XOneH1B.strip (head_xf cx g))) =
  [(sp200, Some 0, rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false)].
Proof.
  cbn [XOneH1B.strip XOneH1B.hr XOneH1B.br]. rewrite (head_br cx g). reflexivity.
Qed.

Theorem head_noconflict cx g : ~ XOneH1B.HConflict0 (XOneH1B.strip (head_xf cx g)).
Proof.
  pose proof (head_states cx g) as (Ecq & Ecr & Esq & Esr).
  intros [C | [Bq | [Br | [Oq | [Or | Cc]]]]].
  - destruct C as [Dq | [Dr | [Orp | [Ef | [Ec | Ec]]]]].
    + cbn [XOneH1B.xone XOne.rqs] in Dq. rewrite XOneH1B.strip_hq in Dq.
      unfold XOne.DirConflict, XOne.Misattr, XOne.Changed, XOne.Dup, XOne.Unwritten, XOne.Unmatched in Dq.
      rewrite (head_rqs_r cx g), (head_rqs_w cx g) in Dq.
      destruct Dq as [(x & y & Ix & Iy & Es & Ek) | [(x & y & Ix & Iy & Es & Ek & Nk) | [(x & y & i & Ix & Iy & Ep & _ & _) | [(_ & x & i & Ix & Es & Ni) | (_ & x & Ix & Es & _)]]]].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk] in Es, Ek.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk] in Es, Ek; [exact (Ek eq_refl)|discriminate Es].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk XOne.rv] in Es, Ek, Nk.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk XOne.wv] in Es, Ek, Nk; [|discriminate Es].
        exact (Nk (XOneH1B.hok_refl _)).
      * destruct Ix as [<-|[]]. destruct Iy as [<-|[]]. cbn [XOne.rp] in Ep. exact (Ep eq_refl).
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. injection Es as <-.
        apply Ni. cbn [map XOne.wi]. left. reflexivity.
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. discriminate Es.
    + cbn [XOneH1B.xone XOne.rsp] in Dr. unfold XOne.DirConflict, XOne.Misattr, XOne.Changed, XOne.Dup, XOne.Unwritten, XOne.Unmatched in Dr.
      rewrite (strip_head_rsp cx g), (strip_head_rsp_w cx g) in Dr.
      destruct Dr as [(x & y & Ix & Iy & Es & Ek) | [(x & y & Ix & Iy & Es & Ek & Nk) | [(x & y & i & Ix & Iy & Ep & _ & _) | [(_ & x & i & Ix & Es & Ni) | (_ & x & Ix & Es & _)]]]].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk] in Es, Ek.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk] in Es, Ek; [exact (Ek eq_refl)|discriminate Es].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk XOne.rv] in Es, Ek, Nk.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk XOne.wv] in Es, Ek, Nk; [|discriminate Es].
        rewrite (proj1 head_cmeth) in Nk. exact (Nk (XOneH1B.hok_refl _)).
      * destruct Ix as [<-|[]]. destruct Iy as [<-|[]]. cbn [XOne.rp] in Ep. exact (Ep eq_refl).
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. injection Es as <-.
        apply Ni. cbn [map XOne.wi]. left. reflexivity.
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. discriminate Es.
    + unfold XOne.Orphan in Orp. destruct Orp as [(_ & k & Ik & Nk) | (_ & k & Ik & Nk)].
      * apply Nk. cbn [XOneH1B.xone XOne.rsp XOne.rqs] in Ik |- *.
        unfold XOne.wkeys in Ik. unfold XOne.rkeys.
        rewrite (strip_head_rsp_w cx g) in Ik. cbn [map XOne.wk XOne.somes] in Ik.
        rewrite XOneH1B.strip_hq, (head_rqs_r cx g). cbn [map XOne.rk XOne.somes].
        destruct Ik as [<-|[]]. left. reflexivity.
      * apply Nk. cbn [XOneH1B.xone XOne.rsp XOne.rqs] in Ik |- *.
        unfold XOne.rkeys in Ik. unfold XOne.wkeys.
        rewrite (strip_head_rsp cx g) in Ik. cbn [map XOne.rk XOne.somes] in Ik.
        rewrite XOneH1B.strip_hq, (head_rqs_w cx g). cbn [map XOne.wk XOne.somes].
        destruct Ik as [<-|[]]. left. reflexivity.
    + unfold XOne.ExtraFinal in Ef. destruct Ef as (x & y & k & Ix & Iy & Ep & _).
      cbn [XOneH1B.xone XOne.rsp] in Ix, Iy. rewrite (strip_head_rsp cx g) in Ix, Iy.
      destruct Ix as [<-|[]]. destruct Iy as [<-|[]]. cbn [XOne.rp] in Ep. exact (Ep eq_refl).
    + unfold XOne.EndConflict in Ec. destruct Ec as (k & s & _ & Lw & Ns).
      cbn [XOneH1B.xone XOne.cq XOneH1B.strip XOneH1B.hcq] in Lw.
      rewrite Ecq in Lw. apply Ns.
      refine (lookup_all_ended _ k s _ Lw). intros p [<-|[<-|[]]]; reflexivity.
    + unfold XOne.EndConflict in Ec. destruct Ec as (k & s & _ & Lw & Ns).
      cbn [XOneH1B.xone XOne.sr XOneH1B.strip XOneH1B.hsr] in Lw.
      rewrite Esr in Lw. apply Ns.
      refine (lookup_all_ended _ k s _ Lw). intros p [<-|[]]; reflexivity.
  - unfold XOneH1B.Boundary in Bq. destruct Bq as (_ & [(x & Ix & Nx) | (p & Ep & _)]).
    + rewrite XOneH1B.strip_hq, (head_hq_br cx g) in Ix.
      destruct Ix as [<-|[]]. apply Nx. rewrite XOneH1B.strip_hq, (head_hq_bw cx g).
      cbn [map XOneH1B.bsp fst snd]. left. reflexivity.
    + rewrite XOneH1B.strip_hq in Ep. discriminate Ep.
  - unfold XOneH1B.Boundary in Br. destruct Br as (_ & [(x & Ix & Nx) | (p & Ep & _)]).
    + rewrite (strip_head_br cx g) in Ix.
      destruct Ix as [<-|[]]. apply Nx.
      cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bw]. rewrite (head_bw cx g).
      cbn [map XOneH1B.bsp fst snd]. left. reflexivity.
    + cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bp] in Ep. discriminate Ep.
  - unfold XOneH1B.Overlap in Oq. destruct Oq as (p & x & Ep & _). rewrite XOneH1B.strip_hq in Ep. discriminate Ep.
  - unfold XOneH1B.Overlap in Or. destruct Or as (p & x & Ep & _). cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bp] in Ep. discriminate Ep.
  - unfold XOneH1B.CompConflict in Cc. destruct Cc as (c & Ic & _). cbn [XOneH1B.strip XOneH1B.hcomp] in Ic. destruct Ic.
Qed.

(** So the candidate does not judge this execution a violation: the only
    misattribution is the one the 408 clause excuses. *)
Theorem head_consistentC cx g : ~ UViewC.HConflictC (head_xf cx g).
Proof. exact (UViewC.res408C_consistent _ 1 (head_res408C cx g) (head_noconflict cx g)). Qed.

(** ** Complete under V-C8 (after HS622)

    [XOneH1B.HComplete] asks for the nine items of evidence, the method
    of every keyed response record, and that the connection be finished.
    The one condition the execution does not settle by itself is the
    request views being full, which by HS474 is the target identity
    being determined - the same condition HCC v1 carries. *)

Lemma head_rsp_r cx g :
  XOne.r (XOneH1B.xdir (XOneH1B.hr (head_xf cx g))) =
  [XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false);
   XOne.Rd 1 (Some 1) (Some (0, 1)) (rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true)].
Proof.
  cbn [XOneH1B.xdir XOne.r]. rewrite (head_br cx g), (head_bw cx g). vm_compute. reflexivity.
Qed.

Lemma head_rsp_w cx g :
  XOne.w (XOneH1B.xdir (XOneH1B.hr (head_xf cx g))) =
  [XOne.Wr (0, 0) (Some 0) (rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false);
   XOne.Wr (0, 1) None (rsp_hv_conn HFMultiEx.r408 true)].
Proof. cbn [XOneH1B.xdir XOne.w]. rewrite (head_bw cx g). vm_compute. reflexivity. Qed.

Lemma head_rqs cx g : XOne.rqs (XOneH1B.xone (head_xf cx g)) = XOneH1B.xdir (XOneH1B.hq (head_xf cx g)).
Proof. reflexivity. Qed.

Lemma head_rsp cx g : XOne.rsp (XOneH1B.xone (head_xf cx g)) = XOneH1B.xdir (XOneH1B.hr (head_xf cx g)).
Proof. reflexivity. Qed.

Lemma head_keys cx g :
  XOne.wkeys (XOne.rqs (XOneH1B.xone (head_xf cx g))) = [0; 1] /\
  XOne.rkeys (XOne.rqs (XOneH1B.xone (head_xf cx g))) = [0].
Proof.
  rewrite (head_rqs cx g). unfold XOne.wkeys, XOne.rkeys.
  rewrite (head_rqs_w cx g), (head_rqs_r cx g).
  cbn [map XOne.wk XOne.rk XOne.somes]. split; reflexivity.
Qed.

Theorem head_completeC cx g : HSOne.TargetDet cx gq -> HSOne.TargetDet cx hq -> UViewC.HCompleteC (head_xf cx g).
Proof.
  intros TD TH.
  assert (Qf : XOneH1B.hfull (XOneH1B.HQ (qvf cx g gq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD. }
  assert (Qh : XOneH1B.hfull (XOneH1B.HQ (qvf cx g hq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TH. }
  pose proof (head_states cx g) as (Ecq & Ecr & Esq & Esr).
  pose proof (head_keys cx g) as (Eks & Erd).
  split; [|split].
  - unfold XOne.Evidence. rewrite (head_rqs cx g), (head_rsp cx g).
    split; [cbn [XOneH1B.xone XOne.pc XOne.ps head_xf]; split; discriminate|].
    split; [split; reflexivity|].
    split; [split; reflexivity|].
    split.
    { intros x Ix. rewrite (head_rqs_r cx g) in Ix. destruct Ix as [<-|[]]. discriminate. }
    split.
    { intros x Ix. rewrite (head_rsp_r cx g) in Ix. destruct Ix as [<-|[<-|[]]]; discriminate. }
    split.
    { intros x i Ix Es. rewrite (head_rqs_r cx g) in Ix. destruct Ix as [<-|[]].
      cbn [XOne.rs] in Es. injection Es as <-.
      rewrite (head_rqs_w cx g). cbn [map XOne.wi]. left. reflexivity. }
    split.
    { intros x i Ix Es. rewrite (head_rsp_r cx g) in Ix. rewrite (head_rsp_w cx g).
      cbn [map XOne.wi]. destruct Ix as [<-|[<-|[]]]; cbn [XOne.rs] in Es; injection Es as <-;
        [left; reflexivity|right; left; reflexivity]. }
    split.
    { split.
      - intros y Iy. rewrite (head_rqs_w cx g) in Iy.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wv]; [exact Qf|exact Qh].
      - intros x Ix. rewrite (head_rqs_r cx g) in Ix.
        destruct Ix as [<-|[]]; cbn [XOne.rv]; exact Qf. }
    split.
    + intros y Iy. rewrite (head_rsp_w cx g) in Iy. destruct Iy as [<-|[<-|[]]]; cbn [XOne.wv].
      * apply rsp_hv_known_full. vm_compute. discriminate.
      * apply rsp_hv_conn_full.
    + intros x Ix. rewrite (head_rsp_r cx g) in Ix. destruct Ix as [<-|[<-|[]]]; cbn [XOne.rv];
        apply rsp_hv_known_full; vm_compute; discriminate.
  - unfold XOneH1B.MethFull. rewrite (head_rsp cx g). split.
    + intros y Iy Nk. rewrite (head_rsp_w cx g) in Iy. destruct Iy as [<-|[<-|[]]]; cbn [XOne.wv XOne.wk] in *.
      * apply rsp_hv_known_meth.
      * exfalso. exact (Nk eq_refl).
    + intros x Ix _. rewrite (head_rsp_r cx g) in Ix.
      destruct Ix as [<-|[<-|[]]]; cbn [XOne.rv]; apply rsp_hv_known_meth.
  - unfold UViewC.HFinishedC. cbv zeta. rewrite Eks, Erd.
    split.
    { intros k Ik. cbn [XOneH1B.xone XOne.cq]. rewrite Ecq.
      exists XOne.Ended. destruct Ik as [<-|[<-|[]]]; split; reflexivity. }
    split.
    { intros k Ik. cbn [XOneH1B.xone XOne.cr]. rewrite Ecr.
      exists XOne.Ended. destruct Ik as [<-|[<-|[]]]; split; reflexivity. }
    split.
    { intros k Ik. destruct Ik as [<-|[<-|[]]].
      - left. split; [left; reflexivity|]. split.
        + intros j Ij. cbn [XOneH1B.xone XOne.sq]. rewrite Esq.
          exists XOne.Ended. destruct Ij as [<-|[]]; split; reflexivity.
        + intros j Ij. cbn [XOneH1B.xone XOne.sr]. rewrite Esr.
          exists XOne.Ended. destruct Ij as [<-|[]]; split; reflexivity.
      - right. split; [intros [E|[]]; discriminate E|]. right. exact (head_res408C cx g). }
    split.
    { unfold UViewC.TakenQC. cbv zeta. intros y Iy. rewrite (head_rqs_w cx g) in Iy.
      destruct Iy as [<-|[<-|[]]].
      - left. exists (XOne.Rd 0 (Some 0) (Some (0, 0)) (XOneH1B.HQ (qvf cx g gq))).
        split; [rewrite (head_rqs_r cx g); left; reflexivity|reflexivity].
      - right. exists 1. split; [reflexivity|]. right. right. exact (head_res408C cx g). }
    split.
    { unfold XOneH1B.TakenR. cbv zeta. intros y Iy. rewrite (head_rsp_w cx g) in Iy.
      destruct Iy as [<-|[<-|[]]]; left.
      - exists (XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false)).
        split; [rewrite (head_rsp_r cx g); left; reflexivity|reflexivity].
      - exists (XOne.Rd 1 (Some 1) (Some (0, 1)) (rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true)).
        split; [rewrite (head_rsp_r cx g); right; left; reflexivity|reflexivity]. }
    split.
    { intros k Lk. cbn [XOneH1B.xone XOne.cr] in Lk. rewrite Ecr in Lk.
      pose proof (XOne.lookup_in _ _ _ Lk) as Ik. rewrite (head_rsp cx g), (head_rsp_r cx g).
      destruct Ik as [E|[E|[]]]; injection E as <-.
      - exists (XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false)).
        split; [left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity].
      - exists (XOne.Rd 1 (Some 1) (Some (0, 1)) (rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true)).
        split; [right; left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. }
    split; reflexivity.
Qed.

(** ** The verdicts *)
Theorem head_safeC cx g : HSOne.TargetDet cx gq -> HSOne.TargetDet cx hq -> UViewC.HSafeC (head_xf cx g).
Proof.
  intros TD TH. split; [exact (head_xf_wf cx g)|].
  split; [exact (head_consistentC cx g)|exact (head_completeC cx g TD TH)].
Qed.

Theorem head_not_violC cx g : ~ UViewC.HViolC (head_xf cx g).
Proof. intros (_ & C). exact (head_consistentC cx g C). Qed.

(** F260: v0.1 Viol, V-C8 Safe, and the integrated candidate Safe. *)
Theorem head_f260 cx g : HSOne.TargetDet cx gq -> HSOne.TargetDet cx hq ->
  XOneH1B.HViol (head_xf cx g) /\ UViewC.HSafeC (head_xf cx g) /\ UV02.QSafe [] (head_xf cx g).
Proof.
  intros TD TH. pose proof (head_safeC cx g TD TH) as S.
  split; [exact (head_viol cx g)|split; [exact S|exact (UV02.safeC_Q _ S)]].
Qed.

(** The run of HS516 (a GET where HEAD is now): Safe on v0.1, and so on both candidates. *)
Theorem after_f260 cx g : HSOne.TargetDet cx gq ->
  XOneH1B.HSafe (after_xf cx g) /\ UViewC.HSafeC (after_xf cx g) /\ UV02.QSafe [] (after_xf cx g).
Proof.
  intros TD. pose proof (after_xf_safe cx g TD) as S.
  split; [exact S|split; [exact (UViewC.safe_safeC _ S)|exact (UV02.safe_Q _ S)]].
Qed.
