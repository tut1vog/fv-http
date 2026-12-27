(** * HS-V-C, HS576-HS580 (file HSRegress): the new domain, what it keeps and what it drops

    [HSFinal.DomRange] is [HSBoth.DomBoth] with the status range of RFC
    9110 §15 written in.  Switching the line's main proposition to that
    domain is only honest if the earlier witnesses are shown to still
    live in it: a smaller domain does not inherit a NO from a larger one
    (HS-F246), and the one execution the range excludes has to be named.

    This file does that regression:
    - [after_dom_range], [dom_range_safe]: the 200-then-408 run is in the
      new domain and is still judged [HCCv1.Safe].
    - [opts_dom_range], [dom_range_safe_no]: HS478's OPTIONS run is in the
      new domain too, and its verdict is still [HCCv1.Gap] and not
      [HCCv1.Safe].  So "every execution is Safe" is NO on the new domain
      as well, and "some execution is Gap" is YES (HS-F245).
    - [low42_not_range], [dom_range_proper]: the 042 run of [HSLow] is
      not in the new domain, so the inclusion is strict and the negative
      witness of HS566-HS570 is exactly what the range rules out.

    Nothing here changes HCC v1 or any frozen definition. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSDomRun HSNeeded HSStatus HSFinal HSLow.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The 200-then-408 run is in the new domain *)

Lemma range_said_two (s : sconn) (r1 r2 : response) :
  s_pre s = [] -> s_said s = [[r1]; [r2]] ->
  100 <= rsp_status r1 -> rsp_status r1 <= 599 ->
  100 <= rsp_status r2 -> rsp_status r2 <= 599 ->
  forall j ws r n, nth_error (vgroups s) j = Some ws -> nth_error ws n = Some r ->
    100 <= rsp_status r /\ rsp_status r <= 599.
Proof.
  intros Ep Es L1 H1 L2 H2 j ws r n Nw Nr.
  apply nth_error_In in Nw. apply nth_error_In in Nr.
  rewrite (vgroups_nopre s Ep), Es in Nw. cbn in Nw.
  destruct Nw as [<-|[<-|[]]]; cbn in Nr; destruct Nr as [<-|[]]; split; assumption.
Qed.

Lemma range_said_one (s : sconn) (r1 : response) :
  s_pre s = [] -> s_said s = [[r1]] ->
  100 <= rsp_status r1 -> rsp_status r1 <= 599 ->
  forall j ws r n, nth_error (vgroups s) j = Some ws -> nth_error ws n = Some r ->
    100 <= rsp_status r /\ rsp_status r <= 599.
Proof.
  intros Ep Es L1 H1 j ws r n Nw Nr.
  apply nth_error_In in Nw. apply nth_error_In in Nr.
  rewrite (vgroups_nopre s Ep), Es in Nw. cbn in Nw.
  destruct Nw as [<-|[]]; cbn in Nr; destruct Nr as [<-|[]]; split; assumption.
Qed.

Theorem after_dom_range : exists m, DomRange cl2 origin_idle (ak8, as7 m) (ss_after m).
Proof.
  destruct after_dom_both as (m & Db). exists m. split; [exact Db|].
  apply (range_said_two (as7 m) ok3_r HFMultiEx.r408);
    try reflexivity; vm_compute; lia.
Qed.

(** HS535's statement, with the domain strengthened to [DomRange]. *)
Theorem dom_range_safe (g : request -> nat) : exists m,
  DomRange cl2 origin_idle (ak8, as7 m) (ss_after m) /\
  HCCv1.Safe (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after) /\
  ~ HCCv1.Viol (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  destruct after_dom_range as (m & Dr). exists m. split; [exact Dr|].
  split; [exact (after_safe g)|].
  intros Vi. exact (proj1 (HCCv1.verdicts_disjoint _) (conj (after_safe g) Vi)).
Qed.

(** ** HS478's OPTIONS run is in the new domain, and is still [Gap] *)

Theorem opts_dom_range : exists m,
  DomRange cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh].
Proof.
  destruct opts_should as (m & Ds). exists m.
  split; [exact (dom_should_both cl2 origin_idle (ok4, os3 m) _ Ds I)|].
  apply (range_said_one (os3 m) HFMultiEx.r408); try reflexivity; vm_compute; lia.
Qed.

(** HS-F245: the cell "some execution is [HCCv1.Gap]" was settled on
    [HSBoth.DomBoth] by [HSBoth.dom_both_safe_no]; here it is settled on
    [HSFinal.DomRange] by the same run, whose only response is a 408. *)
Theorem dom_range_safe_no (g : request -> nat) : exists m o wv rv,
  DomRange cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct (dom_both_safe_no g) as (m & o & wv & rv & Db & _ & _ & _ & _ & Gp & Ns).
  exists m, o, wv, rv.
  split; [split; [exact Db|
    apply (range_said_one (os3 m) HFMultiEx.r408); try reflexivity; vm_compute; lia]|].
  split; [exact Gp|exact Ns].
Qed.

Corollary dom_range_no_safe_universal (g : request -> nat) : exists m,
  DomRange cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  ~ (forall o rend sts wv rv, HCCv1.Safe (one o [] rend sts wv rv)).
Proof.
  destruct (dom_range_safe_no g) as (m & o & wv & rv & Dr & _ & Ns).
  exists m. split; [exact Dr|]. intros All. exact (Ns (All _ _ _ _ _)).
Qed.

(** ** What the range rules out: the 042 run of [HSLow] *)

Theorem low42_not_range (m : bytes) (ss : list sconn) :
  ~ DomRange cl2 origin_idle (bk8 T42 R42, bs7 T42 R42 m) ss.
Proof.
  intros [_ Hr].
  destruct (Hr 0 [R42] R42 0 eq_refl eq_refl) as (Lo & _).
  vm_compute in Lo. lia.
Qed.

(** The inclusion is strict, and [HSLow]'s run is a witness of that:
    it is in [HSBoth.DomBoth] and not in [HSFinal.DomRange]. *)
Theorem dom_range_proper :
  (forall c d b ss, DomRange c d b ss -> DomBoth c d b ss) /\
  (exists c d b ss, DomBoth c d b ss /\ ~ DomRange c d b ss).
Proof.
  split; [exact dom_range_both|].
  destruct low42_dom_both as (m & Db).
  exists cl2, origin_idle, (bk8 T42 R42, bs7 T42 R42 m), (ss_low T42 R42 m).
  split; [exact Db|exact (low42_not_range m _)].
Qed.
