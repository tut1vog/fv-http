(** * SD-II-Q-II: non-emptiness of the semantic and response event predicates on DCore v0.3

    The units of SD-II-Q-II reuse the frozen theorems
    [RCB.content_differs_03], [RCB.method_differs_03],
    [RCB.wire_field_differs_03] and [RCB.cross_group_03].  This file adds no
    definition: it shows that each predicate, read against the span evidence
    or the response scope it needs, has a member that is a violation of
    DCore v0.3.  The field predicate already has one ([RCReg.reg_f_viol]).
    The members say nothing of any one historical execution. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HFDuplexEx HFMultiEx
  HFMethod HFClient HFPipe HSIdle SORead SOResp SONs SOFour RCCore.
From FvHttp Require SOEvent HISem HIHttp SNField RCReg RCB.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Content: the server's first message has content the client's has not
    (the shape of PH-24). *)
Definition qc : request := mkRequest (B "GET") (B "/a") (1, 1) [(B "Host", B "a")] (B "x") [].

Theorem content_inhabited : OViol RCReg.cx0 t0 (RCReg.sp2 RCReg.qa RCReg.qa qc RCReg.qa).
Proof.
  apply (RCB.content_differs_03 RCReg.cx0 t0 _ RCReg.w12 (RCReg.ok12 _ _ _ _ _)); [cbn; lia|intros G; exact G|].
  intros i S. destruct (RCReg.mk2_src _ _ _ _ _ _ _ S) as [(_ & ->)|(E & _)]; [|discriminate E].
  vm_compute. discriminate.
Qed.

(** ** Method: the server's first message has another method (the shape of
    PH-29). *)
Definition qm : request := mkRequest (B "POST") (B "/a") (1, 1) [(B "Host", B "a")] [] [].

Theorem method_inhabited : OViol RCReg.cx0 t0 (RCReg.sp2 RCReg.qa RCReg.qa qm RCReg.qa).
Proof.
  apply (RCB.method_differs_03 RCReg.cx0 t0 _ RCReg.w12 (RCReg.ok12 _ _ _ _ _)); [cbn; lia|intros G; exact G|].
  intros i S. destruct (RCReg.mk2_src _ _ _ _ _ _ _ S) as [(_ & ->)|(E & _)]; [|discriminate E].
  vm_compute. discriminate.
Qed.

(** ** Response: a record of the first of two answered GETs that runs to the
    end of both groups (the shape of PH-39), on the run of
    [HFMultiEx.two_done], while the client still reads. *)
Definition o39 : obs := Obs two_k two_s [] [JRec 0 0 (length ok3 + length ok3)] (fun _ => False).

Lemma ok3_octets : RspOctets rstrict (B "GET") ok3 ok3_r CKeep.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & V). rewrite app_nil_r in E. subst u. exact V.
Qed.

Theorem cross_group_inhabited : RespScope o39 /\ RCB.CrossGroupO o39 0 0 (length ok3 + length ok3).
Proof.
  split; [split; [left; reflexivity|reflexivity]|].
  split; [vm_compute; lia|]. split; [vm_compute; left; reflexivity|].
  exists gq, [], ok3, [ok3_r], CKeep. split; [reflexivity|]. split; [exact GT_nil|]. split; [reflexivity|].
  split; [apply W_final; [exact ok3_octets|reflexivity|discriminate]|].
  split; [exists ok3; reflexivity|]. vm_compute. lia.
Qed.

Theorem resp_cross : OViol RCReg.cx0 t0 o39.
Proof. destruct cross_group_inhabited as (Sc & C). exact (RCB.cross_group_03 RCReg.cx0 t0 _ _ _ _ Sc C). Qed.
