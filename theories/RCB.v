(** * SD-II-RC-B: strict request units and request-source contrasts on DCore v0.3

    RC30 (request side): the event predicates of PH-01 ([SLHist.StartInside])
    and PH-09, PH-23 ([SLHist.TwoInOne]) give a violation of DCore v0.3 on any
    observation whose span evidence they are read against: no premise on the
    run, no premise on the other clauses.

    RC34: two observations built by hand, each with one server message out
    of place against the client's spans, are violations through the request
    clause alone and are judged on it. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HFDuplexEx HFMultiEx
  HFMethod HFClient HFPipe HSIdle SORead SOResp SONs SOFour RCCore.
From FvHttp Require SOEvent SOWrite SOCtl TwoHop HIHttp HISem HIAdmit HFTargetUri SNTarget SNField SMCore.
From Stdlib Require String.
From FvHttp Require SLHist RCReg.
Import ListNotations String.StringSyntax.

Section Strict.
  Variables (cx : nat -> HFTargetUri.inbound) (t : hop).

  Theorem ph01_03 o w : o_w o w -> SLHist.StartInside w (SOEvent.msgs (o_ls o)) -> OViol cx t o.
  Proof. intros W S. left. exists w. split; [exact W|]. exact (SMCore.start_inside_p _ _ S). Qed.

  Theorem ph09_03 o w : o_w o w -> SLHist.TwoInOne w (SOEvent.msgs (o_ls o)) -> OViol cx t o.
  Proof. intros W S. left. exists w. split; [exact W|]. exact (SMCore.two_in_one_p _ _ S). Qed.

  (** On an HF run the same predicates are failures of [JR1e]. *)
  Theorem ph01_03_hf c d u k s w : UTr c d u (k, s) -> SOWrite.WSpans 0 (c_sent k) (SOWrite.ctext k) w ->
    SLHist.StartInside w (SOEvent.msgs (uls u)) -> Viol03 cx t u.
  Proof.
    intros U W S. unfold Viol03. apply (ph01_03 _ w); [|exact S].
    unfold obs_of. rewrite <- (utr_fin _ _ _ _ U). exact W.
  Qed.
End Strict.

(** ** RC34: the request clause alone

    Client spans [w24]: two messages of two bytes.  The server's messages
    are as stated; both sides see the same request, so the semantic clause
    has nothing to object to beyond sources; the response part is judged
    and holds (no record, nothing owned). *)
Definition w24 : list (nat * nat) := [(0, 2); (2, 4)].
Definition oreq (sp : list (nat * nat)) : obs :=
  Obs (RCReg.kw RCReg.qa RCReg.qa) sfresh (map (fun x => SOEvent.EvEntry (Took RCReg.qa) (fst x) (snd x)) sp) [] (fun w => w = w24).

Lemma oreq_judged sp : ReqJudged (oreq sp).
Proof. exists w24. split; [reflexivity|intros w' E; exact E]. Qed.

(** The server's second message starts inside the client's first (PH-01's shape). *)
Theorem req_start_inside : OViol RCReg.cx0 t0 (oreq [(0, 1); (1, 4)]) /\ ReqJudged (oreq [(0, 1); (1, 4)]).
Proof.
  split; [|apply oreq_judged]. apply (ph01_03 RCReg.cx0 t0 (oreq [(0, 1); (1, 4)]) w24 eq_refl).
  exists 1, 0. vm_compute. lia.
Qed.

(** Two server messages inside the client's first (PH-09, PH-23's shape). *)
Theorem req_two_in_one : OViol RCReg.cx0 t0 (oreq [(0, 1); (1, 2)]) /\ ReqJudged (oreq [(0, 1); (1, 2)]).
Proof.
  split; [|apply oreq_judged]. apply (ph09_03 RCReg.cx0 t0 (oreq [(0, 1); (1, 2)]) w24 eq_refl).
  exists 0, 0, 1. vm_compute. lia.
Qed.

(** The same requests read at the client's boundaries: no request violation. *)
Theorem req_aligned : ~ ReqViol (oreq [(0, 2); (2, 4)]).
Proof.
  intros (w & -> & N). apply N. unfold SOEvent.R1e. change (SOEvent.msgs (o_ls (oreq [(0, 2); (2, 4)]))) with w24.
  apply SOCtl.r1p_self; [constructor; [intros [E|[]]; discriminate E|constructor; [intros []|constructor]]|].
  intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia.
Qed.
