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
From FvHttp Require SLHist RCReg H1Joint SNSource.
Import ListNotations String.StringSyntax.

Section Strict.
  Variables (cx : nat -> HFTargetUri.inbound) (t : hop).

  Theorem ph01_03 o w : SpansOK o w -> SLHist.StartInside w (SOEvent.msgs (o_ls o)) -> OViol cx t o.
  Proof. intros W S. left. exists w. split; [exact W|]. exact (SMCore.start_inside_p _ _ S). Qed.

  Theorem ph09_03 o w : SpansOK o w -> SLHist.TwoInOne w (SOEvent.msgs (o_ls o)) -> OViol cx t o.
  Proof. intros W S. left. exists w. split; [exact W|]. exact (SMCore.two_in_one_p _ _ S). Qed.

  (** On an HF run the same predicates are failures of [JR1e]. *)
  Theorem ph01_03_hf c d u k s w : UTr c d u (k, s) -> SOWrite.WSpans 0 (c_sent k) (SOWrite.ctext k) w ->
    SLHist.StartInside w (SOEvent.msgs (uls u)) -> Viol03 cx t u.
  Proof.
    intros U W S. unfold Viol03. apply (ph01_03 _ w); [|exact S].
    unfold SpansOK, obs_of. rewrite <- (utr_fin _ _ _ _ U). cbn [o_w o_k fst].
    split; [exact W|split; [intros w' W'; exact (SOWrite.wspans_unique _ _ _ _ _ W' W)|exact (SOWrite.wspans_len _ _ _ _ W)]].
  Qed.
  (** The definition-level request units (PH-03 to PH-08, PH-18 to PH-21,
      PH-32, PH-33): a server message that starts inside a client message
      or runs past its end, against usable span evidence of nonempty,
      exclusive spans. *)
  Theorem boundary_03 o w : SpansOK o w -> H1Joint.Excl w -> SMCore.NonEmptyReads w ->
    SLHist.StartInside w (SOEvent.msgs (o_ls o)) \/ SNSource.Straddles w (SOEvent.msgs (o_ls o)) -> OViol cx t o.
  Proof. intros W X N B. left. exists w. split; [exact W|]. exact (SNSource.boundary_r1p _ _ X N B). Qed.

  (** The semantic units on the wire hop: PH-29 (method), PH-24 (content),
      PH-10 and PH-30 (a field other than Host), with usable span evidence. *)
  Theorem method_differs_03 o w : SpansOK o w -> 0 < HISem.msgs (oexec o) 1 -> ~ HISem.granted t HIHttp.HMethod ->
    (forall i, HISem.src (oexec o) 0 0 i -> HIHttp.hnf HIHttp.HMethod (HISem.view (oexec o) 1 0) <> HIHttp.hnf HIHttp.HMethod (HISem.view (oexec o) 0 i)) ->
    OViol cx t o.
  Proof.
    intros W M G D. right; left. split; [exists w; exact W|]. left. intros (Se & Mk & _).
    destruct (Se 0 0 ltac:(cbn; lia) M) as (i & _ & Si). exact (D i Si (Mk 0 0 i ltac:(cbn; lia) M Si G)).
  Qed.
  Theorem content_differs_03 o w : SpansOK o w -> 0 < HISem.msgs (oexec o) 1 -> ~ HISem.granted t HIHttp.HContent ->
    (forall i, HISem.src (oexec o) 0 0 i -> SNField.vcontent (HISem.view (oexec o) 1 0) <> SNField.vcontent (HISem.view (oexec o) 0 i)) ->
    OViol cx t o.
  Proof.
    intros W M G D. right; left. split; [exists w; exact W|]. left. intros (Se & _ & _ & C).
    destruct (Se 0 0 ltac:(cbn; lia) M) as (i & _ & Si). exact (D i Si (C 0 0 i ltac:(cbn; lia) M Si G)).
  Qed.
  Theorem wire_field_differs_03 o w n : SpansOK o w -> 0 < HISem.msgs (oexec o) 1 -> n <> s_host -> ~ HISem.granted t (HIHttp.HField n) ->
    (forall i, HISem.src (oexec o) 0 0 i -> ~ SNField.FKeep n (SNField.vfs (HISem.view (oexec o) 0 i)) (SNField.vfs (HISem.view (oexec o) 1 0))) ->
    OViol cx t o.
  Proof.
    intros W M H G D. right; left. split; [exists w; exact W|]. left. intros (Se & _ & F & _).
    destruct (Se 0 0 ltac:(cbn; lia) M) as (i & _ & Si). exact (D i Si (F 0 0 i n ltac:(cbn; lia) M Si H eq_refl G)).
  Qed.

  (** Within a complete group, one client record over two responses of
      the group, located in the group's written text as the server wrote it.
      This has the shape of PH-40 but is not its historical correspondence:
      the frozen fact reads up to the close, outside [RespScope] (F131). *)
  Definition OneOverTwoO (o : obs) (i a e : nat) : Prop :=
    i < c_owner (o_k o) /\ In (a, e) (recs_at i (o_lj o)) /\
    exists q v0 w ws h j0 j1 r0 p0 t0 r1 p1 t1,
      nth_error (c_sent (o_k o)) i = Some q /\ GTexts (firstn i (c_sent (o_k o))) (firstn i (vgroups (o_s o))) v0 /\
      nth_error (vgroups (o_s o)) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
      Begins (v0 ++ w) (s_out (o_s o)) /\ j0 < j1 /\
      Piece (req_method q) (offers_upgrade q) ws w j0 r0 p0 t0 /\ Piece (req_method q) (offers_upgrade q) ws w j1 r1 p1 t1 /\
      inside' (length v0 + length p0, length v0 + length p0 + length t0) (a, e) /\
      inside' (length v0 + length p1, length v0 + length p1 + length t1) (a, e).

  Theorem ph40_03 o i a e : RespScope o -> OneOverTwoO o i a e -> OViol cx t o.
  Proof.
    intros Sc (L & I & q & v0 & w & ws & h & j0 & j1 & r0 & p0 & t0 & r1 & p1 & t1 & Nq & G & Nw & W & Bo & Lt & P0 & P1 & I0 & I1).
    apply complete_failure_viol; [exact Sc|]. intros RV.
    apply In_nth_error in I as (n & N).
    destruct (rv_one_over_two _ _ _ _ _ _ _ RV L N) as (q' & v0' & w' & ws' & h' & r & p & t' & Nq' & G' & Nw' & W' & _ & Bo' & _ & _ & _ & No).
    rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
    destruct Bo as (x & Ex). destruct Bo' as (y & Ey).
    assert (Ev : v0 = v0') by (apply (gtexts_unique _ _ _ _ (w ++ x) (w' ++ y) G G'); rewrite !app_assoc, <- Ex, <- Ey; reflexivity).
    subst v0'. rewrite Ex, <- !app_assoc in Ey. apply app_inv_head in Ey.
    assert (Ew : w = w') by exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W W' Ey). subst w'.
    exact (No _ _ _ _ _ _ _ _ Lt P0 P1 (conj I0 I1)).
  Qed.
  (** RC32, O-O1-5: a record of a complete group that runs past the end of
      that group's written text (into the next group's) is a violation:
      the response clause already bounds every record by its group. *)
  Definition CrossGroupO (o : obs) (i a e : nat) : Prop :=
    i < c_owner (o_k o) /\ In (a, e) (recs_at i (o_lj o)) /\
    exists q v0 w ws h,
      nth_error (c_sent (o_k o)) i = Some q /\ GTexts (firstn i (c_sent (o_k o))) (firstn i (vgroups (o_s o))) v0 /\
      nth_error (vgroups (o_s o)) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
      Begins (v0 ++ w) (s_out (o_s o)) /\ length v0 + length w < e.

  Theorem cross_group_03 o i a e : RespScope o -> CrossGroupO o i a e -> OViol cx t o.
  Proof.
    intros Sc (L & I & q & v0 & w & ws & h & Nq & G & Nw & W & Bo & Lt).
    apply complete_failure_viol; [exact Sc|]. intros RV.
    apply In_nth_error in I as (n & N).
    destruct (rv_one_over_two _ _ _ _ _ _ _ RV L N) as (q' & v0' & w' & ws' & h' & r & p & t' & Nq' & G' & Nw' & W' & _ & Bo' & Pc & _ & Ee & _).
    rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
    destruct Bo as (x & Ex). destruct Bo' as (y & Ey).
    assert (Ev : v0 = v0') by (apply (gtexts_unique _ _ _ _ (w ++ x) (w' ++ y) G G'); rewrite !app_assoc, <- Ex, <- Ey; reflexivity).
    subst v0'. rewrite Ex, <- !app_assoc in Ey. apply app_inv_head in Ey.
    assert (Ew : w = w') by exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W W' Ey). subst w'.
    destruct (piece_within _ _ _ _ _ _ _ _ Pc) as (z & Ez). rewrite Ez, !length_app in Lt. lia.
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

Lemma oreq_ok sp : SpansOK (oreq sp) w24.
Proof. split; [reflexivity|split; [intros w' E; exact E|reflexivity]]. Qed.
Lemma oreq_judged sp : ReqJudged (oreq sp).
Proof. exists w24. apply oreq_ok. Qed.

(** The server's second message starts inside the client's first (PH-01's shape). *)
Theorem req_start_inside : OViol RCReg.cx0 t0 (oreq [(0, 1); (1, 4)]) /\ ReqJudged (oreq [(0, 1); (1, 4)]).
Proof.
  split; [|apply oreq_judged]. apply (ph01_03 RCReg.cx0 t0 (oreq [(0, 1); (1, 4)]) w24 (oreq_ok _)).
  exists 1, 0. vm_compute. lia.
Qed.

(** Two server messages inside the client's first (PH-09, PH-23's shape). *)
Theorem req_two_in_one : OViol RCReg.cx0 t0 (oreq [(0, 1); (1, 2)]) /\ ReqJudged (oreq [(0, 1); (1, 2)]).
Proof.
  split; [|apply oreq_judged]. apply (ph09_03 RCReg.cx0 t0 (oreq [(0, 1); (1, 2)]) w24 (oreq_ok _)).
  exists 0, 0, 1. vm_compute. lia.
Qed.

(** The same requests read at the client's boundaries: no request violation. *)
Theorem req_aligned : ~ ReqViol (oreq [(0, 2); (2, 4)]).
Proof.
  intros (w & (-> & _) & N). apply N. unfold SOEvent.R1e. change (SOEvent.msgs (o_ls (oreq [(0, 2); (2, 4)]))) with w24.
  apply SOCtl.r1p_self; [constructor; [intros [E|[]]; discriminate E|constructor; [intros []|constructor]]|].
  intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia.
Qed.

(** ** RC23-RC25: normal behaviour *)

(** Every steady HF run is a unified execution whose labels form a
    steady labelled run. *)
Lemma steady_utr c d b : Steady c d b -> exists u, UTr c d u b /\ STRun c d (ulj u) b.
Proof.
  induction 1 as [|b b' _ (u & U & T) J Dn]; [exists []; split; [apply U_here|apply ST_here]|].
  destruct (jstep_ulegal _ _ _ _ J) as (g & L). exists (u ++ [(g, (b, b'))]). split; [exact (U_step _ _ _ _ _ _ U L)|].
  unfold ulj. rewrite map_app. exact (ST_step _ _ _ _ _ T J Dn).
Qed.

(** On a steady run whose framings agree, the response clause holds:
    DCore v0.3 brings back no response misjudgment there. *)
Theorem steady_no_resp_viol c d k s : Steady c d (k, s) -> Framings k s -> reads k ->
  exists u, UTr c d u (k, s) /\ CResp u.
Proof.
  intros Sy F R. destruct (steady_utr _ _ _ Sy) as (u & U & T). exists u. split; [exact U|].
  rewrite cresp_rv. rewrite <- (utr_fin _ _ _ _ U). exact (inst_attrib_rv _ _ _ _ _ T F R).
Qed.

(** A run in which the server took no request has nothing to compare: the
    semantic clause holds and judges (drains, refusals, the idle 408). *)
Theorem no_took_sem cx (t : hop) o : tooks (o_ls o) = [] -> OSem cx t o /\ SemJudged cx t o.
Proof.
  intros E. assert (E0 : forall k j, j < HISem.msgs (oexec o) (S k) -> False).
  { intros k j L. cbn [oexec HISem.msgs amsgs] in L. destruct k; [rewrite E in L; cbn in L; lia|cbn in L; lia]. }
  split; [|intros k j i _ Lj; destruct (E0 k j Lj)].
  split; [intros k j _ Lj; destruct (E0 k j Lj)|].
  split; [intros k j i _ Lj; destruct (E0 k j Lj)|].
  split; [intros k j i _ Lj; destruct (E0 k j Lj)|].
  split; [intros k j i n _ Lj; destruct (E0 k j Lj)|].
  intros k j i _ Lj; destruct (E0 k j Lj).
Qed.
