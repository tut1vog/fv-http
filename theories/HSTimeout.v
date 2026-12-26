(** * HS-IV-Q: where the remaining obligation of the two domains sits

    HS363 ([theories/HSAhead.v]) closed the read point's side of
    attribution: given the invariant, the record the client files is the
    group's next unfiled response, with no framing condition.  What the
    invariant itself still needs is [HFMulti.Framings], and
    [theories/HSMinv.v] pinned that to one index of one step
    ([HSMinv.ServerNeeds]).

    This file asks what is left of that on the two frozen domains.  On
    [HSFixed.DomKeep] the framing of a refusal is settled by the domain's
    own conditions wherever the server had the request-line in
    ([HSFixed.path_refusal_method], [HSFixed.refusal_line]), so the only
    entries left are the two that a timeout makes: a [Refused 408] and an
    [HFSeq.Idled] at an index the client sent a HEAD at.  Those two are
    exactly the gap [HSAlign.dom_keep_400_strict] excludes by hypothesis.

    What is new here: on these domains a 408 is terminal
    ([HFLimits.late_halts] through [dom_keep_408_terminal]), so the gap
    is one index at the end of the log and nothing the server writes
    afterwards can be misattributed, because it writes nothing.  The
    verdict for each domain is the disjunction [dom_keep_strict_or_timeout]:
    either attribution holds outright, or the run has already timed out
    and halted.  Whether the terminal entry itself is attributed rightly
    stays open, and the obligation is now a single one -- weakening
    [HFMulti.server_step_q] to [HSMinv.ServerNeeds] -- which lives in
    HF's file, not here.  No new execution domain is added. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HSAhead HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The server side of a guarded path is a [HFLimits.KeepPath]

    [HSLimit.jpath_refusal] is this for [HFLimits.RefusalStep] alone.
    With the condition a parameter it reads off any of them, which is
    what the domains' [HFLimits.CloseOn408] component needs. *)
Lemma jpathg_keep P Q c d b ss : JPathG P Q c d b ss -> KeepPath Q d ss.
Proof.
  intros G. induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq].
  - apply KP_one.
  - exact IH.
  - destruct (jpathg_head P Q c d (k, s) ss0 G) as (ss1 & E). cbn [snd] in E. subst ss0.
    exact (KP_step Q d s ss1 s' IH H Hq).
Qed.

(** ** HS364: a 408 on these domains is the log's last entry *)
Theorem dom_keep_408_terminal c d k s ss f : DomKeep c d (k, s) ss -> In (Refused 408 f) (s_log s) ->
  (exists l, s_log s = l ++ [Refused 408 f]) /\ s_mode s = Halted /\ s_due s = true.
Proof.
  intros (_ & G) I0.
  destruct (jpathg_head NoDriftStep (BothStep RefusalStep CloseOn408) c d (k, s) ss G) as (ss0 & E).
  cbn [snd] in E. subst ss.
  exact (late_halts d s ss0 f
           (jpathg_keep NoDriftStep CloseOn408 c d (k, s) (s :: ss0)
              (jpathg_both_right NoDriftStep RefusalStep CloseOn408 c d (k, s) (s :: ss0) G)) I0).
Qed.

(** And a halted server logs nothing more, so no later state of the run
    answers a further index. *)
Corollary dom_keep_408_no_more c d k s ss s' f : DomKeep c d (k, s) ss -> In (Refused 408 f) (s_log s) ->
  SRun d s s' -> s_log s' = s_log s /\ s_mode s' = Halted.
Proof.
  intros D I0 R. destruct (dom_keep_408_terminal c d k s ss f D I0) as (_ & Hm & _).
  exact (server_shut d s s' Hm R).
Qed.

(** ** The verdict for the two domains

    Either the framing condition and the attribution results hold
    outright, or the run has already timed out: the log ends with a 408
    and the connection is halted and due.  The one hypothesis left is the
    other timeout entry, [HFSeq.Idled] at an index the client sent a HEAD
    at; HS-O44's connection-own 408 carries no request there, so
    [HSFixed.head_known_but_none] is the shape that case takes. *)
Theorem dom_keep_strict_or_timeout c d k s ss : DomKeep400 c d (k, s) ss ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  (Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s))
  \/ (exists l f, s_log s = l ++ [Refused 408 f] /\ s_mode s = Halted /\ s_due s = true).
Proof.
  intros D Id.
  destruct (existsb (fun a => match a with Refused st _ => Nat.eqb st 408 | _ => false end) (s_log s)) eqn:Ex.
  - right. destruct (proj1 (existsb_exists _ _) Ex) as (a & I0 & Ea).
    destruct a as [q0|st f|m0]; try discriminate Ea.
    apply Nat.eqb_eq in Ea. subst st.
    assert (Dk : DomKeep c d (k, s) ss).
    { destruct D as (Lo & G). split; [exact Lo|].
      refine (jpathg_weaken NoDriftStep NoDriftStep
                (BothStep (BothStep RefusalStep CloseOn408) Seen400Step)
                (BothStep RefusalStep CloseOn408) c d (k, s) ss _ _ G);
        [intros c0 k0 k' Hp; exact Hp|intros d0 s0 s1 (Hq & _); exact Hq]. }
    destruct (dom_keep_408_terminal c d k s ss f Dk I0) as ((l & El) & Hm & Hd).
    exists l, f. split; [exact El|]. split; [exact Hm|exact Hd].
  - left. refine (dom_keep_400_strict c d k s ss D _ Id).
    intros i st f N E8. subst st.
    assert (I0 : In (Refused 408 f) (s_log s)) by exact (nth_error_In _ _ N).
    assert (B : existsb (fun a => match a with Refused st0 _ => Nat.eqb st0 408 | _ => false end) (s_log s) = true).
    { apply (proj2 (existsb_exists _ _)). exists (Refused 408 f). split; [exact I0|reflexivity]. }
    rewrite B in Ex. discriminate Ex.
Qed.

(** The same read as a two-valued statement about the frozen domains:
    on [HSFixed.DomShould], which is [HSFixed.DomKeep] with the server at
    [Should], the only way attribution is not settled is that the run has
    timed out, or that a timeout entry of the connection's own sits at an
    index the client sent a HEAD at. *)
Corollary dom_should_strict_or_timeout c d k s ss : DomShould c d (k, s) ss ->
  JPathG NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) Seen400Step) c d (k, s) ss ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  (Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s))
  \/ (exists l f, s_log s = l ++ [Refused 408 f] /\ s_mode s = Halted /\ s_due s = true).
Proof.
  intros Ds G Id. destruct (dom_should_keep c d (k, s) ss Ds) as (Lo & _).
  exact (dom_keep_strict_or_timeout c d k s ss (conj Lo G) Id).
Qed.
