(** * HS-IV-O: HS311 to HS325, the close that goes with a refusal

    HS309-HS310 left three places open ([HSLimit.rfc_gaps]).  The one the
    witness of [HSLimit.rfc_head_desync] uses is the 408: it is the only
    refusal the server may decide before any method is fixed, so it is the
    only one [HFLimits.RefusalStep] does not constrain.  HF models the
    close that goes with it as a condition of its own
    ([HFLimits.CloseOn408]), and places it outside
    [HFLimits.RfcRefusalPath], because the current specification does not
    ask for it: RFC 7231 §6.5.7 recommended sending the "close" connection
    option with a 408, RFC 9110 §15.5.9, which replaces it, no longer says
    so, and RFC 9112 §9.6 asks for "close" from a sender that intends to
    close the connection.

    This round asks what that condition buys, and -- just as important --
    what kind of condition each premise is: an obligation of HTTP/1.1
    itself, or an extra safety policy.  A security property proved by
    writing it into the execution domain is no result.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS311: one path relation, with the conditions as parameters

    [HSLimit.JPathD] and [HSLimit.JPath] differ only in what they ask of a
    client step.  Rather than a third relation for each further condition,
    the conditions become parameters: [P] on the client's steps, [Q] on
    the server's.  The run, the records of the server states it passes
    through, and the two sides' views of each other are the same as in
    [HFConn.JStep]. *)
Inductive JPathG (P : ccfg -> cconn -> cconn -> Prop) (Q : scfg -> sconn -> sconn -> Prop)
    (c : ccfg) (d : scfg) : cconn * sconn -> list sconn -> Prop :=
| JG_here : JPathG P Q c d jfresh [sfresh]
| JG_client k k' s ss : JPathG P Q c d (k, s) ss -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> P c k k' ->
    JPathG P Q c d (k', s) ss
| JG_server k s s' ss : JPathG P Q c d (k, s) ss -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> Q d s s' ->
    JPathG P Q c d (k, s') (s' :: ss).

(** The conditions of this development, as parameters of that relation. *)
Definition AnyStep {A B : Type} (_ : A) (_ _ : B) : Prop := True.
Definition NoDriftStep (_ : ccfg) (k k' : cconn) : Prop := ~ Drifts k k'.
Definition BothStep (Q1 Q2 : scfg -> sconn -> sconn -> Prop) (d : scfg) (s s' : sconn) : Prop := Q1 d s s' /\ Q2 d s s'.

Lemma jpathg_jrun P Q c d b ss : JPathG P Q c d b ss -> JRun c d jfresh b.
Proof.
  intros G. induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq]; [apply JR_here| |].
  - exact (JR_step c d jfresh (k, s) (k', s) IH (J_client c d k k' s H Bg Fn)).
  - exact (JR_step c d jfresh (k, s) (k, s') IH (J_server c d k s s' H Bg Fn)).
Qed.

Lemma jpathg_head P Q c d b ss : JPathG P Q c d b ss -> exists ss0, ss = snd b :: ss0.
Proof.
  intros G. induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq]; cbn [snd] in *.
  - exists []. reflexivity.
  - exact IH.
  - exists ss0. reflexivity.
Qed.

(** ** HS312: the relations of HS309 are instances of it *)
Theorem jpathg_jpathd c d b ss : JPathG NoDriftStep RefusalStep c d b ss <-> JPathD c d b ss.
Proof.
  split; intros G.
  - induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq].
    + apply JPD_here.
    + exact (JPD_client c d k k' s ss0 IH H Bg Fn Hp).
    + exact (JPD_server c d k s s' ss0 IH H Bg Fn Hq).
  - induction G as [|k k' s ss0 G IH H Bg Fn Nd|k s s' ss0 G IH H Bg Fn Rs].
    + apply JG_here.
    + exact (JG_client NoDriftStep RefusalStep c d k k' s ss0 IH H Bg Fn Nd).
    + exact (JG_server NoDriftStep RefusalStep c d k s s' ss0 IH H Bg Fn Rs).
Qed.

Theorem jpathg_jpath c d b ss : JPathG AnyStep RefusalStep c d b ss <-> JPath c d b ss.
Proof.
  split; intros G.
  - induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq].
    + apply JP_here.
    + exact (JP_client c d k k' s ss0 IH H Bg Fn).
    + exact (JP_server c d k s s' ss0 IH H Bg Fn Hq).
  - induction G as [|k k' s ss0 G IH H Bg Fn|k s s' ss0 G IH H Bg Fn Rs].
    + apply JG_here.
    + exact (JG_client AnyStep RefusalStep c d k k' s ss0 IH H Bg Fn I).
    + exact (JG_server AnyStep RefusalStep c d k s s' ss0 IH H Bg Fn Rs).
Qed.

(** ** HS313: conditions may be weakened, added and taken apart

    Which is what lets this round carry [HFLimits.CloseOn408] alongside
    [HFLimits.RefusalStep] without a relation of its own, and still read
    off the results proved of either one alone. *)
Theorem jpathg_weaken P P' Q Q' c d b ss :
  (forall c0 k k', P c0 k k' -> P' c0 k k') -> (forall d0 s s', Q d0 s s' -> Q' d0 s s') ->
  JPathG P Q c d b ss -> JPathG P' Q' c d b ss.
Proof.
  intros Hp Hq G. induction G as [|k k' s ss0 G IH H Bg Fn Hp0|k s s' ss0 G IH H Bg Fn Hq0].
  - apply JG_here.
  - exact (JG_client P' Q' c d k k' s ss0 IH H Bg Fn (Hp c k k' Hp0)).
  - exact (JG_server P' Q' c d k s s' ss0 IH H Bg Fn (Hq d s s' Hq0)).
Qed.

Corollary jpathg_free P Q c d b ss : JPathG P Q c d b ss -> JPathG AnyStep AnyStep c d b ss.
Proof. apply jpathg_weaken; intros; exact I. Qed.

Corollary jpathg_both_left P Q1 Q2 c d b ss : JPathG P (BothStep Q1 Q2) c d b ss -> JPathG P Q1 c d b ss.
Proof. apply jpathg_weaken; [auto|intros d0 s s' [H _]; exact H]. Qed.

Corollary jpathg_both_right P Q1 Q2 c d b ss : JPathG P (BothStep Q1 Q2) c d b ss -> JPathG P Q2 c d b ss.
Proof. apply jpathg_weaken; [auto|intros d0 s s' [_ H]; exact H]. Qed.

Corollary jpathg_close_refusal P c d b ss :
  JPathG P (BothStep RefusalStep CloseOn408) c d b ss -> JPathG P RefusalStep c d b ss.
Proof. exact (jpathg_both_left P RefusalStep CloseOn408 c d b ss). Qed.

(** A path carrying both conditions is a [HSLimit.JPath], so everything
    HS309-HS310 proves of those paths holds of it. *)
Corollary jpathg_both_jpath c d b ss :
  JPathG AnyStep (BothStep RefusalStep CloseOn408) c d b ss -> JPath c d b ss.
Proof. intros G. exact (proj1 (jpathg_jpath c d b ss) (jpathg_close_refusal AnyStep c d b ss G)). Qed.

Corollary jpathg_both_jpathd c d b ss :
  JPathG NoDriftStep (BothStep RefusalStep CloseOn408) c d b ss -> JPathD c d b ss.
Proof. intros G. exact (proj1 (jpathg_jpathd c d b ss) (jpathg_close_refusal NoDriftStep c d b ss G)). Qed.

(** ** HS314 and HS315: what the close condition does to the server

    [HFLimits.CloseOn408] is about the step that makes the entry: it sets
    [s_mode] to [Halted] and [s_due] to true.  What that is worth shows up
    one step later, when the server answers that entry: [HFServerConn.W_answer]
    asks for a group that ends the connection whenever the entry it
    answers is the last one in the log and [s_due] is set.  So the server
    stops reading and its write side goes to [WLast] (HS314), and -- at a
    server that follows the SHOULD of RFC 9112 §9.6 -- the last response of
    that group says "close" (HS315, [HFDuplex.Told]).

    A refusal cannot be answered by a group that switches the connection
    ([HFSwitch.refused_not_tunnel]), so [HFServerConn.W_switch] is not an
    escape from this. *)
Lemma answer_due_closes d s s' a ws :
  obeys (k_lv d) Should -> SStep d s s' ->
  nth_error (s_log s) (s_done s) = Some a -> (forall ws0 w, ~ Replied a ws0 w CTunnel) ->
  s_due s = true -> S (s_done s) = length (s_log s) ->
  s_said s' = s_said s ++ [ws] ->
  says_close (rsp_fields (last ws none_yet)) = true /\ s_mode s' = Halted /\ s_write s' = WLast.
Proof.
  intros Ob H Na Nt0 Du La Es.
  destruct H as [y E0 Nw|e E0 Ne|a0 m z b Wo Rd En|m z Wo Rd
                |a0 ws0 w k cl Wo Le Na0 Rp Nt Cc Dl Td Sa Pf
                |a0 ws0 w Wo Le Na0 Ln Rp Sa Sw Pf
                |q r t k cl Wo Le Md Dn Pf Ro Nt In0 Cc Tl
                |v u Le Wm|Nw|Wo];
    cbn [s_said s_mode s_write s_done s_log s_due s_pre] in *;
    try (apply (f_equal (@length (list response))) in Es; rewrite length_app in Es; cbn [length] in Es; lia).
  - (* W_answer: the entry is the last one and the connection is due to end *)
    assert (Ec : cl = true) by (apply Dl; [exact Du|exact La]).
    subst cl.
    apply app_inv_head in Es. injection Es as Ew. subst ws.
    split; [|split; reflexivity].
    exact (Td Ob eq_refl).
  - (* W_switch: this entry is never answered by a tunnel *)
    exfalso. rewrite Na in Na0. injection Na0 as Ea. subst a0.
    exact (Nt0 (map fst (s_pre s) ++ ws0) (pre_text (s_pre s) ++ w) Rp).
Qed.

Lemma refusal_answer_closes d s s' st f ws :
  SRun d sfresh s -> obeys (k_lv d) Should -> SStep d s s' ->
  nth_error (s_log s) (s_done s) = Some (Refused st f) ->
  s_due s = true -> S (s_done s) = length (s_log s) ->
  s_said s' = s_said s ++ [ws] ->
  says_close (rsp_fields (last ws none_yet)) = true /\ s_mode s' = Halted /\ s_write s' = WLast.
Proof.
  intros Run Ob H Na Du La Es.
  refine (answer_due_closes d s s' (Refused st f) ws Ob H Na _ Du La Es).
  intros ws0 w. exact (refused_not_tunnel d s st f ws0 w Run (nth_error_In _ _ Na)).
Qed.

(** The connection's own record is answered the same way, and it is
    always due and always last ([HSIdle.jrun_idle_due],
    [HSIdle.jrun_idle_last]), so no extra policy is needed for it: on
    every joint run, a server that follows the SHOULD of RFC 9112 §9.6
    ends the connection with the 408 it decided for itself.  That SHOULD
    is still a premise of the statement -- what falls away is
    [HFLimits.CloseOn408], not the server's level (HS-F147). *)
Theorem idle_answer_closes c d k s s' m ws :
  JRun c d jfresh (k, s) -> obeys (k_lv d) Should -> SStep d s s' ->
  nth_error (s_log s) (s_done s) = Some (Idled m) ->
  s_said s' = s_said s ++ [ws] ->
  says_close (rsp_fields (last ws none_yet)) = true /\ s_mode s' = Halted /\ s_write s' = WLast.
Proof.
  intros R Ob H Na Es.
  pose proof (jrun_idle_due c d k s m R (nth_error_In _ _ Na)) as Du.
  pose proof (jrun_idle_last c d k s m (s_done s) R Na) as La.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (log_idled _ _ _ R2 (nth_error_In _ _ Na)) as (x & Bl & _ & Af).
  refine (answer_due_closes d s s' (Idled m) ws Ob H Na _ Du La Es).
  intros ws0 w. exact (idled_no_tunnel m ws0 w (proj2 (idle_framed _ _ Bl Af))).
Qed.

(** ** HS316: what a declared close does to the client

    Nothing in the model makes the client watch the server's write side.
    What reaches it is the response: once it has filed one that says
    "close", the client's own invariant ([HFClientConn.KInv], kept by
    every step, [HFClientConn.krun_inv]) puts it in [MClosed] or
    [MSwitched], and then it is not reading ([HFClientConn.reads]).  A
    client that is not reading files nothing more, whatever it receives:
    the three steps that file a response all ask for [reads]. *)
Theorem close_stops_client c k i r :
  KRun c cfresh k -> In (i, r) (c_got k) -> says_close (rsp_fields r) = true -> ~ reads k.
Proof.
  intros R I0 Cl. pose proof (krun_inv c cfresh k (cfresh_inv c) R) as Inv.
  destruct (ki_told c k Inv i r I0 Cl) as [E|E]; intros [Rd|Rd]; rewrite E in Rd; discriminate Rd.
Qed.

Corollary stopped_files_nothing c k k' : ~ reads k -> KStep c k k' -> c_got k' = c_got k.
Proof.
  intros Nr H.
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 E0 Rq Sa Wc|v u Rd L0
                |q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi
                |q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|];
    cbn [c_got]; try reflexivity; try (destruct (Nr Rd)).
Qed.

(** The two together: after the client has filed a closing response, no
    later step of it files another one, so no response can be attributed
    to a request behind that one. *)
Theorem close_stops_filing c k k' i r :
  KRun c cfresh k -> In (i, r) (c_got k) -> says_close (rsp_fields r) = true ->
  KStep c k k' -> c_got k' = c_got k.
Proof. intros R I0 Cl H. exact (stopped_files_nothing c k k' (close_stops_client c k i r R I0 Cl) H). Qed.

(** ** HS317 and HS318: what the connection's own record does to the two
    cross-end conditions

    [HFServerConn.log_idled]: every [HFSeq.Idled] record was made on blank
    input, and [HFServerConn.idle_framed] then says it is not framed for a
    HEAD.  So wherever a HEAD sits at its index, [HSRefuse.HeadKnown]
    fails -- and with it [HFMulti.Framings] and [HSIdle.BodyAgrees].  No
    condition on the client is needed for this: it is a property of every
    [HFConn.JRun]. *)
Theorem idle_head_breaks c d k s i m q :
  JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD ->
  ~ HeadKnown k s /\ ~ Framings k s /\ ~ BodyAgrees k s.
Proof.
  intros R N Q Hq.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (log_idled _ _ _ R2 (nth_error_In _ _ N)) as (x & Bl & _ & Af).
  pose proof (proj1 (idle_framed _ _ Bl Af)) as Nh.
  assert (NH : ~ HeadKnown k s) by (intros Hk; exact (Nh (Hk i (Idled m) m q N eq_refl Q Hq))).
  split; [exact NH|]. split; [intros F; exact (NH (framings_head_known k s F))|].
  intros B. exact (NH (framings_head_known k s (proj2 (framings_body_rule k s) B))).
Qed.

(** ** HS319: the second premise of HS310c cannot be dropped

    [HSLimit.path_strict_limits] asks, besides the limit statuses, that no
    HEAD sit at the index of a connection's own record.  HS-F145 left the
    necessity of that premise open, because the witness that had such a
    record (HS274's) failed the client's condition as well.  This one does
    not: the client pipelines a HEAD and a GET and does nothing irregular,
    the server receives none of it and answers the connection's own 408,
    and that record lands at the index of the HEAD.  Every server step
    keeps [HFLimits.RefusalStep] and [HFLimits.CloseOn408] -- the latter
    vacuously, since the record is not a [Refused] one -- so adding the
    close condition does not recover the premise either. *)
Lemma idle_head_path m : AnswersFor [] m ->
  JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh].
Proof.
  intros Am.
  assert (ND : forall k k' : cconn, c_wait k <> [] -> NoDriftStep cl_should k k') by
    (intros k k' W (Wq & _); exact (W Wq)).
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (P1 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late (dk1, sfresh) [sfresh]).
  { apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late cfresh dk1 sfresh _
             (JG_here NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late)).
    - exact (K_start cl_should cfresh head_q head_u false eq_refl eq_refl eq_refl head_u_octets ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same.
    - intros (_ & Bl & _). vm_compute in Bl. discriminate Bl. }
  assert (P2 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late (dk2, sfresh) [sfresh]).
  { apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late dk1 dk2 sfresh _ P1).
    - exact (K_write cl_should dk1 head_u [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same.
    - apply ND. discriminate. }
  assert (P3 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late (dk3, sfresh) [sfresh]).
  { apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late dk2 dk3 sfresh _ P2).
    - exact (K_start cl_should dk2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)).
    - exists []. reflexivity.
    - apply fin_same.
    - apply ND. discriminate. }
  apply (JG_server NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late dk3 sfresh (ref_s2 m) [sfresh] P3).
  - refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
    + apply R1_idle. reflexivity.
    + apply E_idle; [reflexivity|exact I|exact Am].
  - exists head_u. reflexivity.
  - apply fin_same.
  - split.
    + intros a E. cbn [s_log ref_s2 sfresh] in E. injection E as Ea. subst a. exact I.
    + intros f E. cbn [s_log ref_s2 sfresh] in E. discriminate E.
Qed.

Theorem idle_head_witness : exists c d k s ss,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\
  JPathG NoDriftStep (BothStep RefusalStep CloseOn408) c d (k, s) ss /\
  JPathD c d (k, s) ss /\ JRun c d jfresh (k, s) /\ RfcRefusalPath d ss /\ LimitsOk (k_lim d) /\
  (forall i st f, nth_error (s_log s) i <> Some (Refused st f)) /\
  nth_error (c_sent k) 0 = Some head_q /\ req_method head_q = s_HEAD /\ s_all s = [] /\
  ~ HeadKnown k s /\ ~ Framings k s /\ ~ BodyAgrees k s /\ StrictAttrib k s.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_path m Am) as G.
  pose proof (jpathg_both_jpathd cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh] G) as PD.
  destruct (jpathd_rfc cl_should origin_late dk3 (ref_s2 m) _
              ltac:(cbn [k_lim origin_late]; exact no_limits_ok) PD) as (Rfc & _ & _ & J & _).
  destruct (idle_head_breaks cl_should origin_late dk3 (ref_s2 m) 0 m head_q J eq_refl eq_refl
              ltac:(vm_compute; reflexivity)) as (NH & NF & NB).
  exists cl_should, origin_late, dk3, (ref_s2 m), [ref_s2 m; sfresh].
  split; [exact I|]. split; [exact I|]. split; [exact G|]. split; [exact PD|]. split; [exact J|].
  split; [exact Rfc|]. split; [cbn [k_lim origin_late]; exact no_limits_ok|].
  split; [intros i st f; destruct i as [|i]; [cbn; discriminate|destruct i; cbn; discriminate]|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split; [exact NH|]. split; [exact NF|]. split; [exact NB|].
  intros i r R0. cbn [RespRead c_got dk3 In] in R0. destruct R0.
Qed.

(** So the premise is not removable, and the failure is of the condition,
    not of attribution: on this run the client has filed nothing, so
    [HSParse.StrictAttrib] holds of it. *)
Corollary idle_premise_needed :
  ~ (forall c d k s ss, LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
       (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> limit st) -> Framings k s).
Proof.
  intros H. destruct idle_head_witness as (c & d & k & s & ss & _ & _ & _ & PD & _ & _ & Lo & Nr & _ & _ & _ & _ & NF & _).
  apply NF. apply (H c d k s ss Lo PD). intros i st f N. destruct (Nr i st f N).
Qed.

(** ** HS320: once the reading has halted, the log never grows again

    Every constructor of [HFSeq.Reads1] that makes an entry starts from
    [Reading] or [Bodying]; from [Halted] only [HFSeq.R1_halt] applies,
    and it makes none.  So a server that has halted keeps its log, its
    mode and what it owes, whatever else it does. *)
Lemma halted_step d s s' : s_mode s = Halted -> SStep d s s' ->
  s_log s' = s_log s /\ s_mode s' = Halted /\ s_due s' = s_due s.
Proof.
  intros Hm H. destruct H; cbn [s_log s_mode s_due] in *;
    first
      [ match goal with Hr : Reads1 _ _ _ _ _ (Some _) _ _ |- _ => rewrite Hm in Hr; exfalso; inversion Hr end
      | match goal with Hr : Reads1 _ _ _ _ _ None _ _ |- _ => rewrite Hm in Hr; inversion Hr; subst end
      | match goal with Hb : s_mode _ = Bodying _ |- _ => rewrite Hm in Hb; discriminate Hb end
      | idtac ];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    (repeat split); first [reflexivity|assumption].
Qed.

Lemma halted_run d s s' : s_mode s = Halted -> SRun d s s' ->
  s_log s' = s_log s /\ s_mode s' = Halted /\ s_due s' = s_due s.
Proof.
  intros Hm R. induction R as [|s1 s2 R IH H]; [auto|].
  destruct IH as (El & Em & Ed). destruct (halted_step d s1 s2 Em H) as (El2 & Em2 & Ed2).
  split; [congruence|split; [exact Em2|congruence]].
Qed.

(** ** HS321 and HS322: what the close condition closes

    [HFLimits.CloseOn408] halts the reading at the step that makes the
    408.  By HS320 that entry is then the last one for good, so when the
    server answers it [HFServerConn.W_answer] is in the case that forces
    the group to end the connection, and at a server that follows the
    SHOULD of RFC 9112 §9.6 the last response of that group says "close"
    ([HS315]).  The client that files such a response stops filing
    ([close_stops_filing]) -- which is exactly the step the witness of
    [HSLimit.rfc_head_desync] needs and would no longer have. *)
Theorem close408_group_closes d s0 s1 s2 s3 f ws :
  obeys (k_lv d) Should -> SRun d sfresh s2 ->
  SStep d s0 s1 -> CloseOn408 d s0 s1 -> s_log s1 = s_log s0 ++ [Refused 408 f] ->
  SRun d s1 s2 -> SStep d s2 s3 -> s_done s2 = length (s_log s0) -> s_said s3 = s_said s2 ++ [ws] ->
  says_close (rsp_fields (last ws none_yet)) = true /\ s_mode s3 = Halted /\ s_write s3 = WLast.
Proof.
  intros Ob Run H Cl El R2 H3 Dn Es.
  destruct (Cl f El) as (Hm & Hd).
  destruct (halted_run d s1 s2 Hm R2) as (El2 & Em2 & Ed2).
  assert (Na : nth_error (s_log s2) (s_done s2) = Some (Refused 408 f)).
  { rewrite El2, El, Dn, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  assert (La : S (s_done s2) = length (s_log s2)).
  { rewrite El2, El, length_app, Dn. cbn [length]. lia. }
  exact (refusal_answer_closes d s2 s3 408 f ws Run Ob H3 Na ltac:(congruence) La Es).
Qed.

(** ** HS324: the two directions of the same run, for SD-II

    [HSLimit.rfc_head_desync] settles both directions at once, which is
    what SD-II needs: on that run the request direction is safe -- no
    chain smuggling, [HSJoint.hs_conn_no], with [HFConn.JRun] as the only
    premise -- while the response direction loses the attribution.  The
    safety already proved for request boundaries does not carry over to
    response semantics; they have to be stated and proved separately on
    the same run. *)
Corollary sd_two_directions : exists c d k s ss,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\ JPathD c d (k, s) ss /\ RfcRefusalPath d ss /\
  ~ ChainSmuggling (conn_obs k s) 0 /\ ~ BodyAgrees k s /\ ~ StrictAttrib k s.
Proof.
  destruct rfc_head_desync as (c & d & k & s & ss & Oc & Od & P & Rfc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NC & _ & NB & _ & NSt & _ & _ & _ & _).
  exists c, d, k, s, ss.
  split; [exact Oc|]. split; [exact Od|]. split; [exact P|]. split; [exact Rfc|].
  split; [exact NC|]. split; [exact NB|exact NSt].
Qed.

(** ** HS321 and HS322 for the first domain, as a two-valued answer (HS-F146)

    The first question of this round splits by what is asked of the
    client, and the widest of the three domains is settled here.
    [HFLimits.CloseOn408] constrains one step shape only -- the one that
    logs a [HFSeq.Refused] 408 -- so a run whose log never holds such an
    entry carries the policy everywhere, and can be upgraded without
    being looked at again. *)
Lemma jpathg_add_close P Q c d b ss : JPathG P Q c d b ss ->
  (forall i f, nth_error (s_log (snd b)) i <> Some (Refused 408 f)) ->
  JPathG P (BothStep Q CloseOn408) c d b ss.
Proof.
  intros G. induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq]; cbn [snd]; intros Nr.
  - apply JG_here.
  - exact (JG_client P (BothStep Q CloseOn408) c d k k' s ss0 (IH Nr) H Bg Fn Hp).
  - assert (Nr0 : forall i f, nth_error (s_log s) i <> Some (Refused 408 f)).
    { intros i f N. apply (Nr i f).
      destruct (HFLimits.sstep_log d s s' H) as [E|(a & E)]; rewrite E; [exact N|].
      rewrite nth_error_app1 by exact (nth_some_lt _ _ _ N). exact N. }
    refine (JG_server P (BothStep Q CloseOn408) c d k s s' ss0 (IH Nr0) H Bg Fn (conj Hq _)).
    intros f E. exfalso. apply (Nr (length (s_log s)) f).
    rewrite E, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** The witness of HS310b is such a run: its log holds the connection's
    own record and nothing else ([HSLimit.head_known_rfc]).  So on the
    corrected subdomain with the policy added and nothing asked of the
    client, strict attribution still fails -- the verdict is NO, and it
    needs no new witness. *)
Theorem close_policy_free_client : exists c d k s ss,
  LimitsOk (k_lim d) /\ RfcRefusalPath d ss /\
  JPathG AnyStep (BothStep RefusalStep CloseOn408) c d (k, s) ss /\
  JPath c d (k, s) ss /\ JRun c d jfresh (k, s) /\
  HeadKnown k s /\ Framings k s /\ BodyAgrees k s /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ obeys (c_lv c) Should.
Proof.
  destruct head_known_rfc as (c & d & k & s & ss & Pth & Rfc & _ & J & Hk & Fr & Bd & _ & _ & Nr
    & _ & _ & _ & NSt & NSA & NRA & Nob).
  exists c, d, k, s, ss.
  split; [exact (proj1 Rfc)|]. split; [exact Rfc|].
  split.
  { apply jpathg_add_close; [exact (proj2 (jpathg_jpath c d (k, s) ss) Pth)|].
    cbn [snd]. intros i f. exact (Nr i 408 f). }
  split; [exact Pth|]. split; [exact J|]. split; [exact Hk|]. split; [exact Fr|]. split; [exact Bd|].
  split; [exact NSt|]. split; [exact NSA|]. split; [exact NRA|exact Nob].
Qed.

Corollary close_policy_not_strict :
  ~ (forall c d k s ss, LimitsOk (k_lim d) ->
       JPathG AnyStep (BothStep RefusalStep CloseOn408) c d (k, s) ss -> StrictAttrib k s).
Proof.
  intros H. destruct close_policy_free_client as (c & d & k & s & ss & Lo & _ & G & _ & _ & _ & _ & _ & NSt & _).
  exact (NSt (H c d k s ss Lo G)).
Qed.

(** What stays open is therefore the narrower pair: the same domain with
    [HSIdle.Keeps] (or [NoDriftStep]) on the client, at any server level
    and at a [Should] server.  The witness above cannot answer either,
    because its client drifts ([HSLimit.idle_cross_drifts]) and does not
    obey the SHOULD it breaks. *)

(** ** HS333 to HS336, named here and not proved (HS-F147)

    [HS315] is about the response the server sends; [HS316] is about the
    response the client files.  Between them sits a property that this
    development has not proved and does not assume: that the close the
    server declared is still there in what the client files at that
    index.  It cannot be taken from the attribution theorems, which have
    [HFMulti.Framings] as a premise -- the very condition that fails on
    the runs at issue -- so it is named and left for the next round. *)
Definition CloseKept (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    says_close (rsp_fields (last ws none_yet)) = true -> says_close (rsp_fields r) = true.

(** What it would buy, once proved: it is exactly the step from HS315 to
    HS316, and nothing else is missing between them. *)
Theorem close_kept_stops c k s i ws r : KRun c cfresh k -> CloseKept k s ->
  nth_error (s_said s) i = Some ws -> says_close (rsp_fields (last ws none_yet)) = true ->
  In (i, r) (c_got k) -> ~ reads k.
Proof. intros R Ck N Cl I0. exact (close_stops_client c k i r R I0 (Ck i ws r N I0 Cl)). Qed.

(** ** HS323 inside the model (HS-F150): what a refusal may be while the
    method is still open

    Two questions were run together under HS323.  Whether the current
    [HFServerRead.Refusal] allows a refusal that is neither a limit
    status nor 408 while no method is fixed is a question about the
    present definitions, and HS can answer it; whether the specification
    ought to allow one is HF's.  The first is started here.

    A server reading a joint run has a prefix of what the client wrote,
    and the client writes whole requests ([HFOctets.ReqOctets] at
    [Spec.strict]).  Two of the nine ways to refuse are shut out by that
    alone, because both say that nothing more can make a request: the
    rest of the request is exactly what can. *)
Lemma prefix_not_hopeless u q cl x : ReqOctets strict u q cl -> Begins x u -> ~ Hopeless x.
Proof.
  intros Ro (z & Eu) Hp. apply Hp.
  pose proof (proj2 Ro ([] : bytes)) as R. cbv beta in R.
  rewrite Eu, <- app_assoc in R. exists (z ++ []), q, [], cl. exact R.
Qed.

Lemma prefix_not_bad_line u q cl x : ReqOctets strict u q cl -> Begins x u -> ~ BadRequestLine x.
Proof.
  intros Ro (z & Eu) Bd. apply Bd.
  pose proof (proj2 Ro ([] : bytes)) as R. cbv beta in R.
  rewrite Eu, <- app_assoc in R.
  inversion R as [x0 m t maj minor fs x1 body tr x' forced close Hd]; subst.
  destruct (Head_start strict _ _ _ _ Hd) as (x2 & S0).
  inversion S0 as [x3 x4 rl x5 Sk|x3 c0 x4 rl E0 Rl]; [discriminate Sk|].
  exists (z ++ []), c0, x2, (m, t, (1, minor)). split; [exact E0|exact Rl].
Qed.

Corollary pre2_not_hopeless : ~ Hopeless pre2 /\ ~ BadRequestLine pre2.
Proof.
  assert (Bg : Begins pre2 head_u) by (exists pre_rest; exact head_u_split).
  split; [exact (prefix_not_hopeless head_u head_q false pre2 head_u_octets Bg)
         |exact (prefix_not_bad_line head_u head_q false pre2 head_u_octets Bg)].
Qed.

(** So on such an input the refusals left are the five named ones, 408,
    and the three limit statuses. *)
Theorem prefix_refusal_cases lim lv u q cl x st : ReqOctets strict u q cl -> Begins x u ->
  Refusal lim lv x st ->
  (st = 411 /\ LengthRequired x) \/ (st = 400 /\ EmptyHost x) \/
  (st = 501 /\ UnimplementedMethod x) \/ (st = 417 /\ ExpectOther x) \/
  (st = 408 /\ ~ exists r rest close, Req strict x r rest close) \/ limit st.
Proof.
  intros Ro Bg Rf. pose proof (prefix_not_hopeless u q cl x Ro Bg) as NH.
  pose proof (prefix_not_bad_line u q cl x Ro Bg) as NB.
  cbn [Allowed] in Rf.
  destruct (proj1 Rf) as [(_ & Hp & _)|[Lr|[(_ & Bd)|[Eh|[Um|[Ex|[Ei|Li]]]]]]].
  - destruct (NH Hp).
  - left. exact Lr.
  - destruct (NB Bd).
  - right. left. exact Eh.
  - right. right. left. exact Um.
  - right. right. right. left. exact Ex.
  - right. right. right. right. left. exact Ei.
  - right. right. right. right. right. unfold limit. tauto.
Qed.

(** Of the five, two fix the method by themselves, so
    [HFLimits.RefusalStep] does constrain how their framing is chosen: a
    request-line has been read in both cases
    ([HFLimits.method_fixed_start]). *)
Lemma unimplemented_fixed x : UnimplementedMethod x -> exists m, MethodFixed x m.
Proof.
  intros (c & x1 & m & t & v & E0 & Rl & _ & _).
  exists m. exact (method_fixed_start x m t v x1 (RS_line lenient_req x c x1 (m, t, v) E0 Rl)).
Qed.

Lemma expect_other_fixed x : ExpectOther x -> exists m, MethodFixed x m.
Proof.
  intros (rl & fs & x1 & Hd & _).
  destruct (Head_start lenient_req _ _ _ _ Hd) as (x2 & S0).
  destruct rl as ((m & t) & v). exists m. exact (method_fixed_start x m t v x2 S0).
Qed.

(** What is left of the model-internal half of HS323: 411 and the 400
    for an empty host.  They are the only refusals of a prefix of a
    well-formed request that are neither a limit status nor 408 and that
    are not yet known to fix the method.  Settling those two is HS329 to
    HS332; the question of what the specification ought to allow stays
    with HF. *)
Theorem refusal_open_cases lim lv u q cl x st : ReqOctets strict u q cl -> Begins x u ->
  Refusal lim lv x st -> ~ limit st -> st <> 408 -> (exists m, MethodFixed x m) \/
  (st = 411 /\ LengthRequired x) \/ (st = 400 /\ EmptyHost x).
Proof.
  intros Ro Bg Rf Nl N8.
  destruct (prefix_refusal_cases lim lv u q cl x st Ro Bg Rf)
    as [Lr|[Eh|[(_ & Um)|[(_ & Ex)|[(E8 & _)|Li]]]]].
  - right. left. exact Lr.
  - right. right. exact Eh.
  - left. exact (unimplemented_fixed x Um).
  - left. exact (expect_other_fixed x Ex).
  - destruct (N8 E8).
  - destruct (Nl Li).
Qed.

(** ** HS323 and HS325: what is settled, and what is handed on

    Settled this round, on the corrected subdomain of HS309-HS310:

    - The conditions can be carried separately on one path relation
      ([JPathG], HS311-HS313), so a verdict never has to leave the run it
      is about.
    - [HFLimits.CloseOn408] has the effect it was meant to have: the
      reading halts, the log stops growing (HS320), the group that answers
      the 408 must end the connection (HS314), at a [Should] server its
      last response says so (HS315), and a client that files such a
      response files nothing more (HS316).  The step the witness of
      [HSLimit.rfc_head_desync] needs is exactly the one it would then not
      have -- that witness keeps a 408 open ([HSLimit.rfc_gaps]).
    - The connection's own record needs no condition for the same
      conclusion ([idle_answer_closes]): it is always due and always last.
      But it still breaks the cross-end framing condition wherever a HEAD
      sits at its index (HS317, HS318), and that premise of
      [HSLimit.path_strict_limits] is therefore not removable (HS319,
      closing HS-F145 with "necessary").

    Not settled, and deliberately not claimed either way:

    - Whether the corrected subdomain plus [HFLimits.CloseOn408] gives
      strict attribution (the round's first question).  What is missing is
      a refusal with a status that is neither a limit one nor 408,
      decided while no method is fixed: [HFServerRead.Refusal] does not
      obviously allow one, but HS has not proved that it does not, and
      that is a question about the specification, not about this
      development.  It is handed to HF as HS323 (HF's line is paused, so
      it is registered here rather than sent).
    - The round's second question -- which of the conditions used are
      obligations of HTTP/1.1 itself and which are extra safety policy --
      has one answer already: [HFLimits.CloseOn408] is **policy**, not a
      SHOULD of the current specification (HS-F143), so any verdict that
      uses it is a verdict about a server that follows that policy, not
      about HTTP/1.1.  [HFDuplex.Told] likewise bites only at a [Should]
      server.  A property proved by writing it into the execution domain
      would be no result, so these premises stay visible in every
      statement above. *)
