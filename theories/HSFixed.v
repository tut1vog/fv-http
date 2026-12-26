(** * HS-IV-P: HS326 to HS345, strict attribution, two-valued where it can be

    HS-IV-O left the first question answered for one execution domain out
    of three.  This round freezes the three, settles what can be settled,
    and -- where a verdict is not reachable -- says which premise is
    missing rather than adding one.

    The guiding fact of this round is that [HFMulti.Framings] is a
    sufficient condition of the existing proofs, not the safety property
    itself; the aim is the attribution statements, not the recovery of
    that condition.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS326: the three execution domains, frozen

    All three carry the corrected subdomain of #709 ([HFLimits.LimitsOk]
    and [HFLimits.RefusalStep]) and the policy
    ([HFLimits.CloseOn408]) on one joint run ([HSClose.JPathG]).  They
    differ only in what is asked of the client, and the third adds the
    server's compliance level. *)
Definition DomFree (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  LimitsOk (k_lim d) /\ JPathG AnyStep (BothStep RefusalStep CloseOn408) c d b ss.
Definition DomKeep (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  LimitsOk (k_lim d) /\ JPathG NoDriftStep (BothStep RefusalStep CloseOn408) c d b ss.
Definition DomShould (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  DomKeep c d b ss /\ obeys (k_lv d) Should.

Theorem dom_should_keep c d b ss : DomShould c d b ss -> DomKeep c d b ss.
Proof. intros (K & _). exact K. Qed.

Theorem dom_keep_free c d b ss : DomKeep c d b ss -> DomFree c d b ss.
Proof.
  intros (Lo & G). split; [exact Lo|].
  refine (jpathg_weaken NoDriftStep AnyStep (BothStep RefusalStep CloseOn408)
            (BothStep RefusalStep CloseOn408) c d b ss _ _ G);
    [intros; exact I|intros d0 s s' Hq; exact Hq].
Qed.

(** Each domain is a joint run with the server path the [HFLimits]
    conditions are about. *)
Theorem dom_free_run c d b ss : DomFree c d b ss -> JRun c d jfresh b /\ RfcRefusalPath d ss.
Proof.
  intros (Lo & G). split; [exact (jpathg_jrun _ _ c d b ss G)|].
  split; [exact Lo|].
  exact (jpath_refusal c d b ss
           (proj1 (jpathg_jpath c d b ss) (jpathg_both_left AnyStep RefusalStep CloseOn408 c d b ss G))).
Qed.

(** ** HS327: none of the three is empty

    The witness of HS319 is in all three: both sides at [Should], the
    client never drifts, and the server's every step keeps both the
    framing condition and the policy. *)
Theorem dom_should_nonvacuous : exists c d k s ss,
  DomShould c d (k, s) ss /\ obeys (c_lv c) Should /\ s_log s <> [].
Proof.
  destruct idle_head_witness as (c & d & k & s & ss & Oc & Od & G & _ & _ & _ & Lo & _ & _ & _ & _ & NH & _).
  exists c, d, k, s, ss. split; [split; [split; [exact Lo|exact G]|exact Od]|].
  split; [exact Oc|]. intros El. apply NH. intros i a m q N. rewrite El in N. destruct i; discriminate N.
Qed.

Corollary dom_keep_nonvacuous : exists c d k s ss, DomKeep c d (k, s) ss.
Proof.
  destruct dom_should_nonvacuous as (c & d & k & s & ss & Ds & _).
  exists c, d, k, s, ss. exact (dom_should_keep c d (k, s) ss Ds).
Qed.

(** ** HS328: the domain with no condition on the client

    The verdict of HS-IV-O, as a statement about the domain. *)
Theorem dom_free_not_strict :
  ~ (forall c d k s ss, DomFree c d (k, s) ss -> StrictAttrib k s).
Proof.
  intros H. apply close_policy_not_strict. intros c d k s ss Lo G.
  exact (H c d k s ss (conj Lo G)).
Qed.

(** ** The step that logged a refusal, with the condition the path kept

    [HSLimit.jpathd_refused_step] for [JPathG]: whatever the path asks of
    a server step, the step that logged the entry satisfies it. *)
Lemma jpathg_refused_step P Q c d b ss i st f : JPathG P Q c d b ss ->
  nth_error (s_log (snd b)) i = Some (Refused st f) ->
  exists kt t t', JRun c d jfresh (kt, t) /\ SStep d t t' /\ Begins (s_all t') (c_out kt) /\
    FinFrom (s_end t) (s_end t') (SendEnded kt) (s_all t') (c_out kt) /\ Q d t t' /\
    s_log t' = s_log t ++ [Refused st f] /\ length (s_log t) = i /\ exists w, c_sent (fst b) = c_sent kt ++ w.
Proof.
  intros P0. induction P0 as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq];
    cbn [fst snd] in *; intros N.
  - destruct i; discriminate N.
  - destruct (IH N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & (w & Ew)).
    destruct (kstep_sent_pre c k k' H) as (w0 & Ew0).
    exists kt, t, t'. do 6 (split; [assumption|]). split; [exact Li|].
    exists (w ++ w0). rewrite Ew0, Ew, <- app_assoc. reflexivity.
  - destruct (HFLimits.sstep_log d s s' H) as [Es|(a & Es)]; rewrite Es in N.
    + destruct (IH N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & Ew).
      exists kt, t, t'. do 6 (split; [assumption|]). split; [exact Li|exact Ew].
    + destruct (Nat.lt_ge_cases i (length (s_log s))) as [Lt|Ge].
      * rewrite nth_error_app1 in N by exact Lt. destruct (IH N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & Ew).
        exists kt, t, t'. do 6 (split; [assumption|]). split; [exact Li|exact Ew].
      * rewrite nth_error_app2 in N by exact Ge. destruct (i - length (s_log s)) as [|j] eqn:D; [|destruct j; discriminate N].
        cbn in N. injection N as <-.
        exists k, s, s'. split; [exact (jpathg_jrun P Q c d (k, s) ss0 G)|]. split; [exact H|]. split; [exact Bg|].
        split; [exact Fn|]. split; [exact Hq|]. split; [exact Es|]. split; [lia|exists []; rewrite app_nil_r; reflexivity].
Qed.

(** ** HS329: the two ways a refusal is decided

    [HFServerRead.ServerSays] has two clauses that refuse.  One is
    [HFServerRead.Refusal], which goes through [Spec.Allowed]; the other
    is §8's permission to answer an incomplete request that has begun,
    once the connection is no longer open to read.  The second asks
    nothing of the method, so it is a hole of the same shape as the 408.
    Which of the two decided a refusal is therefore the first question to
    ask of it. *)
Theorem refusal_or_closing d e x st f : MayRefuse d e x st f ->
  Refusal (k_lim d) (k_lv d) x st \/ (e <> EOpen /\ NoRequest x /\ (st = 400 \/ st = 408)).
Proof.
  intros (Sy & _ & _ & _). inversion Sy as [| st0 Rf | | a0 Ne Nr Rb Ia O4 |]; subst.
  - left. exact Rf.
  - right. destruct Ia as [X|[X|X]]; [discriminate X| |]; injection X as <-;
      (split; [exact Ne|]); (split; [exact Nr|]); [left|right]; reflexivity.
Qed.

(** ** HS330: what [Spec.Allowed] asks of the octets in

    Two of its nine ways to refuse say that nothing more can make a
    request ([HFServerRead.Hopeless], [Spec.BadRequestLine]); neither can
    hold of octets that are a prefix of a well-formed request, or that
    hold a whole one, because the rest of the request is exactly what can
    ([HSClose.prefix_not_hopeless], [HSClose.prefix_not_bad_line]). *)
Lemma app_split {A : Type} (x w u rest : list A) : x ++ w = u ++ rest ->
  (exists z, u = x ++ z) \/ (exists z, x = u ++ z).
Proof.
  revert u. induction x as [|a x IH]; intros u E; [left; exists u; reflexivity|].
  destruct u as [|b u]; [right; exists (a :: x); reflexivity|].
  cbn in E. injection E as -> E. destruct (IH u E) as [(z & ->)|(z & ->)]; [left|right]; exists z; reflexivity.
Qed.

Lemma text_req u q cl x w rest : ReqOctets strict u q cl -> x ++ w = u ++ rest ->
  exists y rest', Req strict (x ++ y) q rest' cl.
Proof.
  intros Ro E. destruct (app_split x w u rest E) as [(z & ->)|(z & ->)].
  - pose proof (proj2 Ro ([] : bytes)) as R. cbv beta in R.
    exists (z ++ []), []. rewrite app_assoc. exact R.
  - pose proof (proj2 Ro z) as R. cbv beta in R.
    exists [], z. rewrite app_nil_r. exact R.
Qed.

Lemma text_not_hopeless u q cl x w rest : ReqOctets strict u q cl -> x ++ w = u ++ rest -> ~ Hopeless x.
Proof.
  intros Ro E Hp. destruct (text_req u q cl x w rest Ro E) as (y & rest' & R).
  apply Hp. exists y, q, rest', cl. exact R.
Qed.

Lemma text_not_bad_line u q cl x w rest : ReqOctets strict u q cl -> x ++ w = u ++ rest -> ~ BadRequestLine x.
Proof.
  intros Ro E Bd. destruct (text_req u q cl x w rest Ro E) as (y & rest' & R).
  apply Bd. inversion R as [x0 m t maj minor fs x1 body tr x' forced close Hd]; subst.
  destruct (Head_start strict _ _ _ _ Hd) as (x2 & S0).
  inversion S0 as [x3 x4 rl x5 Sk|x3 c0 x4 rl E0 Rl]; [discriminate Sk|].
  exists y, c0, x2, (m, t, (1, minor)). split; [exact E0|exact Rl].
Qed.

(** The other seven name a status.  Four of them are decided on octets
    that hold a whole request-line: 411 and 417 need the fields, 400 for
    an empty host needs the whole request, 501 needs the method.  The
    411 reads its head at [Spec.lenient], which differs from
    [Spec.lenient_req] in one flag only -- whitespace before a field's
    colon -- and that flag is not consulted in a start-line position
    ([Spec.ws_colon_at]), so the line it read is a line of
    [Spec.lenient_req] as well. *)
Lemma reqline_req c rl : ReqLine lenient c rl -> ReqLine lenient_req c rl.
Proof.
  intros H. destruct H as [m t v Mm Mt Mv|w0 m w1 t w2 v w3 Ll Mw0 Mw1 Mw2 Mw3 Mm Mt Mv].
  - exact (RL_strict lenient_req m t v Mm Mt Mv).
  - exact (RL_lenient lenient_req w0 m w1 t w2 v w3 eq_refl Mw0 Mw1 Mw2 Mw3 Mm Mt Mv).
Qed.

Lemma reqstart_req x rl x1 : ReqStart lenient x rl x1 -> ReqStart lenient_req x rl x1.
Proof.
  intros R. induction R as [x0 x2 rl0 x' Sk E R IH|x0 c x2 rl0 E Rl].
  - exact (RS_skip lenient_req x0 x2 rl0 x' eq_refl E IH).
  - exact (RS_line lenient_req x0 c x2 rl0 E (reqline_req c rl0 Rl)).
Qed.

Lemma length_required_line x : LengthRequired x -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
Proof.
  intros (rl & fs & x' & Hd & _ & _). destruct (Head_start lenient _ _ _ _ Hd) as (x2 & S0).
  destruct rl as ((m & t) & v). exists m, t, v, x2. exact (reqstart_req x (m, t, v) x2 S0).
Qed.

Lemma empty_host_line x : EmptyHost x -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
Proof.
  intros (r & rest & close & Rq & _).
  inversion Rq as [x0 m t maj minor fs x1 body tr x' forced close0 Hd]; subst.
  destruct (Head_start lenient_req _ _ _ _ Hd) as (x2 & S0).
  exists m, t, (1, minor), x2. exact S0.
Qed.

Lemma unimplemented_line x : UnimplementedMethod x -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
Proof.
  intros (c & x1 & m & t & v & E0 & Rl & _ & _).
  exists m, t, v, x1. exact (RS_line lenient_req x c x1 (m, t, v) E0 Rl).
Qed.

Lemma expect_other_line x : ExpectOther x -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
Proof.
  intros (rl & fs & x1 & Hd & _). destruct (Head_start lenient_req _ _ _ _ Hd) as (x2 & S0).
  destruct rl as ((m & t) & v). exists m, t, v, x2. exact S0.
Qed.

(** So on octets that are a prefix of a well-formed request, or hold one,
    every status that [Spec.Allowed] permits and that is neither a limit
    one nor 408 was decided with the request-line in. *)
Theorem refusal_line lim lv u q cl x w rest st : ReqOctets strict u q cl -> x ++ w = u ++ rest ->
  Refusal lim lv x st -> ~ limit st -> st <> 408 ->
  exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
Proof.
  intros Ro E Rf Nl N8.
  pose proof (text_not_hopeless u q cl x w rest Ro E) as NH.
  pose proof (text_not_bad_line u q cl x w rest Ro E) as NB.
  cbn [Allowed] in Rf.
  destruct (proj1 Rf) as [(_ & Hp & _)|[(_ & Lr)|[(_ & Bd)|[(_ & Eh)|[(_ & Um)|[(_ & Ex)|[(E8 & _)|Li]]]]]]].
  - destruct (NH Hp).
  - exact (length_required_line x Lr).
  - destruct (NB Bd).
  - exact (empty_host_line x Eh).
  - exact (unimplemented_line x Um).
  - exact (expect_other_line x Ex).
  - destruct (N8 E8).
  - exfalso. apply Nl. unfold limit. tauto.
Qed.

(** ** HS331: the method such a refusal is framed for

    [HFDuplex.AnswersFor], which [HFLimits.MayRefuse] already carries,
    then settles the framing with no further condition: where the octets
    in hold a request-line, the response is framed for its method. *)
Theorem mayrefuse_line_method d e x st f m t v x1 :
  MayRefuse d e x st f -> ReqStart lenient_req x (m, t, v) x1 -> f = m.
Proof. intros (_ & (A1 & _) & _ & _) S0. exact (A1 m t v x1 S0). Qed.

Theorem open_refusal_method d x st f u q cl w rest :
  ReqOctets strict u q cl -> x ++ w = u ++ rest -> MayRefuse d EOpen x st f ->
  ~ limit st -> st <> 408 -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1 /\ f = m.
Proof.
  intros Ro E My Nl N8.
  destruct (refusal_or_closing d EOpen x st f My) as [Rf|(Ne & _)]; [|destruct (Ne eq_refl)].
  destruct (refusal_line (k_lim d) (k_lv d) u q cl x w rest st Ro E Rf Nl N8) as (m & t & v & x1 & S0).
  exists m, t, v, x1. split; [exact S0|exact (mayrefuse_line_method d EOpen x st f m t v x1 My S0)].
Qed.

(** ** HS332: the same, on the path of the run itself

    The bridge of HS309b, with the client's text as its conclusion: the
    octets the server had in when it logged the entry sit at the start of
    the client's request at that index, so the two are comparable as
    strings. *)
Lemma step_request_text c d k s s' i q st f :
  JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  s_log s' = s_log s ++ [Refused st f] -> length (s_log s) = i ->
  nth_error (c_sent k) i = Some q ->
  exists u0 cl0 w rest, ReqOctets strict u0 q cl0 /\ s_in s ++ w = u0 ++ rest.
Proof.
  intros R H Bg Fn El Li Q.
  destruct (refusal_step_shape d s s' st f H El) as (Mr & Ea & My).
  pose proof (JR_step c d jfresh (k, s) (k, s') R (J_server c d k s s' H Bg Fn)) as R'.
  assert (N : nth_error (s_log s') i = Some (Refused st f)).
  { rewrite El, <- Li, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  destruct (conn_split c d k s' i (Refused st f) R' N) as (u & y1 & Eall & Tx & Sq & _).
  destruct (conn_ends c d k s R) as (R1 & R2 & (b & Bo) & _).
  pose proof (server_log d s R2) as Qs. rewrite Mr in Qs.
  assert (Efi : firstn i (s_log s') = s_log s).
  { rewrite El, <- Li, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  rewrite Efi, Ea in Sq.
  pose proof (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ Sq Qs eq_refl) as Ey.
  rewrite Ea, Ey in Eall.
  destruct (texts_nth (c_sent k) (c_out k ++ c_left k) i q (client_texts c k R1) Q) as (u0 & ui & rest & cl & Ev & T0 & Ui).
  assert (Ex : u ++ (s_in s ++ (b ++ c_left k)) = u0 ++ (ui ++ rest)).
  { rewrite <- Ev, Bo, Eall, <- !app_assoc. reflexivity. }
  pose proof (texts_unique _ _ _ _ _ Tx T0 Ex) as <-. apply app_inv_head in Ex.
  exists ui, cl, (b ++ c_left k), rest. split; [exact Ui|exact Ex].
Qed.

(** The two guards that [HFLimits.RefusalEntry] and §8 leave open, as a
    condition on a step: a refusal that is neither a limit status nor a
    408 is decided with the read side open and with octets in.  Where the
    status is a limit, [HFLimits.LimitsOk] gives both
    ([HFLimits.basis_fixed]), so the condition asks nothing new there. *)
Definition SeenRefusalStep (c : scfg) (s s' : sconn) : Prop :=
  forall st f, s_log s' = s_log s ++ [Refused st f] ->
    limit st \/ st = 408 \/ (s_end s = EOpen /\ blank (s_in s) = false).

Lemma seen_of_quiet c s s' : s_log s' = s_log s -> SeenRefusalStep c s s'.
Proof.
  intros E st f E'. rewrite E in E'. apply (f_equal (@length _)) in E'.
  rewrite length_app in E'. cbn in E'. lia.
Qed.

(** HS332: with that condition, every refusal in the log that is not a
    408 is framed for the method of the request at its index -- the
    premise of HS310c weakens from "every refusal has a limit status" to
    "no refusal is a 408". *)
Theorem path_refusal_method c d k s ss i st f q : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss ->
  nth_error (s_log s) i = Some (Refused st f) -> st <> 408 ->
  nth_error (c_sent k) i = Some q -> f = req_method q.
Proof.
  intros Lo G N N8 Q.
  assert (PD : JPathD c d (k, s) ss).
  { apply (proj1 (jpathg_jpathd c d (k, s) ss)).
    exact (jpathg_both_left NoDriftStep RefusalStep SeenRefusalStep c d (k, s) ss G). }
  destruct (Nat.eq_dec st 413) as [->|N13]; [exact (path_limit_method c d k s ss i 413 f q Lo PD N ltac:(left; reflexivity) Q)|].
  destruct (Nat.eq_dec st 414) as [->|N14]; [exact (path_limit_method c d k s ss i 414 f q Lo PD N ltac:(right; left; reflexivity) Q)|].
  destruct (Nat.eq_dec st 431) as [->|N31]; [exact (path_limit_method c d k s ss i 431 f q Lo PD N ltac:(right; right; reflexivity) Q)|].
  assert (Nl : ~ limit st) by (intros [X|[X|X]]; [exact (N13 X)|exact (N14 X)|exact (N31 X)]).
  destruct (jpathg_refused_step NoDriftStep (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss i st f G N)
    as (kt & t & t' & R & S1 & B1 & F1 & (Rs1 & Sn1) & El & Li & (w & Ew)).
  cbn [fst snd] in Ew.
  destruct (Sn1 st f El) as [Li1|[E8|(Eo & Bk)]]; [destruct (Nl Li1)|destruct (N8 E8)|].
  destruct (step_request_exists c d kt t t' i st f R S1 B1 F1 El Li Bk) as (q0 & Q0).
  assert (Q1 : nth_error (c_sent kt) i = Some q).
  { rewrite Ew, nth_error_app1 in Q by (apply nth_error_Some; rewrite Q0; discriminate). exact Q. }
  destruct (step_request_text c d kt t t' i q st f R S1 B1 F1 El Li Q1) as (u0 & cl0 & w0 & rest0 & Ui & Ex).
  destruct (refusal_step_shape d t t' st f S1 El) as (Mr & Ea & My).
  rewrite Eo in My.
  destruct (open_refusal_method d (s_in t) st f u0 q cl0 w0 rest0 Ui Ex My Nl N8) as (m & tt0 & v0 & x1 & S0 & Ef).
  destruct (step_request_start c d kt t t' i q st f R S1 B1 F1 El Li Q1) as (y & tt1 & v1 & x2 & Sq1).
  rewrite Ef. exact (eq_sym (reqstart_one _ _ _ _ _ _ _ _ _ _ Sq1 (reqstart_more _ _ _ _ y S0))).
Qed.

(** HS332, as the two statements of HS310c with the weaker premise. *)
Theorem path_head_known_seen c d k s ss : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> st <> 408) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  HeadKnown k s.
Proof.
  intros Lo G N8 Id i a m q N Fa Q Hq.
  destruct a as [q0|st f|m0]; cbn [framed] in Fa; [discriminate Fa| |].
  - injection Fa as Ef. subst m. rewrite <- Hq.
    exact (path_refusal_method c d k s ss i st f q Lo G N (N8 i st f N) Q).
  - injection Fa as Ef. subst m. destruct (Id i m0 q N Q Hq).
Qed.

Theorem path_strict_seen c d k s ss : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> st <> 408) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s).
Proof.
  intros Lo G N8 Id. pose proof (path_head_known_seen c d k s ss Lo G N8 Id) as Hk.
  assert (PD : JPathD c d (k, s) ss).
  { apply (proj1 (jpathg_jpathd c d (k, s) ss)).
    exact (jpathg_both_left NoDriftStep RefusalStep SeenRefusalStep c d (k, s) ss G). }
  pose proof (jpathd_jrund c d (k, s) ss PD) as RD.
  pose proof (conn_framings c d k s (jrund_jrun _ _ _ _ RD) Hk) as Fr.
  split; [exact Fr|]. split; [exact (strict_attrib_nodrift c d k s RD Fr)|].
  intros Lv. exact (sim_attrib_nodrift c d k s RD Fr Lv).
Qed.

(** ** HS333: on the widest domain the close is not kept

    [HSClose.CloseKept] fails on [DomFree], and on [DomFree] with a
    [Should] server ([dom_free_should_not_strict] below).  On the run of
    HS328 the server wrote one group, a 408 that says "close", and the
    client filed a 200 at that index -- it read the response inside the
    408's body.  The policy does not help: that run carries it (its log
    holds no [HFSeq.Refused] entry at all).

    The witness drifts, so this says nothing about [DomKeep] or
    [DomShould]: there the property is open (HS-F152). *)
Theorem close_not_kept : exists c d k s ss,
  DomFree c d (k, s) ss /\ ~ CloseKept k s /\ ~ StrictAttrib k s.
Proof.
  destruct head_known_rfc as (c & d & k & s & ss & Pth & Rfc & _ & J & Hk & Fr & Bd & Lv & Ne & Nr
    & Rr & St & Nsd & NSt & NSA & NRA & Nob).
  exists c, d, k, s, ss. split.
  { split; [exact (proj1 Rfc)|].
    apply jpathg_add_close; [exact (proj2 (jpathg_jpath c d (k, s) ss) Pth)|].
    cbn [snd]. intros i f. exact (Nr i 408 f). }
  split; [|exact NSt].
  intros Ck. pose proof (Ck 0 [r408b] smug_r Nsd Rr ltac:(vm_compute; reflexivity)) as Cs.
  vm_compute in Cs. discriminate Cs.
Qed.

(** ** HS334 and HS335: where the bridge sits

    It is implied by the exact form of attribution -- a client whose
    every filed response is the one group the server wrote at that index
    keeps the close trivially -- so it cannot be had from the
    attribution theorems without circularity.  What it needs instead is
    agreement between the two sides' readings of the same header.  That
    is HS's own work, not a question for HF: [Response.RHead] does not
    mention the request method at all, and the pattern for such a proof
    is already in [Response.v] ([Response.RHead_mono],
    [Response.rhead_exec_complete] on one input, [SpRun.field_values_sim]).
    It is HS346 to HS349 (HS-F154).

    [HSClose.CloseKept] as it stands also asks for more than the chain
    needs: it carries the close of a group's last response to every
    record the client filed at that index, interim ones included.  The
    statement to aim for is about the final response (HS-F152). *)
Definition GotDecided (k : cconn) (s : sconn) : Prop :=
  forall i r, In (i, r) (c_got k) -> nth_error (s_said s) i = Some [r].

Theorem got_decided_close_kept k s : GotDecided k s -> CloseKept k s.
Proof.
  intros Gd i ws r N I0 Cl. rewrite (Gd i r I0) in N. injection N as <-. cbn [last] in Cl. exact Cl.
Qed.

(** ** HS337 to HS340: what exempting one record does and does not do

    The attribution results take [HFMulti.Framings] as a premise, and
    [HSRefuse.HeadKnown] is what gives it on a run
    ([HSRefuse.conn_framings]).  Both are stated index by index, so the
    relaxation asked for -- exempt one index -- is immediate to state. *)
Definition HeadKnownBut (n : nat) (k : cconn) (s : sconn) : Prop :=
  forall i a m q, i <> n -> nth_error (s_log s) i = Some a -> framed a = Some m ->
    nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> m = s_HEAD.

Theorem head_known_but_head n k s : HeadKnownBut n k s ->
  (forall q, nth_error (c_sent k) n = Some q -> req_method q <> s_HEAD) -> HeadKnown k s.
Proof.
  intros Hb Nh i a m q N Fa Q Hq.
  destruct (Nat.eq_dec i n) as [->|Ne]; [destruct (Nh q Q Hq)|exact (Hb i a m q Ne N Fa Q Hq)].
Qed.

Corollary head_known_but_none n k s : HeadKnownBut n k s -> nth_error (c_sent k) n = None -> HeadKnown k s.
Proof.
  intros Hb En. apply (head_known_but_head n k s Hb). intros q Q. rewrite En in Q. discriminate Q.
Qed.

Theorem head_known_but_equiv n k s q : nth_error (c_sent k) n = Some q -> req_method q <> s_HEAD ->
  (HeadKnownBut n k s <-> HeadKnown k s).
Proof.
  intros Q Nh. split; [intros Hb|intros Hk i a m q0 _ N Fa Q0 Hq; exact (Hk i a m q0 N Fa Q0 Hq)].
  apply (head_known_but_head n k s Hb). intros q0 Q0. rewrite Q in Q0. injection Q0 as <-. exact Nh.
Qed.

(** So the runs the relaxation adds are exactly those with a HEAD at the
    exempt index: [but_not_enough] shows the relaxation is real there,
    and that is the witness family.  What does not follow is a verdict:
    the existing induction takes [HFMulti.Framings] whole, so it cannot
    be applied to those runs as it stands.  Whether [HeadKnownBut]
    together with a condition at the exempt index gives attribution is
    open, and the way to it is the induction of [HSIdle] with the
    invariant adjusted (HS356 to HS358, HS-F156). *)
Theorem but_not_enough : exists c d k s ss,
  DomShould c d (k, s) ss /\ HeadKnownBut 0 k s /\ ~ HeadKnown k s /\ obeys (c_lv c) Should.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_path m Am) as G.
  pose proof (jpathg_jrun NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late
                (dk3, ref_s2 m) [ref_s2 m; sfresh] G) as J.
  exists cl_should, origin_late, dk3, (ref_s2 m), [ref_s2 m; sfresh].
  split; [split; [split; [cbn [k_lim origin_late]; exact no_limits_ok|exact G]|exact I]|].
  split.
  { intros i a m0 q Ne N. destruct i as [|i]; [destruct (Ne eq_refl)|].
    cbn [s_log ref_s2 nth_error] in N. destruct i; discriminate N. }
  split; [|exact I].
  destruct (idle_head_breaks cl_should origin_late dk3 (ref_s2 m) 0 m head_q J eq_refl eq_refl
              ltac:(vm_compute; reflexivity)) as (NH & _ & _).
  exact NH.
Qed.

(** ** HS343: the level does not make up for a client that drifts

    The verdict of HS328 holds at a server that follows the SHOULD of
    §9.6: the run of [HSLimit.lax_cross_path] is at
    [HSRefuse.origin_late], whose level is [Should].  So the level does
    not make up for a client that drifts -- it forces the close to be
    declared (HS315), and the declaration alone does not reach that
    client's filing (HS333).

    What this does not answer: whether the level makes a difference once
    the client does not drift, that is between [DomKeep] and
    [DomShould].  That is open (HS-F153). *)
Theorem dom_free_should_not_strict : exists c d k s ss,
  DomFree c d (k, s) ss /\ obeys (k_lv d) Should /\ ~ obeys (c_lv c) Should /\
  ~ StrictAttrib k s /\ ~ CloseKept k s.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (lax_cross_path m Am) as Pth.
  assert (G : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km5, sm4 m)
                [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply jpathg_add_close;
      [exact (proj2 (jpathg_jpath cl_lax origin_late (km5, sm4 m) _) Pth)|].
    cbn [snd]. intros i f. destruct i as [|i]; [cbn; discriminate|destruct i; cbn; discriminate]. }
  assert (Ns : forall r, RespDecided (sm4 m) 0 r -> rsp_status r = 408).
  { intros r (ws & N & I0). cbn [nth_error s_said sm4] in N. injection N as <-.
    cbn [In] in I0. destruct I0 as [<-|[]]. reflexivity. }
  assert (Rr : RespRead km5 0 smug_r) by (cbn [RespRead c_got km5 In]; tauto).
  exists cl_lax, origin_late, km5, (sm4 m), [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
  split; [split; [cbn [k_lim origin_late]; exact no_limits_ok|exact G]|].
  split; [exact I|]. split; [exact lax_adrift|].
  split.
  { intros Sa. destruct (Sa 0 smug_r Rr) as (q & r & _ & D & St).
    pose proof (Ns r D) as E8. destruct St as (_ & E2 & _). rewrite E8 in E2. vm_compute in E2. discriminate E2. }
  intros Ck. pose proof (Ck 0 [r408b] smug_r eq_refl Rr ltac:(vm_compute; reflexivity)) as Cs.
  vm_compute in Cs. discriminate Cs.
Qed.

(** ** HS344: the same hole, in SD-II's response instance

    [SOResp.InstAttribRV] is the response-side instance SD-II carries.
    It uses [HFMulti.Framings] as well, and fails on the same state
    ([SOResp.lax_not_rv]); on that same server state, a client that read
    the 408 whole satisfies it ([SOResp.idle408_rv]), so what fails is
    the client's reading, not the server's record.

    The two domains are not the same, though: [SOResp.inst_attrib_rv]
    also asks for a labelled run and for [HFClientConn.reads].  That
    [SOResp.InstAttribRV] must fail wherever HS cannot establish
    [HFMulti.Framings], and that a weaker condition in HS would carry
    over to SD-II unchanged, are both unproved (HS-F155). *)
Theorem sd_rv_same_hole : exists m,
  ~ InstAttribRV km5 (sm4 m) l_lax /\ InstAttribRV k408 (sm4 m) l408 /\ InstAttribV km5 (sm4 m) l_lax.
Proof.
  destruct idle408_rv as (m & Rv & Iv & Nrv).
  exists m. split; [exact Nrv|split; [exact Rv|exact Iv]].
Qed.

(** ** HS341: the domain with a client that does not drift

    With the two guards of HS332 added to the server's steps, what is
    left is two kinds of entry: a 408 refusal, and the connection's own
    record where a HEAD sits at its index.  This is a statement about
    [DomKeepSeen], not about [DomKeep]: the latter has a third kind of
    its own, the refusals that do not satisfy the guards, and whether
    the guards follow from it is open (HS-F151, HS359, HS360). *)
Definition DomKeepSeen (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  LimitsOk (k_lim d) /\
  JPathG NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep) c d b ss.

Lemma jpathg_add_seen P Q c d b ss : JPathG P Q c d b ss ->
  (forall i st f, nth_error (s_log (snd b)) i <> Some (Refused st f)) ->
  JPathG P (BothStep Q SeenRefusalStep) c d b ss.
Proof.
  intros G. induction G as [|k k' s ss0 G IH H Bg Fn Hp|k s s' ss0 G IH H Bg Fn Hq]; cbn [snd]; intros Nr.
  - apply JG_here.
  - exact (JG_client P (BothStep Q SeenRefusalStep) c d k k' s ss0 (IH Nr) H Bg Fn Hp).
  - assert (Nr0 : forall i st f, nth_error (s_log s) i <> Some (Refused st f)).
    { intros i st f N. apply (Nr i st f).
      destruct (HFLimits.sstep_log d s s' H) as [E|(a & E)]; rewrite E; [exact N|].
      rewrite nth_error_app1 by exact (nth_some_lt _ _ _ N). exact N. }
    refine (JG_server P (BothStep Q SeenRefusalStep) c d k s s' ss0 (IH Nr0) H Bg Fn (conj Hq _)).
    intros st f E. exfalso. apply (Nr (length (s_log s)) st f).
    rewrite E, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Theorem dom_keep_seen_keep c d b ss : DomKeepSeen c d b ss -> DomKeep c d b ss.
Proof.
  intros (Lo & G). split; [exact Lo|].
  refine (jpathg_weaken NoDriftStep NoDriftStep
            (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep)
            (BothStep RefusalStep CloseOn408) c d b ss _ _ G);
    [intros c0 k k' Hp; exact Hp|intros d0 s s' (Hq & _); exact Hq].
Qed.

Theorem dom_keep_seen_nonvacuous : exists c d k s ss,
  DomKeepSeen c d (k, s) ss /\ obeys (k_lv d) Should /\ obeys (c_lv c) Should /\ ~ HeadKnown k s.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_path m Am) as G.
  assert (Nr : forall i st f, nth_error (s_log (snd (dk3, ref_s2 m))) i <> Some (Refused st f)).
  { cbn [snd s_log ref_s2]. intros i st f. destruct i as [|i]; [cbn; discriminate|destruct i; cbn; discriminate]. }
  pose proof (jpathg_add_seen NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late
                (dk3, ref_s2 m) [ref_s2 m; sfresh] G Nr) as G2.
  pose proof (jpathg_jrun NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep)
                cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh] G2) as J.
  exists cl_should, origin_late, dk3, (ref_s2 m), [ref_s2 m; sfresh].
  split; [split; [cbn [k_lim origin_late]; exact no_limits_ok|exact G2]|].
  split; [exact I|]. split; [exact I|].
  destruct (idle_head_breaks cl_should origin_late dk3 (ref_s2 m) 0 m head_q J eq_refl eq_refl
              ltac:(vm_compute; reflexivity)) as (NH & _ & _).
  exact NH.
Qed.

Theorem dom_keep_seen_strict c d k s ss : DomKeepSeen c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> st <> 408) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s).
Proof.
  intros (Lo & G) N8 Id. apply (path_strict_seen c d k s ss Lo); [|exact N8|exact Id].
  refine (jpathg_weaken NoDriftStep NoDriftStep
            (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep)
            (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss _ _ G);
    [intros c0 k0 k' Hp; exact Hp|intros d0 s0 s0' ((Hr & _) & Hs); exact (conj Hr Hs)].
Qed.

(** ** HS342: what the policy closes once the bridge is given

    The chain of HS-IV-O, assembled: at a [Should] server the group that
    answers the refusal says "close" ([HSClose.refusal_answer_closes]);
    with the bridge ([HSClose.CloseKept]) the client's own filed response
    says it too, and then it files nothing more.  The bridge is the only
    premise here that this development has not proved (HS333). *)
Theorem close408_stops_filing c d k s s' st f ws r : SRun d sfresh s -> obeys (k_lv d) Should ->
  SStep d s s' -> nth_error (s_log s) (s_done s) = Some (Refused st f) ->
  s_due s = true -> S (s_done s) = length (s_log s) -> s_said s' = s_said s ++ [ws] ->
  KRun c cfresh k -> CloseKept k s' -> In (length (s_said s), r) (c_got k) ->
  ~ reads k /\ (forall k', KStep c k k' -> c_got k' = c_got k).
Proof.
  intros Run Ob H Na Du La Es R Ck I0.
  destruct (refusal_answer_closes d s s' st f ws Run Ob H Na Du La Es) as (Cl & _ & _).
  assert (N : nth_error (s_said s') (length (s_said s)) = Some ws).
  { rewrite Es, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  pose proof (Ck (length (s_said s)) ws r N I0 Cl) as Cr.
  pose proof (close_stops_client c k (length (s_said s)) r R I0 Cr) as Nr.
  split; [exact Nr|intros k' Hk; exact (stopped_files_nothing c k k' Nr Hk)].
Qed.
