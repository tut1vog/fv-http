(** * PC01, PC02, PC06 on the nginx chain: the profile side

    The profile against which the nginx implementation is checked is the
    joint system of [ChainTrace]: hop 1 read by nginx's closing reader
    [ngx_close_mr lim early] (the nginx profile, P_nginx), hop 2 read by
    the back end's reader [mr2] (P_backend), and the client.  nginx does
    not refine an RFC profile ([ProfileRefine]: it is an implementation
    deviation; [ImplRI] gives response-side witnesses), so P_nginx is
    nginx's own reader, not an RFC [Profile] record.

    [JStep] carries no events.  This file labels it with the observations
    the security properties read ([obs]): every client write and abort,
    every delivery on either hop, every nginx read with what it
    committed and whether it closed, nginx's close, every back-end read
    with what it committed and whether it closed, the back end's close.
    Nothing of the model is hidden.

    - [JStepL]: the labelled joint step; [jstepl_jstep] and
      [jstep_jstepl]: it has exactly the transitions of [JStep]
      ([jstepl_iff]), so [jhreach_jreach]: every labelled history ends in
      a [JReach] state, and every [ChainTrace] theorem applies.
    - [FrozenAfterClose]: a property of the order of events, which a
      reachable-state invariant does not state: once nginx has closed the
      client connection, no later event is an nginx read.
      [model_frozen]: every finite observed trace of the profile has it.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent PCCore.
Import ListNotations.

Inductive obs :=
| OWrite (w : qwrite)
| OAbort (w : qwrite) (k : nat)
| ODlv1 (d : nat)
| OFwd (q : request) (c : bool)      (* nginx commits q, writes its forward on hop 2, closes iff c *)
| OStop (q : request)                (* nginx commits q, forwards nothing, closes *)
| OMid1 (c : bool)                   (* nginx reads, commits nothing; closed after iff c *)
| OClose1
| ODlv2 (d : nat)
| ORead2 (got : list request) (c : bool)
| OClose2.

Definition closes1 (o : obs) : bool :=
  match o with OFwd _ c => c | OStop _ => true | OMid1 c => c | OClose1 => true | _ => false end.

Definition reads1 (o : obs) : bool :=
  match o with OFwd _ _ | OStop _ | OMid1 _ => true | _ => false end.

Definition FrozenAfterClose (t : list obs) : Prop :=
  forall i j o o', i < j -> nth_error t i = Some o -> nth_error t j = Some o' -> closes1 o = true -> reads1 o' = false.

Section Chain.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation Step1 := (CompTrace.Step byte qwrite request qw_bytes qw_ok (mr1 lim early)).
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok mr2).
  Abbreviation JStepM := (JStep lim early hostv buffering part mr2).
  Abbreviation JReachM := (JReach lim early hostv buffering part mr2).

  Inductive JStepL : jst -> obs -> jst -> Prop :=
  | JLWrite s1 s1' s2 w : Step1 s1 (EWrite qwrite w) s1' -> JStepL (J s1 s2) (OWrite w) (J s1' s2)
  | JLAbort s1 s1' s2 w k : Step1 s1 (EAbort qwrite w k) s1' -> JStepL (J s1 s2) (OAbort w k) (J s1' s2)
  | JLDlv1 s1 s1' s2 d : Step1 s1 (EDeliver qwrite d) s1' -> JStepL (J s1 s2) (ODlv1 d) (J s1' s2)
  | JLFwd s1 s1' s2 s2' q : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q] ->
      ok_of hostv q = true -> Step2 s2 (EWrite qwrite (fwd_of hostv buffering part q)) s2' ->
      JStepL (J s1 s2) (OFwd q (s_bclosed _ _ _ s1')) (J s1' s2')
  | JLStop s1 s1' s1'' s2 q : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q] ->
      ok_of hostv q = false -> Step1 s1' (EBClose qwrite) s1'' -> JStepL (J s1 s2) (OStop q) (J s1'' s2)
  | JLMid s1 s1' s2 : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ->
      JStepL (J s1 s2) (OMid1 (s_bclosed _ _ _ s1')) (J s1' s2)
  | JLClose1 s1 s1' s2 : Step1 s1 (EBClose qwrite) s1' -> JStepL (J s1 s2) OClose1 (J s1' s2)
  | JLDlv2 s1 s2 s2' d : Step2 s2 (EDeliver qwrite d) s2' -> JStepL (J s1 s2) (ODlv2 d) (J s1 s2')
  | JLRead2 s1 s2 s2' : Step2 s2 (ERead qwrite) s2' ->
      JStepL (J s1 s2) (ORead2 (s_got _ _ _ s2') (s_bclosed _ _ _ s2')) (J s1 s2')
  | JLClose2 s1 s2 s2' : Step2 s2 (EBClose qwrite) s2' -> JStepL (J s1 s2) OClose2 (J s1 s2').

  Definition JInit (S : jst) : Prop := S = jinit.

  Theorem jstepl_jstep S o S' : JStepL S o S' -> JStepM S S'.
  Proof.
    destruct 1.
    - apply JFront with (e := EWrite qwrite w); [exact I|assumption].
    - apply JFront with (e := EAbort qwrite w k); [exact I|assumption].
    - apply JFront with (e := EDeliver qwrite d); [exact I|assumption].
    - eapply JFwd; eassumption.
    - eapply JStop; eassumption.
    - eapply JMidRead; eassumption.
    - eapply JMidClose; eassumption.
    - apply JBack with (e := EDeliver qwrite d); [exact I|assumption].
    - apply JBack with (e := ERead qwrite); [exact I|assumption].
    - apply JBack with (e := EBClose qwrite); [exact I|assumption].
  Qed.

  Theorem jstep_jstepl S S' : JStepM S S' -> exists o, JStepL S o S'.
  Proof.
    destruct 1 as [s1 s1' s2 e Fe St|s1 s1' s2 s2' q St Eg Ok St2|s1 s1' s1'' s2 q St Eg Ok St2
                  |s1 s1' s2 St Eg|s1 s1' s2 St|s1 s2 s2' e Be St].
    - destruct e as [w|w k|d| |]; cbn in Fe; try contradiction; eexists.
      + apply JLWrite. exact St.
      + apply JLAbort. exact St.
      + apply JLDlv1. exact St.
    - eexists. eapply JLFwd; eassumption.
    - eexists. eapply JLStop; eassumption.
    - eexists. eapply JLMid; eassumption.
    - eexists. eapply JLClose1. exact St.
    - destruct e as [w|w k|d| |]; cbn in Be; try contradiction; eexists.
      + apply JLDlv2. exact St.
      + apply JLRead2. exact St.
      + apply JLClose2. exact St.
  Qed.

  Theorem jstepl_iff S S' : JStepM S S' <-> exists o, JStepL S o S'.
  Proof. split; [apply jstep_jstepl|intros (o & H); exact (jstepl_jstep S o S' H)]. Qed.

  Theorem jhreach_jreach h S : HReach jst obs JInit JStepL h S -> JReachM S.
  Proof.
    induction 1 as [S I0|h S o S' _ IH St]; [unfold JInit in I0; subst; apply JRInit|].
    exact (JRStep _ _ _ _ _ _ _ _ IH (jstepl_jstep _ _ _ St)).
  Qed.

  (** ** The order of events *)
  Lemma reads1_open S o S' : JStepL S o S' -> reads1 o = true -> s_bclosed _ _ _ (j1 S) = false.
  Proof. destruct 1; cbn; intros E; try discriminate E; inversion H; subst; assumption. Qed.

  Lemma closes1_closed S o S' : JStepL S o S' -> closes1 o = true -> s_bclosed _ _ _ (j1 S') = true.
  Proof.
    destruct 1; cbn; intros E; try discriminate E; try exact E.
    - inversion H2; subst; reflexivity.
    - inversion H; subst; reflexivity.
  Qed.

  Lemma closed_stays S o S' : JStepL S o S' -> s_bclosed _ _ _ (j1 S) = true -> s_bclosed _ _ _ (j1 S') = true.
  Proof.
    destruct 1; cbn; intros C; try exact C;
      repeat match goal with H : CompTrace.Step _ _ _ _ _ _ _ _ _ |- _ => apply step_bclosed in H; [|assumption] end; assumption.
  Qed.

  Lemma frozen_hist h S : HReach jst obs JInit JStepL h S ->
    FrozenAfterClose (evs h) /\ ((exists o, In o (evs h) /\ closes1 o = true) -> s_bclosed _ _ _ (j1 S) = true).
  Proof.
    induction 1 as [S I0|h S o S' _ (IHf & IHc) St].
    - split; [intros i j o o' _ E; destruct i; discriminate E|intros (o & [] & _)].
    - rewrite evs_app. cbn. split.
      + intros i j o1 o2 Lij Ei Ej C1.
        destruct (Nat.lt_ge_cases j (length (evs h))) as [Lj|Lj].
        * rewrite nth_error_app1 in Ei by lia. rewrite nth_error_app1 in Ej by lia. exact (IHf i j o1 o2 Lij Ei Ej C1).
        * rewrite nth_error_app2 in Ej by lia.
          destruct (j - length (evs h)) as [|n] eqn:Ejl; [|destruct n; discriminate Ej]. cbn in Ej. injection Ej as <-.
          rewrite nth_error_app1 in Ei by lia.
          destruct (reads1 o) eqn:R; [|reflexivity]. exfalso.
          assert (Cl : s_bclosed _ _ _ (j1 S) = true) by (apply IHc; exists o1; split; [eapply nth_error_In; exact Ei|exact C1]).
          rewrite (reads1_open S o S' St R) in Cl. discriminate Cl.
      + intros (o1 & Hi & C1). apply in_app_or in Hi as [Hi|[Eo|[]]].
        * exact (closed_stays S o S' St (IHc (ex_intro _ o1 (conj Hi C1)))).
        * subst o. exact (closes1_closed S o1 S' St C1).
  Qed.

  Theorem model_frozen t : FinTrace jst obs obs JInit JStepL (@Some obs) t -> FrozenAfterClose t.
  Proof. intros (h & S & H & <-). rewrite proj_some. exact (proj1 (frozen_hist h S H)). Qed.
End Chain.
