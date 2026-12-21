(** * PES-III-A (PES41-PES50): a stateful writer, and the two-sided
    single-connection execution

    PES18 ([PESWriter.pes18]) describes the front end by one relation [F]
    from inputs to writes, and its execution premise [ExecFB F B ins s t]
    only asks that the writes of the execution be related to some input
    list: the inputs are chosen after the fact ([PESWriter.exec_inputs]).
    This file gives the writer a state, as a P3 object on supplied inputs
    ([P3Core.SP], [P3Core.SRun]), runs it together with a stateful reader
    ([PESState]) on one connection, and records the writer's state, its
    inputs and its outputs in the execution itself.

    - PES41 (audit) [WRel], [pes41_bound], [pes41_sound], [pes41_gap]:
      the stateless shadow of a writer is the union over its reachable
      states of its input-output relation.  It has the same language
      bound ([WSContract W Lw <-> WContract (WRel W) Lw]) and every run
      of the writer is a run of the shadow, but not conversely: [ws2]
      writes [w_ok] and then [w_short], and its shadow accepts the write
      record [w_short; w_short], which no run produces.  PES18's
      attribution through [Forall2 F ins] is therefore only "some
      reachable state could have written this".
    - PES42 [WRun], [srun_wrun], [sobs_wrun], [wrun_nth]: the writer's
      runs, with their last state; the [n]-th output comes from the state
      reached on the first [n] inputs.
    - PES43 [WSContract], [WOut], [wscontract_iff]: the writer contract on
      reachable states (an inductive invariant [J]); it holds exactly when
      every write a reachable state can emit is [oeq] to one of [Lw].
    - PES44 [JSt], [Hist], [WHist], [pes44], [pes44_wire]: the joint
      state is the trace state, the writer state, the reader state, the
      writer's inputs and outputs.  On every execution the writer state
      is the end of a run from an initial state on the recorded inputs
      with the recorded outputs, the sent writes ([s_fwd]) are those
      outputs (all of them, or all but an aborted last one), and the wire
      is a prefix of their bytes.
    - PES45 [pes45], [pes45_joint]: the local writer contract bounds every
      run and every execution: all outputs and all sent writes are in
      [Sat Lw].
    - PES46 [pes46]: [CompatB b (WOut W)] is the writer side of
      compatibility; it holds exactly when some writer contract [Lw] with
      [CompatB b Lw] exists.
    - PES47 [JStep], [JExec], [pes47], [pes47_sat]: the two-sided
      execution.  A write or an abort is one writer transition; a
      delivery, a read or a back-end close is a step of [PESState.SStep].
      The hop language is not assumed.  Every two-sided execution projects
      to an [SExec] of the reader with the writer's language.
    - PES48 [Attr], [pes48_wout], [pes48], [pes48_instance]: under the
      writer contract, the reader contract and compatibility, every
      two-sided execution is SD safe ([SDSafeSt]) and every committed
      message is the view of the writer output with the same index,
      emitted on the recorded input with the same index from the writer
      state the actual run reached before it.
    - PES49 [wscontract_of_rel], [pes49_lift], [pes49_fb], [pes49_of_fb],
      [pes49_18], [pes49_28]: the stateless special cases.  For
      [of_rel F] the writer contract is [WContract F]; two-sided
      executions with [of_rel F] and [of_parser I] are the [ExecFB F I]
      executions (both directions, the inputs of an aborted write
      dropped); PES18 and PES28 follow from PES48.

    Boundaries: the writer emits exactly one write per input and every
    output is written (or aborted): it cannot stay silent, split an
    output, or refuse; the writer's inputs are an arbitrary type, not tied
    to a client hop (PES-O9); one connection; the conclusion is safety
    only.  Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState.
Import ListNotations.

Local Abbreviation St := (st byte qwrite V).
Local Abbreviation ERd := (ERead qwrite).

Lemma firstn_len_app {A} (l l' : list A) : firstn (length l) (l ++ l') = l.
Proof. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all. Qed.

(** ** PES42: the writer as a P3 object

    A writer is a P3 object on supplied inputs ([P3Core.SRun]): on each
    input it takes one transition and emits one write.  [WRun] is the same
    run with its last state, in snoc form, so that the state before the
    [n]-th output can be named. *)
Section Writer.
  Context {X : Type}.
  Variable W : @SP X qwrite.

  Inductive WRun : sp_st W -> list X -> list qwrite -> sp_st W -> Prop :=
  | WR0 s : WRun s [] [] s
  | WRS s xs os s1 x o s2 : WRun s xs os s1 -> sp_step W s1 x o s2 -> WRun s (xs ++ [x]) (os ++ [o]) s2.

  Lemma wrun_len s xs os s' : WRun s xs os s' -> length xs = length os.
  Proof. induction 1 as [|s xs os s1 x o s2 _ IH _]; [reflexivity|rewrite !length_app, IH; reflexivity]. Qed.

  Lemma wrun_cons s x o s1 xs os s2 : sp_step W s x o s1 -> WRun s1 xs os s2 -> WRun s (x :: xs) (o :: os) s2.
  Proof.
    intros St R. induction R as [s1|s1 xs os s3 y p s4 R IH St'].
    - exact (WRS s [] [] s x o s1 (WR0 s) St).
    - rewrite !app_comm_cons. exact (WRS _ _ _ _ _ _ _ (IH St) St').
  Qed.

  Lemma wrun_srun_app s xs os s1 : WRun s xs os s1 -> forall ys ps, P3Core.SRun W s1 ys ps -> P3Core.SRun W s (xs ++ ys) (os ++ ps).
  Proof.
    induction 1 as [s|s xs os s1 x o s2 R IH St]; intros ys ps R'; [exact R'|].
    rewrite <- !app_assoc. apply IH. exact (SCons W s1 x o s2 ys ps St R').
  Qed.

  Theorem srun_wrun s xs os : P3Core.SRun W s xs os <-> exists s', WRun s xs os s'.
  Proof.
    split.
    - induction 1 as [s|s x o s1 xs os St _ (s2 & R)]; [exists s; constructor|].
      exists s2. exact (wrun_cons s x o s1 xs os s2 St R).
    - intros (s' & R). rewrite <- (app_nil_r xs), <- (app_nil_r os). exact (wrun_srun_app s xs os s' R [] [] (SNil W s')).
  Qed.

  Corollary sobs_wrun xs os : SObs W xs os <-> exists s0 s, sp_init W s0 /\ WRun s0 xs os s.
  Proof.
    split.
    - intros (s0 & I & R). destruct (proj1 (srun_wrun s0 xs os) R) as (s & R'). exists s0, s. auto.
    - intros (s0 & s & I & R). exists s0. split; [exact I|]. apply srun_wrun. exists s. exact R.
  Qed.

  (** The states a writer can be in. *)
  Definition WReach : sp_st W -> Prop := INVCore.Reach (sp_st W) (X * qwrite) (sp_init W) (P3Core.Step W).

  Lemma wrun_reach s0 xs os s : WRun s0 xs os s -> sp_init W s0 -> WReach s.
  Proof.
    induction 1 as [s|s xs os s1 x o s2 _ IH St]; intros I; [exact (RInit _ _ _ _ s I)|].
    exact (RNext _ _ _ _ s1 (x, o) s2 (IH I) St).
  Qed.

  Theorem wreach_iff s : WReach s <-> exists s0 xs os, sp_init W s0 /\ WRun s0 xs os s.
  Proof.
    split.
    - induction 1 as [s I|s [x o] s' _ (s0 & xs & os & I & R) St]; [exists s, [], []; split; [exact I|constructor]|].
      exists s0, (xs ++ [x]), (os ++ [o]). split; [exact I|exact (WRS _ _ _ _ _ _ _ R St)].
    - intros (s0 & xs & os & I & R). exact (wrun_reach s0 xs os s R I).
  Qed.

  (** The [n]-th output of a run, with the run state before it. *)
  Lemma wrun_nth s0 xs os s n w : WRun s0 xs os s -> nth_error os n = Some w ->
    exists s1 x s2, WRun s0 (firstn n xs) (firstn n os) s1 /\ sp_step W s1 x w s2 /\ nth_error xs n = Some x.
  Proof.
    intros R. revert n w. induction R as [s|s xs os s1 x o s2 R IH St]; intros n w E; [destruct n; discriminate E|].
    pose proof (wrun_len _ _ _ _ R) as Ln. destruct (Nat.lt_ge_cases n (length os)) as [Lt|Ge].
    - rewrite nth_error_app1 in E by exact Lt. destruct (IH n w E) as (t1 & y & t2 & R1 & S1 & Ey).
      exists t1, y, t2. rewrite !firstn_app, (proj2 (Nat.sub_0_le n (length xs))), (proj2 (Nat.sub_0_le n (length os))) by lia.
      rewrite !firstn_O, !app_nil_r. split; [exact R1|]. split; [exact S1|]. rewrite nth_error_app1 by lia. exact Ey.
    - rewrite nth_error_app2 in E by exact Ge. destruct (n - length os) as [|m] eqn:D; [|destruct m; discriminate E].
      injection E as <-. assert (En : n = length os) by lia. subst n. exists s1, x, s2.
      rewrite <- Ln at 1. rewrite !firstn_len_app. split; [exact R|]. split; [exact St|].
      rewrite nth_error_app2 by lia. rewrite Ln, Nat.sub_diag. reflexivity.
  Qed.

  (** ** PES43: the writer contract on reachable states *)

  (** Init => J, J and a step => J, J => every output of the state is
      equivalent (for the observation [oeq]) to a write of [Lw]. *)
  Definition WSContract (Lw : lang) : Prop :=
    exists J : sp_st W -> Prop,
      (forall s, sp_init W s -> J s) /\
      (forall s e s', J s -> P3Core.Step W s e s' -> J s') /\
      (forall s x w s', J s -> sp_step W s x w s' -> Sat Lw w).

  (** The writes a reachable state can emit: the writer's own language. *)
  Definition WOut : lang := fun w => exists s x s', WReach s /\ sp_step W s x w s'.

  (** The union over the reachable states of the input-output relation:
      the stateless shadow of the writer. *)
  Definition WRel (x : X) (w : qwrite) : Prop := exists s s', WReach s /\ sp_step W s x w s'.

  Theorem wscontract_live Lw : WSContract Lw -> forall s x w s', WReach s -> sp_step W s x w s' -> Sat Lw w.
  Proof.
    intros (J & Ji & Jp & Jo) s x w s' R St. apply (Jo s x w s'); [|exact St].
    exact (ind_invariant (sp_st W) (X * qwrite) (sp_init W) (P3Core.Step W) J (conj Ji Jp) s R).
  Qed.

  Theorem wscontract_iff Lw : WSContract Lw <-> sub WOut (Sat Lw).
  Proof.
    split.
    - intros C w (s & x & s' & R & St). exact (wscontract_live Lw C s x w s' R St).
    - intros H. exists WReach. split; [|split].
      + intros s I. exact (RInit _ _ _ _ s I).
      + intros s e s' R St. exact (RNext _ _ _ _ s e s' R St).
      + intros s x w s' R St. apply H. exists s, x, s'. auto.
  Qed.

  Lemma wlang_wrel w : WLang WRel w <-> WOut w.
  Proof.
    split; [intros (x & s & s' & R & St); exists s, x, s'; auto|].
    intros (s & x & s' & R & St). exists x, s, s'. auto.
  Qed.

  (** ** PES41: what the stateless shadow keeps and what it loses *)

  (** The language bound is the same for the writer and its shadow ... *)
  Theorem pes41_bound Lw : WSContract Lw <-> WContract WRel Lw.
  Proof.
    rewrite wscontract_iff, wcontract_iff. split; intros H w Hw; apply H; apply wlang_wrel; exact Hw.
  Qed.

  (** ... and every run of the writer is a run of the shadow ... *)
  Theorem pes41_sound s0 xs os s : sp_init W s0 -> WRun s0 xs os s -> Forall2 WRel xs os.
  Proof.
    intros I R. cut (Forall2 WRel xs os /\ WReach s); [tauto|].
    revert I. induction R as [s|s xs os s1 x o s2 R IH St]; intros I; [split; [constructor|exact (RInit _ _ _ _ s I)]|].
    destruct (IH I) as (F2 & Rs). split; [|exact (RNext _ _ _ _ s1 (x, o) s2 Rs St)].
    apply Forall2_app; [exact F2|]. constructor; [exists s1, s2; auto|constructor].
  Qed.

  (** ** PES45: the local writer contract bounds every run *)
  Theorem pes45 Lw s0 xs os s : WSContract Lw -> sp_init W s0 -> WRun s0 xs os s -> Forall (Sat Lw) os.
  Proof.
    intros C I R. apply Forall_forall. intros w Hw.
    destruct (In_nth_error _ _ Hw) as (n & En). destruct (wrun_nth s0 xs os s n w R En) as (s1 & x & s2 & R1 & St & _).
    exact (wscontract_live Lw C s1 x w s2 (wrun_reach _ _ _ _ R1 I) St).
  Qed.

  Corollary pes45_wout s0 xs os s : sp_init W s0 -> WRun s0 xs os s -> Forall WOut os.
  Proof.
    intros I R. apply Forall_forall. intros w Hw.
    destruct (In_nth_error _ _ Hw) as (n & En). destruct (wrun_nth s0 xs os s n w R En) as (s1 & x & s2 & R1 & St & _).
    exists s1, x, s2. split; [exact (wrun_reach _ _ _ _ R1 I)|exact St].
  Qed.

  (** ** PES46: the compatibility condition *)

  (** [CompatB b WOut] is the writer side of compatibility; it holds
      exactly when some writer contract [Lw] is compatible with [b]. *)
  Theorem pes46 b : CompatB b WOut <-> exists Lw, WSContract Lw /\ CompatB b Lw.
  Proof.
    split.
    - intros Cb. exists WOut. split; [|exact Cb]. apply wscontract_iff. exact (sat_ext WOut).
    - intros (Lw & C & Cb). apply (compatB_antitone b (Sat Lw) WOut); [exact (proj1 (wscontract_iff Lw) C)|].
      exact (compatB_sat b Lw Cb).
  Qed.
End Writer.

(** PES41: a writer that writes [w_ok] on its first input and [w_short]
    on every later one.  Its shadow [WRel ws2] accepts the write record
    [w_short; w_short], which no run of [ws2] produces. *)
Definition ws2 : @SP unit qwrite :=
  {| sp_st := bool; sp_init := fun s => s = false;
     sp_step := fun s _ w s' => s' = true /\ w = if s then w_short else w_ok |}.

Lemma w_ok_short : w_ok <> w_short.
Proof. discriminate. Qed.

Theorem pes41_gap :
  Forall2 (WRel ws2) [tt; tt] [w_short; w_short] /\ ~ SObs ws2 [tt; tt] [w_short; w_short] /\
  SObs ws2 [tt; tt] [w_ok; w_short].
Proof.
  assert (R1 : WReach ws2 true).
  { apply (RNext _ _ _ _ false (tt, w_ok) true); [exact (RInit _ _ _ _ false eq_refl)|split; reflexivity]. }
  split; [|split].
  - repeat constructor; exists true, true; (split; [exact R1|split; reflexivity]).
  - intros (s & I & R). cbn in I. subst s. inversion R as [|s x o s' xs os St _ E1 E2]; subst.
    destruct St as (_ & E). exact (w_ok_short (eq_sym E)).
  - exists false. split; [reflexivity|]. apply (SCons ws2 false tt w_ok true); [split; reflexivity|].
    apply (SCons ws2 true tt w_short true); [split; reflexivity|constructor].
Qed.

(** ** Facts on the front-end side of a trace step *)

Definition Back (e : ev qwrite) : Prop :=
  match e with EWrite _ _ | EAbort _ _ _ => False | _ => True end.

Lemma hstep_front L mr s e s' : Back e -> HStep L mr s e s' ->
  s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
Proof. intros Bk St. destruct St; cbn in *; try contradiction; auto. Qed.

Lemma hstep_write L mr s w s' : HStep L mr s (EWrite qwrite w) s' ->
  L w /\ s_fclosed _ _ _ s = false /\ s_fwd _ _ _ s' = s_fwd _ _ _ s ++ [w] /\
  s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = false.
Proof. intros St. inversion St; subst; cbn; auto. Qed.

Lemma hstep_abort L mr s w k s' : HStep L mr s (EAbort qwrite w k) s' ->
  L w /\ s_fclosed _ _ _ s = false /\ k < length (qw_bytes w) /\ s_fwd _ _ _ s' = s_fwd _ _ _ s /\
  s_tail _ _ _ s' = firstn k (qw_bytes w) /\ s_fclosed _ _ _ s' = true.
Proof. intros St. inversion St; subst; cbn; auto 7. Qed.

Lemma hstep_mono L L' mr s e s' : sub L L' -> HStep L mr s e s' -> HStep L' mr s e s'.
Proof.
  intros H St. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d H1 H2|s q r c Bc E|s Bc E|s|s Bc E].
  - apply SWrite; [exact (H w Pw)|exact Fc].
  - apply SAbort; [exact (H w Pw)|exact Fc|exact Lk].
  - apply SDeliver; assumption.
  - apply SReadAcc; assumption.
  - apply SReadRej; assumption.
  - apply SBClose.
  - apply SReadMore; assumption.
Qed.

Lemma hstep_lang L L' mr s e s' :
  (forall w, (e = EWrite qwrite w \/ exists k, e = EAbort qwrite w k) -> L' w) -> HStep L mr s e s' -> HStep L' mr s e s'.
Proof.
  intros H St. revert H. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d H1 H2|s q r c Bc E|s Bc E|s|s Bc E]; intros H.
  - apply SWrite; [apply H; left; reflexivity|exact Fc].
  - apply SAbort; [apply H; right; exists k; reflexivity|exact Fc|exact Lk].
  - apply SDeliver; assumption.
  - apply SReadAcc; assumption.
  - apply SReadRej; assumption.
  - apply SBClose.
  - apply SReadMore; assumption.
Qed.

Lemma sstep_mono (B : HP3) L L' x e x' : sub L L' -> SStep B L x e x' -> SStep B L' x e x'.
Proof.
  intros H St. destruct St as [s r e s' Ne Hs|s r o r' s' Sp Hs].
  - apply SOther; [exact Ne|exact (hstep_mono L L' _ s e s' H Hs)].
  - apply (SRead B L' s r o r' s' Sp). exact (hstep_mono L L' _ s _ s' H Hs).
Qed.

Lemma sstep_back (B : HP3) L L' x e x' : Back e -> SStep B L x e x' -> SStep B L' x e x'.
Proof.
  intros Bk St. assert (H : forall w, (e = EWrite qwrite w \/ exists k, e = EAbort qwrite w k) -> L' w).
  { intros w [->|(k & ->)]; contradiction. }
  destruct St as [s r e s' Ne Hs|s r o r' s' Sp Hs].
  - apply SOther; [exact Ne|exact (hstep_lang L L' _ s e s' H Hs)].
  - apply (SRead B L' s r o r' s' Sp). exact (hstep_lang L L' _ s _ s' H Hs).
Qed.

Lemma sstep_front (B : HP3) L s r e s' r' : Back e -> SStep B L (s, r) e (s', r') ->
  s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
Proof.
  intros Bk St. inversion St as [s1 r1 e1 s1' _ Hs E1 E2 E3|s1 r1 o r1' s1' _ Hs E1 E2 E3]; subst;
    exact (hstep_front _ _ _ _ _ Bk Hs).
Qed.

Lemma sexec_mono (B : HP3) L L' h : sub L L' -> SExec B L h -> SExec B L' h.
Proof.
  intros H. induction 1 as [r I|x h e x' _ IH St]; [exact (SXInit B L' r I)|].
  exact (SXStep B L' x h e x' IH (sstep_mono B L L' x e x' H St)).
Qed.

(** ** PES47: the two-sided execution

    One state carries the trace state of the hop ([CompTrace]), the
    writer state, the reader state, and the writer's input and output
    history.  A write or an abort is one writer transition: its output is
    the write the front end sends (an abort sends a prefix of it and
    closes).  A delivery, a read or a back-end close is a step of the
    stateful reader execution of [PESState] ([SStep]).  The hop language
    is not assumed: the trace steps run with the language of all writes,
    and the writer bounds what is written. *)

Definition AllW : lang := fun _ => True.

Section Joint.
  Context {X : Type}.
  Variables (W : @SP X qwrite) (B : HP3).

  Record JSt := mkJ { j_es : St; j_w : sp_st W; j_r : sp_st B; j_ins : list X; j_outs : list qwrite }.

  Inductive JStep : JSt -> ev qwrite -> JSt -> Prop :=
  | JWrite s ws r ins outs x w ws' s' :
      sp_step W ws x w ws' -> HStep AllW (fun _ => MMore) s (EWrite qwrite w) s' ->
      JStep (mkJ s ws r ins outs) (EWrite qwrite w) (mkJ s' ws' r (ins ++ [x]) (outs ++ [w]))
  | JAbort s ws r ins outs x w k ws' s' :
      sp_step W ws x w ws' -> HStep AllW (fun _ => MMore) s (EAbort qwrite w k) s' ->
      JStep (mkJ s ws r ins outs) (EAbort qwrite w k) (mkJ s' ws' r (ins ++ [x]) (outs ++ [w]))
  | JBack s ws r ins outs e s' r' :
      Back e -> SStep B AllW (s, r) e (s', r') ->
      JStep (mkJ s ws r ins outs) e (mkJ s' ws r' ins outs).

  Inductive JExec : list JSt -> Prop :=
  | JXInit ws r : sp_init W ws -> sp_init B r -> JExec [mkJ (CompTrace.init byte qwrite V) ws r [] []]
  | JXStep j h e j' : JExec (j :: h) -> JStep j e j' -> JExec (j' :: j :: h).

  (** ** PES44: the writer history is the actual write record *)

  (** The writes the hop has sent are the writer's outputs: all of them,
      or all but the last one, which was aborted after [k] of its bytes. *)
  Definition Hist (j : JSt) : Prop :=
    (j_outs j = s_fwd _ _ _ (j_es j) /\ s_tail _ _ _ (j_es j) = []) \/
    (s_fclosed _ _ _ (j_es j) = true /\ exists w k, j_outs j = s_fwd _ _ _ (j_es j) ++ [w] /\
       k < length (qw_bytes w) /\ s_tail _ _ _ (j_es j) = firstn k (qw_bytes w)).

  (** The writer state is the end of a run from an initial state on the
      recorded inputs with the recorded outputs. *)
  Definition WHist (j : JSt) : Prop := exists w0, sp_init W w0 /\ WRun W w0 (j_ins j) (j_outs j) (j_w j).

  Lemma jexec_facts l : JExec l -> forall j h, l = j :: h -> WHist j /\ Hist j /\ SLive B (j_r j).
  Proof.
    induction 1 as [ws r Iw Ir|j h e j' Xe IH St]; intros j0 h0 E.
    - injection E as <- <-. split; [exists ws; split; [exact Iw|constructor]|].
      split; [left; split; reflexivity|exact (RInit _ _ _ _ r Ir)].
    - injection E as <- <-. destruct (IH j h eq_refl) as ((w0 & I0 & R) & Hs & Lr).
      destruct St as [s ws r ins outs x w ws' s' Sw Sh|s ws r ins outs x w k ws' s' Sw Sh|s ws r ins outs e s' r' Bk Ss];
        unfold Hist in *; cbn [j_es j_w j_r j_ins j_outs] in *.
      + split; [exists w0; split; [exact I0|exact (WRS W _ _ _ _ _ _ _ R Sw)]|]. split; [|exact Lr].
        destruct (hstep_write _ _ _ _ _ Sh) as (_ & Fc & Ef & Et & _).
        destruct Hs as [(Eo & Et0)|(Fc' & _)]; [|rewrite Fc in Fc'; discriminate].
        left. rewrite Ef, Et, Eo. split; reflexivity || exact Et0.
      + split; [exists w0; split; [exact I0|exact (WRS W _ _ _ _ _ _ _ R Sw)]|]. split; [|exact Lr].
        destruct (hstep_abort _ _ _ _ _ _ Sh) as (_ & Fc & Lk & Ef & Et & Fc2).
        destruct Hs as [(Eo & _)|(Fc' & _)]; [|rewrite Fc in Fc'; discriminate].
        right. split; [exact Fc2|]. exists w, k. rewrite Ef, Eo. auto.
      + split; [exists w0; split; [exact I0|exact R]|].
        destruct (sstep_front _ _ _ _ _ _ _ Bk Ss) as (Ef & Et & Fc). split; [|exact (sstep_live B AllW s r e s' r' Lr Ss)].
        rewrite Ef, Et, Fc. exact Hs.
  Qed.

  Theorem pes44 j h : JExec (j :: h) -> WHist j /\ Hist j.
  Proof. intros Xe. destruct (jexec_facts _ Xe j h eq_refl) as (A & B' & _). exact (conj A B'). Qed.

  Corollary pes44_sobs j h : JExec (j :: h) -> SObs W (j_ins j) (j_outs j).
  Proof. intros Xe. destruct (pes44 j h Xe) as ((w0 & I & R) & _). apply sobs_wrun. exists w0, (j_w j). auto. Qed.

  Corollary pes44_reach j h : JExec (j :: h) -> WReach W (j_w j).
  Proof. intros Xe. destruct (pes44 j h Xe) as ((w0 & I & R) & _). exact (wrun_reach W _ _ _ _ R I). Qed.

  Corollary pes44_live j h : JExec (j :: h) -> SLive B (j_r j).
  Proof. intros Xe. exact (proj2 (proj2 (jexec_facts _ Xe j h eq_refl))). Qed.

  (** The bytes on the wire are a prefix of the writer's outputs. *)
  Corollary pes44_wire j h : JExec (j :: h) ->
    exists n, wire byte qwrite V qw_bytes (j_es j) = firstn n (carrier qw_bytes (j_outs j)).
  Proof.
    intros Xe. destruct (pes44 j h Xe) as (_ & [(Eo & Et)|(_ & w & k & Eo & _ & Et)]); unfold wire; rewrite Et, Eo.
    - exists (length (carrier qw_bytes (s_fwd _ _ _ (j_es j)))). rewrite app_nil_r, firstn_all. reflexivity.
    - exists (length (carrier qw_bytes (s_fwd _ _ _ (j_es j))) + k). unfold carrier. rewrite flat_map_app.
      cbn [flat_map]. rewrite app_nil_r, firstn_app_2. reflexivity.
  Qed.

  (** The sent writes are a prefix of the outputs. *)
  Lemma hist_prefix j : Hist j -> exists rest, j_outs j = s_fwd _ _ _ (j_es j) ++ rest.
  Proof. intros [(Eo & _)|(_ & w & _ & Eo & _)]; [exists []; rewrite app_nil_r|exists [w]]; exact Eo. Qed.

  (** ** PES45 on the two-sided execution *)
  Theorem pes45_joint Lw j h : WSContract W Lw -> JExec (j :: h) ->
    Forall (Sat Lw) (j_outs j) /\ Forall (Sat Lw) (s_fwd _ _ _ (j_es j)).
  Proof.
    intros C Xe. destruct (pes44 j h Xe) as ((w0 & I & R) & Hs). pose proof (pes45 W Lw _ _ _ _ C I R) as F.
    split; [exact F|]. destruct (hist_prefix j Hs) as (rest & E). rewrite E in F. apply Forall_app in F. exact (proj1 F).
  Qed.

  (** ** PES47: the projection to the stateful reader execution *)
  Definition proj (j : JSt) : St * sp_st B := (j_es j, j_r j).

  Theorem pes47 h : JExec h -> SExec B (WOut W) (map proj h).
  Proof.
    induction 1 as [ws r Iw Ir|j h e j' Xe IH St]; [exact (SXInit B (WOut W) r Ir)|].
    pose proof (pes44_reach j h Xe) as Rw. cbn [map] in *. apply (SXStep B (WOut W) (proj j) (map proj h) e (proj j') IH).
    destruct St as [s ws r ins outs x w ws' s' Sw Sh|s ws r ins outs x w k ws' s' Sw Sh|s ws r ins outs e s' r' Bk Ss];
      cbn [proj j_es j_r j_w] in *.
    - apply SOther; [discriminate|]. apply (hstep_lang AllW); [|exact Sh].
      intros w1 [E|(k & E)]; [|discriminate E]. injection E as <-. exists ws, x, ws'. auto.
    - apply SOther; [discriminate|]. apply (hstep_lang AllW); [|exact Sh].
      intros w1 [E|(k1 & E)]; [discriminate E|]. injection E as <- _. exists ws, x, ws'. auto.
    - exact (sstep_back B AllW (WOut W) _ e _ Bk Ss).
  Qed.

  Corollary pes47_sat Lw h : WSContract W Lw -> JExec h -> SExec B (Sat Lw) (map proj h).
  Proof. intros C Xe. exact (sexec_mono B _ _ _ (proj1 (wscontract_iff W Lw) C) (pes47 h Xe)). Qed.

  (** ** PES48: two-sided single-connection SD safety *)

  (** Every committed message is the view of the writer output with the
      same index, emitted on the input with the same index, from the
      writer state reached on the inputs before it: the actual run. *)
  Definition Attr (j : JSt) : Prop :=
    forall n v, nth_error (s_got _ _ _ (j_es j)) n = Some v ->
      exists w0 s x w s', sp_init W w0 /\ WRun W w0 (firstn n (j_ins j)) (firstn n (j_outs j)) s /\
        sp_step W s x w s' /\ nth_error (j_ins j) n = Some x /\ nth_error (j_outs j) n = Some w /\
        nth_error (s_fwd _ _ _ (j_es j)) n = Some w /\ qw_view w = v.

  Lemma attr_of j h : JExec (j :: h) -> prefix_by eq (s_got _ _ _ (j_es j)) (map qw_view (s_fwd _ _ _ (j_es j))) -> Attr j.
  Proof.
    intros Xe Pr n v Ev. destruct (pes44 j h Xe) as ((w0 & I & R) & Hs).
    destruct (prefix_nth _ _ n v Pr Ev) as (w & Ew & Vw).
    destruct (hist_prefix j Hs) as (rest & Eo).
    assert (Eo' : nth_error (j_outs j) n = Some w).
    { rewrite Eo. rewrite nth_error_app1; [exact Ew|]. apply nth_error_Some. rewrite Ew. discriminate. }
    destruct (wrun_nth W _ _ _ _ n w R Eo') as (s1 & x & s2 & R1 & St & Ex).
    exists w0, s1, x, w, s2. auto 8.
  Qed.

  (** The weakest form: the reader contract below [b], and [b] compatible
      with what the writer can emit. *)
  Theorem pes48_wout prof b j h : SContract B prof b -> CompatB b (WOut W) -> JExec (j :: h) ->
    SDSafeSt (j_es j) (map j_es (j :: h)) /\ Attr j.
  Proof.
    intros C Cb Xe. pose proof (pes28 B prof b (WOut W) C Cb (j_es j) (j_r j) (map proj h) (pes47 _ Xe)) as S.
    cbn [map fst] in S. rewrite map_map in S. split; [exact S|]. exact (attr_of j h Xe (proj1 S)).
  Qed.

  (** PES48: WriterContract(P_F) /\ ReaderContract(P_B) /\ Compatible /\
      JointExec(P_F, P_B, E) => SDSafeSt(E), with the attribution. *)
  Theorem pes48 Lw prof b j h : WSContract W Lw -> SContract B prof b -> CompatB b Lw -> JExec (j :: h) ->
    SDSafeSt (j_es j) (map j_es (j :: h)) /\ Attr j /\ SObs W (j_ins j) (j_outs j).
  Proof.
    intros Cw C Cb Xe. destruct (pes48_wout prof b j h C (proj2 (pes46 W b) (ex_intro _ Lw (conj Cw Cb))) Xe) as (S & A).
    exact (conj S (conj A (pes44_sobs j h Xe))).
  Qed.
End Joint.

Arguments JExec {X} W B _.
Arguments JStep {X} W B _ _ _.

(** ** PES49: the stateless special cases *)

Theorem wscontract_of_rel {X : Type} (F : X -> qwrite -> Prop) Lw : WSContract (of_rel F) Lw <-> WContract F Lw.
Proof.
  rewrite wscontract_iff, wcontract_iff. split; intros H w Hw; apply H.
  - destruct Hw as (x & Fx). exists tt, x, tt. split; [exact (RInit _ _ _ _ tt Logic.I)|exact Fx].
  - destruct Hw as (s & x & s' & _ & Fx). exists x. exact Fx.
Qed.

Lemma wout_of_rel {X : Type} (F : X -> qwrite -> Prop) : sub (WOut (of_rel F)) (WLang F).
Proof. intros w (s & x & s' & _ & Fx). exists x. exact Fx. Qed.

(** Every stateful reader execution whose writes are outputs of [F] is
    the projection of a two-sided execution with the stateless writer
    [of_rel F]. *)
Theorem pes49_lift {X : Type} (F : X -> qwrite -> Prop) (B : HP3) h :
  SExec B (WLang F) h -> exists hj, JExec (of_rel F) B hj /\ map (proj (of_rel F) B) hj = h.
Proof.
  induction 1 as [r I|x h e x' _ (hj & Xj & Ej) St].
  - exists [mkJ (of_rel F) B (CompTrace.init byte qwrite V) tt r [] []]. split; [|reflexivity].
    exact (JXInit (of_rel F) B tt r Logic.I I).
  - destruct hj as [|j hj0]; [discriminate Ej|]. cbn [map] in Ej. injection Ej as Ej Eh.
    destruct j as [s0 ws0 r0 ins0 outs0]. unfold proj in Ej. cbn [j_es j_r] in Ej. subst x.
    assert (Hs : forall s1 r1, JStep (of_rel F) B (mkJ (of_rel F) B s0 ws0 r0 ins0 outs0) e (mkJ (of_rel F) B s1 ws0 r1 ins0 outs0) ->
              exists hj, JExec (of_rel F) B hj /\ map (proj (of_rel F) B) hj = (s1, r1) :: (s0, r0) :: h).
    { intros s1 r1 Sj. exists (mkJ (of_rel F) B s1 ws0 r1 ins0 outs0 :: mkJ (of_rel F) B s0 ws0 r0 ins0 outs0 :: hj0).
      split; [exact (JXStep _ _ _ _ _ _ Xj Sj)|]. cbn [map]. rewrite Eh. reflexivity. }
    remember (s0, r0) as x0 eqn:Ex0. destruct St as [s r e1 s' Ne Sh|s r o r' s' Sp Sh]; injection Ex0 as <- <-.
    + destruct e1 as [w|w k|d| |].
      * destruct (hstep_write _ _ _ _ _ Sh) as ((i & Fi) & _).
        exists (mkJ (of_rel F) B s' tt r (ins0 ++ [i]) (outs0 ++ [w]) :: mkJ (of_rel F) B s ws0 r ins0 outs0 :: hj0).
        split; [|cbn [map]; rewrite Eh; reflexivity].
        apply (JXStep _ _ _ _ (EWrite qwrite w) _ Xj). apply (JWrite (of_rel F) B s ws0 r ins0 outs0 i w tt s' Fi).
        exact (hstep_mono _ AllW _ _ _ _ (fun _ _ => Logic.I) Sh).
      * destruct (hstep_abort _ _ _ _ _ _ Sh) as ((i & Fi) & _).
        exists (mkJ (of_rel F) B s' tt r (ins0 ++ [i]) (outs0 ++ [w]) :: mkJ (of_rel F) B s ws0 r ins0 outs0 :: hj0).
        split; [|cbn [map]; rewrite Eh; reflexivity].
        apply (JXStep _ _ _ _ (EAbort qwrite w k) _ Xj). apply (JAbort (of_rel F) B s ws0 r ins0 outs0 i w k tt s' Fi).
        exact (hstep_mono _ AllW _ _ _ _ (fun _ _ => Logic.I) Sh).
      * apply Hs. apply JBack; [exact Logic.I|]. apply (sstep_mono B (WLang F) AllW); [intros ? ?; exact Logic.I|].
        exact (SOther B _ s r _ s' Ne Sh).
      * contradiction (Ne eq_refl).
      * apply Hs. apply JBack; [exact Logic.I|]. apply (sstep_mono B (WLang F) AllW); [intros ? ?; exact Logic.I|].
        exact (SOther B _ s r _ s' Ne Sh).
    + apply Hs. apply JBack; [exact Logic.I|]. apply (sstep_mono B (WLang F) AllW); [intros ? ?; exact Logic.I|].
      exact (SRead B _ s r o r' s' Sp Sh).
Qed.

(** The two-sided executions with [of_rel F] and [of_parser I] are the
    PES18 executions [ExecFB F I] (the inputs of the aborted write, if
    any, are dropped). *)
Theorem pes49_fb {X : Type} (F : X -> qwrite -> Prop) I j h :
  JExec (of_rel F) (of_parser I) (j :: h) ->
  exists ins rest, ExecFB F I ins (j_es _ _ j) (map (j_es _ _) h) /\ j_ins _ _ j = ins ++ rest.
Proof.
  intros Xe. pose proof (sexec_mono _ _ _ _ (wout_of_rel F) (pes47 _ _ _ Xe)) as Sx.
  pose proof (stateless_exec I (WLang F) _ Sx) as Ex. cbn [map] in Ex. rewrite map_map in Ex.
  destruct (pes44 _ _ j h Xe) as ((w0 & I0 & R) & Hs). destruct (hist_prefix _ _ j Hs) as (rest & Eo).
  assert (F2 : Forall2 F (j_ins _ _ j) (j_outs _ _ j)).
  { apply (of_rel_sobs F). exists w0. split; [exact I0|]. apply srun_wrun. exists (j_w _ _ j). exact R. }
  rewrite Eo in F2. destruct (Forall2_app_inv_r _ _ F2) as (ins & ins2 & F2a & _ & Ei).
  exists ins, ins2. split; [split; [exact Ex|exact F2a]|exact Ei].
Qed.

(** ... and every [ExecFB F I] execution is the projection of one. *)
Theorem pes49_of_fb {X : Type} (F : X -> qwrite -> Prop) I ins s t :
  ExecFB F I ins s t -> exists hj, JExec (of_rel F) (of_parser I) hj /\ map (j_es _ _) hj = s :: t.
Proof.
  intros [Ex _]. destruct (pes49_lift F (of_parser I) _ (exec_stateless I (WLang F) _ Ex)) as (hj & Xj & Ej).
  exists hj. split; [exact Xj|]. apply (f_equal (map fst)) in Ej. rewrite !map_map in Ej. cbn in Ej.
  rewrite map_id in Ej. exact Ej.
Qed.

(** PES18 through PES48. *)
Corollary pes49_18 {X : Type} (F : X -> qwrite -> Prop) Lw I b j h :
  WContract F Lw -> PContract I b -> CompatB b Lw -> JExec (of_rel F) (of_parser I) (j :: h) ->
  SDSafeH1 I (j_es _ _ j) (map (j_es _ _) h).
Proof.
  intros Hw Hb Hc Xe. destruct (pes49_fb F I j h Xe) as (ins & _ & Ex & _).
  exact (proj1 (pes18 F Lw I b ins _ _ Hw Hb Hc Ex)).
Qed.

(** PES28 through PES48: a stateful reader execution with the writes of
    [L] is a two-sided execution with the writer that may write any write
    of [L]. *)
Corollary pes49_28 (B : HP3) prof b L s r t : SContract B prof b -> CompatB b L ->
  SExec B L ((s, r) :: t) -> SDSafeSt s (map fst ((s, r) :: t)).
Proof.
  intros C Cb Sx. set (F := fun (_ : unit) (w : qwrite) => L w).
  assert (Sx' : SExec B (WLang F) ((s, r) :: t)) by (apply (sexec_mono B L); [intros w Lw; exists tt; exact Lw|exact Sx]).
  destruct (pes49_lift F B _ Sx') as ([|j hj] & Xj & Ej); [discriminate Ej|].
  assert (Cw : WSContract (of_rel F) L) by (apply wscontract_of_rel; intros i w Lw; exists w; split; [exact Lw|apply oeq_refl]).
  destruct (pes48 (of_rel F) B L prof b j hj Cw C Cb Xj) as (S & _).
  assert (E2 : map (j_es _ _) (j :: hj) = map fst ((s, r) :: t)) by (rewrite <- Ej, map_map; reflexivity).
  assert (E1 : j_es _ _ j = s) by (apply (f_equal (map fst)) in Ej; injection Ej as E1 _; exact E1).
  rewrite <- E2, <- E1. exact S.
Qed.

(** ** PES48: an instance with commits *)

(** The execution of PES21 (a stateful reader that reads [w_ok] twice)
    with the writer that writes [w_ok] on every input: two commits, each
    attributed to a writer transition. *)
Definition F_ok (_ : unit) (w : qwrite) : Prop := w = w_ok.

Theorem pes48_instance : exists j h, JExec (of_rel F_ok) (two_req strict) (j :: h) /\
  length (s_got _ _ _ (j_es _ _ j)) = 2 /\
  SDSafeSt (j_es _ _ j) (map (j_es _ _) (j :: h)) /\ Attr (of_rel F_ok) (two_req strict) j.
Proof.
  assert (Sx : SExec (two_req strict) (WLang F_ok) _)
    by (apply (sexec_mono _ (fun w => w = w_ok)); [intros w E; exists tt; exact E|exact audit_exec]).
  destruct (pes49_lift F_ok _ _ Sx) as ([|j h] & Xj & Ej); [discriminate Ej|].
  apply (f_equal (fun l => match l with x :: _ => length (s_got _ _ _ (fst x)) | [] => 0 end)) in Ej. cbn in Ej.
  assert (Cw : WSContract (of_rel F_ok) qw_ok)
    by (apply wscontract_of_rel; intros i w ->; exists w_ok; split; [exact w_ok_ok|apply oeq_refl]).
  destruct (pes48 _ _ qw_ok (fun _ => strict) strict j h Cw (two_req_contract strict) (compatB_ok strict) Xj) as (S & A & _).
  exists j, h. split; [exact Xj|]. split; [exact Ej|]. exact (conj S A).
Qed.
