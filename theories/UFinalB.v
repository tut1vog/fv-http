(** * SD-II-VI, F312 (file UFinalB): the final verdict and SD-TR's request
      boundary

    The final boundary conflict is [UFinalI.FConfB f := ~ HBoundOK (hopB f)]
    ([UBoundOK]: [HStarts /\ HWithin /\ HEndOK]).  SD-TR's [TRBoundHcc]
    relates [HBoundOK] to [TRBound.BoundaryOK] on the observation
    [Ended]; [TRBound.bound_exactly]: [BoundaryOK <-> ~ Misread].

    - [wrong_end_viol]: an execution where the origin declared a request
      over at [x] while the written request it starts in ends at [b <> x]
      is a final violation on that connection, whatever is missing
      elsewhere: never a Gap, never Safe.  No completeness is consulted.
    - [unstarted_viol]: a request counted from an octet where no written
      request starts is a final violation likewise.
    - [misread_conf]: for an origin that counts nothing in after declaring
      a request over ([TRBoundHcc.Tidy]), a misread execution has a
      connection with a boundary conflict; [misread_not_all]: no family of
      valid final observations of its connections is free of violations.
      Without [Tidy] a further read after the declared end can pass the
      observation ([TRBoundHcc.two_seen]: the misread [late_more] passes
      [hboundb]); that two executions with one observation differ in
      [BoundaryOK] is not shown there (TR38, SD-TR-V).  The observation gap
      is open: the user's proposal adds one bit, [Late]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import XOne XOneH1B RTSys RTObs RTGen RTHops RTAbort RTAbortObs RTSettled TRMach TRRun TREarly TRGround TRConsume TRBound UConsume UBoundOK TRConsumeHcc TRBoundHcc TRLate TRLateHcc.
From FvHttp Require UFinalI.
Import ListNotations.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

Set Default Goal Selector "!".

Lemma viol_only f : UFinalI.FViol f -> ~ UFinalI.FGap f /\ ~ UFinalI.FSafe f.
Proof. intros V. pose proof (UFinalI.fverdicts f). tauto. Qed.

Section Wrong.
Variables (s : state) (o : nat -> hobs).
Hypothesis S : forall c, Ended s c (o c).

Theorem wrong_end_viol c j x a m i a' b f :
  In (Consumed c j x) (st_log s) -> nth_error (eps s c) j = Some (a, m) -> In (Sent i c a' b) (st_log s) -> a' <= a < b -> x <> b ->
  UFinalI.hopB f = o c -> UFinalI.FValid f -> UFinalI.FViol f /\ ~ UFinalI.FGap f /\ ~ UFinalI.FSafe f.
Proof.
  intros C E Q L N H V. assert (F : UFinalI.FViol f).
  { apply UFinalI.bound_viol; [exact V|]. rewrite H. intros (_ & HE). apply (proj1 (ends_one s c (o c) (S c))) in HE. exact (N (HE _ _ _ _ _ _ _ C E Q L)). }
  split; [exact F|exact (viol_only f F)].
Qed.

Theorem unstarted_viol c j a m f :
  nth_error (eps s c) j = Some (a, m) -> (forall i b, ~ In (Sent i c a b) (st_log s)) ->
  UFinalI.hopB f = o c -> UFinalI.FValid f -> UFinalI.FViol f /\ ~ UFinalI.FGap f /\ ~ UFinalI.FSafe f.
Proof.
  intros E N H V. assert (F : UFinalI.FViol f).
  { apply UFinalI.bound_viol; [exact V|]. rewrite H. intros ((HS & _) & _). destruct (proj1 (starts_on s c (o c) (S c)) HS j a m E) as (i & b & Q). exact (N i b Q). }
  split; [exact F|exact (viol_only f F)].
Qed.

Theorem misread_conf e : play false start e = Some s -> Tidy s -> Misread e -> ~ forall c, HBoundOK (o c).
Proof. intros P T M H. apply (proj1 (bound_exactly e s P)); [|exact M]. apply (proj2 (bound_seen s o S T)). exact H. Qed.

Theorem misread_not_all e (fs : nat -> UFinalI.obsF) : play false start e = Some s -> Tidy s -> Misread e ->
  (forall c, UFinalI.hopB (fs c) = o c) -> (forall c, UFinalI.FValid (fs c)) -> ~ forall c, ~ UFinalI.FViol (fs c).
Proof.
  intros P T M H V N. apply (misread_conf e P T M). intros c.
  assert (D : UBoundOK.hboundb (o c) = true \/ UBoundOK.hboundb (o c) = false) by (destruct (UBoundOK.hboundb (o c)); auto).
  destruct D as [D|D]; [now apply UBoundOK.hboundb_ok|]. exfalso. apply (N c). apply UFinalI.bound_viol; [exact (V c)|]. rewrite H. intros B. apply UBoundOK.hboundb_ok in B. congruence.
Qed.
End Wrong.

(** ** Without [Tidy]: the reader's flag (SD-TR-V, TR36–TR38)
    [TRLateHcc.bound_bit_on]: with the flag of each connection true exactly
    when content was counted in for a request already declared over on
    it ([TRLate.LateOn]), [BoundaryOK] is [HBoundOK] and a false flag on
    every connection.  [UFinalI.FConfB] takes the flag ([of_late]), so:

    - [bound_final]: [BoundaryOK] holds exactly when no connection's final
      observation has a boundary conflict; no [Tidy] premise;
    - [late_viol]: a late count is a final violation on its connection;
    - [misread_final]: a misread execution has a connection whose valid
      final observation is a violation (in the sense that not all of them
      are free of violations).
    [TRLateHcc.same_seen], [no_judge]: without the flag, two executions
    with the same observation and fact record differ in [BoundaryOK]: the
    one bit is needed.  [TRLateHcc.real_not_late]: on RT the flag is
    always false, so RT's regressions are unchanged. *)
Section Late.
Variables (h : bool) (s : state) (o : nat -> hobs) (l : nat -> bool).
Hypothesis R : Run h s.
Hypothesis S : forall c, Ended s c (o c).
Hypothesis L : forall c, l c = true <-> TRLate.LateOn s c.

Theorem bound_final (fs : nat -> UFinalI.obsF) : (forall c, UFinalI.hopB (fs c) = o c) -> (forall c, UFinalI.of_late (fs c) = l c) ->
  (BoundaryOK s <-> forall c, ~ UFinalI.FConfB (fs c)).
Proof.
  intros Hb Hl. rewrite (TRLateHcc.bound_bit_on h s o l R S L). split.
  - intros H c [N|E]; destruct (H c) as [B F]; [rewrite Hb in N; exact (N B)|rewrite Hl in E; congruence].
  - intros H c. split.
    + destruct (UBoundOK.hboundb (o c)) eqn:D; [now apply UBoundOK.hboundb_ok|]. exfalso. apply (H c). left. rewrite Hb. intros B. apply UBoundOK.hboundb_ok in B. congruence.
    + destruct (l c) eqn:D; [|reflexivity]. exfalso. apply (H c). right. rewrite Hl. exact D.
Qed.

Theorem late_viol c f : TRLate.LateOn s c -> UFinalI.of_late f = l c -> UFinalI.FValid f -> UFinalI.FViol f /\ ~ UFinalI.FGap f /\ ~ UFinalI.FSafe f.
Proof.
  intros Lc E V. assert (F : UFinalI.FViol f) by (split; [exact V|right; right; right; right; rewrite E; exact (proj2 (L c) Lc)]).
  split; [exact F|exact (viol_only f F)].
Qed.

Theorem misread_final e (fs : nat -> UFinalI.obsF) : play false start e = Some s -> Misread e ->
  (forall c, UFinalI.hopB (fs c) = o c) -> (forall c, UFinalI.of_late (fs c) = l c) -> (forall c, UFinalI.FValid (fs c)) ->
  ~ forall c, ~ UFinalI.FViol (fs c).
Proof.
  intros P M Hb Hl V N. apply (proj1 (bound_exactly e s P)); [|exact M]. apply (proj2 (bound_final fs Hb Hl)).
  intros c B. apply (N c). split; [exact (V c)|right; right; right; exact B].
Qed.
End Late.
