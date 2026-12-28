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
      Without [Tidy] the further read is not on the observation
      ([TRBoundHcc.two_seen]); that is the limit of this connection. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import XOne XOneH1B RTSys RTObs RTGen RTHops RTAbort RTAbortObs RTSettled TRMach TRRun TREarly TRGround TRConsume TRBound UConsume UBoundOK TRConsumeHcc TRBoundHcc.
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
