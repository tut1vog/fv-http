(** * TD-Σ v0.4: from IV's acceptances to an execution record of D1 (TDS66, TDS69)

    TD-Σ-II-E.  IV states two properties of what an implementation
    accepts, for clients that observe in their own words
    (implementations/interfaces/IVBoth.v, PR #584):

    - [Leaves R]: whatever is accepted from an input [w], what is left is a
      suffix of [w];
    - [Settled R]: what is accepted does not depend on how the input came;
      two acceptances on compatible inputs agree.

    For nginx IV proves [Leaves] ([ngx_leaves]); [Settled] is not proved
    (N8u2).  For HAProxy it proves both when no octet was rewritten
    ([hap_leaves], [hap_settled]).  IVBoth.v is built in IV's own
    environment, not in this one, so [Leaves] and [Settled] are restated
    here with the same text; the register cites the file and its commit,
    and the checker compares the two definitions when the file is present.

    This module asks what those two properties give the candidate.  A
    reader reads a stream by accepting a request and going on with what is
    left ([Reads]).  Its reads, written as D1 reads (start, end of the
    message, end of what it consumed; the end of the message is where it
    stopped), together with a writer that wrote the whole stream as
    consecutive messages, form an execution:

    - [reads_legal]: with [Leaves], and when every acceptance consumes at
      least one octet, the execution is legal, so the execution entry of
      TD-Σ v0.3 takes it ([reads_explained]: [explain_exec] does not refuse
      it).
    - [reads_unique]: with [Settled], the reads are a function of the
      stream, so the record and the verdict are as well.  Without it (nginx)
      the record is one record of the stream, not the record.

    Nothing here says where the writer's message boundaries come from: IV
    has no writer (MC-1 of TD-Σ v0.3).  The verdict on Q-CROSS and Q-END
    depends on those boundaries, so on a real system it stays undecided
    until they are given.  Every consumed octet ends a message here, so
    [m = c] in each read: a reader that skips octets (as in [skip2]) is not
    the image of an acceptance.  No axiom. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require JDDomain TSEval TSOut.
Import ListNotations.

Definition Leaves {A X} (R : list A -> X -> list A -> Prop) : Prop := forall w x rest, R w x rest -> exists p, w = p ++ rest.
Definition Settled {A X} (R : list A -> X -> list A -> Prop) : Prop :=
  forall w1 x1 rest1 w2 x2 rest2 z1 z2, R w1 x1 rest1 -> R w2 x2 rest2 -> w1 ++ z1 = w2 ++ z2 -> x1 = x2 /\ rest1 ++ z1 = rest2 ++ z2.

Section Reader.
  Variables (A X : Type) (R : list A -> X -> list A -> Prop).

  (** [Reads p w xs rds]: from position [p], the reader reads [w] as the
      requests [xs], with D1 reads [rds], until nothing is left. *)
  Inductive Reads : nat -> list A -> list X -> list (nat * nat * nat) -> Prop :=
  | RDone p : Reads p [] [] []
  | RStep p w x rest xs rds :
      R w x rest -> length rest < length w ->
      Reads (p + (length w - length rest)) rest xs rds ->
      Reads p w (x :: xs) ((p, p + (length w - length rest), p + (length w - length rest)) :: rds).

  Lemma reads_chain p w xs rds : Leaves R -> Reads p w xs rds ->
    JDDomain.RChain p rds /\ forall s m c, In (s, m, c) rds -> c <= p + length w.
  Proof.
    intros L H. induction H as [p|p w x rest xs rds Hr Hl Hs (IH1 & IH2)]; [split; [exact I|intros ? ? ? []]|].
    split.
    - cbn. split; [reflexivity|split; [lia|split; [lia|exact IH1]]].
    - intros s m c [E|I]; [injection E as <- <- <-; lia|].
      specialize (IH2 _ _ _ I). lia.
  Qed.

  (** The writer wrote [w] as consecutive messages. *)
  Definition Writes (n : nat) (wr : list (nat * nat)) : Prop := JDDomain.WChain 0 wr /\ JDDomain.wend wr = n.

  Theorem reads_legal w xs rds wr : Leaves R -> Reads 0 w xs rds -> Writes (length w) wr -> JDDomain.Legal (JDDomain.Ex wr rds).
  Proof.
    intros L H (W & E). destruct (reads_chain _ _ _ _ L H) as (C & B).
    split; [exact W|split; [exact C|]]. intros s m c I. cbn [JDDomain.wr JDDomain.rd] in *. rewrite E. exact (B s m c I).
  Qed.

  Theorem reads_explained w xs rds wr q : Leaves R -> Reads 0 w xs rds -> Writes (length w) wr ->
    exists o, TSOut.Out.explain_exec (JDDomain.Ex wr rds) q = Some o.
  Proof.
    intros L H W. pose proof (reads_legal _ _ _ _ L H W) as G. unfold TSOut.Out.explain_exec.
    destruct (TSOut.legal_dec _) as [G'|N]; [eexists; reflexivity|contradiction].
  Qed.

  Theorem reads_unique p w xs rds xs' rds' : Settled R -> Reads p w xs rds -> Reads p w xs' rds' -> xs = xs' /\ rds = rds'.
  Proof.
    intros S H. revert xs' rds'. induction H as [p|p w x rest xs rds Hr Hl Hs IH]; intros xs' rds' H'.
    - inversion H' as [|p' w' x' rest' xs2 rds2 Hr' Hl' Hs']; [split; reflexivity|]. subst. cbn in Hl'. lia.
    - inversion H' as [p' E1 E2 E3|p' w' x' rest' xs2 rds2 Hr' Hl' Hs' E1 E2 E3]; subst.
      + cbn in Hl. lia.
      + destruct (S _ _ _ _ _ _ [] [] Hr Hr' eq_refl) as (-> & E). rewrite !app_nil_r in E. subst rest'.
        destruct (IH _ _ Hs') as (-> & ->). split; reflexivity.
  Qed.
End Reader.

(** Both lists of reads end where they consumed: [m = c].  So no read of
    such a record skips octets. *)
Theorem reads_no_skip A X (R : list A -> X -> list A -> Prop) p w xs rds :
  Reads A X R p w xs rds -> forall s m c, In (s, m, c) rds -> m = c.
Proof.
  intros H. induction H as [p|p w x rest xs rds _ _ _ IH]; intros s m c I; [destruct I|].
  destruct I as [E|I]; [injection E as _ <- <-; reflexivity|exact (IH _ _ _ I)].
Qed.

(** An example: a reader of a stream of single-octet requests [1], which
    leaves the rest; on [1; 1] it gives the reads (0, 1, 1) and (1, 2, 2). *)
Definition one (w : list nat) (x : nat) (rest : list nat) : Prop := w = x :: rest /\ x = 1.

Theorem one_leaves : Leaves one.
Proof. intros w x rest (-> & _). exists [x]. reflexivity. Qed.

Theorem one_settled : Settled one.
Proof.
  intros w1 x1 r1 w2 x2 r2 z1 z2 (-> & ->) (-> & ->) E. injection E as E. split; [reflexivity|exact E].
Qed.

Theorem one_reads : Reads nat nat one 0 [1; 1] [1; 1] [(0, 1, 1); (1, 2, 2)].
Proof.
  apply (RStep _ _ one 0 [1; 1] 1 [1]); [split; reflexivity|cbn; lia|].
  apply (RStep _ _ one 1 [1] 1 []); [split; reflexivity|cbn; lia|]. exact (RDone _ _ one 2).
Qed.

(** The record of [one_reads], with two writers.  If the writer wrote the
    two octets as two messages, both questions are answered false (MT1,
    and MTDB, which finds the reads aligned).  If it wrote them as one
    message, both are answered true: the reader ends a request inside the
    writer's message, and starts the next one where no message starts. *)
Theorem one_two_messages :
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex [(0, 1); (1, 2)] [(0, 1, 1); (1, 2, 2)]) TSEval.D1.CQC) = Some (TSOut.Out.V_ANSWER false) /\
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex [(0, 1); (1, 2)] [(0, 1, 1); (1, 2, 2)]) TSEval.D1.CQE) = Some (TSOut.Out.V_ANSWER false) /\
  option_map TSOut.Out.contributing (TSOut.Out.explain_exec (JDDomain.Ex [(0, 1); (1, 2)] [(0, 1, 1); (1, 2, 2)]) TSEval.D1.CQC) =
    Some [(TSEval.D1.E_T1, false); (TSEval.D1.E_TDB, false)].
Proof. vm_compute. split; [reflexivity|split; reflexivity]. Qed.

Theorem one_one_message :
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex [(0, 2)] [(0, 1, 1); (1, 2, 2)]) TSEval.D1.CQC) = Some (TSOut.Out.V_ANSWER true) /\
  option_map TSOut.Out.v_all (TSOut.Out.explain_exec (JDDomain.Ex [(0, 2)] [(0, 1, 1); (1, 2, 2)]) TSEval.D1.CQE) = Some (TSOut.Out.V_ANSWER true).
Proof. vm_compute. split; reflexivity. Qed.
