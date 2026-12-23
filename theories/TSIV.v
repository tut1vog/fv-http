(** * TD-Σ v0.4: from IV's acceptances to an execution record of D1 (TDS66, TDS69)

    TD-Σ-II-E.  IV states two properties of what an implementation
    accepts, for clients that observe in their own words
    (implementations/interfaces/IVBoth.v, PR #584):

    - [Leaves R]: whatever is accepted from an input [w], what is left is a
      suffix of [w];
    - [Settled R]: what is accepted does not depend on how the input came;
      two acceptances on compatible inputs agree.

    For nginx IV proves [Leaves] ([ngx_leaves]); [Settled] is not proved
    (N8u2).  For HAProxy it proves both on the runs of [QuietReports]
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

    - [reads_legal]: when every acceptance consumes at least one octet,
      the execution is legal, so the execution entry of TD-Σ v0.3 takes it
      ([reads_explained]).  This uses no property of IV: it is about the
      numbers of the record (TDS-F27).
    - [reads_bytes]: with [Leaves], the record is a record of this stream:
      the [i]-th read [(s, m, c)] is an acceptance on the stream from octet
      [s] that leaves the stream from octet [c].  Without [Leaves] a legal
      record need not be one ([jump_legal_not_bytes]).
    - [reads_unique]: with [Settled] (it uses only [Determined], one
      acceptance on one input), two complete records of one input are the
      same.  It does not say that a record exists (TDS-F28).  Without it
      (nginx) the record is one record of the stream, not the record.
    - [reads_scope]: a record of [Reads] consumes the whole input.  A reader
      that stops with input left, refuses or is closed has none, so the
      image of [Reads] is a part of D1 only.

    The correspondence with IV is a parametric proof here and a textual
    one with IVBoth.v; [hap_leaves] and the others are not instantiated
    mechanically (TDS-F29).  HAProxy's [Leaves] and [Settled] hold on the
    runs of [QuietReports], with its premises.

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

(** TD-Σ v0.5 (TDS72): IV-V-A states [Consumes] in
    implementations/interfaces/IVConsume.v; restated here with the same text. *)
Definition Consumes {A X} (R : list A -> X -> list A -> Prop) : Prop := forall w x rest, R w x rest -> length rest < length w.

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

  (** The numbers of the record.  This part does not use [Leaves]: the
      record is legal because [Reads] advances by what it consumed, which is
      a number.  It says nothing about which octets were consumed. *)
  Lemma reads_chain p w xs rds : Reads p w xs rds ->
    JDDomain.RChain p rds /\ forall s m c, In (s, m, c) rds -> c <= p + length w.
  Proof.
    intros H. induction H as [p|p w x rest xs rds Hr Hl Hs (IH1 & IH2)]; [split; [exact I|intros ? ? ? []]|].
    split.
    - cbn. split; [reflexivity|split; [lia|split; [lia|exact IH1]]].
    - intros s m c [E|I]; [injection E as <- <- <-; lia|].
      specialize (IH2 _ _ _ I). lia.
  Qed.

  (** The writer wrote [w] as consecutive messages. *)
  Definition Writes (n : nat) (wr : list (nat * nat)) : Prop := JDDomain.WChain 0 wr /\ JDDomain.wend wr = n.

  Theorem reads_legal w xs rds wr : Reads 0 w xs rds -> Writes (length w) wr -> JDDomain.Legal (JDDomain.Ex wr rds).
  Proof.
    intros H (W & E). destruct (reads_chain _ _ _ _ H) as (C & B).
    split; [exact W|split; [exact C|]]. intros s m c I. cbn [JDDomain.wr JDDomain.rd] in *. rewrite E. exact (B s m c I).
  Qed.

  Theorem reads_explained w xs rds wr q : Reads 0 w xs rds -> Writes (length w) wr ->
    exists o, TSOut.Out.explain_exec (JDDomain.Ex wr rds) q = Some o.
  Proof.
    intros H W. pose proof (reads_legal _ _ _ _ H W) as G. unfold TSOut.Out.explain_exec.
    destruct (TSOut.legal_dec _) as [G'|N]; [eexists; reflexivity|contradiction].
  Qed.

  (** The octets of the record (TDS-F27).  With [Leaves], the [i]-th read
      [(s, m, c)] is the [i]-th acceptance on the stream itself: the reader
      accepted [x] from the input that starts at octet [s] of the stream and
      left the input that starts at octet [c].  So the consumed octets are
      those from [s] to [c] of the stream, and the record is a record of
      this stream, not only a legal list of numbers. *)
  Lemma skipn_prefix (q r : list A) : skipn (length q) (q ++ r) = r.
  Proof. induction q as [|a q IH]; [reflexivity|exact IH]. Qed.

  Lemma reads_bytes_from p w xs rds u : Leaves R -> Reads p w xs rds -> skipn p u = w ->
    forall i s m c x, nth_error rds i = Some (s, m, c) -> nth_error xs i = Some x -> R (skipn s u) x (skipn c u).
  Proof.
    intros L H. revert u. induction H as [p|p w x rest xs rds Hr Hl Hs IH]; intros u U i s m c y Ei Ex.
    - destruct i; discriminate.
    - assert (Hc : skipn (p + (length w - length rest)) u = rest).
      { destruct (L _ _ _ Hr) as (q & ->). rewrite length_app in *.
        replace (length q + length rest - length rest) with (length q) by lia.
        rewrite Nat.add_comm, <- skipn_skipn, U. apply skipn_prefix. }
      destruct i as [|i]; cbn in Ei, Ex.
      + injection Ei as <- <- <-. injection Ex as <-. rewrite U, Hc. exact Hr.
      + exact (IH u Hc i s m c y Ei Ex).
  Qed.

  Theorem reads_bytes w xs rds : Leaves R -> Reads 0 w xs rds ->
    forall i s m c x, nth_error rds i = Some (s, m, c) -> nth_error xs i = Some x -> R (skipn s w) x (skipn c w).
  Proof. intros L H. exact (reads_bytes_from 0 w xs rds w L H eq_refl). Qed.

  (** [Accepted]: the same chain of acceptances, without the side
      condition that each consumes an octet.  With [Consumes] (IV-V-A) the
      side condition is a theorem, so a chain of acceptances is a record
      of [Reads] (TDS72). *)
  Inductive Accepted : nat -> list A -> list X -> list (nat * nat * nat) -> Prop :=
  | ADone p : Accepted p [] [] []
  | AStep p w x rest xs rds :
      R w x rest -> Accepted (p + (length w - length rest)) rest xs rds ->
      Accepted p w (x :: xs) ((p, p + (length w - length rest), p + (length w - length rest)) :: rds).

  Theorem consumes_reads p w xs rds : Consumes R -> Accepted p w xs rds -> Reads p w xs rds.
  Proof.
    intros K H. induction H as [p|p w x rest xs rds Hr Ha IH]; [constructor|].
    apply RStep; [exact Hr|exact (K _ _ _ Hr)|exact IH].
  Qed.

  (** The scope of [Reads] (TDS-F28): a record of [Reads] consumes the whole
      input, one read for each request, and its last read ends at the end
      of the input.  A reader that stops with input left, refuses, or is
      closed has no record of [Reads]. *)
  Theorem reads_scope p w xs rds : Reads p w xs rds ->
    length xs = length rds /\ (w = [] <-> rds = []) /\ (w <> [] -> exists s m, In (s, m, p + length w) rds).
  Proof.
    intros H. induction H as [p|p w x rest xs rds Hr Hl Hs (IH1 & IH2 & IH3)].
    - split; [reflexivity|split; [tauto|intros N; contradiction]].
    - split; [cbn; lia|split; [split; [intros ->; cbn in Hl; lia|discriminate]|intros _]].
      destruct rest as [|a rest].
      + exists p, (p + (length w - 0)). left. cbn. f_equal. f_equal. lia.
      + destruct (IH3 ltac:(discriminate)) as (s & m & I). exists s, m. right.
        replace (p + length w) with (p + (length w - length (a :: rest)) + length (a :: rest)) by lia. exact I.
  Qed.

  (** What [reads_unique] uses of [Settled]: on one input, one acceptance. *)
  Definition Determined : Prop := forall w x1 r1 x2 r2, R w x1 r1 -> R w x2 r2 -> x1 = x2 /\ r1 = r2.

  Theorem settled_determined : Settled R -> Determined.
  Proof.
    intros S w x1 r1 x2 r2 H1 H2. destruct (S _ _ _ _ _ _ [] [] H1 H2 eq_refl) as (-> & E).
    rewrite !app_nil_r in E. split; [reflexivity|exact E].
  Qed.

  (** Two records of [Reads] on the same input are the same (TDS-F28).  It
      does not say that a record exists for every input, nor that every way
      the input arrives gives one. *)
  Theorem reads_unique_determined p w xs rds xs' rds' : Determined -> Reads p w xs rds -> Reads p w xs' rds' -> xs = xs' /\ rds = rds'.
  Proof.
    intros D H. revert xs' rds'. induction H as [p|p w x rest xs rds Hr Hl Hs IH]; intros xs' rds' H'.
    - inversion H' as [|p' w' x' rest' xs2 rds2 Hr' Hl' Hs']; [split; reflexivity|]. subst. cbn in Hl'. lia.
    - inversion H' as [p' E1 E2 E3|p' w' x' rest' xs2 rds2 Hr' Hl' Hs' E1 E2 E3]; subst.
      + cbn in Hl. lia.
      + destruct (D _ _ _ _ _ Hr Hr') as (-> & ->).
        destruct (IH _ _ Hs') as (-> & ->). split; reflexivity.
  Qed.

  Theorem reads_unique p w xs rds xs' rds' : Settled R -> Reads p w xs rds -> Reads p w xs' rds' -> xs = xs' /\ rds = rds'.
  Proof. intros S. apply reads_unique_determined, settled_determined, S. Qed.
End Reader.

(** Both lists of reads end where they consumed: [m = c].  So no read of
    such a record skips octets. *)
Theorem reads_no_skip A X (R : list A -> X -> list A -> Prop) p w xs rds :
  Reads A X R p w xs rds -> forall s m c, In (s, m, c) rds -> m = c.
Proof.
  intros H. induction H as [p|p w x rest xs rds _ _ _ IH]; intros s m c I; [destruct I|].
  destruct I as [E|I]; [injection E as _ <- <-; reflexivity|exact (IH _ _ _ I)].
Qed.

(** [Leaves] is what [reads_bytes] needs (TDS-F27).  The reader [jump]
    accepts [0; 1] and leaves [2], which is not what follows in its input,
    and then accepts [2].  Its record on [0; 1] is legal, but its second
    acceptance is not an acceptance on the stream from octet 1. *)
Inductive jump : list nat -> unit -> list nat -> Prop :=
| J1 : jump [0; 1] tt [2]
| J2 : jump [2] tt [].

Theorem jump_reads : Reads nat unit jump 0 [0; 1] [tt; tt] [(0, 1, 1); (1, 2, 2)].
Proof.
  apply (RStep _ _ jump 0 [0; 1] tt [2]); [constructor|cbn; lia|].
  apply (RStep _ _ jump 1 [2] tt []); [constructor|cbn; lia|]. exact (RDone _ _ jump 2).
Qed.

Theorem jump_legal_not_bytes :
  JDDomain.Legal (JDDomain.Ex [(0, 2)] [(0, 1, 1); (1, 2, 2)]) /\ ~ Leaves jump /\ ~ jump (skipn 1 [0; 1]) tt (skipn 2 [0; 1]).
Proof.
  split; [|split].
  - apply (reads_legal _ _ _ _ _ _ _ jump_reads). split; [cbn; repeat split; lia|reflexivity].
  - intros L. destruct (L _ _ _ J1) as ([|a [|b [|c q]]] & E); discriminate.
  - intros H. inversion H.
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
