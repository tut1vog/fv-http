(** * SD-II-V-I/II: the independent meaning of HCC-X conflicts (one direction, one exchange set)

    The other direction of the U rounds: from a conflict of the frozen
    HCC-X v0.1 to an error of the communication stated without HCC-X.

    The ground truth of one direction is [gt]: the instances the writer
    really generated ([sent]: identity, exchange, view) and, for each
    position the reader took, the instance whose octets it really was
    ([src]; [None]: no generated instance).  The reader's own records
    ([r d]) are facts of its execution: where it took, for which
    exchange, with which view.  [Faithful] says what the observation's
    writer records and delivery evidence must satisfy to be read as
    evidence of that truth:

    - every write record is a generated instance;
    - a write list marked complete lists every generated instance;
    - a take's delivery evidence names the instance it really was;
    - generated identities are unique.

    The errors are statements on the ground truth and the reader's own
    facts only, and do not mention any HCC-X definition:

    - [EMisattr]: the reader took a generated instance for another
      exchange than the one it was generated for;
    - [EAlter]: the reader took it for its exchange with another view
      (views compared by equality);
    - [EDup]: one generated instance taken at two positions;
    - [ESourceless]: a take that is no generated instance.

    [XOne]'s section [Truth] already gives the converse picture for a
    fully recorded direction ([XOne.consistent_history]); here the
    records may be partial and the delivery evidence absent. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne.
Import ListNotations.

Section Err.
  Context {V : Type} (ok : V -> V -> Prop) (ok_refl : forall v, ok v v).

  Record gt := GT { sent : list (@wrec V); src : nat -> option iid }.

  Definition Faithful (d : @dir V) (g : gt) : Prop :=
    (forall y, In y (w d) -> In y (sent g)) /\
    (wc d = true -> forall y, In y (sent g) -> In y (w d)) /\
    (forall x i, In x (r d) -> rs x = Some i -> src g (rp x) = Some i) /\
    NoDup (map wi (sent g)).

  Definition EMisattr (d : @dir V) (g : gt) : Prop :=
    exists x y, In x (r d) /\ In y (sent g) /\ src g (rp x) = Some (wi y) /\ rk x <> wk y.
  Definition EAlter (d : @dir V) (g : gt) : Prop :=
    exists x y, In x (r d) /\ In y (sent g) /\ src g (rp x) = Some (wi y) /\ rk x = wk y /\ wv y <> rv x.
  Definition EDup (d : @dir V) (g : gt) : Prop :=
    exists x x' i, In x (r d) /\ In x' (r d) /\ rp x <> rp x' /\ src g (rp x) = Some i /\ src g (rp x') = Some i.
  Definition ESourceless (d : @dir V) (g : gt) : Prop :=
    exists x, In x (r d) /\ forall y, In y (sent g) -> src g (rp x) <> Some (wi y).

  Theorem misattr_err d g : Faithful d g -> Misattr d -> EMisattr d g.
  Proof. intros (F1 & _ & F3 & _) (x & y & X & Y & S & N). exists x, y. split; [exact X|split; [exact (F1 y Y)|split; [exact (F3 x _ X S)|exact N]]]. Qed.

  Theorem changed_err d g : Faithful d g -> Changed ok d -> EAlter d g.
  Proof.
    intros (F1 & _ & F3 & _) (x & y & X & Y & S & K & N). exists x, y.
    split; [exact X|split; [exact (F1 y Y)|split; [exact (F3 x _ X S)|split; [exact K|]]]]. intros E. apply N. rewrite E. apply ok_refl.
  Qed.

  Theorem dup_err d g : Faithful d g -> Dup d -> EDup d g.
  Proof. intros (_ & _ & F3 & _) (x & y & i & X & Y & P & Sx & Sy). exists x, y, i. split; [exact X|split; [exact Y|split; [exact P|split; [exact (F3 x i X Sx)|exact (F3 y i Y Sy)]]]]. Qed.

  Theorem unwritten_err d g : Faithful d g -> Unwritten d -> ESourceless d g.
  Proof.
    intros (_ & F2 & F3 & _) (C & x & i & X & S & N). exists x. split; [exact X|]. intros y Y E.
    rewrite (F3 x i X S) in E. injection E as E. apply N. rewrite E. apply in_map. exact (F2 C y Y).
  Qed.

  (** An unmatched take: no delivery evidence, and no write of its
      exchange agrees with it.  Whatever octets it really was, it is one
      of the three errors. *)
  Theorem unmatched_err d g : Faithful d g -> Unmatched ok d -> ESourceless d g \/ EMisattr d g \/ EAlter d g.
  Proof.
    intros (_ & F2 & _ & _) (C & x & X & _ & N).
    destruct (src g (rp x)) as [i|] eqn:Si.
    - destruct (in_dec iid_dec i (map wi (sent g))) as [I|I].
      + apply in_map_iff in I as (y & <- & Y). right.
        destruct (okey_dec (wk y) (rk x)) as [K|K].
        * right. exists x, y. split; [exact X|split; [exact Y|split; [exact Si|split; [auto|]]]].
          intros E. apply (N y (F2 C y Y) K). rewrite E. apply ok_refl.
        * left. exists x, y. auto.
      + left. exists x. split; [exact X|]. intros y Y E. rewrite Si in E. injection E as E. apply I. rewrite E. apply in_map. exact Y.
    - left. exists x. split; [exact X|]. intros y Y E. rewrite Si in E. discriminate E.
  Qed.

  (** The whole direction: a direction conflict on a faithful observation
      is an error of the communication. *)
  Theorem dirconflict_err d g : Faithful d g -> DirConflict ok d ->
    EMisattr d g \/ EAlter d g \/ EDup d g \/ ESourceless d g.
  Proof.
    intros F [M|[Cg|[Dp|[U|U]]]].
    - left. exact (misattr_err d g F M).
    - right. left. exact (changed_err d g F Cg).
    - right. right. left. exact (dup_err d g F Dp).
    - right. right. right. exact (unwritten_err d g F U).
    - destruct (unmatched_err d g F U) as [E|[E|E]]; tauto.
  Qed.

  (** Faithfulness is needed: a write list marked complete that leaves out
      the instance the reader really took gives an unwritten take, with
      no error ([IV #845]'s first inaccurate observation has this shape). *)
  Theorem unfaithful_unwritten (v : V) :
    let d := Dir [] [Rd 0 (Some 0) (Some (0, 0)) v] true true in
    let g := GT [Wr (0, 0) (Some 0) v] (fun _ => Some (0, 0)) in
    Unwritten d /\ ~ (EMisattr d g \/ EAlter d g \/ EDup d g \/ ESourceless d g) /\ ~ Faithful d g.
  Proof.
    intros d g. split; [split; [reflexivity|exists (Rd 0 (Some 0) (Some (0, 0)) v), (0, 0); split; [left; reflexivity|split; [reflexivity|intros []]]]|split].
    - intros [(x & y & [<-|[]] & [<-|[]] & _ & N)|[(x & y & [<-|[]] & [<-|[]] & _ & _ & N)|[(x & x' & i & [<-|[]] & [<-|[]] & P & _)|(x & [<-|[]] & N)]]].
      + apply N. reflexivity.
      + apply N. reflexivity.
      + apply P. reflexivity.
      + apply (N (Wr (0, 0) (Some 0) v)); [left; reflexivity|reflexivity].
    - intros (_ & F2 & _ & _). specialize (F2 eq_refl (Wr (0, 0) (Some 0) v) (or_introl eq_refl)). destruct F2.
  Qed.
End Err.

(** ** Orphan responses

    The truth of the server's side: the exchanges whose requests it really
    took ([took]).  Faithful: every response write record is a response
    the server really generated (as above), and a request read list marked
    complete lists every exchange it took.  The error: the server
    generated a response for an exchange whose request it never took. *)
Section Orphan.
  Context {V : Type}.

  Definition FaithfulTook (o : @obs V) (resp : list (@wrec V)) (took : list nat) : Prop :=
    (forall y, In y (w (rsp o)) -> In y resp) /\ (rc (rqs o) = true -> forall k, In k took -> In k (rkeys (rqs o))).

  Definition EOrphanResp (resp : list (@wrec V)) (took : list nat) : Prop :=
    exists y k, In y resp /\ wk y = Some k /\ ~ In k took.

  Lemma somes_in (l : list (option nat)) k : In k (somes l) -> In (Some k) l.
  Proof.
    induction l as [|[a|] l IH]; cbn; [intros []| |].
    - intros [<-|I]; [left; reflexivity|right; exact (IH I)].
    - intros I. right. exact (IH I).
  Qed.

  Theorem orphan_resp_err o resp took : FaithfulTook o resp took ->
    (rc (rqs o) = true /\ exists k, In k (wkeys (rsp o)) /\ ~ In k (rkeys (rqs o))) -> EOrphanResp resp took.
  Proof.
    intros (F1 & F2) (C & k & K & N). unfold wkeys in K. apply somes_in, in_map_iff in K as (y & E & Y).
    exists y, k. split; [exact (F1 y Y)|split; [exact E|]]. intros T. exact (N (F2 C k T)).
  Qed.
End Orphan.

(** Not vacuous: a faithful observation with a misattribution, on views
    compared by equality. *)
Example misattr_inst :
  let d := Dir [Wr (0, 0) (Some 0) 7; Wr (1, 0) (Some 1) 8] [Rd 0 (Some 1) (Some (0, 0)) 7] true true in
  let g := GT [Wr (0, 0) (Some 0) 7; Wr (1, 0) (Some 1) 8] (fun p => if Nat.eqb p 0 then Some (0, 0) else None) in
  Faithful d g /\ Misattr d /\ EMisattr d g.
Proof.
  intros d g. assert (F : Faithful d g).
  { split; [intros y Y; exact Y|split; [intros _ y Y; exact Y|split; [intros x i [<-|[]] E; injection E as <-; reflexivity|]]].
    repeat constructor; cbn; intuition discriminate. }
  assert (M : Misattr d) by (exists (Rd 0 (Some 1) (Some (0, 0)) 7), (Wr (0, 0) (Some 0) 7); repeat split; [left; reflexivity|left; reflexivity|discriminate]).
  split; [exact F|split; [exact M|exact (misattr_err d g F M)]].
Qed.
