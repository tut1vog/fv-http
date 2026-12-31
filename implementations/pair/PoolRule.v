(** * IV1354, IV1355, IV1356 (file PoolRule): ways to keep the ledger of a
      pool of connections

    [PoolRight.Ledger] is what a proxy has to keep.  Here are two ways to do
    so, as rules that speak of what a program does with a connection: when it
    may be taken, when a buffer is emptied, whom an octet may be given to.  No
    rule says whose an octet is, nor that a response belongs to a request.

    First way, [step]: a connection is lent to one request at a time.
    - [alone]: it is not lent while someone has it;
    - [idle]: it is not lent while a response on it is still to be read;
    - [clear]: what is left in its buffer is dropped when it is lent.
    The reader counts: an octet is taken for the response to the first request
    whose response was not yet read to its end.  An octet is given to him who
    has the connection.

    - [lent_right] (IV1354): with the three rules, each octet that was given to
      [o] was taken for a request that was sent for [o];
    - [each_counts] (IV1355): with any two of them only, there is an execution
      where that is not so.  So none can be left out of this set;
    - [queue_right] (IV1356): the second way, [qstep], keeps none of the three.
      Requests for different clients follow each other on one connection
      without waiting, and an octet goes to him whose request is the first in
      the queue when it is taken.  The ledger is right here too.

    So the three together are enough, and none of them is needed of every
    proxy.  No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRRelay TRLink TRMany.
From IVPair Require PoolRight.
Import ListNotations.
Set Default Goal Selector "!".

Section RULES.
(** Whom a request is sent for, and an octet that comes from a server. *)
Variables (O Y : Type).
Record pool := Pool {
  sent : nat -> list O;                  (* on each connection, whom each request was sent for *)
  read : nat -> nat;                     (* how many responses were read to their end *)
  has : nat -> list O;                   (* who has it *)
  buf : nat -> list Y;                   (* taken out of the stream and not dropped *)
  took : list (nat * Y * nat);           (* what was taken, and for the response to which request *)
  gave : list (O * nat * Y) }.
Definition put {A : Type} (f : nat -> A) (c : nat) (v : A) : nat -> A := fun c' => if c' =? c then v else f c'.
Lemma put_at {A : Type} (f : nat -> A) c v : put f c v c = v. Proof. unfold put. now rewrite Nat.eqb_refl. Qed.
Lemma put_off {A : Type} (f : nat -> A) c v c' : c' <> c -> put f c v c' = f c'. Proof. intros N. unfold put. now destruct (Nat.eqb_spec c' c). Qed.
Definition pool0 : pool := Pool (fun _ => []) (fun _ => 0) (fun _ => []) (fun _ => []) [] [].
Definition Right (g : pool) : Prop := forall o c y, In (o, c, y) (gave g) -> exists j, In (c, y, j) (took g) /\ nth_error (sent g c) j = Some o.

(** ** Lent to one at a time *)
Record rules := Rules { alone : bool; idle : bool; clear : bool }.
Inductive step (r : rules) (g : pool) : pool -> Prop :=
| Lend c o : (alone r = true -> has g c = []) -> (idle r = true -> read g c = length (sent g c)) ->
    step r g (Pool (put (sent g) c (sent g c ++ [o])) (read g) (put (has g) c (o :: has g c)) (put (buf g) c (if clear r then [] else buf g c)) (took g) (gave g))
| Take c y : read g c < length (sent g c) -> step r g (Pool (sent g) (read g) (has g) (put (buf g) c (y :: buf g c)) ((c, y, read g c) :: took g) (gave g))
| Done c : read g c < length (sent g c) -> step r g (Pool (sent g) (put (read g) c (S (read g c))) (has g) (buf g) (took g) (gave g))
| Give c o y : In o (has g c) -> In y (buf g c) -> step r g (Pool (sent g) (read g) (has g) (buf g) (took g) ((o, c, y) :: gave g))
| Back c l : incl l (has g c) -> step r g (Pool (sent g) (read g) (put (has g) c l) (buf g) (took g) (gave g)).
Inductive run (r : rules) : pool -> Prop := R0 : run r pool0 | RS g g' : run r g -> step r g g' -> run r g'.
Definition all_rules : rules := Rules true true true.

Record Kept (g : pool) : Prop := mkKept {
  ke_gave : Right g;
  ke_most : forall c, length (sent g c) <= S (read g c) /\ read g c <= length (sent g c);
  ke_has : forall c o, In o (has g c) -> exists l, sent g c = l ++ [o] /\ forall y, In y (buf g c) -> In (c, y, length l) (took g) }.
Lemma grow_nth {A : Type} (l : list A) x j v : nth_error l j = Some v -> nth_error (l ++ [x]) j = Some v.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma kept_step g g' : step all_rules g g' -> Kept g -> Kept g'.
Proof.
  intros S [K1 K2 K3]. destruct S as [c o A I|c y L|c L|c o y H B|c l H]; cbn [all_rules alone idle clear] in *.
  - specialize (A eq_refl). specialize (I eq_refl). split; cbn [gave took sent read has buf].
    + intros o' c' y' J. destruct (K1 _ _ _ J) as (j & T & N). exists j. split; [exact T|]. cbn [sent]. destruct (Nat.eq_dec c' c) as [->|Nc]; [rewrite put_at; now apply grow_nth|rewrite put_off by exact Nc; exact N].
    + intros c'. unfold put. destruct (Nat.eqb_spec c' c) as [->|_]; [rewrite length_app; cbn; lia|apply K2].
    + intros c' o'. unfold put. destruct (Nat.eqb_spec c' c) as [->|_]; [|apply K3]. rewrite A. intros [<-|[]]. exists (sent g c). split; [reflexivity|intros y []].
  - split; cbn [gave took sent read has buf]; [|exact K2|].
    + intros o' c' y' J. destruct (K1 _ _ _ J) as (j & T & N). exists j. split; [now right|exact N].
    + intros c' o' H. destruct (K3 _ _ H) as (l & E & B). exists l. split; [exact E|]. unfold put. destruct (Nat.eqb_spec c' c) as [->|_]; [|intros y' J; right; now apply B].
      intros y' [<-|J]; [left|right; now apply B]. f_equal. destruct (K2 c) as [M _]. rewrite E, length_app in L, M. cbn in L, M. lia.
  - split; cbn [gave took sent read has buf]; [exact K1| |exact K3]. intros c'. specialize (K2 c'). unfold put. destruct (Nat.eqb_spec c' c) as [->|_]; lia.
  - split; cbn [gave took sent read has buf]; [|exact K2|exact K3]. intros o' c' y' [[= <- <- <-]|J]; [|exact (K1 _ _ _ J)]. destruct (K3 _ _ H) as (l & E & T). exists (length l). split; [exact (T _ B)|]. cbn [sent]. rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; cbn [gave took sent read has buf]; [exact K1|exact K2|]. intros c' o'. unfold put. destruct (Nat.eqb_spec c' c) as [->|_]; [intros J; exact (K3 _ _ (H _ J))|apply K3].
Qed.
(** IV1354 *)
Theorem lent_right g : run all_rules g -> Right g.
Proof.
  intros R. apply ke_gave. induction R as [|g g' _ IH S]; [|exact (kept_step _ _ S IH)]. split; cbn; [intros o c y []|intros c; lia|intros c o []].
Qed.

(** ** None can be left out *)
Section Two.
Variables (o1 o2 : O) (y : Y).
Hypothesis Ne : o1 <> o2.
(** The one before has not been answered yet. *)
Lemma no_idle : exists g, run (Rules true false true) g /\ ~ Right g.
Proof.
  eexists. split.
  - refine (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (R0 _) (Lend _ _ 0 o1 _ _)) (Back _ _ 0 [] _)) (Lend _ _ 0 o2 _ _)) (Take _ _ 0 y _)) (Give _ _ 0 o2 y _ _)); cbn; auto; try discriminate; intros ? [].
  - intros X. destruct (X o2 0 y (or_introl eq_refl)) as (j & [[= <-]|[]] & N). cbn in N. congruence.
Qed.
(** Something of the one before is still in the buffer. *)
Lemma no_clear : exists g, run (Rules true true false) g /\ ~ Right g.
Proof.
  eexists. split.
  - refine (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (R0 _) (Lend _ _ 0 o1 _ _)) (Take _ _ 0 y _)) (Done _ _ 0 _)) (Back _ _ 0 [] _)) (Lend _ _ 0 o2 _ _)) (Give _ _ 0 o2 y _ _)); cbn; auto; intros ? [].
  - intros X. destruct (X o2 0 y (or_introl eq_refl)) as (j & [[= <-]|[]] & N). cbn in N. congruence.
Qed.
(** The one before still has the connection. *)
Lemma no_alone : exists g, run (Rules false true true) g /\ ~ Right g.
Proof.
  eexists. split.
  - refine (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (RS _ _ _ (R0 _) (Lend _ _ 0 o1 _ _)) (Done _ _ 0 _)) (Lend _ _ 0 o2 _ _)) (Take _ _ 0 y _)) (Give _ _ 0 o1 y _ _)); cbn; auto; discriminate.
  - intros X. destruct (X o1 0 y (or_introl eq_refl)) as (j & [[= <-]|[]] & N). cbn in N. congruence.
Qed.
(** IV1355 *)
Theorem each_counts r : r <> all_rules -> exists g, run r g /\ ~ Right g.
Proof.
  assert (Less : forall r r' g, (alone r' = true -> alone r = true) -> (idle r' = true -> idle r = true) -> clear r = clear r' -> run r g -> run r' g).
  { intros r1 r2 g A I C. induction 1 as [|g g' _ IH S]; [constructor|]. refine (RS _ _ _ IH _). destruct S; [rewrite C|..]; constructor; auto. }
  destruct r as [[|] [|] [|]]; intros N; try (destruct N; reflexivity).
  - exact no_clear.
  - exact no_idle.
  - destruct no_clear as (g & R & W). exists g. split; [|exact W]. revert R. now apply Less.
  - exact no_alone.
  - destruct no_clear as (g & R & W). exists g. split; [|exact W]. revert R. now apply Less.
  - destruct no_idle as (g & R & W). exists g. split; [|exact W]. revert R. now apply Less.
  - destruct no_clear as (g & R & W). exists g. split; [|exact W]. revert R. now apply Less.
Qed.
End Two.

(** ** A queue *)
Record queue := Queue { q_sent : nat -> list O; q_read : nat -> nat; q_buf : O -> list (nat * Y); q_took : list (nat * Y * nat); q_gave : list (O * nat * Y) }.
Definition queue0 : queue := Queue (fun _ => []) (fun _ => 0) (fun _ => []) [] [].
Definition Q_right (g : queue) : Prop := forall o c y, In (o, c, y) (q_gave g) -> exists j, In (c, y, j) (q_took g) /\ nth_error (q_sent g c) j = Some o.
Inductive qstep (g : queue) : queue -> Prop :=
| QSend c o : qstep g (Queue (put (q_sent g) c (q_sent g c ++ [o])) (q_read g) (q_buf g) (q_took g) (q_gave g))
| QTake c y o f : nth_error (q_sent g c) (q_read g c) = Some o -> f o = (c, y) :: q_buf g o -> (forall o', o' <> o -> f o' = q_buf g o') ->
    qstep g (Queue (q_sent g) (q_read g) f ((c, y, q_read g c) :: q_took g) (q_gave g))
| QDone c : q_read g c < length (q_sent g c) -> qstep g (Queue (q_sent g) (put (q_read g) c (S (q_read g c))) (q_buf g) (q_took g) (q_gave g))
| QGive c y o : In (c, y) (q_buf g o) -> qstep g (Queue (q_sent g) (q_read g) (q_buf g) (q_took g) ((o, c, y) :: q_gave g)).
Inductive qrun : queue -> Prop := Q0 : qrun queue0 | QS g g' : qrun g -> qstep g g' -> qrun g'.
Hypothesis Odec : forall o o' : O, {o = o'} + {o <> o'}.
Lemma queue_kept g : qrun g -> Q_right g /\ forall o c y, In (c, y) (q_buf g o) -> exists j, In (c, y, j) (q_took g) /\ nth_error (q_sent g c) j = Some o.
Proof.
  induction 1 as [|g g' _ [K1 K2] S]; [split; intros o c y []|].
  assert (Go : forall (P : O -> nat -> Y -> Prop) c0 o0, (forall o c y, P o c y -> exists j, In (c, y, j) (q_took g) /\ nth_error (q_sent g c) j = Some o) ->
    forall o c y, P o c y -> exists j, In (c, y, j) (q_took g) /\ nth_error (put (q_sent g) c0 (q_sent g c0 ++ [o0]) c) j = Some o).
  { intros P c0 o0 H o c y J. destruct (H _ _ _ J) as (j & T & N). exists j. split; [exact T|]. destruct (Nat.eq_dec c c0) as [->|Nc]; [rewrite put_at; now apply grow_nth|rewrite put_off by exact Nc; exact N]. }
  destruct S as [c o|c y o f N F1 F2|c L|c y o B].
  - split; [exact (Go (fun o c y => In (o, c, y) (q_gave g)) c o K1)|exact (Go (fun o c y => In (c, y) (q_buf g o)) c o K2)].
  - split; unfold Q_right; cbn [q_gave q_took q_sent q_buf].
    + intros o' c' y' J. destruct (K1 _ _ _ J) as (j & T & E). exists j. split; [now right|exact E].
    + intros o' c' y'. destruct (Odec o' o) as [->|Ne]; [rewrite F1|rewrite F2 by exact Ne]; [intros [[= <- <-]|J]|intros J]; [exists (q_read g c); split; [now left|exact N]| |]; destruct (K2 _ _ _ J) as (j & T & E); exists j; (split; [now right|exact E]).
  - split; [exact K1|exact K2].
  - split; [|exact K2]. intros o' c' y' [[= <- <- <-]|J]; [exact (K2 _ _ _ B)|exact (K1 _ _ _ J)].
Qed.
(** IV1356 *)
Theorem queue_right g : qrun g -> Q_right g.
Proof. intros R. exact (proj1 (queue_kept g R)). Qed.
(** Two requests on one connection, and the first is not answered: what
    [idle] and [alone] do not allow. *)
Theorem queue_waits (o1 o2 : O) : exists g, qrun g /\ q_sent g 0 = [o1; o2] /\ q_read g 0 = 0.
Proof. eexists. split; [exact (QS _ _ (QS _ _ Q0 (QSend _ 0 o1)) (QSend _ 0 o2))|split; reflexivity]. Qed.
End RULES.

(** ** Either way, the ledger *)
Section LEDGER.
Variables (a b : engine).
Variable t : list (jev (many a) b).
Local Abbreviation Oct := (g_X b * nat)%type.
Local Abbreviation Who := (nat * nat)%type.
(** The execution goes by these books: whom a request was sent for, what was
    taken for which response, what was given to whom. *)
Record Goes_by (sent_ : nat -> list Who) (took_ : list (nat * Oct * nat)) (gave_ : list (Who * nat * Oct)) : Prop := mkGoesBy {
  gb_sent : forall c j k i, nth_error (sent_ c) j = Some (k, i) -> Sent_for a b t c j k i;
  gb_took : forall c y p j, In (c, (y, p), j) took_ -> s_takes (g_side b (ups (many a) b c t)) y p j;
  gb_gave : forall k x p i c y p', PoolRight.Given_to a b t k x p i -> drew_ (many a) b t (k, x) p c y p' -> In ((k, i), c, (y, p')) gave_ }.
Lemma books_ledger s k g : (forall o c y, In (o, c, y) g -> exists j, In (c, y, j) k /\ nth_error (s c) j = Some o) -> Goes_by s k g -> PoolRight.Ledger a b t.
Proof. intros W [B1 B2 B3] k0 x p i c y p' Gi Dr. destruct (W _ _ _ (B3 _ _ _ _ _ _ _ Gi Dr)) as (j & T & N). exists j. split; [exact (B2 _ _ _ _ T)|exact (B1 _ _ _ _ N)]. Qed.
Corollary lent_ledger g : run Who Oct all_rules g -> Goes_by (sent _ _ g) (took _ _ g) (gave _ _ g) -> PoolRight.Ledger a b t.
Proof. intros R. exact (books_ledger _ _ _ (lent_right _ _ g R)). Qed.
Corollary queue_ledger g : qrun Who Oct g -> Goes_by (q_sent _ _ g) (q_took _ _ g) (q_gave _ _ g) -> PoolRight.Ledger a b t.
Proof. refine (fun R => books_ledger _ _ _ (queue_right _ _ _ g R)). decide equality; apply Nat.eq_dec. Qed.
End LEDGER.
