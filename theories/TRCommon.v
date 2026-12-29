(** * SD-2.0-VI: the core, for any version of HTTP

    What [TRMend.CoreN] and [TRSafe.SafeE] say of HTTP/1.1 they say in its
    own terms: the n-th request of a connection, the octets from here to
    there, one message after another.  Here is what is left when those
    terms are taken away.  Nothing in this file knows a version.

    What goes one way between two ends lies on lines, unit after unit.  In
    HTTP/1.1 a connection is one line each way and a unit an octet; where
    there are streams each is a line of its own.  A message is an interval
    of a line.  Each end makes claims about messages: where one begins,
    how far it goes, whether that is all of it, whether it is a final one,
    and for which exchange it is, if that end says so at all.  Beyond that
    there is what is known of how messages came about: which request a
    response was given to, and what a message was made of.

    - [Core]: no two of these contradict each other.
      + [k_line]: claims that share a unit are of one message;
      + [k_answer]: the response to a request is for its exchange;
      + [k_stray]: one given to no request is not taken for an answer;
      + [k_cross]: what is made of a response goes to the request that the
        one behind that response was made of; and if that response is known
        to have been made for none, it is not used as an answer;
      + [k_out]: the ends agree on which final messages lead out of HTTP.
    - [conflict_stays]: a contradiction is there for good, since all of
      this speaks of what has been claimed and not of what is missing.
    - [core_common]: the claims on the lines do not contradict each other
      exactly if there is one account of the messages of which all of them
      are true.  That is [k_line] alone, and not the five together.
    - [core_through]: over any number of intermediaries, whatever is
      spoken on either side of each, a response comes from an answer to a
      request that was made of the one it is given to.

    That something is not contradicted does not say that enough is known;
    what must be known for [core_through] is in its premises.  So a response
    of which nothing says whom it was made for ([Unknown_]) breaks nothing,
    while one known to be made for none ([Stray]) may break [k_cross]:
    [unknown_free].

    Three things are kept apart from the core.
    - [Life]: an exchange has one final message, its last, on any one line.
      It was a clause of the core, and [Core_six] still has it.  In no
      execution there is does it say more than the others ([TRLife]); of
      facts that are of none it does ([TRLife.twice_life]).
    - [Kinds]: a final message is made of a final one.  That an interim
      response was made into a final one is no matter of which message is
      whose; where the ends come to differ over it, the core says so by its
      other conditions ([TRKindEx.turned_kind]).
    - [Core_], the core where some responses may by right answer requests
      that they were not made for, as a cache's do ([May]).  No execution
      here has such; with none, it is the core ([owed_none]). *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Set Default Goal Selector "!".

Section Common.
Context {E L : Type}.
(** Where a message begins. *)
Definition spot : Type := L * nat.
Inductive ext := Part | Whole | Broken.   (* so far; all of it; given up by its sender before that.  A receiver that wants no more of it says [Part]. *)
Record claim := Claim { c_who : option E; c_line : L; c_from : nat; c_to : nat; c_ext : ext; c_last : bool }.
Definition c_at (c : claim) : spot := (c_line c, c_from c).
Definition Some_unit (c : claim) : Prop := c_from c < c_to c.
Inductive fact :=
| Says (c : claim)
| Answers (m q : spot)      (* the response there is given to the request there *)
| Relays (m r : spot)       (* the message there is made of the one there *)
| Own (m : spot)            (* the message there is made of none *)
| Stray (m : spot)          (* the response there is given to no request *)
| Exits (m : spot) (b : bool).  (* one end: with that message the exchange leaves HTTP, or is over without that *)

Definition Meet (c d : claim) : Prop := c_line c = c_line d /\ Nat.max (c_from c) (c_from d) < Nat.min (c_to c) (c_to d).
Definition Within (c d : claim) : Prop := c_ext c = Whole -> c_to d <= c_to c /\ c_ext d <> Broken.
Definition Agree (c d : claim) : Prop := (forall x y, c_who c = Some x -> c_who d = Some y -> x = y) /\ c_from c = c_from d /\ c_last c = c_last d /\ Within c d /\ Within d c.
Record Core (P : fact -> Prop) : Prop := {
  k_line : forall c d, P (Says c) -> P (Says d) -> Meet c d -> Agree c d;
  k_answer : forall m q c d x y, P (Answers m q) -> P (Says c) -> P (Says d) -> c_at c = m -> c_at d = q -> Some_unit c -> Some_unit d -> c_who c = Some x -> c_who d = Some y -> x = y;
  k_cross : forall m q r, P (Answers m q) -> P (Relays m r) -> ~ P (Stray r) /\ forall q', P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q;
  k_stray : forall m c, P (Stray m) -> P (Says c) -> c_at c = m -> Some_unit c -> c_who c = None;
  k_out : forall m b b', P (Exits m b) -> P (Exits m b') -> b = b' }.
Theorem core_less P P' : (forall f, P f -> P' f) -> Core P' -> Core P.
Proof.
  intros H [A B C Z G]. constructor; eauto. intros m q r H1 H2. destruct (C m q r (H _ H1) (H _ H2)) as [N K]. split; [eauto|]. intros q' H3. destruct (K q' (H _ H3)) as [O R]. split; eauto.
Qed.
Corollary conflict_stays P P' : (forall f, P f -> P' f) -> ~ Core P -> ~ Core P'.
Proof. intros H N C. exact (N (core_less _ _ H C)). Qed.

(** What the core had besides. *)
Definition Life (P : fact -> Prop) : Prop := forall c d x, P (Says c) -> P (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> Some_unit c -> Some_unit d -> c_last c = true -> c_from d <= c_from c.
Definition Core_six (P : fact -> Prop) : Prop := Core P /\ Life P.
Theorem six_five P : (Core P -> Life P) -> (Core_six P <-> Core P).
Proof. intros H. split; [now intros [C _]|intros C; exact (conj C (H C))]. Qed.

(** The two halves of [k_cross]. *)
Definition Crossed (P : fact -> Prop) : Prop := forall m q r, P (Answers m q) -> P (Relays m r) -> ~ P (Stray r) /\ forall q', P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q.
Definition Rooted (P : fact -> Prop) : Prop := forall m q r, P (Answers m q) -> P (Relays m r) -> ~ P (Stray r).
Definition Same_ask (P : fact -> Prop) : Prop := forall m q r q', P (Answers m q) -> P (Relays m r) -> P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q.
Lemma crossed_of P : Rooted P -> Same_ask P -> Crossed P.
Proof. intros R S m q r A B. split; [exact (R _ _ _ A B)|]. intros q' D. exact (S _ _ _ _ A B D). Qed.
Lemma core_rooted P : Core P -> Rooted P.
Proof. intros C m q r A B. exact (proj1 (k_cross _ C _ _ _ A B)). Qed.
Lemma core_cross P : Core P -> Same_ask P.
Proof. intros C m q r q' A B D. exact (proj2 (k_cross _ C _ _ _ A B) _ D). Qed.
(** Not of the core: a message handed on as final was final. *)
Definition Kinds (P : fact -> Prop) : Prop := forall m r c d, P (Relays m r) -> P (Says c) -> P (Says d) -> c_at c = m -> c_at d = r -> Some_unit c -> Some_unit d -> c_last c = true -> c_last d = true.
(** Nothing says whom it was made for, nor that it was for none. *)
Definition Unknown_ (P : fact -> Prop) (r : spot) : Prop := ~ P (Stray r) /\ forall q, ~ P (Answers r q).
Theorem unknown_free P : (forall m q r, P (Answers m q) -> P (Relays m r) -> Unknown_ P r) -> Crossed P.
Proof. intros U m q r A B. destruct (U _ _ _ A B) as [N K]. split; [exact N|]. intros q' D. destruct (K _ D). Qed.
(** Where a response may by right answer a request, that it was made of
    another's is no fault: it is left out of what is asked.  [May r q] has
    to come from the rules that give such a right, and not from what an
    intermediary has on its books. *)
Definition Owed (May : spot -> spot -> Prop) (P : fact -> Prop) (f : fact) : Prop := P f /\ match f with Relays m r => ~ exists q, P (Answers m q) /\ May r q | _ => True end.
Definition Core_ (May : spot -> spot -> Prop) (P : fact -> Prop) : Prop := Core (Owed May P).
Theorem owed_none P : Core_ (fun _ _ => False) P <-> Core P.
Proof. split; apply core_less; [|now intros f [H _]]. intros f H. split; [exact H|]. destruct f; try exact I. intros (? & _ & []). Qed.
Theorem owed_less (M M' : spot -> spot -> Prop) P : (forall r q, M r q -> M' r q) -> Core_ M P -> Core_ M' P.
Proof. intros H. apply core_less. intros f [F G]. split; [exact F|]. destruct f; auto. intros (q & A & B). apply G. eauto. Qed.

(** ** One account of all *)
(** A message as it is: how far it goes, or how far at least. *)
Record msg := Msg { g_who : option E; g_line : L; g_from : nat; g_to : nat; g_whole : bool; g_last : bool }.
Definition Apart (g g' : msg) : Prop := g_line g = g_line g' -> Nat.max (g_from g) (g_from g') < Nat.min (g_to g) (g_to g') -> g = g'.
Definition True_of (c : claim) (g : msg) : Prop := c_line c = g_line g /\ c_from c = g_from g /\ c_last c = g_last g /\ c_to c <= g_to g /\ (c_who c = None \/ c_who c = g_who g) /\
  (c_ext c = Whole -> c_to c = g_to g /\ g_whole g = true) /\ (c_ext c = Broken -> g_whole g = false).
Definition One_account (l : list claim) : Prop := exists W : msg -> Prop, (forall g g', W g -> W g' -> Apart g g') /\ forall c, In c l -> Some_unit c -> exists g, W g /\ True_of c g.
Definition Line_ok (l : list claim) : Prop := forall c d, In c l -> In d l -> Meet c d -> Agree c d.
Lemma account_ok l : One_account l -> Line_ok l.
Proof.
  intros (W & Ap & H) c d Ic Id [El M]. destruct (H c Ic ltac:(unfold Some_unit; lia)) as (g & Wg & C1 & C2 & C3 & C4 & C5 & C6 & C7). destruct (H d Id ltac:(unfold Some_unit; lia)) as (g' & Wg' & D1 & D2 & D3 & D4 & D5 & D6 & D7).
  assert (g = g') as <- by (apply (Ap _ _ Wg Wg'); [congruence|lia]). split; [|split; [congruence|split; [congruence|]]].
  - intros x y Ex Ey. destruct C5 as [C5|C5]; [congruence|]. destruct D5 as [D5|D5]; congruence.
  - split; intros Q; [destruct (C6 Q) as [Z Wh]|destruct (D6 Q) as [Z Wh]]; (split; [lia|]); intros B; [rewrite (D7 B) in Wh|rewrite (C7 B) in Wh]; discriminate Wh.
Qed.
Lemma agree_meet c d : c_line c = c_line d -> c_from c = c_from d -> Some_unit c -> Some_unit d -> Meet c d.
Proof. unfold Some_unit, Meet. intros -> ->. split; [reflexivity|lia]. Qed.

(** The account that the claims themselves give: of those that begin at a
    place, the farthest end, and a name and an end where one has it. *)
Hypothesis Ldec : forall a b : L, {a = b} + {a <> b}.
Definition here (l : list claim) (p : spot) : list claim := filter (fun c => (if Ldec (c_line c) (fst p) then true else false) && (c_from c =? snd p) && (c_from c <? c_to c)) l.
Lemma here_in l p c : In c (here l p) <-> In c l /\ c_at c = p /\ Some_unit c.
Proof.
  unfold here, c_at, Some_unit. rewrite filter_In, !andb_true_iff, Nat.eqb_eq, Nat.ltb_lt. destruct p as [a n]. cbn [fst snd]. destruct (Ldec (c_line c) a) as [->|N]; split.
  - intros (I & (_ & <-) & Q). auto.
  - intros (I & [= ->] & Q). auto.
  - intros (_ & (X & _) & _). discriminate X.
  - intros (_ & [= X _] & _). now destruct N.
Qed.
Definition far (l : list claim) : nat := fold_right (fun c n => Nat.max (c_to c) n) 0 l.
Lemma far_in l c : In c l -> c_to c <= far l.
Proof. induction l as [|a l IH]; [intros []|]. intros [->|I]; match goal with |- _ <= far (?x :: ?m) => change (far (x :: m)) with (Nat.max (c_to x) (far m)) end; [lia|]. specialize (IH I). lia. Qed.
Lemma far_is l : l <> [] -> exists c, In c l /\ c_to c = far l.
Proof.
  induction l as [|a l IH]; [intros N; now destruct N|]. intros _. destruct l as [|b l]; [exists a; split; [now left|cbn; lia]|]. destruct IH as (c & I & Q); [discriminate|]. change (far (a :: b :: l)) with (Nat.max (c_to a) (far (b :: l))).
  destruct (Nat.le_gt_cases (c_to a) (far (b :: l))) as [Z|Z]; [exists c; split; [now right|lia]|exists a; split; [now left|lia]].
Qed.
Definition name_ (l : list claim) : option E := fold_right (fun c o => match c_who c with Some x => Some x | None => o end) None l.
Lemma name_in l x : name_ l = Some x -> exists c, In c l /\ c_who c = Some x.
Proof. induction l as [|a l IH]; [discriminate|]. cbn. destruct (c_who a) as [y|] eqn:Q; [intros [= ->]; exists a; auto|]. intros H. destruct (IH H) as (c & I & Z). exists c. auto. Qed.
Lemma name_none l : name_ l = None -> forall c, In c l -> c_who c = None.
Proof. induction l as [|a l IH]; [intros _ c []|]. cbn. destruct (c_who a) as [y|] eqn:Q; [discriminate|]. intros H c [<-|I]; auto. Qed.
Definition wholes (c : claim) : bool := match c_ext c with Whole => true | _ => false end.
Definition the_msg (l : list claim) (c : claim) : msg := let h := here l (c_at c) in Msg (name_ h) (c_line c) (c_from c) (far h) (existsb wholes h) (c_last c).
Theorem ok_account l : Line_ok l -> One_account l.
Proof.
  intros Ok. assert (Hr : forall c d, In c l -> Some_unit c -> In d (here l (c_at c)) -> Agree c d). { intros c d Ic Sc Id. apply here_in in Id as (Id & [= Q1 Q2] & Sd). apply Ok; auto. now apply agree_meet. }
  exists (fun g => exists c, In c l /\ Some_unit c /\ g = the_msg l c). split.
  - intros g g' (c & Ic & Sc & ->) (d & Id & Sd & ->) El Ov. cbn [the_msg g_line g_from g_to] in *.
    assert (Nc : here l (c_at c) <> []) by (intros Z; assert (X : In c (here l (c_at c))) by (now apply here_in); rewrite Z in X; destruct X). assert (Nd : here l (c_at d) <> []) by (intros Z; assert (X : In d (here l (c_at d))) by (now apply here_in); rewrite Z in X; destruct X).
    destruct (far_is _ Nc) as (c1 & I1 & F1). destruct (far_is _ Nd) as (d1 & J1 & G1). apply here_in in I1 as (I1 & [= A1 A2] & S1). apply here_in in J1 as (J1 & [= B1 B2] & T1).
    destruct (Ok c1 d1 I1 J1) as (_ & Fr & _); [split; [congruence|lia]|]. assert (Ea : c_at c = c_at d) by (unfold c_at; congruence).
    destruct (Hr c d Ic Sc) as (_ & _ & La & _); [rewrite Ea; now apply here_in|]. unfold the_msg. rewrite Ea, La. unfold c_at in Ea. injection Ea as -> ->. reflexivity.
  - intros c Ic Sc. exists (the_msg l c). split; [eauto|]. assert (Hc : In c (here l (c_at c))) by (now apply here_in). unfold True_of, the_msg. cbn [g_line g_from g_last g_to g_who g_whole]. do 3 (split; [reflexivity|]). split; [now apply far_in|]. split; [|split].
    + destruct (c_who c) as [x|] eqn:W; [right|now left]. destruct (name_ (here l (c_at c))) as [y|] eqn:N; [|rewrite (name_none _ N _ Hc) in W; discriminate W]. destruct (name_in _ _ N) as (d & Id & Wd). f_equal. exact (proj1 (Hr c d Ic Sc Id) _ _ W Wd).
    + intros W. split; [|apply existsb_exists; exists c; split; [exact Hc|unfold wholes; now rewrite W]]. destruct (far_is (here l (c_at c)) ltac:(intros Z; rewrite Z in Hc; destruct Hc)) as (d & Id & Fd). destruct (Hr c d Ic Sc Id) as (_ & _ & _ & Wi & _). pose proof (proj1 (Wi W)). pose proof (far_in _ _ Hc). lia.
    + intros B. destruct (existsb wholes (here l (c_at c))) eqn:Q; [|reflexivity]. apply existsb_exists in Q as (d & Id & Wd). destruct (Hr c d Ic Sc Id) as (_ & _ & _ & _ & Wi). exfalso. apply (proj2 (Wi ltac:(unfold wholes in Wd; destruct (c_ext d); congruence))). exact B.
Qed.
Theorem core_common l : Line_ok l <-> One_account l.
Proof. split; [apply ok_account|apply account_ok]. Qed.

(** ** From end to end *)
(** Each message of the one side made of the one before it. *)
Inductive Down_from (P : fact -> Prop) : spot -> spot -> Prop :=
| D_here m : Down_from P m m
| D_on m r r' : P (Relays m r) -> Down_from P r r' -> Down_from P m r'.
Inductive Up_from (P : fact -> Prop) : spot -> spot -> Prop :=
| U_here q : Up_from P q q
| U_on q q1 q' : P (Relays q1 q) -> Up_from P q1 q' -> Up_from P q q'.
(** What has to be known: of a response relayed, to which request it was
    given, and of that, what it was made of or that it was made of none. *)
Definition Known (P : fact -> Prop) : Prop := forall m r, P (Relays m r) -> (exists q, P (Answers m q)) -> exists q', P (Answers r q') /\ (P (Own q') \/ exists q0, P (Relays q' q0)).
Theorem core_through P : Core P -> Known P -> forall m r, Down_from P m r -> forall q, P (Answers m q) -> exists q', P (Answers r q') /\ Up_from P q q'.
Proof.
  intros C K m r D. induction D as [m|m r r' Re D IH]; intros q A; [exists q; split; [exact A|constructor]|]. destruct (K _ _ Re (ex_intro _ q A)) as (q1 & A1 & S). destruct (core_cross _ C _ _ _ _ A Re A1) as [No Ro].
  destruct S as [S|(q0 & S)]; [now destruct No|]. rewrite (Ro _ S) in S. destruct (IH _ A1) as (q' & A' & U). exists q'. split; [exact A'|]. exact (U_on P q q1 q' S U).
Qed.
End Common.

(** ** Hop by hop
    What is known of each connection by itself, and what intermediaries
    make of what.  The connections may be of different versions: of each
    only its facts are asked. *)
Section Hops.
Context {H E L : Type}.
Variable P : H -> @fact E L -> Prop.
Variable R : @fact (H * E) (H * L) -> Prop.
Definition on_hop (h : H) (c : @claim E L) : @claim (H * E) (H * L) := Claim (option_map (pair h) (c_who c)) (h, c_line c) (c_from c) (c_to c) (c_ext c) (c_last c).
Definition spot_on (h : H) (m : @spot L) : @spot (H * L) := ((h, fst m), snd m).
Inductive Joined : @fact (H * E) (H * L) -> Prop :=
| J_says h c : P h (Says c) -> Joined (Says (on_hop h c))
| J_answers h m q : P h (Answers m q) -> Joined (Answers (spot_on h m) (spot_on h q))
| J_stray h m : P h (Stray m) -> Joined (Stray (spot_on h m))
| J_exits h m b : P h (Exits m b) -> Joined (Exits (spot_on h m) b)
| J_relays m r : R (Relays m r) -> Joined (Relays m r)
| J_own m : R (Own m) -> Joined (Own m).
Lemma join_says c : Joined (Says c) -> exists h c0, P h (Says c0) /\ c = on_hop h c0.
Proof. intros J. inversion J; subst. eauto. Qed.
Lemma join_answers m q : Joined (Answers m q) -> exists h m0 q0, P h (Answers m0 q0) /\ m = spot_on h m0 /\ q = spot_on h q0.
Proof. intros J. inversion J; subst. eauto 6. Qed.
Lemma join_stray m : Joined (Stray m) -> exists h m0, P h (Stray m0) /\ m = spot_on h m0.
Proof. intros J. inversion J; subst. eauto. Qed.
Lemma join_exits m b : Joined (Exits m b) -> exists h m0, P h (Exits m0 b) /\ m = spot_on h m0.
Proof. intros J. inversion J; subst. eauto. Qed.
Lemma join_relays m r : Joined (Relays m r) -> R (Relays m r).
Proof. intros J. now inversion J. Qed.
Lemma join_own m : Joined (Own m) -> R (Own m).
Proof. intros J. now inversion J. Qed.
Lemma spot_same h h' m m' : spot_on h m = spot_on h' m' -> h = h' /\ m = m'.
Proof. destruct m, m'. unfold spot_on. cbn. intros [= -> -> ->]. auto. Qed.
Lemma at_on h c : c_at (on_hop h c) = spot_on h (c_at c).
Proof. reflexivity. Qed.
Lemma agree_on h c d : Agree (on_hop h c) (on_hop h d) <-> Agree c d.
Proof.
  destruct c as [w l a z e b], d as [w' l' a' z' e' b']. unfold Agree, Within, on_hop. cbn. split; intros (A & B); (split; [|exact B]); intros x y Ex Ey.
  - specialize (A (h, x) (h, y)). rewrite Ex, Ey in A. specialize (A eq_refl eq_refl). now injection A.
  - destruct w as [w|], w' as [w'|]; try discriminate. cbn in *. injection Ex as <-. injection Ey as <-. now rewrite (A _ _ eq_refl eq_refl).
Qed.
Lemma who_on h c x : c_who (on_hop h c) = Some x -> exists y, x = (h, y) /\ c_who c = Some y.
Proof. destruct c as [[w|] l a z e b]; cbn; [intros [= <-]; eauto|discriminate]. Qed.
Theorem hops_core : (forall h, Core (P h)) -> Crossed Joined -> Core Joined.
Proof.
  intros C X. constructor.
  - intros c d Jc Jd M. apply join_says in Jc as (h & c0 & Pc & ->). apply join_says in Jd as (h' & d0 & Pd & ->). destruct M as [M1 M2]. cbn in M1. injection M1 as <- M1. apply agree_on. apply (k_line _ (C h) _ _ Pc Pd). split; [exact M1|exact M2].
  - intros m q c d x y Ja Jc Jd Ec Ed Sc Sd Wc Wd. apply join_answers in Ja as (h & m0 & q0 & Pa & -> & ->). apply join_says in Jc as (h1 & c0 & Pc & ->). apply join_says in Jd as (h2 & d0 & Pd & ->). rewrite at_on in Ec, Ed. apply spot_same in Ec as [-> Ec]. apply spot_same in Ed as [-> Ed].
    apply who_on in Wc as (x0 & -> & Wc). apply who_on in Wd as (y0 & -> & Wd). f_equal. exact (k_answer _ (C h) _ _ _ _ _ _ Pa Pc Pd Ec Ed Sc Sd Wc Wd).
  - exact X.
  - intros m c Ja Jc Ec Sc. apply join_stray in Ja as (h & m0 & Pa & ->). apply join_says in Jc as (h1 & c0 & Pc & ->). rewrite at_on in Ec. apply spot_same in Ec as [-> Ec]. cbn. now rewrite (k_stray _ (C h) _ _ Pa Pc Ec Sc).
  - intros m b b' J1 J2. apply join_exits in J1 as (h & m0 & P1 & ->). apply join_exits in J2 as (h' & m1 & P2 & E'). apply spot_same in E' as [<- <-]. exact (k_out _ (C h) _ _ _ P1 P2).
Qed.
(** And no less is asked: on each connection the same core. *)
Theorem core_hops : (forall h m r, ~ P h (Relays m r)) -> Core Joined -> (forall h, Core (P h)) /\ Crossed Joined.
Proof.
  intros NR C. split; [|exact (k_cross _ C)]. intros h. constructor.
  - intros c d Pc Pd [M1 M2]. apply (agree_on h). apply (k_line _ C _ _ (J_says _ _ Pc) (J_says _ _ Pd)). split; [cbn; now rewrite M1|exact M2].
  - intros m q c d x y Pa Pc Pd Ec Ed Sc Sd Wc Wd. assert (Z : (h, x) = (h, y)); [|now injection Z]. apply (k_answer _ C _ _ _ _ _ _ (J_answers _ _ _ Pa) (J_says _ _ Pc) (J_says _ _ Pd)); rewrite ?at_on; try congruence; try assumption; cbn; [now rewrite Wc|now rewrite Wd].
  - intros m q r _ Pr. destruct (NR _ _ _ Pr).
  - intros m c Pa Pc Ec Sc. pose proof (k_stray _ C _ _ (J_stray _ _ Pa) (J_says _ _ Pc) (f_equal (spot_on h) Ec) Sc) as Z. cbn in Z. destruct (c_who c); [discriminate Z|reflexivity].
  - intros m b b' P1 P2. exact (k_out _ C _ _ _ (J_exits _ _ _ P1) (J_exits _ _ _ P2)).
Qed.
End Hops.
