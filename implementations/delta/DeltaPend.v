(** * IV1044, IV1045, IV1047 to IV1050 (file DeltaPend): a request that is
      under way and of which the length is not known

    [DeltaFact.FPut] gives a request its whole length, so it says what is not
    yet decided when a sender passes on a body as it comes (IV-O445).  Here
    is one fact more, beside those of before, which do not change:

    - [Under (Pend c i a m u)]: request [i] of [c] begins at [a]; its sender
      has made [m] octets of it so far, and has not decided where it ends;
      [u]: it gave it up.  [Fixed f] is a fact of before.  A request is
      [Fixed (FPut c i a n)] from the moment its length is decided, whether
      it was sent to there or not.

    So four places are kept apart, each by its own fact: made (the [m] of
    [Under], or the [n] of [FPut]), sent ([FSent]), taken ([FTook], or
    [Pt] for a part) and decided ([FPut]).  [places_in_order].

    [Laid_g]: [DeltaLaid.Laid] with its clauses on requests for both kinds.
    [Did_g]: the deeds of [DeltaGiveUp.Did_a], and for a request under way
    that so much was put and that it is open there, or cut when given up.
    Nothing is said of a length.

    - [no_desync_g]: [Laid_g], with what a reader has in part, is enough for
      no desync in the sense of SD 2.0;
    - [laid_embeds], [did_embeds], [took_embeds]: facts of before are a case,
      with the same deeds ([did_embeds_h]) and the same octets taken; [no_desync_before]: so
      [DeltaGiveUp.no_desync_up] follows for them.

    The proof does not repeat DeltaCore, DeltaHalf or DeltaGiveUp.  Of a
    history that is given up to [M], [Done_] fills in a length for each
    request under way: the one that is decided later, and one more than was
    made if none is by [M].  This is a means of the proof only: no fact, deed
    or premise names it.  For any pair of implementations.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFXOctets.
From FvHttp Require TRCommon TRDesync TRUnits TRHistMade.
From IVDelta Require Import DeltaFact DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaGiveUp.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation tdeed := (TRDesync.deed line).
Local Abbreviation req c := ((c, ToServer) : line).

(** ** Deeds that say no more than others

    Of a message that is still open, or cut, a desync remains one when more
    of it is known to have been put. *)
Inductive Less {L : Type} (E : TRDesync.deed L -> Prop) : TRDesync.deed L -> Prop :=
| L_same d : E d -> Less E d
| L_open l a z z' e : E (TRDesync.Put l a z' e) -> z <= z' -> Less E (TRDesync.Put l a z TRDesync.Open_)
| L_cut l a z z' : E (TRDesync.Put l a z' TRDesync.Cut) -> z <= z' -> Less E (TRDesync.Put l a z TRDesync.Cut).
Ltac same_ := repeat match goal with H : Less _ ?d |- _ => match d with TRDesync.Put _ _ _ _ => fail 1 | _ => inversion H; clear H; subst end end.
Lemma desync_less {L} (E E' : TRDesync.deed L -> Prop) : (forall d, E d -> Less E' d) -> TRDesync.Desync E -> TRDesync.Desync E'.
Proof.
  intros H [D|[D|[D|D]]].
  - left. destruct D as [l a z e a' z' v P G R|l a z e a' z' v P G R R'|l a z e z' P G R|l a z z' v P G R|l a z z' P G R]; apply H in P, G; same_; inversion P; subst;
      first [eapply TRDesync.DM_inside; [eassumption|eassumption|lia]|eapply TRDesync.DM_across; [eassumption|eassumption|lia|lia]|eapply TRDesync.DM_short; [eassumption|eassumption|lia]|eapply TRDesync.DM_long; [eassumption|eassumption|lia]|eapply TRDesync.DM_cut; [eassumption|eassumption|lia]].
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & P & R & B & C & U & N). apply H in P, B, C, U. same_. inversion P; subst; do 8 eexists; repeat split; try eassumption; lia.
  - right. right. left. destruct D as [m q n n' A B C N|l a z e p n P R B C|m r q q' q0 A B C N|m r q q' A B C|m r q A B].
    + apply H in A, B, C. same_. eapply TRDesync.DA_other; eassumption.
    + apply H in P, B, C. same_. inversion P; subst; (eapply TRDesync.DA_none; [eassumption| |eassumption|eassumption]; lia).
    + apply H in A, B, C. same_. eapply TRDesync.DA_passed; eassumption.
    + apply H in A, B, C. same_. eapply TRDesync.DA_own; eassumption.
    + apply H in A, B. same_. eapply TRDesync.DA_passed_none; eassumption.
  - right. right. right. destruct D as (m & x & y & A & B & N). apply H in A, B. same_. exists m, x, y. auto.
Qed.

(** ** The facts *)
Record pend := Pend { pn_c : conn; pn_no : nat; pn_at : nat; pn_len : nat; pn_up : bool }.
Inductive gfact := Fixed (f : ifact) | Under (p : pend).

Section OF.
Variables (G : nat -> gfact -> Prop) (M : nat).
Definition old (k : nat) (f : ifact) : Prop := G k (Fixed f).
(** A request of which [m] octets are made; [b]: that is all of it. *)
Inductive Ask_ (k : nat) (c : conn) (i a m : nat) : bool -> Prop :=
| K_all : old k (FPut c i a m) -> Ask_ k c i a m true
| K_part u : G k (Under (Pend c i a m u)) -> Ask_ k c i a m false.
(** Of one request at two moments: what is all of it does not change, and no
    part is more. *)
Definition Grows (m : nat) (b : bool) (m' : nat) (b' : bool) : Prop := match b, b' with true, true => m = m' | false, true => m <= m' | true, false => m' <= m | false, false => True end.
Record Laid_g : Prop := mkLaidG {
  (* requests *)
  lg_ask : forall k k' c i a m b i' a' m' b', Ask_ k c i a m b -> Ask_ k' c i' a' m' b' -> 0 < m /\ (i = i' /\ a = a' /\ Grows m b m' b' \/ Order i a m i' a' m');
  lg_first : forall k c a m b, Ask_ k c 0 a m b -> a = 0;
  lg_low : forall k c i j a m b, Ask_ k c i a m b -> j < i -> exists a' n', old k (FPut c j a' n');       (* the ones before it have their ends *)
  lg_next : forall k k' c i a e a' m b, old k (FTook c i a e) -> Ask_ k' c (S i) a' m b -> a' = e;
  lg_took : forall k c i a e, old k (FTook c i a e) -> a < e /\ old k (FPut c i a (e - a)) /\ exists z, old k (FSent c ToServer z) /\ e <= length z;   (* read whole: its end was decided *)
  lg_out : forall k c i a m b, Ask_ k c i a m b -> exists z, old k (FSent c ToServer z) /\ a < length z;
  lg_came : forall k c z, old k (FCame c ToServer z) -> exists z', old k (FSent c ToServer z') /\ length z <= length z' /\ forall x, x < length z' -> exists i a m b, Ask_ k c i a m b /\ a <= x < a + m;
  (* those under way *)
  lg_made : forall k c i a m u z, G k (Under (Pend c i a m u)) -> old k (FSent c ToServer z) -> length z <= a + m;
  lg_on : forall k c i a m u, G k (Under (Pend c i a m u)) -> (u = false /\ exists k' n, old k' (FPut c i a n)) \/ exists m' u', G M (Under (Pend c i a m' u')) /\ m <= m' /\ (u = true -> u' = true /\ m' = m);   (* given up: no octet more is made *)
  lg_one : forall k c i a m u i' a' m' u', G k (Under (Pend c i a m u)) -> G k (Under (Pend c i' a' m' u')) -> i = i' /\ a = a' /\ m = m' /\ u = u';
  lg_fix : forall k c i a n a' m u, old k (FPut c i a n) -> ~ G M (Under (Pend c i a' m u));
  lg_more : forall k c z z' i a m u, G M (Under (Pend c i a m u)) -> old k (FSent c ToServer z) -> old M (FSent c ToServer z') -> length z <= length z';
  (* responses, as before *)
  lg_rsp : forall k k' c p i a t fin p' i' a' t' fin', old k (FGave c p i a t fin) -> old k' (FGave c p' i' a' t' fin') ->
    0 < length t /\ (p = p' /\ i = i' /\ a = a' /\ t = t' /\ fin = fin' \/ Order p a (length t) p' a' (length t'));
  lg_way : forall k k' g p i a t fin, old k (FGoing g) -> old k' (FGave Front p i a t fin) ->
    0 < length (go_text g) /\ (p = go_nth g /\ i = go_no g /\ a = go_at g /\ fin = go_fin g /\ length (go_text g) <= length t /\ go_up g = false \/ Order p a (length t) (go_nth g) (go_at g) (length (go_text g)));
  lg_ways : forall k k' g g', old k (FGoing g) -> old k' (FGoing g') ->
    0 < length (go_text g) /\ (go_nth g = go_nth g' /\ go_no g = go_no g' /\ go_at g = go_at g' /\ go_fin g = go_fin g' \/ Order (go_nth g) (go_at g) (length (go_text g)) (go_nth g') (go_at g') (length (go_text g')));
  lg_read : forall k c p i a e fin, old k (FRead c p i a e fin) -> exists t, old k (FGave c p i a t fin) /\ e = a + length t;
  lg_framed : forall k m j a l b n, old k (FFramed m j a l b n) -> 0 < l /\ exists t, old k (FGave Back m j a t true) /\ l + n <= length t;
  lg_fwd : forall k k' i i' j, old k (FFwd i j) -> old k' (FFwd i' j) -> i = i';
  lg_from : forall k k' k'' p m rd md i a t fin j a' t' fin', old k (FFrom p m rd md) -> old k' (FGave Front p i a t fin) -> old k'' (FGave Back m j a' t' fin') -> exists k0, old k0 (FFwd i j);
  lg_from_way : forall k k' k'' g m rd md j a' t' fin', old k (FFrom (go_nth g) m rd md) -> old k' (FGoing g) -> old k'' (FGave Back m j a' t' fin') -> exists k0, old k0 (FFwd (go_no g) j);
  lg_stays : forall k c p i a t fin, old k (FGave c p i a t fin) -> old M (FGave c p i a t fin);
  lg_come : exists zf zb, old M (FSent Front ToClient zf) /\ old M (FSent Back ToClient zb) /\
    (forall k p i a e fin, old k (FRead Front p i a e fin) -> e <= length zf) /\ (forall k p i a e fin, old k (FRead Back p i a e fin) -> e <= length zb) /\
    forall k m j a l b n, old k (FFramed m j a l b n) -> a + l + n <= length zb;
  lg_shut : forall k k' c z z', old k (FShut c) -> old k (FSent c ToClient z) -> old k' (FSent c ToClient z') -> length z' <= length z;
  lg_back : forall k c z, old k (FCame c ToClient z) -> exists z', old k (FSent c ToClient z') /\ length z <= length z' /\ forall x, x < length z' ->
    (exists p i a t fin, old k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ old k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g) }.

(** ** The deeds *)
Variable Pt : nat -> conn -> dir -> nat -> nat -> nat -> Prop.     (* what a reader has in part, as in DeltaHalf *)
Variable Ab : nat -> conn -> Prop.                                 (* a sender of requests that has closed, as in DeltaGiveUp *)
Inductive Did_g : tdeed -> Prop :=
| DG_old d : Did_a old Pt Ab d -> Did_g d
| DG_put k c i a m u z : G k (Under (Pend c i a m u)) -> old k (FSent c ToServer z) -> Did_g (TRDesync.Put (req c) a (Nat.min (a + m) (length z)) (if u then TRDesync.Cut else TRDesync.Open_))
| DG_asked k c i a m u : G k (Under (Pend c i a m u)) -> Did_g (TRDesync.Asked (req c, a) (who c i))
| DG_behalf k k' i j a m u q : old k (FFwd i j) -> G k' (Under (Pend Back j a m u)) -> Stands old Front i q -> Did_g (TRDesync.Behalf (req Back, a) (req Front, q)).
Definition Took_g : line -> nat -> xid -> Prop := Took_h old Pt.
Definition Unsent_g (l : line) (x : nat) : Prop := TRHistMade.Nowhere Did_g l x.

Hypothesis L : Laid_g.
Hypothesis Ask : forall k c i a z, Pt k c ToServer i a z -> exists m b s, Ask_ k c i a m b /\ old k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Hypothesis Rsp : forall k c i a z, Pt k c ToClient i a z -> exists s, old k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Hypothesis Stop : forall k k' c z z', Ab k c -> old k (FSent c ToServer z) -> old k' (FSent c ToServer z') -> length z' <= length z.

(** Taken, sent, made, decided, in this order. *)
Theorem places_in_order k c i a m u : G k (Under (Pend c i a m u)) ->
  (forall z y, Pt k c ToServer i a y -> old k (FSent c ToServer z) -> y <= a + m) /\ (forall z, old k (FSent c ToServer z) -> length z <= a + m) /\ forall k' n, old k' (FPut c i a n) -> m <= n.
Proof.
  intros U. split; [|split].
  - intros z y P Z. destruct (Ask _ _ _ _ _ P) as (m' & b & s & A & S & R & Ls). pose proof (lg_made L _ _ _ _ _ _ _ U S). lia.
  - intros z Z. exact (lg_made L _ _ _ _ _ _ _ U Z).
  - intros k' n P. destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ (K_part _ _ _ _ _ _ U) (K_all _ _ _ _ _ P)) as (_ & [(_ & _ & Gr)|[]]); [exact Gr|lia..].
Qed.

(** All four, when a connection has one text sent at a moment (a run has: see
    [DeltaPendTab.places]).  What is taken is then not only made but sent. *)
Theorem four_places k c i a m b y z : (forall z', old k (FSent c ToServer z') -> length z' = length z) -> Ask_ k c i a m b -> old k (FSent c ToServer z) -> Pt k c ToServer i a y ->
  y <= length z /\ y <= a + m /\ (b = false -> length z <= a + m) /\ forall k' n, old k' (FPut c i a n) -> m <= n.
Proof.
  intros One A Z P. destruct (Ask _ _ _ _ _ P) as (m' & b' & s & A' & S & R & Ls). rewrite (One _ S) in Ls. split; [exact Ls|]. assert (Le : b = false -> length z <= a + m) by (intros ->; inversion A as [|u U]; subst; exact (lg_made L _ _ _ _ _ _ _ U Z)). split; [|split; [exact Le|]].
  - destruct b; [|specialize (Le eq_refl); lia]. destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ A A') as (_ & [(_ & _ & Gr)|[(Q & _)|(Q & _)]]); [|lia..]. destruct b'; cbn [Grows] in Gr; lia.
  - intros k' n O. destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ A (K_all _ _ _ _ _ O)) as (_ & [(_ & _ & Gr)|[(Q & _)|(Q & _)]]); [|lia..]. destruct b; cbn [Grows] in Gr; lia.
Qed.
(** The same of a request that was read whole. *)
Theorem four_places_whole k c i a e z : (forall z', old k (FSent c ToServer z') -> length z' = length z) -> old k (FTook c i a e) -> old k (FSent c ToServer z) -> e <= length z /\ old k (FPut c i a (e - a)).
Proof. intros One T Z. destruct (lg_took L _ _ _ _ _ T) as (_ & P & s & S & Ls). rewrite (One _ S) in Ls. auto. Qed.
(** Given up is said of what is made: from then on no octet is made, and what
    was made may still be sent.  That nothing more is sent is another thing,
    and holds from the moment the sender has closed ([Ab], by [Stop]). *)
Theorem given_up k c i a m : G k (Under (Pend c i a m true)) -> G M (Under (Pend c i a m true)) /\ forall z, old M (FSent c ToServer z) -> length z <= a + m.
Proof.
  intros U. destruct (lg_on L _ _ _ _ _ _ U) as [(Q & _)|(m' & u' & U' & _ & Q)]; [discriminate Q|]. destruct (Q eq_refl) as (-> & ->). split; [exact U'|]. intros z Z. exact (lg_made L _ _ _ _ _ _ _ U' Z).
Qed.
Theorem closed_sends_none k k' c z z' : (forall x x', old k' (FSent c ToServer x) -> old k (FSent c ToServer x') -> length x' <= length x) -> Ab k c -> old k (FSent c ToServer z) -> old k' (FSent c ToServer z') -> length z' = length z.
Proof. intros Mo A Z Z'. apply Nat.le_antisymm; [exact (Stop _ _ _ _ _ A Z Z')|exact (Mo _ _ Z' Z)]. Qed.

(** ** A means of the proof: a length for each *)
Inductive Done_ (k : nat) : ifact -> Prop :=
| N_old f : old k f -> Done_ k f
| N_later c i a m u k' n : G k (Under (Pend c i a m u)) -> old k' (FPut c i a n) -> Done_ k (FPut c i a n)
| N_never c i a m u m' u' : G k (Under (Pend c i a m u)) -> G M (Under (Pend c i a m' u')) -> Done_ k (FPut c i a (S m')).
Lemma done_other k f : Done_ k f -> (forall c i a n, f <> FPut c i a n) -> old k f.
Proof. intros H N. destruct H; [assumption|destruct (N _ _ _ _ eq_refl)..]. Qed.
(** What it says of a request, for each of both kinds. *)
Lemma done_put k c i a n : Done_ k (FPut c i a n) -> exists m b, Ask_ k c i a m b /\ m <= n /\ (b = true -> m = n) /\
  ((exists k', old k' (FPut c i a n)) \/ exists m' u', G M (Under (Pend c i a m' u')) /\ n = S m').
Proof.
  intros H. inversion H as [f O|c0 i0 a0 m u k' n0 U O|c0 i0 a0 m u m' u' U U']; subst.
  - exists n, true. repeat split; eauto using K_all.
  - exists m, false. split; [eapply K_part; exact U|]. split; [exact (proj2 (proj2 (places_in_order _ _ _ _ _ _ U)) _ _ O)|]. split; [discriminate|]. left. eauto.
  - exists m, false. split; [eapply K_part; exact U|]. split; [|split; [discriminate|right; eauto]].
    destruct (lg_on L _ _ _ _ _ _ U) as [(_ & k' & n & O)|(m2 & u2 & U2 & Lm & _)]; [destruct (lg_fix L _ _ _ _ _ _ _ _ O U')|].
    destruct (lg_one L _ _ _ _ _ _ _ _ _ _ U' U2) as (_ & _ & -> & _). lia.
Qed.
Lemma done_from k c i a m b : Ask_ k c i a m b -> exists n, Done_ k (FPut c i a n) /\ m <= n.
Proof.
  intros [O|u U]; [exists m; split; [apply N_old; exact O|apply le_n]|]. destruct (lg_on L _ _ _ _ _ _ U) as [(_ & k' & n & O)|(m' & u' & U' & Lm & _)].
  - exists n. split; [eapply N_later; eassumption|]. exact (proj2 (proj2 (places_in_order _ _ _ _ _ _ U)) _ _ O).
  - exists (S m'). split; [eapply N_never; eassumption|lia].
Qed.
(** One length for one request, and in their order. *)
Lemma done_two k k' c i a n i' a' n' : Done_ k (FPut c i a n) -> Done_ k' (FPut c i' a' n') -> 0 < n /\ (i = i' /\ a = a' /\ n = n' \/ Order i a n i' a' n').
Proof.
  assert (Lo : forall k k' c i a n i' a' n', Done_ k (FPut c i a n) -> Done_ k' (FPut c i' a' n') -> i < i' -> a + n <= a').
  { intros h h' d j b n0 j' b' n0' P P' Lt. destruct (done_put _ _ _ _ _ P) as (m & x & A & _ & _ & W), (done_put _ _ _ _ _ P') as (m' & x' & A' & _). destruct (lg_low L _ _ _ _ _ _ _ A' Lt) as (a2 & n2 & O).
    destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ A (K_all _ _ _ _ _ O)) as (_ & [(_ & <- & _)|[(Q & _)|(Q & _)]]); [|lia..].
    assert (E : n2 = n0). { destruct W as [(k2 & O')|(m2 & u2 & U2 & _)]; [|destruct (lg_fix L _ _ _ _ _ _ _ _ O U2)]. destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ (K_all _ _ _ _ _ O) (K_all _ _ _ _ _ O')) as (_ & [(_ & _ & Gr)|[(Q & _)|(Q & _)]]); [exact Gr|lia..]. }
    subst n2. destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ (K_all _ _ _ _ _ O) A') as (_ & [(Q & _)|[(_ & Q)|(Q & _)]]); lia. }
  intros P P'. destruct (done_put _ _ _ _ _ P) as (m & x & A & Lm & _ & W), (done_put _ _ _ _ _ P') as (m' & x' & A' & Lm' & _ & W'). destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ A A') as (N & Q). split; [lia|].
  destruct (Nat.lt_trichotomy i i') as [T|[<-|T]].
  - right. left. split; [exact T|]. exact (Lo _ _ _ _ _ _ _ _ _ P P' T).
  - left. destruct Q as [(_ & <- & _)|[(Q & _)|(Q & _)]]; [|lia..]. repeat split. destruct W as [(k2 & O)|(m2 & u2 & U & ->)], W' as [(k2' & O')|(m2' & u2' & U' & ->)].
    + destruct (lg_ask L _ _ _ _ _ _ _ _ _ _ _ (K_all _ _ _ _ _ O) (K_all _ _ _ _ _ O')) as (_ & [(_ & _ & Gr)|[(R & _)|(R & _)]]); [exact Gr|lia..].
    + destruct (lg_fix L _ _ _ _ _ _ _ _ O U').
    + destruct (lg_fix L _ _ _ _ _ _ _ _ O' U).
    + destruct (lg_one L _ _ _ _ _ _ _ _ _ _ U U') as (_ & _ & -> & _). reflexivity.
  - right. right. split; [exact T|]. exact (Lo _ _ _ _ _ _ _ _ _ P' P T).
Qed.
Ltac od := repeat match goal with H : Done_ _ ?f |- _ => match f with FPut _ _ _ _ => fail 1 | _ => apply done_other in H; [|intros; discriminate] end end.
Theorem done_laid : Laid Done_ M.
Proof.
  constructor.
  - exact done_two.
  - intros k c a n P. destruct (done_put _ _ _ _ _ P) as (m & b & A & _). exact (lg_first L _ _ _ _ _ A).
  - intros k c i j a n P Lj. destruct (done_put _ _ _ _ _ P) as (m & b & A & _). destruct (lg_low L _ _ _ _ _ _ _ A Lj) as (a' & n' & O). exists a', n'. apply N_old. exact O.
  - intros k k' c i a e a' n T P. od. destruct (done_put _ _ _ _ _ P) as (m & b & A & _). exact (lg_next L _ _ _ _ _ _ _ _ _ T A).
  - intros k c i a e T. od. destruct (lg_took L _ _ _ _ _ T) as (La & O & z & Z & Lz). split; [exact La|]. split; [apply N_old; exact O|]. exists z. split; [apply N_old; exact Z|exact Lz].
  - intros k c i a n P. destruct (done_put _ _ _ _ _ P) as (m & b & A & _). destruct (lg_out L _ _ _ _ _ _ A) as (z & Z & Lz). exists z. split; [apply N_old; exact Z|exact Lz].
  - intros * A B. od. exact (lg_rsp L _ _ _ _ _ _ _ _ _ _ _ _ _ A B).
  - intros * A B. od. exact (lg_way L _ _ _ _ _ _ _ _ A B).
  - intros * A B. od. exact (lg_ways L _ _ _ _ A B).
  - intros * A. od. destruct (lg_read L _ _ _ _ _ _ _ A) as (t & X & Y). exists t. split; [apply N_old; exact X|exact Y].
  - intros * A. od. destruct (lg_framed L _ _ _ _ _ _ _ A) as (X & t & Y & Z). split; [exact X|]. exists t. split; [apply N_old; exact Y|exact Z].
  - intros * A B. od. exact (lg_fwd L _ _ _ _ _ A B).
  - intros * A B C. od. destruct (lg_from L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B C) as (k0 & X). exists k0. apply N_old. exact X.
  - intros * A B C. od. destruct (lg_from_way L _ _ _ _ _ _ _ _ _ _ _ A B C) as (k0 & X). exists k0. apply N_old. exact X.
  - intros * A. od. apply N_old. exact (lg_stays L _ _ _ _ _ _ _ A).
  - destruct (lg_come L) as (zf & zb & X1 & X2 & X3 & X4 & X5). exists zf, zb. split; [apply N_old; exact X1|]. split; [apply N_old; exact X2|]. split; [|split]; intros * A; od; eauto.
  - intros * A B C. od. exact (lg_shut L _ _ _ _ _ A B C).
  - intros k c w z H. od. destruct w.
    + destruct (lg_back L _ _ _ H) as (z' & Z & Lz & A). exists z'. split; [apply N_old; exact Z|]. split; [exact Lz|]. intros x Lx. destruct (A x Lx) as [(p & i & a & t & fin & X & R)|(g & X & Y & R)]; [left; do 5 eexists; split; [apply N_old; exact X|exact R]|right; exists g; split; [exact X|]; split; [apply N_old; exact Y|exact R]].
    + destruct (lg_came L _ _ _ H) as (z' & Z & Lz & A). exists z'. split; [apply N_old; exact Z|]. split; [exact Lz|]. intros x Lx. destruct (A x Lx) as (i & a & m & b & X & R). destruct (done_from _ _ _ _ _ _ X) as (n & P & Ln). exists i, a, n. split; [exact P|lia].
Qed.
(** ** No desync *)
Definition Ab_ (k : nat) (c : conn) : Prop := Ab k c \/ k = M /\ exists i a m, G M (Under (Pend c i a m true)).
Lemma old_done k f : old k f -> Done_ k f. Proof. apply N_old. Qed.
Lemma did_done d : Did_a old Pt Ab d -> Did_a Done_ Pt Ab_ d.
Proof.
  intros [d0 D|c i a e (k & n & z & P & Z & A & X)].
  - apply DA_did. destruct D as [d0 D|k c w i a z P|k c i a z x P R]; [apply DH_did; exact (did_more _ _ _ old_done D)|eapply DH_got; exact P|eapply DH_used; [exact P|exact R]].
  - apply (DA_up _ _ _ c i a e). exists k, n, z. split; [apply N_old; exact P|]. split; [apply N_old; exact Z|]. split; [left; exact A|exact X].
Qed.
Lemma ask_done k c i a z : Pt k c ToServer i a z -> exists n s, Done_ k (FPut c i a n) /\ Done_ k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s.
Proof. intros P. destruct (Ask _ _ _ _ _ P) as (m & b & s & A & S & R & Ls). destruct (done_from _ _ _ _ _ _ A) as (n & X & Ln). exists n, s. split; [exact X|]. split; [apply N_old; exact S|]. lia. Qed.
Lemma rsp_done k c i a z : Pt k c ToClient i a z -> exists s, Done_ k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, Done_ k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ Done_ k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros P. destruct (Rsp _ _ _ _ _ P) as (s & S & R & [(p & t & fin & X & Y)|(g & X1 & X2 & X3)]); exists s; (split; [apply N_old; exact S|]); (split; [exact R|]); [left; exists p, t, fin; split; [apply N_old; exact X|exact Y]|right; exists g; split; [exact X1|]; split; [apply N_old; exact X2|exact X3]].
Qed.
Lemma stop_done k k' c z z' : Ab_ k c -> Done_ k (FSent c ToServer z) -> Done_ k' (FSent c ToServer z') -> length z' <= length z.
Proof. intros [A|(-> & i & a & m & U)] Z Z'; od; [eapply Stop; eassumption|exact (lg_more L _ _ _ _ _ _ _ _ U Z' Z)]. Qed.
Lemma did_less d : Did_g d -> Less (Did_a Done_ Pt Ab_) d.
Proof.
  intros [d0 D|k c i a m u z U Z|k c i a m u U|k k' i j a m u q W U St].
  - apply L_same, did_done, D.
  - pose proof (lg_made L _ _ _ _ _ _ _ U Z) as Lz. destruct (lg_out L _ _ _ _ _ _ (K_part _ _ _ _ _ _ U)) as (z1 & Z1 & Lo). destruct u.
    + destruct (lg_on L _ _ _ _ _ _ U) as [(Q & _)|(m' & u' & U' & Lm & Q)]; [discriminate Q|]. destruct (Q eq_refl) as (-> & _). destruct (lg_out L _ _ _ _ _ _ (K_part _ _ _ _ _ _ U')) as (zm & Zm & Lm').
      pose proof (lg_more L _ _ _ _ _ _ _ _ U' Z Zm) as Le. pose proof (lg_made L _ _ _ _ _ _ _ U' Zm) as Lk. refine (L_cut _ _ _ _ (length zm) _ _); [|lia]. apply (DA_up _ _ _ c i a (length zm)). exists M, (S m'), zm.
      split; [eapply N_never; exact U'|]. split; [apply N_old; exact Zm|]. split; [right; split; [reflexivity|eauto]|]. split; [reflexivity|]. lia.
    + destruct (done_from _ _ _ _ _ _ (K_part _ _ _ _ _ _ U)) as (n & P & Ln). eapply (L_open _ _ _ _ (Nat.min (a + n) (length z))); [apply DA_did, DH_did; eapply D_put; [exact P|apply N_old; exact Z]|lia].
  - destruct (done_from _ _ _ _ _ _ (K_part _ _ _ _ _ _ U)) as (n & P & Ln). apply L_same, DA_did, DH_did. eapply D_asked. exact P.
  - destruct (done_from _ _ _ _ _ _ (K_part _ _ _ _ _ _ U)) as (n & P & Ln). apply L_same, DA_did, DH_did. eapply D_behalf; [apply N_old; exact W|exact P|exact (stands_more _ _ _ _ _ old_done St)].
Qed.
Lemma took_done l x n : Took_g l x n -> Took_h Done_ Pt l x n.
Proof. intros [l0 x0 n0 T|k c w i a z x0 P R]; [apply TH_took; destruct T; [eapply T_read|eapply T_pass|eapply T_took]; eauto using old_done|eapply TH_half; [exact P|exact R]]. Qed.
(** No octet is had by the filled-in lengths that was not put. *)
Lemma unsent_done l x : Unsent_g l x -> Unsent_a Done_ Pt Ab_ l x.
Proof.
  intros N. apply unsent_a, unsent_h. intros a z e D R. assert (Go : Did old (TRDesync.Put l a z e) -> False) by (intros X; exact (N _ _ _ (DG_old _ (DA_did _ _ _ _ (DH_did _ _ _ X))) R)).
  remember (TRDesync.Put l a z e) as d eqn:Ed. destruct D; try discriminate Ed; injection Ed as <- <- <- <-; od; [|apply Go; first [eapply D_gave; eassumption|eapply D_cut; eassumption|eapply D_going; eassumption]..].
  destruct (done_put _ _ _ _ _ H) as (m & b & A & Lm & Eb & _). destruct A as [O|u U].
  - rewrite (Eb eq_refl) in O. apply Go. eapply D_put; eassumption.
  - pose proof (lg_made L _ _ _ _ _ _ _ U H0) as Lz. refine (N _ _ _ (DG_put _ _ _ _ _ _ _ U H0) _). lia.
Qed.
Theorem no_desync_g : ~ TRUnits.Desync_u Did_g Took_g Unsent_g.
Proof.
  intros D. apply (no_desync_up Done_ M done_laid Pt ask_done rsp_done Ab_ stop_done). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is. destruct D as [D|(l & p & n & T & U)].
  - left. exact (desync_less _ _ did_less D).
  - right. exists l, p, n. split; [exact (took_done _ _ _ T)|exact (unsent_done _ _ U)].
Qed.
(** A request that is given up while its length is not known was read whole
    by nobody; nor is one that is still under way. *)
Theorem under_not_read k k' c i a m u e : G k (Under (Pend c i a m u)) -> old k' (FTook c i a e) -> u = false /\ m <= e - a.
Proof.
  intros U T. destruct (lg_took L _ _ _ _ _ T) as (_ & O & _). split; [|exact (proj2 (proj2 (places_in_order _ _ _ _ _ _ U)) _ _ O)].
  destruct (lg_on L _ _ _ _ _ _ U) as [(E & _)|(m' & u' & U' & _)]; [exact E|destruct (lg_fix L _ _ _ _ _ _ _ _ O U')].
Qed.
End OF.

(** ** The facts of before are a case (IV1050) *)
Definition embed (F : nat -> ifact -> Prop) (k : nat) (g : gfact) : Prop := match g with Fixed f => F k f | Under _ => False end.
Theorem laid_embeds F M : Laid F M -> Laid_g (embed F) M.
Proof.
  intros L. assert (A : forall k c i a m b, Ask_ (embed F) k c i a m b -> b = true /\ F k (FPut c i a m)) by (intros * [O|u []]; auto).
  constructor; try (intros; contradiction).
  - intros * X Y. apply A in X as (-> & X), Y as (-> & Y). exact (ld_ask _ _ L _ _ _ _ _ _ _ _ _ X Y).
  - intros * X. apply A in X as (_ & X). exact (ld_first _ _ L _ _ _ _ X).
  - intros * X Lj. apply A in X as (_ & X). exact (ld_low _ _ L _ _ _ _ _ _ X Lj).
  - intros * T X. apply A in X as (_ & X). exact (ld_next _ _ L _ _ _ _ _ _ _ _ T X).
  - exact (ld_took _ _ L).
  - intros * X. apply A in X as (_ & X). exact (ld_out _ _ L _ _ _ _ _ X).
  - intros k c z H. destruct (ld_all _ _ L _ _ _ _ H) as (z' & Z & Lz & C). exists z'. split; [exact Z|]. split; [exact Lz|]. intros x Lx. destruct (C x Lx) as (i & a & n & P & R). exists i, a, n, true. split; [apply K_all; exact P|exact R].
  - intros * _ [].
  - exact (ld_rsp _ _ L).
  - exact (ld_way _ _ L).
  - exact (ld_ways _ _ L).
  - exact (ld_read _ _ L).
  - exact (ld_framed _ _ L).
  - exact (ld_fwd _ _ L).
  - exact (ld_from _ _ L).
  - exact (ld_from_way _ _ L).
  - exact (ld_stays _ _ L).
  - exact (ld_come _ _ L).
  - exact (ld_shut _ _ L).
  - intros k c z H. exact (ld_all _ _ L _ _ _ _ H).
Qed.
Theorem did_embeds F Pt Ab d : Did_g (embed F) Pt Ab d <-> Did_a F Pt Ab d.
Proof. split; [intros [d0 D|k c i a m u z []|k c i a m u []|k k' i j a m u q _ []]; exact D|intros D; apply DG_old; exact D]. Qed.
Theorem took_embeds F Pt l x n : Took_g (embed F) Pt l x n <-> Took_h F Pt l x n.
Proof. reflexivity. Qed.
Theorem unsent_embeds F Pt Ab l x : Unsent_g (embed F) Pt Ab l x <-> Unsent_a F Pt Ab l x.
Proof. split; intros N a z e D; apply (N a z e), did_embeds; exact D. Qed.
(** Where no sender of requests is said to have closed, these are the deeds of
    DeltaHalf, in which IV-XIII and IV-XIV-B are stated. *)
Theorem did_embeds_h F Pt d : Did_g (embed F) Pt (fun _ _ => False) d <-> Did_h F Pt d.
Proof. rewrite did_embeds. split; [intros [d0 D|c i a e (k & n & z & _ & _ & [] & _)]; exact D|apply DA_did]. Qed.
(** So what was proved of facts of before is had from the theorem here. *)
Theorem no_desync_before F M Pt Ab : Laid F M ->
  (forall k c i a z, Pt k c ToServer i a z -> exists n s, F k (FPut c i a n) /\ F k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s) ->
  (forall k c i a z, Pt k c ToClient i a z -> exists s, F k (FSent c ToClient s) /\ a < z <= length s /\
    ((exists p t fin, F k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ F k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g))) ->
  (forall k k' c z z', Ab k c -> F k (FSent c ToServer z) -> F k' (FSent c ToServer z') -> length z' <= length z) ->
  ~ TRUnits.Desync_u (Did_a F Pt Ab) (Took_h F Pt) (Unsent_a F Pt Ab).
Proof.
  intros L Ask Rsp Stop D. apply (no_desync_g (embed F) M Pt Ab (laid_embeds _ _ L)); [|exact Rsp|exact Stop|].
  - intros k c i a z P. destruct (Ask _ _ _ _ _ P) as (n & s & X & Y). exists n, true, s. split; [apply K_all; exact X|exact Y].
  - apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is. destruct D as [D|(l & p & n & T & U)]; [left; eapply TRDesync.desync_more; [|exact D]; intros d; apply did_embeds|right; exists l, p, n; split; [exact T|apply unsent_embeds; exact U]].
Qed.

(** ** More facts, more deeds (IV1046)

    So what was done by a moment is done when the history goes on: a request
    that is longer now, or decided, takes back nothing that was said of it. *)
Theorem did_g_more (G G' : nat -> gfact -> Prop) Pt Pt' Ab Ab' d : (forall k g, G k g -> G' k g) -> (forall k c w i a z, Pt k c w i a z -> Pt' k c w i a z) -> (forall k c, Ab k c -> Ab' k c) -> Did_g G Pt Ab d -> Did_g G' Pt' Ab' d.
Proof.
  intros H HP HA D. assert (Ho : forall k f, old G k f -> old G' k f) by (intros k f; apply H). destruct D as [d0 [d1 [d2 D|k c w i a z P|k c i a z x P R]|c i a e (k & n & z & P & Z & A & X)]|k c i a m u z U Z|k c i a m u U|k k' i j a m u q W U St].
  - apply DG_old, DA_did, DH_did. exact (did_more _ _ _ Ho D).
  - apply DG_old, DA_did. eapply DH_got. apply HP. exact P.
  - apply DG_old, DA_did. eapply DH_used; [apply HP; exact P|exact R].
  - apply DG_old, (DA_up _ _ _ c i a e). exists k, n, z. auto 8.
  - eapply DG_put; [apply H; exact U|apply H; exact Z].
  - eapply DG_asked. apply H. exact U.
  - eapply DG_behalf; [apply H; exact W|apply H; exact U|exact (stands_more _ _ _ _ _ Ho St)].
Qed.
