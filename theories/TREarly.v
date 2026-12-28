(** * SD-TR: the transaction machine with early answers

    [TRMach] lets an origin answer a request only after it has read it
    whole.  Origins do answer earlier (413, or a head read in part;
    RS-IV), and then [TRMach] refuses an execution in which every response
    went to its own request.  This machine tells three facts apart:

    - [Began c j a]: on connection [c] the origin has begun its [j]-th
      request, at octet [a];
    - [Consumed c j b]: it has read that request whole, to octet [b];
    - [Answered c j s e]: it has written the answer to it.

    An answer depends on [Began] alone.  Whose request it was is told by
    the octet where the reading began ([owner]).

    Nothing here relies on a connection having one request:
    - requests stand on a connection one after another, so an octet
      belongs to at most one ([octet_one], [start_one]);
    - a request begins where one was written: never inside the unread rest
      of another ([rest_unread]);
    - after an early answer nothing else begins on the connection until
      the rest was read, whole ([next_waits]).  Closing it instead is
      always possible.
    [Consumed] says that the end of the request was reached, thrown away
    or not.  A reader that takes another octet for the end has no
    [Consumed], and what it begins next begins where no request does.

    [reading_free]: that a request was not read whole is never by itself
    an error.  [only_place]: once the facts fit together, the one thing that
    can be wrong is an answer placed on another exchange's stream; and
    [placed_right]: an answer that is allowed goes back, by facts of the
    history, to the request of its own stream.

    [same_as_before]: on [TRRun]'s executions, where the origin reads every
    request whole, this machine and [TRMach] accept the same histories. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun.
Import ListNotations.

(** ** Facts *)
Inductive fact :=
| Sent (i c a b : nat)       (* the request of exchange i written on connection c at octets [a, b) *)
| Began (c j a : nat)
| Consumed (c j b : nat)
| Answered (c j s e : nat)   (* at octets [s, e) of the way back *)
| Read_ (c n s e : nat)      (* the gateway's n-th response of connection c, from these octets *)
| Use (i c n : nat)          (* exchange i settled on that response *)
| Swap (i c n : nat)         (* on an answer of the gateway's own in place of it *)
| Own (i : nat)
| Place (i : nat)            (* the first unit of the answer put on stream i *)
| Halt.                      (* somebody stops: a reset, a close, a response or a request given up *)

Inductive source := Of (c n : nat) | Mine_.
Definition msg := (nat * span)%type.  (* a connection, and octets of its way back *)
Record facts := Facts_ {
  f_sent : list (span * (nat * nat));  (* (connection, first octet), (end, exchange) *)
  f_began : list (span * nat);         (* (connection, number), first octet *)
  f_done : list (span * nat);          (* (connection, number), end *)
  f_said : list (msg * nat);           (* octets, number of the request *)
  f_read : list (span * span);         (* (connection, number), octets *)
  f_ans : list (nat * source) }.
Definition no_facts := Facts_ [] [] [] [] [] [].
Definition eqm (x y : msg) : bool := (fst x =? fst y) && eqs (snd x) (snd y).
Lemma eqm_ok x y : eqm x y = true <-> x = y.
Proof. destruct x, y. unfold eqm. cbn [fst snd]. rewrite andb_true_iff, Nat.eqb_eq, eqs_ok. split; [intros [-> ->]; reflexivity|intros [= -> ->]; auto]. Qed.
Definition by_msg {A} (x : msg) (l : list (msg * A)) : option A := option_map snd (find (fun p => eqm (fst p) x) l).
Definition on {A} (c : nat) (p : span * A) : bool := fst (fst p) =? c.

Definition add (w : facts) (x : fact) : facts :=
  let (s, g, d, z, r, n) := w in
  match x with
  | Sent i c a b => Facts_ (s ++ [((c, a), (b, i))]) g d z r n
  | Began c j a => Facts_ s (g ++ [((c, j), a)]) d z r n
  | Consumed c j b => Facts_ s g (d ++ [((c, j), b)]) z r n
  | Answered c j a b => Facts_ s g d (z ++ [((c, (a, b)), j)]) r n
  | Read_ c k a b => Facts_ s g d z (r ++ [((c, k), (a, b))]) n
  | Use i c k => Facts_ s g d z r (n ++ [(i, Of c k)])
  | Swap i _ _ | Own i => Facts_ s g d z r (n ++ [(i, Mine_)])
  | Place _ | Halt => w end.

(** The exchange whose request the origin was reading when it wrote the
    gateway's [n]-th response of connection [c]. *)
Definition owner (w : facts) (c n : nat) : option nat :=
  match by_span (c, n) (f_read w) with
  | Some s => match by_msg (c, s) (f_said w) with
              | Some j => match by_span (c, j) (f_began w) with Some a => option_map snd (by_span (c, a) (f_sent w)) | None => None end
              | None => None end
  | None => None end.
Definition fits (w : facts) (x : fact) : bool :=
  match x with
  | Sent _ c a b => (a <? b) && forallb (fun p => negb (on c p) || (fst (snd p) <=? a)) (f_sent w)
  | Began c j a => is_in (by_span (c, a) (f_sent w)) && negb (is_in (by_span (c, j) (f_began w))) &&
      forallb (fun p => negb (on c p) || (negb (snd p =? a) && is_in (by_span (fst p) (f_done w)))) (f_began w)
  | Consumed c j b => negb (is_in (by_span (c, j) (f_done w))) &&
      match by_span (c, j) (f_began w) with Some a => match by_span (c, a) (f_sent w) with Some (b', _) => b' =? b | None => false end | None => false end
  | Answered c j s e => is_in (by_span (c, j) (f_began w)) && negb (existsb (fun p => (fst (fst p) =? c) && (snd p =? j)) (f_said w)) && negb (is_in (by_msg (c, (s, e)) (f_said w)))
  | Read_ c n s e => is_in (by_msg (c, (s, e)) (f_said w)) && negb (existsb (fun p => on c p && eqs (snd p) (s, e)) (f_read w)) && negb (is_in (by_span (c, n) (f_read w)))
  | Use i c n | Swap i c n => is_in (by_span (c, n) (f_read w)) && negb (is_in (by_nat i (f_ans w)))
  | Own i => negb (is_in (by_nat i (f_ans w)))
  | Place _ | Halt => true end.
Definition right_place (w : facts) (i : nat) : bool :=
  match by_nat i (f_ans w) with
  | Some (Of c n) => match owner w c n with Some k => k =? i | None => false end
  | Some Mine_ => true
  | None => false end.
Definition allowed_ (w : facts) (x : fact) : bool := match x with Place i => right_place w i | _ => fits w x end.
Fixpoint goes (w : facts) (p : list fact) : option facts :=
  match p with [] => Some w | x :: p => if allowed_ w x then goes (add w x) p else None end.
Definition gather (p : list fact) : facts := fold_left add p no_facts.
Definition EOK (p : list fact) : Prop := goes no_facts p <> None.

Lemma goes_app p q : forall w, goes w (p ++ q) = match goes w p with Some w' => goes w' q | None => None end.
Proof. induction p as [|x p IH]; intros w; [reflexivity|]. cbn [app goes]. destruct (allowed_ w x); [apply IH|reflexivity]. Qed.
Lemma goes_gathers p : forall w w', goes w p = Some w' -> w' = fold_left add p w.
Proof. induction p as [|x p IH]; intros w w'; cbn [goes fold_left]; [now intros [= <-]|]. destruct (allowed_ w x); [apply IH|discriminate]. Qed.
Theorem eok_iff p : EOK p <-> forall a x b, p = a ++ x :: b -> allowed_ (gather a) x = true.
Proof.
  unfold EOK, gather. generalize no_facts as w. induction p as [|x p IH]; intros w; cbn [goes].
  - split; [intros _ a x b E; now destruct a|discriminate].
  - destruct (allowed_ w x) eqn:A.
    + rewrite IH. split.
      * intros H [|y a] z b E; injection E as <- E; [now subst|]. cbn [fold_left]. exact (H a z b E).
      * intros H a z b ->. exact (H (x :: a) z b eq_refl).
    + split; [intros N; now destruct N|]. intros H. specialize (H [] x p eq_refl). cbn in H. congruence.
Qed.
Theorem eok_before p q : EOK (p ++ q) -> EOK p.
Proof. unfold EOK. rewrite goes_app. destruct (goes _ p); [discriminate|auto]. Qed.
Lemma eok_last p x : EOK (p ++ [x]) -> EOK p /\ allowed_ (gather p) x = true.
Proof. intros K. split; [exact (eok_before _ _ K)|]. exact (proj1 (eok_iff _) K p x [] eq_refl). Qed.
Lemma eok_dec p : {EOK p} + {~ EOK p}.
Proof. unfold EOK. destruct (goes no_facts p); [left; discriminate|right; auto]. Qed.

(** ** What is gathered is what is in the history *)
Lemma gather_snoc p x : gather (p ++ [x]) = add (gather p) x.
Proof. unfold gather. now rewrite fold_left_app. Qed.
Lemma in_sent c a b i : forall p, In ((c, a), (b, i)) (f_sent (gather p)) <-> In (Sent i c a b) p.
Proof. induction p as [|x p IH] using rev_ind; [cbn; tauto|]. rewrite gather_snoc, in_app_iff, <- IH. destruct (gather p) as [s g d z r n]. destruct x; cbn [add f_sent]; rewrite ?in_app_iff; cbn [In]; intuition congruence. Qed.
Lemma in_began c j a : forall p, In ((c, j), a) (f_began (gather p)) <-> In (Began c j a) p.
Proof. induction p as [|x p IH] using rev_ind; [cbn; tauto|]. rewrite gather_snoc, in_app_iff, <- IH. destruct (gather p) as [s g d z r n]. destruct x; cbn [add f_began]; rewrite ?in_app_iff; cbn [In]; intuition congruence. Qed.
Lemma in_done c j b : forall p, In ((c, j), b) (f_done (gather p)) <-> In (Consumed c j b) p.
Proof. induction p as [|x p IH] using rev_ind; [cbn; tauto|]. rewrite gather_snoc, in_app_iff, <- IH. destruct (gather p) as [s g d z r n]. destruct x; cbn [add f_done]; rewrite ?in_app_iff; cbn [In]; intuition congruence. Qed.
Lemma in_said c s e j : forall p, In ((c, (s, e)), j) (f_said (gather p)) <-> In (Answered c j s e) p.
Proof. induction p as [|x p IH] using rev_ind; [cbn; tauto|]. rewrite gather_snoc, in_app_iff, <- IH. destruct (gather p) as [s0 g d z r n]. destruct x; cbn [add f_said]; rewrite ?in_app_iff; cbn [In]; intuition congruence. Qed.
Lemma in_read c n s e : forall p, In ((c, n), (s, e)) (f_read (gather p)) <-> In (Read_ c n s e) p.
Proof. induction p as [|x p IH] using rev_ind; [cbn; tauto|]. rewrite gather_snoc, in_app_iff, <- IH. destruct (gather p) as [s0 g d z r n0]. destruct x; cbn [add f_read]; rewrite ?in_app_iff; cbn [In]; intuition congruence. Qed.
Lemma in_used i c n : forall p, In (i, Of c n) (f_ans (gather p)) <-> In (Use i c n) p.
Proof. induction p as [|x p IH] using rev_ind; [cbn; tauto|]. rewrite gather_snoc, in_app_iff, <- IH. destruct (gather p) as [s g d z r n0]. destruct x; cbn [add f_ans]; rewrite ?in_app_iff; cbn [In]; intuition congruence. Qed.
Lemma in_mine i : forall p, In (i, Mine_) (f_ans (gather p)) -> In (Own i) p \/ exists c n, In (Swap i c n) p.
Proof.
  induction p as [|x p IH] using rev_ind; [intros []|]. rewrite gather_snoc, in_app_iff. destruct (gather p) as [s g d z r n]. cbn [f_ans] in IH. intros I.
  assert (Q : In (i, Mine_) n \/ x = Own i \/ exists c k, x = Swap i c k).
  { destruct x; cbn [add f_ans] in I; try (left; exact I); apply in_app_or in I as [I|[I|[]]]; try (left; exact I); try discriminate I; injection I as ->; right; [right; eauto|now left]. }
  destruct Q as [Q|[->|(c & k & ->)]]; [destruct (IH Q) as [Z|(c & k & Z)]; [left; now left|right; exists c, k; apply in_or_app; now left]|left; right; now left|right; exists c, k; apply in_elt].
Qed.
Lemma look_span {A} k (l : list (span * A)) v : by_span k l = Some v -> In (k, v) l.
Proof. unfold by_span. destruct (find _ l) as [[k' v']|] eqn:F; [|discriminate]. intros [= <-]. apply find_some in F as [I E]. apply eqs_ok in E. cbn [fst] in E. now subst k'. Qed.
Lemma look_msg {A} k (l : list (msg * A)) v : by_msg k l = Some v -> In (k, v) l.
Proof. unfold by_msg. destruct (find _ l) as [[k' v']|] eqn:F; [|discriminate]. intros [= <-]. apply find_some in F as [I E]. apply eqm_ok in E. cbn [fst] in E. now subst k'. Qed.
Lemma look_nat {A} k (l : list (nat * A)) v : by_nat k l = Some v -> In (k, v) l.
Proof. unfold by_nat. destruct (find _ l) as [[k' v']|] eqn:F; [|discriminate]. intros [= <-]. apply find_some in F as [I E]. apply Nat.eqb_eq in E. cbn [fst] in E. now subst k'. Qed.

(** ** An octet belongs to at most one request *)
Theorem sent_in_order p q i c a b i' a' b' : EOK (p ++ Sent i' c a' b' :: q) -> In (Sent i c a b) p -> a < b /\ b <= a' < b'.
Proof.
  intros K I. pose proof (proj1 (eok_iff _) K p _ q eq_refl) as F. cbn [allowed_ fits] in F. apply andb_true_iff in F as [F1 F2]. apply Nat.ltb_lt in F1. rewrite forallb_forall in F2.
  pose proof (F2 _ (proj2 (in_sent c a b i p) I)) as F3. unfold on in F3. cbn [fst snd] in F3. rewrite Nat.eqb_refl in F3. cbn [negb orb] in F3. apply Nat.leb_le in F3.
  apply in_split in I as (p1 & p2 & ->). rewrite <- app_assoc in K. pose proof (proj1 (eok_iff _) K p1 _ _ eq_refl) as F. cbn [allowed_ fits] in F. apply andb_true_iff in F as [F4 _]. apply Nat.ltb_lt in F4. lia.
Qed.
Lemma two_places {A} (p : list A) x y : In x p -> In y p -> x = y \/ (exists a b, p = a ++ y :: b /\ In x a) \/ (exists a b, p = a ++ x :: b /\ In y a).
Proof.
  intros I J. apply in_split in I as (a & b & ->). apply in_app_or in J as [J|[J|J]]; [right; right; exists a, b; auto|now left|right; left].
  apply in_split in J as (b1 & b2 & ->). exists (a ++ x :: b1), b2. split; [now rewrite <- app_assoc|apply in_elt].
Qed.
Theorem octet_one p i c a b i' a' b' x : EOK p -> In (Sent i c a b) p -> In (Sent i' c a' b') p -> a <= x < b -> a' <= x < b' -> i = i' /\ a = a' /\ b = b'.
Proof.
  intros K I J L L'. destruct (two_places _ _ _ I J) as [E|[(u & v & -> & Q)|(u & v & -> & Q)]].
  - injection E as <- <- <-. auto.
  - destruct (sent_in_order _ _ _ _ _ _ _ _ _ K Q). lia.
  - destruct (sent_in_order _ _ _ _ _ _ _ _ _ K Q). lia.
Qed.
Lemma sent_full p i c a b : EOK p -> In (Sent i c a b) p -> a < b.
Proof. intros K I. apply in_split in I as (u & v & ->). pose proof (proj1 (eok_iff _) K u _ v eq_refl) as F. cbn [allowed_ fits] in F. apply andb_true_iff in F as [F _]. now apply Nat.ltb_lt. Qed.
Theorem start_one p i c a b i' b' : EOK p -> In (Sent i c a b) p -> In (Sent i' c a b') p -> i = i' /\ b = b'.
Proof. intros K I J. pose proof (sent_full _ _ _ _ _ K I). pose proof (sent_full _ _ _ _ _ K J). destruct (octet_one p i c a b i' a b' a K I J ltac:(lia) ltac:(lia)) as (E & _ & E'). auto. Qed.

(** ** What the origin reads *)
Theorem began_at_one p c j a : EOK p -> In (Began c j a) p -> exists i b, In (Sent i c a b) p.
Proof.
  intros K I. apply in_split in I as (u & v & ->). pose proof (proj1 (eok_iff _) K u _ v eq_refl) as F. cbn [allowed_ fits] in F. rewrite !andb_true_iff in F. destruct F as [[F _] _].
  destruct (by_span (c, a) _) as [[b i]|] eqn:E; [|discriminate F]. apply look_span, in_sent in E. exists i, b. apply in_or_app. now left.
Qed.
(** Never inside a request: not inside the rest that an early answer left
    unread. *)
Theorem rest_unread p i c a b j x : EOK p -> In (Sent i c a b) p -> In (Began c j x) p -> ~ a < x < b.
Proof. intros K I J L. destruct (began_at_one _ _ _ _ K J) as (i' & b' & S). pose proof (sent_full _ _ _ _ _ K S). destruct (octet_one p i c a b i' x b' x K I S ltac:(lia) ltac:(lia)) as (_ & E & _). lia. Qed.
(** Before the next begins, each one begun was read to its end. *)
Theorem next_waits p q c j a j' a' : EOK (p ++ Began c j' a' :: q) -> In (Began c j a) p -> a <> a' /\ j <> j' /\ exists i b, In (Sent i c a b) p /\ In (Consumed c j b) p.
Proof.
  intros K I. pose proof (proj1 (eok_iff _) K p _ q eq_refl) as F. cbn [allowed_ fits] in F. rewrite !andb_true_iff, forallb_forall in F. destruct F as [[_ F1] F2].
  pose proof (F2 _ (proj2 (in_began c j a p) I)) as F3. unfold on in F3. cbn [fst snd] in F3. rewrite Nat.eqb_refl in F3. cbn [negb orb] in F3. apply andb_true_iff in F3 as [F3 F4]. apply negb_true_iff, Nat.eqb_neq in F3. split; [exact F3|]. split.
  - intros <-. apply negb_true_iff in F1. rewrite (proj2 (by_span_in (c, j) (f_began (gather p))) (in_map fst _ _ (proj2 (in_began c j a p) I))) in F1. discriminate F1.
  - destruct (by_span (c, j) (f_done (gather p))) as [b|] eqn:E; [|discriminate F4]. apply look_span, in_done in E. pose proof E as E0. apply in_split in E as (u & v & ->). rewrite <- app_assoc in K. pose proof (proj1 (eok_iff _) K u _ _ eq_refl) as G. cbn [allowed_ fits] in G. apply andb_true_iff in G as [_ G].
    destruct (by_span (c, j) (f_began (gather u))) as [a1|] eqn:E1; [|discriminate G]. destruct (by_span (c, a1) _) as [[b1 i]|] eqn:E2; [|discriminate G]. apply Nat.eqb_eq in G. subst b1. apply look_span, in_began in E1. apply look_span, in_sent in E2.
    assert (a1 = a) as ->.
    { change (u ++ Consumed c j b :: v ++ Began c j' a' :: q) with (u ++ (Consumed c j b :: v) ++ Began c j' a' :: q) in K. rewrite app_assoc in K. pose proof (eok_before _ _ K) as K1. destruct (two_places _ _ _ I (in_or_app _ _ _ (or_introl E1))) as [Q|[(u1 & v1 & Q & Q')|(u1 & v1 & Q & Q')]]; [congruence|exfalso|exfalso];
        rewrite Q in K1; pose proof (proj1 (eok_iff _) K1 u1 _ v1 eq_refl) as G; cbn [allowed_ fits] in G; rewrite !andb_true_iff in G; destruct G as [[_ G] _]; apply negb_true_iff in G; apply (proj2 (in_began _ _ _ _)) in Q'; rewrite (proj2 (by_span_in (c, j) (f_began (gather u1))) (in_map fst _ _ Q')) in G; discriminate G. }
    exists i, b. split; [apply in_or_app; now left|exact E0].
Qed.

(** ** Causes *)
Theorem answered_begun p q c j s e : EOK (p ++ Answered c j s e :: q) -> exists a, In (Began c j a) p.
Proof.
  intros K. pose proof (proj1 (eok_iff _) K p _ q eq_refl) as F. cbn [allowed_ fits] in F. rewrite !andb_true_iff in F. destruct F as [[F _] _]. destruct (by_span (c, j) _) as [a|] eqn:E; [|discriminate F]. apply look_span, in_began in E. eauto.
Qed.
(** An answer placed on stream [i] is the gateway's own, or the one that
    the origin wrote for the request that it had begun at the first octet
    of the request of exchange [i]. *)
Definition Chain (p : list fact) (i : nat) : Prop := exists c n s e j a b,
  In (Use i c n) p /\ In (Read_ c n s e) p /\ In (Answered c j s e) p /\ In (Began c j a) p /\ In (Sent i c a b) p.
Theorem placed_right p q i : EOK (p ++ Place i :: q) -> Chain p i \/ In (Own i) p \/ exists c n, In (Swap i c n) p.
Proof.
  intros K. pose proof (proj1 (eok_iff _) K p _ q eq_refl) as F. cbn [allowed_] in F. unfold right_place in F. destruct (by_nat i _) as [[c n|]|] eqn:E; [| |discriminate F]; apply look_nat in E; [left|right; now apply in_mine].
  apply in_used in E. unfold owner in F. destruct (by_span (c, n) _) as [[s e]|] eqn:E1; [|discriminate F]. match type of F with context [by_msg ?q ?l] => destruct (by_msg q l) as [j|] eqn:E2; [|discriminate F] end. destruct (by_span (c, j) _) as [a|] eqn:E3; [|discriminate F].
  destruct (by_span (c, a) _) as [[b k]|] eqn:E4; [|discriminate F]. cbn in F. apply Nat.eqb_eq in F. subst k. apply look_span, in_read in E1. apply look_msg, in_said in E2. apply look_span, in_began in E3. apply look_span, in_sent in E4. exists c, n, s, e, j, a, b. auto 6.
Qed.

(** ** Only a wrong place is an error of attribution *)
Definition placing (x : fact) : bool := match x with Place _ => true | _ => false end.
Definition unplaced (p : list fact) := filter (fun x => negb (placing x)) p.
Lemma gather_unplaced p : gather (unplaced p) = gather p.
Proof. unfold gather. generalize no_facts as w. induction p as [|x p IH]; intros w; [reflexivity|]. unfold unplaced in *. cbn [filter fold_left]. destruct x; cbn [placing negb fold_left]; rewrite IH; try reflexivity. now destruct w. Qed.
Theorem only_place p : EOK p <-> EOK (unplaced p) /\ forall a i b, p = a ++ Place i :: b -> right_place (gather a) i = true.
Proof.
  induction p as [|x p IH] using rev_ind.
  - split; [intros K; split; [exact K|intros a i b E; now destruct a]|intros [K _]; exact K].
  - assert (U : unplaced (p ++ [x]) = unplaced p ++ (if placing x then [] else [x])) by (unfold unplaced; rewrite filter_app; cbn; now destruct (placing x)).
    assert (S : forall w, goes no_facts p = Some w -> w = gather p) by (intros w; apply goes_gathers).
    split.
    + intros K. pose proof (eok_last _ _ K) as [K0 A]. apply IH in K0 as [K1 K2]. split; [|intros a i b E; exact (proj1 (eok_iff _) K a (Place i) b E)].
      rewrite U. destruct (placing x) eqn:P; [now rewrite app_nil_r|]. unfold EOK in *. rewrite goes_app. destruct (goes no_facts (unplaced p)) as [w|] eqn:G; [|congruence]. apply goes_gathers in G. fold (gather (unplaced p)) in G. rewrite gather_unplaced in G. subst w. cbn [goes]. now rewrite A.
    + intros [K1 K2]. assert (K : EOK p) by (apply IH; split; [rewrite U in K1; exact (eok_before _ _ K1)|intros a i b ->; apply (K2 a i (b ++ [x])); now rewrite <- app_assoc]).
      unfold EOK in *. rewrite goes_app. destruct (goes no_facts p) as [w|] eqn:G; [|congruence]. rewrite (S w eq_refl). cbn [goes]. assert (A : allowed_ (gather p) x = true); [|now rewrite A].
      destruct (placing x) eqn:P; [destruct x; try discriminate P; exact (K2 p i [] eq_refl)|]. rewrite U in K1. apply eok_last in K1 as [_ A]. now rewrite gather_unplaced in A.
Qed.
(** To have read a request whole matters only if another one begins on the
    same connection afterwards. *)
Definition begins_on (c : nat) (x : fact) : bool := match x with Began c' _ _ => c' =? c | _ => false end.
Definition same_but (w w' : facts) (c : nat) : Prop := f_sent w = f_sent w' /\ f_began w = f_began w' /\ f_said w = f_said w' /\ f_read w = f_read w' /\ f_ans w = f_ans w' /\
  forall k, (fst k <> c -> by_span k (f_done w) = by_span k (f_done w')) /\ (is_in (by_span k (f_done w')) = true -> is_in (by_span k (f_done w)) = true).
Lemma by_span_more {A} k (l : list (span * A)) k' x : by_span k (l ++ [(k', x)]) = match by_span k l with Some v => Some v | None => if eqs k' k then Some x else None end.
Proof. unfold by_span. rewrite find_more. destruct (find _ l) as [[? ?]|]; [reflexivity|]. cbn. now destruct (eqs k' k). Qed.
Lemma forallb_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intros E. induction l as [|x l IH]; [reflexivity|]. cbn. now rewrite E, IH. Qed.
Theorem reading_free p c j b q : EOK (p ++ Consumed c j b :: q) -> existsb (begins_on c) q = false -> (forall b', ~ In (Consumed c j b') q) -> EOK (p ++ q).
Proof.
  unfold EOK. rewrite !goes_app. destruct (goes no_facts p) as [w0|]; [|auto]. cbn [goes]. destruct (allowed_ w0 _); [|intros N; now destruct N]. intros K Nb Nc.
  assert (G : forall q w w', same_but w w' c -> (forall j', j' <> j -> by_span (c, j') (f_done w) = by_span (c, j') (f_done w')) -> existsb (begins_on c) q = false -> (forall b', ~ In (Consumed c j b') q) -> goes w q <> None -> goes w' q <> None).
  { clear. induction q as [|x q IH]; intros w w' S D Nb Nc K; [discriminate|]. cbn [existsb] in Nb. apply orb_false_iff in Nb as [Nx Nb]. cbn [goes] in *. destruct S as (S1 & S2 & S3 & S4 & S5 & S6).
    assert (A : allowed_ w' x = allowed_ w x).
    { destruct x as [i c1 a b1|c1 j1 a|c1 j1 b1|c1 j1 s e|c1 n s e|i c1 n|i c1 n|i|i|]; cbn [allowed_ fits]; unfold right_place, owner; rewrite <- ?S1, <- ?S2, <- ?S3, <- ?S4, <- ?S5; try reflexivity.
      - cbn in Nx. apply Nat.eqb_neq in Nx. apply (f_equal (andb _)). apply forallb_ext. intros [[c2 j2] a2]. unfold on. cbn [fst snd]. destruct (Nat.eqb_spec c2 c1) as [->|]; [|reflexivity]. cbn [negb orb]. now rewrite (proj1 (S6 (c1, j2)) Nx).
      - assert (Q : by_span (c1, j1) (f_done w') = by_span (c1, j1) (f_done w)); [|now rewrite Q]. destruct (Nat.eq_dec c1 c) as [->|N]; [|symmetry; exact (proj1 (S6 (c1, j1)) N)]. symmetry. apply D. intros ->. exact (Nc b1 (or_introl eq_refl)). }
    rewrite A. destruct (allowed_ w x); [|exact K]. refine (IH _ _ _ _ Nb (fun b' I => Nc b' (or_intror I)) K).
    - destruct w as [s g d z r n], w' as [s' g' d' z' r' n']. cbn [f_sent f_began f_done f_said f_read f_ans] in *. subst s' g' z' r' n'.
      destruct x; cbn [add]; repeat (split; [reflexivity|]); try exact S6. cbn [f_done]. intros k. rewrite !by_span_more. destruct (S6 k) as [T1 T2]. split.
      + intros N. now rewrite (T1 N).
      + destruct (by_span k d') as [v|]; [intros _; specialize (T2 eq_refl); destruct (by_span k d); [reflexivity|discriminate T2]|]. destruct (by_span k d); [reflexivity|auto].
    - intros j' N. destruct w as [s g d z r n], w' as [s' g' d' z' r' n']. cbn [f_done] in *. destruct x; cbn [add f_done]; auto. rewrite !by_span_more. now rewrite (D j' N). }
  apply (G q (add w0 (Consumed c j b)) w0); auto.
  - destruct w0 as [s g d z r n]. cbn [add]. repeat (split; [reflexivity|]). cbn [f_done]. intros k. rewrite by_span_more. split.
    + intros N. destruct (by_span k d); [reflexivity|]. destruct (eqs (c, j) k) eqn:E; [|reflexivity]. apply eqs_ok in E. subst k. now destruct N.
    + intros I. now destruct (by_span k d).
  - intros j' N. destruct w0 as [s g d z r n]. cbn [add f_done]. rewrite by_span_more. destruct (by_span (c, j') d); [reflexivity|]. destruct (eqs (c, j) (c, j')) eqn:E; [|reflexivity]. apply eqs_ok in E. injection E as ->. now destruct N.
Qed.

(** ** The first round's histories *)
Definition as_facts (x : commit) : list fact :=
  match x with
  | Ev (EFwd i _ a b) => [Sent i 0 a b]
  | Ev (ETake j a b) => [Began 0 j a; Consumed 0 j b]
  | Ev (ESaid j a b) => [Answered 0 j a b]
  | Ev (EGot n a b) => [Read_ 0 n a b]
  | Ev (ERelay i n) => [Use i 0 n]
  | Ev (EReplace i n) => [Swap i 0 n]
  | Ev (EOwn i) | Nt (NFail i) => [Own i]
  | Put i => [Place i]
  | Nt (NDrop _ _) | Quit _ _ | Shut | Left _ => [Halt] end.
Definition all_facts (p : list commit) : list fact := flat_map as_facts p.
Definition based (b : basis) : source := match b with From n => Of 0 n | Mine => Mine_ end.
Definition lift (m : store) : facts := Facts_
  (map (fun p => ((0, fst (fst p)), (snd (fst p), snd p))) (m_sent m)) (map (fun p => ((0, fst p), fst (snd p))) (m_took m)) (map (fun p => ((0, fst p), snd (snd p))) (m_took m))
  (map (fun p => ((0, fst p), snd p)) (m_said m)) (map (fun p => ((0, fst p), snd p)) (m_got m)) (map (fun p => (fst p, based (snd p))) (m_ans m)).
Definition InOrder (l : list (span * nat)) : Prop := forall u a b i v, l = u ++ ((a, b), i) :: v -> a < b /\ forall a' b' i', In ((a', b'), i') u -> b' <= a.
Record Fine (m : store) : Prop := { fi_sent : InOrder (m_sent m); fi_took : forall j s, In (j, s) (m_took m) -> In s (map fst (m_sent m)) }.

Lemma order_app l z : InOrder (l ++ z) -> InOrder l.
Proof. intros H u a b i v ->. apply (H u a b i (v ++ z)). now rewrite <- app_assoc. Qed.
Lemma order_snoc l a b i : InOrder l -> a < b -> (forall a' b' i', In ((a', b'), i') l -> b' <= a) -> InOrder (l ++ [((a, b), i)]).
Proof.
  intros H L K u a1 b1 i1 v E. destruct v as [|z v] using rev_ind.
  - apply app_inj_tail in E as [<- [= <- <- <-]]. auto.
  - change (l ++ [((a, b), i)] = u ++ (((a1, b1), i1) :: v) ++ [z]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [-> _]. exact (H u a1 b1 i1 v eq_refl).
Qed.
Lemma order_start l a b i b' i' : InOrder l -> In ((a, b), i) l -> In ((a, b'), i') l -> b = b' /\ i = i'.
Proof.
  intros H I J. destruct (two_places _ _ _ I J) as [E|[(u & v & E & Q)|(u & v & E & Q)]]; [injection E; auto|exfalso|exfalso]; pose proof (proj2 (H _ _ _ _ _ E) _ _ _ Q);
    apply in_split in Q as (u1 & u2 & ->); rewrite <- app_assoc in E; pose proof (proj1 (H _ _ _ _ _ E)); lia.
Qed.
Lemma lift_num {X V} (v : X -> V) j (l : list (nat * X)) : by_span (0, j) (map (fun p => ((0, fst p), v (snd p))) l) = option_map v (by_nat j l).
Proof. unfold by_span, by_nat. induction l as [|[k x] l IH]; [reflexivity|]. cbn [map find fst snd]. change (eqs (0, k) (0, j)) with (k =? j). destruct (k =? j); [reflexivity|exact IH]. Qed.
Lemma lift_msg s (l : list (span * nat)) : by_msg (0, s) (map (fun p => ((0, fst p), snd p)) l) = by_span s l.
Proof. unfold by_msg, by_span. induction l as [|[k x] l IH]; [reflexivity|]. cbn [map find fst snd]. change (eqm (0, k) (0, s)) with (eqs k s). destruct (eqs k s); [reflexivity|exact IH]. Qed.
Lemma lift_ans i (l : list (nat * basis)) : by_nat i (map (fun p => (fst p, based (snd p))) l) = option_map based (by_nat i l).
Proof. unfold by_nat. induction l as [|[k x] l IH]; [reflexivity|]. cbn [map find fst snd]. destruct (k =? i); [reflexivity|exact IH]. Qed.
Lemma lift_sent m a b i : InOrder (m_sent m) -> (by_span (0, a) (f_sent (lift m)) = Some (b, i) <-> In ((a, b), i) (m_sent m)).
Proof.
  intros H. split.
  - intros E. apply look_span in E. apply in_map_iff in E as ([[a1 b1] i1] & E & I). cbn in E. now injection E as -> -> ->.
  - intros I. destruct (by_span (0, a) (f_sent (lift m))) as [[b1 i1]|] eqn:E.
    + apply look_span in E. apply in_map_iff in E as ([[a2 b2] i2] & E & J). cbn in E. injection E as -> -> ->. destruct (order_start _ _ _ _ _ _ H I J) as [-> ->]. reflexivity.
    + assert (N : is_in (by_span (0, a) (f_sent (lift m))) = true) by (apply by_span_in; apply in_map_iff; exists ((0, a), (b, i)); split; [reflexivity|]; apply in_map_iff; exists ((a, b), i); auto). rewrite E in N. discriminate N.
Qed.
Lemma is_map {A B} (f : A -> B) o : is_in (option_map f o) = is_in o.
Proof. now destruct o. Qed.
Lemma existsb_map {A B} (f : A -> B) g l : existsb g (map f l) = existsb (fun x => g (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma lift_owner m n : Fine m -> owner (lift m) 0 n = belongs m n.
Proof.
  intros [H1 H2]. unfold owner, belongs. cbn [lift f_read f_said f_began]. rewrite (lift_num (X:=span) (fun x => x)). destruct (by_nat n (m_got m)) as [s|]; [|reflexivity]. cbn [option_map]. rewrite lift_msg. destruct (by_span s (m_said m)) as [j|]; [|reflexivity].
  rewrite (lift_num (X:=span) (@fst nat nat)). destruct (by_nat j (m_took m)) as [[a b]|] eqn:E; [|reflexivity]. cbn [option_map fst]. apply look_nat, H2 in E. apply in_map_iff in E as ([s1 i] & E & I). cbn in E. subst s1.
  rewrite (proj2 (lift_sent m a b i H1) I). cbn [option_map snd]. destruct (by_span (a, b) (m_sent m)) as [i'|] eqn:Q.
  - apply look_span in Q. now rewrite (proj2 (order_start _ _ _ _ _ _ H1 I Q)).
  - assert (N : is_in (by_span (a, b) (m_sent m)) = true) by (apply by_span_in; exact (in_map fst _ _ I)). rewrite Q in N. discriminate N.
Qed.
Lemma lift_settle m i b : (if negb (is_in (by_nat i (f_ans (lift m)))) then Some (Facts_ (f_sent (lift m)) (f_began (lift m)) (f_done (lift m)) (f_said (lift m)) (f_read (lift m)) (f_ans (lift m) ++ [(i, based b)])) else None) = option_map lift (settle_on m i b).
Proof. cbn [lift f_ans]. rewrite lift_ans, is_map. unfold settle_on. destruct (is_in (by_nat i (m_ans m))); [reflexivity|]. cbn [negb option_map]. unfold lift. cbn [m_sent m_took m_said m_got m_ans f_sent f_began f_done f_said f_read f_ans]. now rewrite map_app. Qed.
Lemma fine_settle m i b m' : settle_on m i b = Some m' -> Fine m -> Fine m'.
Proof. unfold settle_on. destruct (is_in _); [discriminate|]. intros [= <-] [H1 H2]. constructor; assumption. Qed.
(** One commit: this machine goes on as [TRMach] does, if what is written
    upstream is in order. *)
Definition orderly (m : store) (x : commit) : bool :=
  match x with Ev (EFwd _ _ a b) => (a <? b) && forallb (fun p => snd (fst p) <=? a) (m_sent m) | _ => true end.
Lemma took_new m j a b : Fine m -> goes (lift m) [Began 0 j a; Consumed 0 j b] =
  if is_in (by_span (a, b) (m_sent m)) && negb (existsb (fun p => eqs (snd p) (a, b)) (m_took m)) && negb (is_in (by_nat j (m_took m)))
  then Some (lift (Store (m_sent m) (m_took m ++ [(j, (a, b))]) (m_said m) (m_got m) (m_ans m))) else None.
Proof.
  intros Fm. pose proof Fm as [H1 H2]. cbn [goes allowed_].
  assert (Fr : is_in (by_span (0, j) (f_began (lift m))) = is_in (by_nat j (m_took m))) by (cbn [lift f_began]; rewrite (lift_num (X:=span) (@fst nat nat)); apply is_map).
  assert (Dn : is_in (by_span (0, j) (f_done (lift m))) = is_in (by_nat j (m_took m))) by (cbn [lift f_done]; rewrite (lift_num (X:=span) (@snd nat nat)); apply is_map).
  destruct (is_in (by_nat j (m_took m))) eqn:J.
  { cbn [fits]. rewrite Fr. rewrite !andb_false_r. reflexivity. }
  assert (Al : forallb (fun p => negb (on 0 p) || (negb (snd p =? a) && is_in (by_span (fst p) (f_done (lift m))))) (f_began (lift m)) = negb (existsb (fun p => fst (snd p) =? a) (m_took m))).
  { cbn [lift f_began f_done]. assert (Z : forall l, incl l (m_took m) -> forallb (fun p => negb (on 0 p) || (negb (snd p =? a) && is_in (by_span (fst p) (map (fun p => ((0, fst p), snd (snd p))) (m_took m))))) (map (fun p => ((0, fst p), fst (snd p))) l) = negb (existsb (fun p => fst (snd p) =? a) l)).
    { induction l as [|[k [x z]] l IH]; intros I; [reflexivity|]. cbn [map forallb existsb fst snd]. rewrite IH by (intros q Q; apply I; now right). cbn [on fst negb orb]. rewrite (lift_num (X:=span) (@snd nat nat)), is_map.
      rewrite (proj2 (by_nat_in k (m_took m))) by exact (in_map fst _ _ (I _ (or_introl eq_refl))). rewrite andb_true_r, negb_orb. reflexivity. }
    apply Z. apply incl_refl. }
  destruct (is_in (by_span (a, b) (m_sent m))) eqn:S.
  - apply by_span_in, in_map_iff in S as ([s i] & E & I). cbn in E. subst s. pose proof (proj2 (lift_sent m a b i H1) I) as Q.
    assert (Eq : existsb (fun p => fst (snd p) =? a) (m_took m) = existsb (fun p => eqs (snd p) (a, b)) (m_took m)).
    { assert (Z : forall l, incl l (m_took m) -> existsb (fun p => fst (snd p) =? a) l = existsb (fun p => eqs (snd p) (a, b)) l); [|exact (Z _ (incl_refl _))]. induction l as [|[k [x z]] l IH]; intros In_; [reflexivity|]. cbn [existsb]. rewrite IH by (intros q Qq; apply In_; now right). f_equal. unfold eqs. cbn [fst snd].
      destruct (Nat.eqb_spec x a) as [->|]; [|reflexivity]. cbn [andb]. symmetry. apply Nat.eqb_eq. specialize (H2 k (a, z) (In_ _ (or_introl eq_refl))). apply in_map_iff in H2 as ([s i'] & E & I'). cbn in E. subst s. symmetry. exact (proj1 (order_start _ _ _ _ _ _ H1 I I')). }
    cbn [fits]. rewrite Q, Fr, Al, Eq. cbn [is_in negb andb]. destruct (existsb _ (m_took m)); [reflexivity|]. cbn [negb andb].
    destruct (lift m) as [s0 g0 d0 z0 r0 n0] eqn:Lf. cbn [add f_done f_began f_sent] in *. rewrite Dn. cbn [negb andb]. rewrite by_span_more. destruct (by_span (0, j) g0) as [q|]; [discriminate Fr|]. rewrite (proj2 (eqs_ok _ _) eq_refl), Q, Nat.eqb_refl.
    cbn [andb]. unfold lift in *. cbn [m_sent m_took m_said m_got m_ans]. injection Lf as <- <- <- <- <- <-. now rewrite !map_app.
  - cbn [andb]. cbn [fits]. destruct (is_in (by_span (0, a) (f_sent (lift m)))) eqn:Q; [|reflexivity]. rewrite Fr, Al. cbn [negb andb]. match goal with |- context [existsb ?f ?l] => destruct (existsb f l) end; [reflexivity|]. cbn [negb].
    destruct (by_span (0, a) (f_sent (lift m))) as [[b1 i1]|] eqn:Q1; [|discriminate Q]. pose proof (proj1 (lift_sent m a b1 i1 H1) Q1) as I1.
    destruct (lift m) as [s0 g0 d0 z0 r0 n0]. cbn [add f_done f_began f_sent] in *. rewrite Dn. cbn [negb andb]. rewrite by_span_more. destruct (by_span (0, j) g0) as [q|]; [discriminate Fr|]. rewrite (proj2 (eqs_ok _ _) eq_refl), Q1.
    destruct (Nat.eqb_spec b1 b) as [->|]; [|reflexivity]. rewrite (proj2 (by_span_in (a, b) (m_sent m)) (in_map fst _ _ I1)) in S. discriminate S.
Qed.
Theorem one_step m x : Fine m -> orderly m x = true -> goes (lift m) (as_facts x) = option_map lift (does m x) /\ forall m', does m x = Some m' -> Fine m'.
Proof.
  intros Fm O. pose proof Fm as [H1 H2]. destruct x as [[i j a b|j a b|j a b|n a b|i n|i|i n]|[i|i n]|i|w i| |i]; cbn [as_facts]; try (split; [reflexivity|intros m' [= <-]; exact Fm]).
  - cbn [orderly] in O. apply andb_true_iff in O as [O1 O2]. pose proof O1 as Lt. apply Nat.ltb_lt in Lt. rewrite forallb_forall in O2. assert (Od : forall a' b' i', In ((a', b'), i') (m_sent m) -> b' <= a) by (intros a' b' i' I; apply O2 in I; cbn in I; now apply Nat.leb_le).
    assert (N : is_in (by_span (a, b) (m_sent m)) = false).
    { apply not_true_is_false. intros Q. apply by_span_in, in_map_iff in Q as ([s k] & E & I). cbn in E. subst s. apply Od in I. lia. }
    cbn [goes allowed_ fits does]. rewrite O1, N. cbn [andb]. replace (forallb _ _) with true.
    + split; [cbn [option_map]; f_equal; unfold lift; cbn [add m_sent m_took m_said m_got m_ans]; now rewrite map_app|]. intros m' [= <-]. constructor; cbn [m_sent m_took]; [now apply order_snoc|]. intros k s I. rewrite map_app. apply in_or_app. left. exact (H2 _ _ I).
    + symmetry. apply forallb_forall. intros [[c0 a0] [b0 i0]] I. apply in_map_iff in I as ([[a1 b1] i1] & E & I). cbn in E. injection E as <- <- <- <-. cbn. apply Nat.leb_le. exact (Od _ _ _ I).
  - rewrite (took_new _ _ _ _ Fm). cbn [does]. destruct (_ && _ && _) eqn:G; [|split; [reflexivity|discriminate]]. split; [reflexivity|]. intros m' [= <-]. constructor; cbn [m_sent m_took]; [exact H1|]. intros k s I. apply in_app_or in I as [I|[I|[]]]; [exact (H2 _ _ I)|]. injection I as <- <-.
    rewrite !andb_true_iff in G. destruct G as [[G _] _]. now apply by_span_in.
  - cbn [goes allowed_ fits does lift f_began f_said]. rewrite (lift_num (X:=span) (@fst nat nat)), is_map, lift_msg, existsb_map. cbn [fst snd]. change (fun x : span * nat => (0 =? 0) && (snd x =? j)) with (fun p : span * nat => snd p =? j). destruct (_ && _ && _); [|split; [reflexivity|discriminate]].
    split; [cbn [option_map]; f_equal; unfold lift; cbn [add m_sent m_took m_said m_got m_ans]; now rewrite map_app|]. intros m' [= <-]. constructor; assumption.
  - cbn [goes allowed_ fits does lift f_said f_read]. rewrite (lift_num (X:=span) (fun x => x)), is_map, lift_msg, existsb_map. unfold on. cbn [fst snd]. change (fun x : nat * span => (0 =? 0) && eqs (snd x) (a, b)) with (fun p : nat * span => eqs (snd p) (a, b)). destruct (_ && _ && _); [|split; [reflexivity|discriminate]].
    split; [cbn [option_map]; f_equal; unfold lift; cbn [add m_sent m_took m_said m_got m_ans]; now rewrite map_app|]. intros m' [= <-]. constructor; assumption.
  - cbn [goes allowed_ fits does]. cbn [lift f_read]. rewrite (lift_num (X:=span) (fun x => x)), is_map. destruct (is_in (by_nat n (m_got m))); [|split; [reflexivity|discriminate]]. split; [exact (lift_settle m i (From n))|]. intros m' E. exact (fine_settle _ _ _ _ E Fm).
  - cbn [goes allowed_ fits does]. split; [exact (lift_settle m i Mine)|]. intros m' E. exact (fine_settle _ _ _ _ E Fm).
  - cbn [goes allowed_ fits does]. cbn [lift f_read]. rewrite (lift_num (X:=span) (fun x => x)), is_map. destruct (is_in (by_nat n (m_got m))); [|split; [reflexivity|discriminate]]. split; [exact (lift_settle m i Mine)|]. intros m' E. exact (fine_settle _ _ _ _ E Fm).
  - cbn [goes allowed_ fits does]. split; [exact (lift_settle m i Mine)|]. intros m' E. exact (fine_settle _ _ _ _ E Fm).
  - cbn [goes allowed_ does]. unfold right_place. change (f_ans (lift m)) with (map (fun p => (fst p, based (snd p))) (m_ans m)). rewrite lift_ans. destruct (by_nat i (m_ans m)) as [[n|]|]; cbn [option_map based].
    + rewrite (lift_owner _ _ Fm). destruct (belongs m n) as [k|]; [|split; [reflexivity|discriminate]]. destruct (k =? i); [|split; [reflexivity|discriminate]]. split; [reflexivity|]. intros m' [= <-]. exact Fm.
    + split; [reflexivity|]. intros m' [= <-]. exact Fm.
    + split; [reflexivity|discriminate].
Qed.
(** Out of order, this machine stops. *)
Lemma disorder m x : orderly m x = false -> goes (lift m) (as_facts x) = None.
Proof.
  destruct x as [[i j a b|j a b|j a b|n a b|i n|i|i n]|[i|i n]|i|w i| |i]; try discriminate. cbn [orderly as_facts goes allowed_ fits]. intros O. destruct (a <? b); [|reflexivity]. cbn [andb] in *. replace (forallb _ _) with false; [reflexivity|]. symmetry. rewrite <- O. clear O. cbn [lift f_sent].
  induction (m_sent m) as [|[[a1 b1] i1] l IH]; [reflexivity|]. cbn [map forallb]. unfold on at 1. cbn [fst snd]. cbn [Nat.eqb negb orb]. f_equal. exact IH.
Qed.
Lemma sent_grows p : forall m m', runs_on m p = Some m' -> exists z, m_sent m' = m_sent m ++ z.
Proof.
  induction p as [|x p IH]; intros m m'; cbn [runs_on]; [intros [= <-]; exists []; now rewrite app_nil_r|]. destruct (does m x) as [m1|] eqn:D; [|discriminate]. intros R. destruct (IH _ _ R) as (z & Z).
  assert (S : exists z1, m_sent m1 = m_sent m ++ z1).
  { destruct x as [[i j a b|j a b|j a b|n a b|i n|i|i n]|[i|i n]|i|w i| |i]; cbn [does] in D; unfold settle_on in D;
      repeat match type of D with (if ?q then _ else _) = Some _ => destruct q; try discriminate D | match ?q with _ => _ end = Some _ => destruct q; try discriminate D end;
      injection D as <-; cbn [m_sent]; first [now exists [((a, b), i)]|exists []; now rewrite app_nil_r]. }
  destruct S as (z1 & Z1). exists (z1 ++ z). now rewrite Z, Z1, app_assoc.
Qed.
Lemma run_same p : forall m, Fine m -> (forall m', runs_on m p = Some m' -> InOrder (m_sent m')) -> goes (lift m) (all_facts p) = option_map lift (runs_on m p).
Proof.
  induction p as [|x p IH]; intros m Fm H; [reflexivity|]. cbn [all_facts flat_map runs_on]. rewrite goes_app. fold (all_facts p). destruct (orderly m x) eqn:O.
  - destruct (one_step m x Fm O) as [E K]. rewrite E. cbn [runs_on] in H. destruct (does m x) as [m1|]; [|reflexivity]. cbn [option_map]. exact (IH m1 (K _ eq_refl) H).
  - rewrite (disorder _ _ O). destruct x as [[i j a b| | | | | |]|[|]| | | |]; try discriminate O. cbn [runs_on] in H |- *. destruct (does m (Ev (EFwd i j a b))) as [m1|] eqn:D; [|reflexivity]. destruct (runs_on m1 p) as [m'|] eqn:R; [|reflexivity]. exfalso.
    destruct (sent_grows _ _ _ R) as (z & Z). pose proof (H _ eq_refl) as I. rewrite Z in I. cbn [does] in D. destruct (is_in _); [discriminate D|]. injection D as <-. cbn [m_sent] in I. rewrite <- app_assoc in I. destruct (I _ _ _ _ _ eq_refl) as [L Q].
    cbn [orderly] in O. rewrite (proj2 (Nat.ltb_lt _ _) L) in O. cbn [andb] in O. rewrite (proj2 (forallb_forall _ _)) in O; [discriminate O|]. intros [[a1 b1] i1] J. cbn. apply Nat.leb_le. exact (Q _ _ _ J).
Qed.
Lemma fwds_order jobs t y : Reach jobs t y -> InOrder (sents t).
Proof.
  intros X u a b i v E. pose proof (proj1 (exec_facts _ _ _ X)) as F. pose proof (proj2 (fa_fwds _ _ F)) as C.
  assert (S : map snd (fwds t) = map fst u ++ (a, b) :: map fst v) by (rewrite <- sents_spans, E, map_app; reflexivity).
  apply map_eq_app in S as (l1 & l2 & El & E1 & E2). destruct l2 as [|[j s] l2]; [discriminate E2|]. cbn in E2. injection E2 as -> _.
  split; [apply (fwds_full _ _ F j a b); rewrite El; apply in_elt|]. intros a' b' i' I. apply (in_map fst) in I. cbn in I. rewrite <- E1 in I. apply in_map_iff in I as ([j' s'] & E' & I). cbn in E'. subst s'.
  apply In_nth_error in I as (n & N). assert (Ln : n < length l1) by (apply nth_error_Some; congruence).
  apply (chain_apart _ _ _ C n (length l1) (j', (a', b')) (j, (a, b)) Ln); rewrite El; [now rewrite nth_error_app1|now rewrite nth_error_app2, Nat.sub_diag].
Qed.
Theorem same_as_before jobs p s : Walk jobs p s -> (EOK (all_facts p) <-> OK p).
Proof.
  intros W. assert (H : forall m', play p = Some m' -> InOrder (m_sent m')).
  { intros m' P. pose proof (walk_agrees _ _ _ W) as A. unfold Agrees in A. rewrite P in A. destruct A as [A _]. rewrite (ho_sent _ _ _ A). exact (fwds_order _ _ _ (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W)))). }
  assert (Fe : Fine empty_store) by (constructor; [intros [|? u] ? ? ? ? E; discriminate E|intros ? ? []]).
  pose proof (run_same p empty_store Fe H) as E. unfold EOK, OK, play. change no_facts with (lift empty_store). rewrite E. destruct (runs_on empty_store p); cbn; split; congruence.
Qed.

(** ** Early answers *)
(** Two requests on one connection.  The origin answers the first with only
    its beginning read, and closes. *)
Definition early_one := [Sent 1 5 0 40; Sent 3 5 40 90; Began 5 0 0; Answered 5 0 0 25; Read_ 5 0 0 25; Halt; Use 1 5 0; Place 1].
(** It reads the rest, then the second. *)
Definition early_both := [Sent 1 5 0 40; Sent 3 5 40 90; Began 5 0 0; Answered 5 0 0 25; Consumed 5 0 40; Began 5 1 40; Answered 5 1 25 60; Read_ 5 0 0 25; Read_ 5 1 25 60; Use 1 5 0; Use 3 5 1; Place 1; Place 3].
(** The gateway passes the early answer to the other exchange. *)
Definition early_crossed := [Sent 1 5 0 40; Sent 3 5 40 90; Began 5 0 0; Answered 5 0 0 25; Read_ 5 0 0 25; Use 3 5 0; Place 3].
(** The origin takes the unread rest of the first for a request. *)
Definition rest_as_request := [Sent 1 5 0 40; Sent 3 5 40 90; Began 5 0 0; Answered 5 0 0 25; Began 5 1 12].
(** It begins the second though the first was not read to its end. *)
Definition rest_skipped := [Sent 1 5 0 40; Sent 3 5 40 90; Began 5 0 0; Answered 5 0 0 25; Began 5 1 40].
Theorem early_runs : EOK early_one /\ EOK early_both /\ ~ EOK early_crossed /\ ~ EOK rest_as_request /\ ~ EOK rest_skipped.
Proof. unfold EOK. repeat split; vm_compute; first [discriminate|intros N; now apply N]. Qed.
