(** * SD-TR-I: how many source records are needed (TR08)

    [n] client exchanges, each sent on once, each with one response
    upstream.  [r i] is the response, numbered by the exchange it was
    generated for, that the gateway in fact used for exchange [i]: the
    operand of its action, not a value matched afterwards.  Everything but
    [r] is taken as settled.  An observation [o] shows some rows of [r].

    | rows observed | any map ([All]) | an injective one ([Inj]) |
    | all, right | Safe ([all_full]) | Safe ([inj_most]) |
    | one missing, the others right | Gap ([all_missing]) | Safe ([inj_most]) |
    | two missing or more, the others right | Gap | Gap ([inj_two]) |
    | one wrong, some map fits | Viol ([wrong_viol]) | Viol |
    | two rows with one response | Viol ([all_twice]) | Invalid ([inj_twice]) |

    [all_needs], [inj_needs]: so the least number of rows that establishes
    a right assignment is [n] without, and [n - 1] with, independent
    evidence that no response is used twice ([n >= 2]).  This is about
    this one kind of evidence, not about logs of HTTP systems in general.

    [shared_viol]: that two exchanges used one and the same response, not
    known which, is a violation, although each of the two may be the one
    that is right ([shared_unknown]).

    That is elementary combinatorics.  Whether an execution of a gateway
    supplies the evidence for injectivity is [TRSource]'s question. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import TRObs.
Import ListNotations.

Section Rows.
Variable n : nat.
Definition map_ := nat -> nat.
Definition All (r : map_) : Prop := forall i, i < n -> r i < n.
Definition Inj (r : map_) : Prop := All r /\ forall i j, i < n -> j < n -> r i = r j -> i = j.
Definition Right_ (r : map_) : Prop := forall i, i < n -> r i = i.
Definition Always (r : map_) : Prop := True.

(** An observation is a set of rows; what it shows of a map. *)
Definition rows := nat -> option nat.
Definition Fits (o : rows) (r : map_) : Prop := forall i k, i < n -> o i = Some k -> r i = k.
(** The verdicts of [TRObs] with "looks like [o]" for "is seen as [o]":
    the state is the map together with the choice of the rows shown. *)
Definition shown (e : map_ * rows) : rows := snd e.
Definition dom (D : map_ -> Prop) (e : map_ * rows) : Prop := D (fst e) /\ Fits (snd e) (fst e).
Definition ok (e : map_ * rows) : Prop := Right_ (fst e).
Definition st (e : map_ * rows) : Prop := Always (fst e).
Definition RSafe D := Safe (dom D) ok st shown.
Definition RViol D := Viol (dom D) ok shown.
Definition RGap D := Gap (dom D) ok st shown.
Definition RInvalid D := Invalid (dom D) shown.
Lemma compat D o r : Compat (dom D) shown o (r, o) <-> D r /\ Fits o r.
Proof. unfold Compat, dom, shown. cbn [fst snd]. tauto. Qed.
Lemma rsafe_iff D o : RSafe D o <-> (exists r, D r /\ Fits o r) /\ forall r, D r -> Fits o r -> Right_ r.
Proof.
  split.
  - intros [([r o'] & [H E]) S]. cbn in E. subst o'. split; [exists r; exact H|]. intros q Dq Fq. exact (proj1 (S (q, o) (proj2 (compat D o q) (conj Dq Fq)))).
  - intros [(r & H) S]. split; [exists (r, o); now apply compat|]. intros [q o'] [[Dq Fq] E]. cbn in E. subst o'. split; [exact (S q Dq Fq)|exact I].
Qed.
Lemma rviol_iff D o : RViol D o <-> (exists r, D r /\ Fits o r) /\ forall r, D r -> Fits o r -> ~ Right_ r.
Proof.
  split.
  - intros [([r o'] & [H E]) S]. cbn in E. subst o'. split; [exists r; exact H|]. intros q Dq Fq. exact (S (q, o) (proj2 (compat D o q) (conj Dq Fq))).
  - intros [(r & H) S]. split; [exists (r, o); now apply compat|]. intros [q o'] [[Dq Fq] E]. cbn in E. subst o'. exact (S q Dq Fq).
Qed.
Lemma rgap_by D o r q : D r -> Fits o r -> Right_ r -> D q -> Fits o q -> ~ Right_ q -> RGap D o.
Proof. intros A B C A' B' C'. exact (blind_pair (dom D) ok st shown (r, o) (q, o) (conj A B) (conj A' B') eq_refl C I C'). Qed.

Definition Sound (o : rows) : Prop := forall i k, i < n -> o i = Some k -> k = i.
Definition missing (o : rows) i : Prop := i < n /\ o i = None.
Definition id_ : map_ := fun i => i.
Lemma id_inj : Inj id_.
Proof. split; [intros i L; exact L|intros i j _ _ E; exact E]. Qed.
Lemma id_right : Right_ id_.
Proof. intros i _. reflexivity. Qed.
Lemma id_fits o : Sound o -> Fits o id_.
Proof. intros S i k L E. symmetry. exact (S i k L E). Qed.

(** ** Any map *)
Theorem all_full o : Sound o -> (forall i, i < n -> o i <> None) -> RSafe All o.
Proof.
  intros S F. apply rsafe_iff. split; [exists id_; split; [exact (proj1 id_inj)|exact (id_fits o S)]|].
  intros r _ H i L. destruct (o i) as [k|] eqn:E; [|now destruct (F i L)]. rewrite (H i k L E). exact (S i k L E).
Qed.
Definition put (r : map_) i k : map_ := fun j => if j =? i then k else r j.
Theorem all_missing o i : 2 <= n -> Sound o -> missing o i -> RGap All o.
Proof.
  intros N S [L M]. set (k := if i =? 0 then 1 else 0). assert (K : k < n /\ k <> i) by (unfold k; destruct (Nat.eqb_spec i 0); lia).
  apply (rgap_by All o id_ (put id_ i k)); [exact (proj1 id_inj)|exact (id_fits o S)|exact id_right| | |].
  - intros j Lj. unfold put, id_. destruct (j =? i); lia.
  - intros j v Lj E. unfold put. destruct (Nat.eqb_spec j i) as [->|]; [congruence|]. symmetry. exact (S j v Lj E).
  - intros R. specialize (R i L). unfold put in R. rewrite Nat.eqb_refl in R. tauto.
Qed.
Theorem all_twice o i j k : (exists r, All r /\ Fits o r) -> i < n -> j < n -> i <> j -> o i = Some k -> o j = Some k -> RViol All o.
Proof.
  intros X Li Lj N A B. apply rviol_iff. split; [exact X|]. intros r _ F R. apply N. rewrite <- (R i Li), <- (R j Lj), (F i k Li A), (F j k Lj B). reflexivity.
Qed.

(** ** A wrong row *)
Theorem wrong_viol D o i k : (exists r, D r /\ Fits o r) -> i < n -> o i = Some k -> k <> i -> RViol D o.
Proof. intros X L E N. apply rviol_iff. split; [exact X|]. intros r _ F R. apply N. rewrite <- (F i k L E). exact (R i L). Qed.

(** ** An injective map *)
Lemma nodup_map_on (r : map_) l : NoDup l -> (forall i j, In i l -> In j l -> r i = r j -> i = j) -> NoDup (List.map r l).
Proof.
  induction l as [|a l IH]; intros N H; [constructor|]. inversion N as [|? ? N1 N2]; subst. cbn [List.map]. constructor.
  - intros I. apply in_map_iff in I as (b & E & I). apply N1. rewrite (H a b (or_introl eq_refl) (or_intror I) (eq_sym E)). exact I.
  - apply IH; [exact N2|]. intros i j A B. apply H; now right.
Qed.
(** All rows but one right: the last one has nothing else left. *)
Lemma last_right r i : Inj r -> i < n -> (forall j, j < n -> j <> i -> r j = j) -> r i = i.
Proof.
  intros [A J] L H. destruct (Nat.eq_dec (r i) i) as [E|N]; [exact E|]. pose proof (H (r i) (A i L) N) as E. symmetry. exact (J i (r i) L (A i L) (eq_sym E)).
Qed.
Theorem inj_most o : Sound o -> (forall i j, missing o i -> missing o j -> i = j) -> RSafe Inj o.
Proof.
  intros S U. apply rsafe_iff. split; [exists id_; split; [exact id_inj|exact (id_fits o S)]|].
  intros r J F i L. destruct (o i) as [k|] eqn:E; [rewrite (F i k L E); exact (S i k L E)|].
  apply (last_right r i J L). intros j Lj N. destruct (o j) as [k|] eqn:Ej; [rewrite (F j k Lj Ej); exact (S j k Lj Ej)|]. destruct N. exact (U j i (conj Lj Ej) (conj L E)).
Qed.
Definition swap i j : map_ := fun k => if k =? i then j else if k =? j then i else k.
Theorem inj_two o i j : Sound o -> missing o i -> missing o j -> i <> j -> RGap Inj o.
Proof.
  intros S [Li Mi] [Lj Mj] N. apply (rgap_by Inj o id_ (swap i j)); [exact id_inj|exact (id_fits o S)|exact id_right| | |].
  - split; [intros k Lk; unfold swap; destruct (k =? i), (k =? j); assumption|]. intros a b _ _. unfold swap. destruct (Nat.eqb_spec a i), (Nat.eqb_spec a j), (Nat.eqb_spec b i), (Nat.eqb_spec b j); subst; congruence.
  - intros k v Lk E. unfold swap. destruct (Nat.eqb_spec k i) as [->|]; [congruence|]. destruct (Nat.eqb_spec k j) as [->|]; [congruence|]. symmetry. exact (S k v Lk E).
  - intros R. specialize (R i Li). unfold swap in R. rewrite Nat.eqb_refl in R. congruence.
Qed.
Theorem inj_twice o i j k : i < n -> j < n -> i <> j -> o i = Some k -> o j = Some k -> RInvalid Inj o.
Proof. intros Li Lj N A B ([r o'] & [[_ J] F] & E). cbn in *. subst o'. apply N, (J i j Li Lj). now rewrite (F i k Li A), (F j k Lj B). Qed.

(** ** The least number of rows *)
Definition seen_rows (o : rows) : nat := length (filter (fun i => match o i with Some _ => true | None => false end) (seq 0 n)).
Definition lost_rows (o : rows) : list nat := filter (fun i => match o i with Some _ => false | None => true end) (seq 0 n).
Lemma lost_in o i : In i (lost_rows o) <-> missing o i.
Proof. unfold lost_rows, missing. rewrite filter_In, in_seq. destruct (o i); split; intros [A B]; try discriminate; split; try lia; reflexivity. Qed.
Lemma seen_lost o : seen_rows o + length (lost_rows o) = n.
Proof.
  unfold seen_rows, lost_rows. rewrite <- (length_seq n 0) at 3. generalize (seq 0 n) as l. induction l as [|a l IH]; [reflexivity|]. cbn [filter length]. destruct (o a); cbn [length]; lia.
Qed.
Lemma safe_sound D o : RSafe D o -> Sound o.
Proof. intros S. apply rsafe_iff in S as [(r & Dr & F) H]. intros i k L E. rewrite <- (F i k L E). exact (H r Dr F i L). Qed.
Definition first_rows (m : nat) : rows := fun i => if i <? m then Some i else None.
Lemma first_sound m : Sound (first_rows m).
Proof. intros i k _ E. unfold first_rows in E. destruct (i <? m); [congruence|discriminate]. Qed.
Lemma first_count m : m <= n -> seen_rows (first_rows m) = m.
Proof.
  intros L. unfold seen_rows. replace n with (m + (n - m)) by lia. rewrite seq_app, filter_app, length_app.
  assert (A : forall k a, a + k <= m -> length (filter (fun i => match first_rows m i with Some _ => true | None => false end) (seq a k)) = k).
  { induction k as [|k IH]; intros a H; [reflexivity|]. cbn [seq filter]. unfold first_rows at 1. destruct (Nat.ltb_spec a m); [|lia]. cbn [length]. rewrite IH by lia. reflexivity. }
  assert (B : forall k a, m <= a -> length (filter (fun i => match first_rows m i with Some _ => true | None => false end) (seq a k)) = 0).
  { induction k as [|k IH]; intros a H; [reflexivity|]. cbn [seq filter]. unfold first_rows at 1. destruct (Nat.ltb_spec a m); [lia|]. apply IH. lia. }
  rewrite A, B by lia. lia.
Qed.
Theorem all_needs : 2 <= n -> (forall o, RSafe All o -> n <= seen_rows o) /\ exists o, RSafe All o /\ seen_rows o = n.
Proof.
  intros N. split.
  - intros o S. pose proof (safe_sound All o S) as So. pose proof (seen_lost o) as Q. destruct (lost_rows o) as [|i l] eqn:E; [cbn in Q; lia|]. exfalso.
    assert (M : missing o i) by (apply lost_in; rewrite E; now left). destruct (all_missing o i N So M) as (_ & NS & _). exact (NS S).
  - exists (first_rows n). split; [|apply first_count; lia]. apply all_full; [apply first_sound|]. intros i L. unfold first_rows. destruct (Nat.ltb_spec i n); [discriminate|lia].
Qed.
Theorem inj_needs : 2 <= n -> (forall o, RSafe Inj o -> n - 1 <= seen_rows o) /\ exists o, RSafe Inj o /\ seen_rows o = n - 1.
Proof.
  intros N. split.
  - intros o S. pose proof (safe_sound Inj o S) as So. pose proof (seen_lost o) as Q. destruct (lost_rows o) as [|i [|j l]] eqn:E; [cbn in Q; lia|cbn in Q; lia|]. exfalso.
    assert (U : NoDup (lost_rows o)) by (apply NoDup_filter, seq_NoDup). rewrite E in U. inversion U as [|? ? U1 _]; subst.
    assert (A : missing o i) by (apply lost_in; rewrite E; now left). assert (B : missing o j) by (apply lost_in; rewrite E; right; now left).
    destruct (inj_two o i j So A B ltac:(intros ->; apply U1; now left)) as (_ & NS & _). exact (NS S).
  - exists (first_rows (n - 1)). split; [|apply first_count; lia]. apply inj_most; [apply first_sound|]. intros i j [Li Mi] [Lj Mj]. unfold first_rows in Mi, Mj.
    destruct (Nat.ltb_spec i (n - 1)); [discriminate|]. destruct (Nat.ltb_spec j (n - 1)); [discriminate|]. lia.
Qed.

(** ** One response, not known which, used for two exchanges *)
Definition Shared i j (r : map_) : Prop := All r /\ r i = r j.
Theorem shared_viol i j : i < n -> j < n -> i <> j -> RViol (Shared i j) (fun _ => None).
Proof.
  intros Li Lj N. apply rviol_iff. split.
  - exists (fun _ => i). split; [split; [intros k _; exact Li|reflexivity]|intros k v _ E; discriminate E].
  - intros r [_ E] _ R. apply N. rewrite <- (R i Li), <- (R j Lj). exact E.
Qed.
Theorem shared_unknown i j : i < n -> j < n -> (exists r, Shared i j r /\ r i = i) /\ exists r, Shared i j r /\ r j = j.
Proof. intros Li Lj. split; [exists (fun _ => i)|exists (fun _ => j)]; (split; [split; [intros k _; assumption|reflexivity]|reflexivity]). Qed.
End Rows.
