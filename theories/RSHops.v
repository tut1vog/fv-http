(** Several connections as one hop.

    Between the REF proxy and the origin servers there is a connection for
    each request forwarded.  HCC-X describes one hop by one observation
    with one space of exchange numbers.  Each of these connections carries
    one exchange only, so the number of the connection can stand for the
    exchange ([moved]), and the books of all the connections together are
    one pair of books ([gathered]).  If the two ends of each connection
    agree, so do the two ends of the hop ([gathered_linked]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOne XOneView RSLedger RSRows RSH1.
Import ListNotations.
Set Default Goal Selector "!".

Definition mark (c : nat) (m : iid * view1) : iid * view1 := ((c, snd (fst m)), snd m).
Definition moved c (x : line) := Line c (map (mark c) (msgs x)) (stage x).
Definition movedb c (b : book) := Book (map (moved c) (out b)) (map (moved c) (into b)).
Definition gathered (bs : list book) :=
  Book (flat_map (fun p => map (moved (fst p)) (out (snd p))) (indexed bs)) (flat_map (fun p => map (moved (fst p)) (into (snd p))) (indexed bs)).

(** One exchange, number 0. *)
Definition lone_line (x : line) := key x = 0 /\ forall m, In m (msgs x) -> fst (fst m) = 0.
Definition lone_book b := (forall x, In x (out b) -> lone_line x) /\ (forall x, In x (into b) -> lone_line x).

Lemma lone_short l : NoDup (map key l) -> (forall x, In x l -> lone_line x) -> l = [] \/ exists x, l = [x].
Proof.
  intros N H. destruct l as [|x [|y l]]; [auto|eauto|]. exfalso. inversion N as [|? ? A _]; subst. apply A. left. now rewrite (proj1 (H x (or_introl eq_refl))), (proj1 (H y (or_intror (or_introl eq_refl)))).
Qed.
Section Part.
Variable part : book -> list line.
Local Abbreviation all bs := (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs)).
Lemma in_all bs x : In x (all bs) <-> exists c b y, nth_error bs c = Some b /\ In y (part b) /\ x = moved c y.
Proof.
  rewrite in_flat_map. split.
  - intros ([c b] & I & J). apply indexed_nth in I. apply in_map_iff in J as (y & <- & Y). exists c, b, y. auto.
  - intros (c & b & y & N & Y & ->). exists (c, b). split; [now apply index_of|]. cbn. now apply in_map.
Qed.
Lemma nodup_indexed {A B} (f : nat * A -> list B) l : (forall c b, nth_error l c = Some b -> NoDup (f (c, b))) ->
  (forall c b c' b' x, nth_error l c = Some b -> nth_error l c' = Some b' -> In x (f (c, b)) -> In x (f (c', b')) -> c = c') -> NoDup (flat_map f (indexed l)).
Proof.
  intros H D. apply nodup_parts.
  - assert (N : NoDup (map fst (indexed l))) by (rewrite indexed_keys; apply seq_NoDup). exact (NoDup_map_inv _ _ N).
  - intros [c b] I. apply indexed_nth in I. auto.
  - intros [c b] [c' b'] x I J X Y. apply indexed_nth in I, J. pose proof (D _ _ _ _ _ I J X Y) as ->. congruence.
Qed.
Lemma flat_map_map {A B C} (f : A -> list B) (g : B -> C) l : map g (flat_map f l) = flat_map (fun a => map g (f a)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now rewrite map_app, IH. Qed.
Lemma flat_flat {A B C} (f : A -> list B) (g : B -> list C) l : flat_map g (flat_map f l) = flat_map (fun a => flat_map g (f a)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now rewrite flat_map_app, IH. Qed.
Lemma all_keys bs : (forall b, In b bs -> NoDup (map key (part b)) /\ forall x, In x (part b) -> lone_line x) -> NoDup (map key (all bs)).
Proof.
  intros H. rewrite flat_map_map. apply nodup_indexed.
  - intros c b N. cbn [fst snd]. destruct (H b (nth_error_In _ _ N)) as [K L]. destruct (lone_short _ K L) as [->|(x & ->)]; cbn; repeat constructor. intros [].
  - intros c b c' b' x _ _ X Y. cbn [fst snd] in *. rewrite map_map in X, Y. apply in_map_iff in X as (? & <- & _), Y as (? & E & _). symmetry. exact E.
Qed.
Lemma ids_all l : ids l = flat_map (fun x => map fst (msgs x)) l.
Proof. unfold ids, entries. induction l as [|x l IH]; [reflexivity|]. cbn. now rewrite map_app, map_map, IH. Qed.
Lemma all_ids bs : (forall b, In b bs -> NoDup (ids (part b)) /\ forall x, In x (part b) -> lone_line x) -> NoDup (ids (all bs)).
Proof.
  intros H. rewrite ids_all, flat_flat. apply nodup_indexed.
  - intros c b N. cbn [fst snd]. destruct (H b (nth_error_In _ _ N)) as [K L]. rewrite ids_all in K.
    assert (E : flat_map (fun x => map fst (msgs x)) (map (moved c) (part b)) = map (fun i : iid => (c, snd i)) (flat_map (fun x => map fst (msgs x)) (part b))).
    { clear. induction (part b) as [|x l IH]; [reflexivity|]. cbn. rewrite map_app, IH, !map_map. reflexivity. }
    rewrite E. assert (Z : forall i, In i (flat_map (fun x => map fst (msgs x)) (part b)) -> fst i = 0).
    { intros i I. apply in_flat_map in I as (x & X & I). apply in_map_iff in I as (m & <- & M). exact (proj2 (L _ X) _ M). }
    revert K Z. generalize (flat_map (fun x => map fst (msgs x)) (part b)). induction l as [|i l IH]; intros K Z; [constructor|]. inversion K as [|? ? A K']; subst. cbn. constructor; [|apply IH; [exact K'|intros; apply Z; now right]].
    intros I. apply in_map_iff in I as (j & E' & J). injection E' as E'. apply A. assert (j = i) as <-; [|exact J]. destruct i as [i1 i2], j as [j1 j2]. cbn in E'. pose proof (Z _ (or_introl eq_refl)) as Z1. pose proof (Z _ (or_intror J)) as Z2. cbn in Z1, Z2. congruence.
  - intros c b c' b' x _ _ X Y. cbn [fst snd] in *. apply in_flat_map in X as (x1 & X1 & X), Y as (y1 & Y1 & Y). apply in_map_iff in X1 as (? & <- & _), Y1 as (? & <- & _).
    cbn [msgs moved] in X, Y. rewrite map_map in X, Y. apply in_map_iff in X as (? & <- & _), Y as (? & E & _). cbn in E. congruence.
Qed.
End Part.

Theorem gathered_linked cs ss : length cs = length ss -> (forall c a b, nth_error cs c = Some a -> nth_error ss c = Some b -> Linked a b /\ lone_book a /\ lone_book b) ->
  Linked (gathered cs) (gathered ss).
Proof.
  intros Ln H.
  assert (Hc : forall a, In a cs -> exists b c, nth_error cs c = Some a /\ nth_error ss c = Some b /\ Linked a b /\ lone_book a /\ lone_book b).
  { intros a I. apply In_nth_error in I as (c & N). destruct (nth_error ss c) as [b|] eqn:M; [exists b, c; split; [exact N|]; split; [exact M|exact (H _ _ _ N M)]|]. apply nth_error_None in M. assert (c < length cs) by (apply nth_error_Some; congruence). lia. }
  assert (Hs : forall b, In b ss -> exists a c, nth_error cs c = Some a /\ nth_error ss c = Some b /\ Linked a b /\ lone_book a /\ lone_book b).
  { intros b I. apply In_nth_error in I as (c & N). destruct (nth_error cs c) as [a|] eqn:M; [exists a, c; split; [exact M|]; split; [exact N|exact (H _ _ _ M N)]|]. apply nth_error_None in M. assert (c < length ss) by (apply nth_error_Some; congruence). lia. }
  assert (Move : forall w r, Carried w r -> forall c, Carried (map (moved c) w) (map (moved c) r)).
  { intros w0 r0 C c x X P. apply in_map_iff in X as (y & <- & Y). destruct (C y Y) as (z & Z & _ & (ms & rest & E & F) & En).
    { destruct P as [P|P]; [left; intros N; apply P; cbn; now rewrite N|now right]. }
    exists (moved c z). split; [now apply in_map|]. split; [reflexivity|]. split; [|exact En]. exists (map (mark c) ms), (map (mark c) rest). cbn. rewrite E, map_app. split; [reflexivity|].
    clear - F. induction F as [|m n l l' [I V] _ IH]; constructor; [|exact IH]. split; [unfold mark; cbn; now rewrite I|exact V]. }
  assert (Car : forall (p q : book -> list line) l l', length l = length l' -> (forall c a b, nth_error l c = Some a -> nth_error l' c = Some b -> Carried (p a) (q b)) ->
    Carried (flat_map (fun x => map (moved (fst x)) (p (snd x))) (indexed l)) (flat_map (fun x => map (moved (fst x)) (q (snd x))) (indexed l'))).
  { intros p q l l' El C x X P. apply in_all in X as (c & b & y & N & Y & ->). destruct (nth_error l c) as [a|] eqn:M; [|apply nth_error_None in M; pose proof (nth_lt _ _ _ N); lia].
    destruct (Move _ _ (C _ _ _ M N) c (moved c y) (in_map _ _ _ Y) P) as (z & Z & R). exists z. split; [|exact R]. apply in_map_iff in Z as (z0 & <- & Z). apply in_all. eauto 6. }
  constructor; cbn [out into gathered].
  - repeat split; apply all_keys; intros b I; first [destruct (Hc _ I) as (? & ? & _ & _ & L & A & B)|destruct (Hs _ I) as (? & ? & _ & _ & L & A & B)]; destruct L as [(K1 & K2 & K3 & K4) _ _ _ _ _ _]; split; try assumption; first [exact (proj1 A)|exact (proj2 A)|exact (proj1 B)|exact (proj2 B)].
  - split; intros x X; apply in_all in X as (c & b & y & N & Y & ->); apply nth_error_In in N; [destruct (Hc _ N) as (? & ? & _ & _ & L & _)|destruct (Hs _ N) as (? & ? & _ & _ & L & _)]; destruct (ln_asked _ _ L) as [A1 A2]; cbn; intros E; apply map_eq_nil in E; [exact (A1 _ Y E)|exact (A2 _ Y E)].
  - split; intros k I; apply in_map_iff in I as (x & <- & X); apply in_all in X as (c & b & y & N & Y & ->); cbn [key moved]; pose proof (nth_error_In _ _ N) as Ib;
      [destruct (Hc _ Ib) as (? & ? & _ & _ & L & A & B)|destruct (Hs _ Ib) as (? & ? & _ & _ & L & A & B)]; destruct (ln_known _ _ L) as [K1 K2].
    + pose proof (K1 _ (in_map key _ _ Y)) as J. apply in_map_iff in J as (z & _ & Z). apply in_map_iff. exists (moved c z). split; [reflexivity|]. apply in_all. eauto 6.
    + pose proof (K2 _ (in_map key _ _ Y)) as J. apply in_map_iff in J as (z & _ & Z). apply in_map_iff. exists (moved c z). split; [reflexivity|]. apply in_all. eauto 6.
  - repeat split; apply all_ids; intros b I; first [destruct (Hc _ I) as (? & ? & _ & _ & L & A & B)|destruct (Hs _ I) as (? & ? & _ & _ & L & A & B)]; destruct (ln_ids _ _ L) as (K1 & K2 & K3 & K4); split; try assumption; first [exact (proj1 A)|exact (proj2 A)|exact (proj1 B)|exact (proj2 B)].
  - apply Car; [exact Ln|]. intros c a b N M. exact (ln_up _ _ (proj1 (H _ _ _ N M))).
  - apply Car; [now symmetry|]. intros c b a M N. exact (ln_down _ _ (proj1 (H _ _ _ N M))).
  - intros x X. apply in_all in X as (c & b & y & N & Y & ->). apply nth_error_In in N. destruct (Hc _ N) as (? & ? & _ & _ & L & _). pose proof (ln_final _ _ L _ Y) as F. cbn [msgs moved].
    clear - F. replace (length (filter _ (map (mark c) (msgs y)))) with (length (filter (fun m : iid * view1 => final1 (snd m)) (msgs y))); [exact F|]. induction (msgs y) as [|m l IH]; [reflexivity|]. cbn [map filter]. change (final1 (snd (mark c m))) with (final1 (snd m)).
    destruct (final1 (snd m)); cbn [length]; [f_equal|]; apply IH; cbn in F; destruct (final1 (snd m)); cbn in F; lia.
Qed.
