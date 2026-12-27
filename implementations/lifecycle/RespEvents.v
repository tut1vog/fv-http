(** * IV721, IV726: several responses for one request, as a list of events

    A connection carries a list of response events, in the order they were
    written.  An event has the number of its request, whether it is the
    final response, and its place.

    [Counted]: the number of an event is the number of final responses
    before it.  So the events of one request stand together, the final one
    is the last of them, there is at most one, and the next event belongs to
    the next request ([counted_last], [counted_one], [counted_up]).  This is
    what [HapInterim] and [NgxInterim] prove of the two programs; it is no
    field that a program has.

    [idx l k]: the positions of the events of request [k]; HCC v1 counts
    the instances of a request by it ([group_places]).

    General lists.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia Sorted.

From FvHttp Require Import RHccI.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record ev := Ev { ev_no : nat; ev_fin : bool; ev_at : span }.
Definition finals (l : list ev) : list ev := filter ev_fin l.
Definition Counted (l : list ev) : Prop := forall m x, nth_error l m = Some x -> ev_no x = length (finals (firstn m l)).

Lemma nth_lt {T : Type} (l : list T) i x : nth_error l i = Some x -> i < length l.
Proof. intros E. apply nth_error_Some. congruence. Qed.
Lemma nth_some {T : Type} (l : list T) i : i < length l -> exists x, nth_error l i = Some x.
Proof. intros L. destruct (nth_error l i) eqn:E; [eauto|]. apply nth_error_None in E. lia. Qed.
Lemma nth_snoc {T : Type} (l : list T) x i y : nth_error (l ++ [x]) i = Some y -> nth_error l i = Some y \/ i = length l /\ y = x.
Proof.
  intros E. destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [rewrite nth_error_app1 in E by exact L; auto|]. right.
  rewrite nth_error_app2 in E by exact L. destruct (i - length l) as [|d] eqn:D; [|destruct d; discriminate E]. injection E as ->. split; [lia|reflexivity].
Qed.
Lemma nth_new {T : Type} (l : list T) x : nth_error (l ++ [x]) (length l) = Some x.
Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma nth_old {T : Type} (l l' : list T) i x : nth_error l i = Some x -> nth_error (l ++ l') i = Some x.
Proof. intros E. rewrite nth_error_app1; [exact E|exact (nth_lt _ _ _ E)]. Qed.
Lemma firstn_old {T : Type} (l l' : list T) n : n <= length l -> firstn n (l ++ l') = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. apply app_nil_r. Qed.
Lemma firstn_at {T : Type} (l : list T) m x : nth_error l m = Some x -> firstn (S m) l = firstn m l ++ [x].
Proof. revert m. induction l as [|y l IH]; intros [|m] E; try discriminate E; cbn in *; [injection E as ->; reflexivity|]. f_equal. exact (IH m E). Qed.

Lemma finals_app l l' : finals (l ++ l') = finals l ++ finals l'. Proof. apply filter_app. Qed.
Lemma counted_nil : Counted []. Proof. intros [|m] x E; discriminate E. Qed.
Lemma counted_snoc l x : Counted l -> ev_no x = length (finals l) -> Counted (l ++ [x]).
Proof.
  intros C N m y E. apply nth_snoc in E as [E|(-> & ->)].
  - rewrite firstn_old by (pose proof (nth_lt _ _ _ E); lia). exact (C m y E).
  - rewrite firstn_old, firstn_all by lia. exact N.
Qed.
Lemma counted_firstn l n : Counted l -> Counted (firstn n l).
Proof.
  intros C m x E. rewrite firstn_firstn. pose proof (nth_lt _ _ _ E) as L. rewrite length_firstn in L. replace (Nat.min m n) with m by lia. apply (C m x). rewrite nth_error_firstn in E. destruct (m <? n); [exact E|discriminate E].
Qed.
Lemma counted_app l l' : Counted (l ++ l') -> Counted l.
Proof. intros C. rewrite <- (firstn_all l), <- (firstn_old l l' (length l) (le_n _)). apply counted_firstn, C. Qed.
Lemma finals_more (l : list ev) m n : m <= n -> length (finals (firstn m l)) <= length (finals (firstn n l)).
Proof. intros L. rewrite <- (firstn_skipn m (firstn n l)), firstn_firstn, Nat.min_l, finals_app, length_app by exact L. lia. Qed.

Section COUNTED.
Variable l : list ev.
Hypothesis C : Counted l.
(** The numbers never go back; behind a final response they go on. *)
Lemma counted_mono m n x y : nth_error l m = Some x -> nth_error l n = Some y -> m <= n -> ev_no x <= ev_no y.
Proof. intros Ex Ey L. rewrite (C _ _ Ex), (C _ _ Ey). exact (finals_more l m n L). Qed.
Theorem counted_up m n x y : nth_error l m = Some x -> nth_error l n = Some y -> m < n -> ev_fin x = true -> ev_no x < ev_no y.
Proof.
  intros Ex Ey L F. rewrite (C _ _ Ex), (C _ _ Ey). pose proof (finals_more l (S m) n L) as G. rewrite (firstn_at _ _ _ Ex), finals_app, length_app in G. cbn [finals filter] in G. rewrite F in G. cbn [length] in G. lia.
Qed.
(** The final response of a request is its last event, and its only one. *)
Theorem counted_last m n x y : nth_error l m = Some x -> nth_error l n = Some y -> ev_fin x = true -> ev_no y = ev_no x -> n <= m.
Proof. intros Ex Ey F E. destruct (Nat.le_gt_cases n m) as [L|L]; [exact L|]. pose proof (counted_up m n x y Ex Ey L F). lia. Qed.
Theorem counted_one m n x y : nth_error l m = Some x -> nth_error l n = Some y -> ev_fin x = true -> ev_fin y = true -> ev_no y = ev_no x -> m = n.
Proof. intros Ex Ey F G E. pose proof (counted_last m n x y Ex Ey F E). pose proof (counted_last n m y x Ey Ex G (eq_sym E)). lia. Qed.
(** Whose turn it is behind the list. *)
Lemma counted_below m x : nth_error l m = Some x -> ev_no x <= length (finals l) /\ (ev_fin x = true -> ev_no x < length (finals l)).
Proof.
  intros E. rewrite (C _ _ E). pose proof (nth_lt _ _ _ E) as L. pose proof (finals_more l m (length l) ltac:(lia)) as G. pose proof (finals_more l (S m) (length l) L) as G'. rewrite firstn_all in *. split; [exact G|].
  intros F. rewrite (firstn_at _ _ _ E), finals_app, length_app in G'. cbn [finals filter] in G'. rewrite F in G'. cbn [length] in G'. lia.
Qed.
(** Each number passed has its final response. *)
Theorem counted_final k : k < length (finals l) -> exists m x, nth_error l m = Some x /\ ev_fin x = true /\ ev_no x = k /\ nth_error (finals l) k = Some x.
Proof using C.
  revert C. induction l as [|x l' IH] using rev_ind; intros C' L; [cbn in L; lia|]. rewrite finals_app, length_app in L. destruct (Nat.lt_ge_cases k (length (finals l'))) as [Lk|Lk].
  - destruct (IH (counted_app _ _ C') Lk) as (m & y & E & F & N & Q). exists m, y. split; [exact (nth_old _ _ _ _ E)|]. split; [exact F|]. split; [exact N|]. rewrite finals_app. exact (nth_old _ _ _ _ Q).
  - cbn [finals filter] in L. destruct (ev_fin x) eqn:F; [|cbn in L; lia]. cbn [length] in L. assert (k = length (finals l')) as -> by lia. exists (length l'), x. split; [apply nth_new|]. split; [exact F|].
    split; [rewrite (C' _ _ (nth_new l' x)), firstn_old, firstn_all by lia; reflexivity|]. rewrite finals_app. cbn [finals filter]. rewrite F. apply nth_new.
Qed.
Lemma final_nth m x : nth_error l m = Some x -> ev_fin x = true -> nth_error (finals l) (ev_no x) = Some x.
Proof.
  intros E F. destruct (counted_final (ev_no x) (proj2 (counted_below _ _ E) F)) as (n & y & E' & F' & N & Q). pose proof (counted_one _ _ _ _ E E' F F' N) as <-. congruence.
Qed.
End COUNTED.

(** ** The events of one request *)
Definition isno (k : nat) (x : ev) : bool := ev_no x =? k.
Definition idx (l : list ev) (k : nat) : list nat := filter (fun m => match nth_error l m with Some x => isno k x | None => false end) (seq 0 (length l)).
Lemma idx_in l k m : In m (idx l k) <-> exists x, nth_error l m = Some x /\ ev_no x = k.
Proof.
  unfold idx. rewrite filter_In, in_seq. unfold isno. destruct (nth_error l m) as [x|] eqn:E.
  - rewrite Nat.eqb_eq. pose proof (nth_lt _ _ _ E). split; [intros (_ & N); eauto|intros (y & Q & N); injection Q as <-; split; [lia|exact N]].
  - split; [intros (_ & N); discriminate N|intros (y & Q & _); discriminate Q].
Qed.
Lemma sorted_seq n : forall a, StronglySorted lt (seq a n).
Proof. induction n as [|n IH]; intros a; constructor; [apply IH|]. apply Forall_forall. intros x I. apply in_seq in I. lia. Qed.
Lemma sorted_filter {T : Type} (R : T -> T -> Prop) (f : T -> bool) l : StronglySorted R l -> StronglySorted R (filter f l).
Proof.
  induction 1 as [|a l S IH F]; [constructor|]. cbn. destruct (f a); [|exact IH]. constructor; [exact IH|]. rewrite Forall_forall in *. intros x I. apply filter_In in I as (I & _). exact (F x I).
Qed.
Lemma idx_sorted l k : StronglySorted lt (idx l k). Proof. apply sorted_filter, sorted_seq. Qed.
Lemma sorted_at (l : list nat) : StronglySorted lt l -> forall i j x y, nth_error l i = Some x -> nth_error l j = Some y -> i < j <-> x < y.
Proof.
  intros S i j x y Ei Ej. assert (A : forall i j x y, nth_error l i = Some x -> nth_error l j = Some y -> i < j -> x < y).
  { clear - S. induction S as [|a l S IH F]; intros [|i] [|j] x y Ei Ej L; try discriminate; try lia; cbn in *; [injection Ei as <-; rewrite Forall_forall in F; exact (F y (nth_error_In _ _ Ej))|exact (IH i j x y Ei Ej ltac:(lia))]. }
  split; [exact (A i j x y Ei Ej)|]. intros L. destruct (Nat.lt_trichotomy i j) as [Q|[<-|Q]]; [exact Q| |]; [rewrite Ei in Ej; injection Ej as <-; lia|pose proof (A j i y x Ej Ei Q); lia].
Qed.
Lemma sorted_nodup (l : list nat) : StronglySorted lt l -> NoDup l.
Proof. induction 1 as [|a l S IH F]; constructor; [|exact IH]. intros I. rewrite Forall_forall in F. specialize (F a I). lia. Qed.
Lemma sorted_firstn {T : Type} (R : T -> T -> Prop) l n : StronglySorted R l -> StronglySorted R (firstn n l).
Proof. intros S. revert n. induction S as [|a l S IH F]; intros [|n]; cbn; try constructor; [apply IH|]. rewrite Forall_forall in *. intros x I. apply F. rewrite <- (firstn_skipn n l). apply in_or_app. auto. Qed.
Lemma sorted_snoc (l : list nat) x : StronglySorted lt l -> Forall (fun y => y < x) l -> StronglySorted lt (l ++ [x]).
Proof. induction 1 as [|a l S IH F]; intros A; cbn; [repeat constructor|]. inversion A; subst. constructor; [auto|]. apply Forall_app. auto. Qed.

Lemma idx_snoc l x k : idx (l ++ [x]) k = idx l k ++ if ev_no x =? k then [length l] else [].
Proof.
  unfold idx. rewrite length_app, Nat.add_1_r, seq_S, filter_app. cbn [filter Nat.add]. rewrite nth_new. unfold isno. f_equal. apply filter_ext_in. intros m I. apply in_seq in I. rewrite nth_error_app1 by lia. reflexivity.
Qed.
(** The places of the instances of request [k]. *)
Definition places_of (l : list ev) (k : nat) : list span := map ev_at (filter (isno k) l).
Lemma group_places l k : length (places_of l k) = length (idx l k) /\ forall n m, nth_error (idx l k) n = Some m -> exists x, nth_error l m = Some x /\ ev_no x = k /\ nth_error (places_of l k) n = Some (ev_at x).
Proof.
  induction l as [|x l IH] using rev_ind; [split; [reflexivity|intros [|n] m E; discriminate E]|]. destruct IH as (L & A). unfold places_of in *. rewrite idx_snoc, filter_app, map_app. cbn [filter]. unfold isno at 2 4. destruct (ev_no x =? k) eqn:E.
  - cbn [map]. split; [rewrite !length_app, L; reflexivity|]. intros n m N. apply nth_snoc in N as [N|(-> & ->)].
    + destruct (A n m N) as (y & Y & Q & P). exists y. split; [exact (nth_old _ _ _ _ Y)|]. split; [exact Q|exact (nth_old _ _ _ _ P)].
    + exists x. split; [apply nth_new|]. split; [apply Nat.eqb_eq; exact E|]. rewrite <- L. apply nth_new.
  - cbn [map]. rewrite !app_nil_r. split; [exact L|]. intros n m N. destruct (A n m N) as (y & Y & Q & P). exists y. split; [exact (nth_old _ _ _ _ Y)|auto].
Qed.
Lemma idx_firstn l c k : exists n, idx (firstn c l) k = firstn n (idx l k).
Proof.
  destruct (Nat.le_gt_cases (length l) c) as [L|L]; [exists (length (idx l k)); rewrite !firstn_all2 by lia; reflexivity|]. clear L.
  replace (idx l k) with (idx (firstn c l ++ skipn c l) k) by (rewrite firstn_skipn; reflexivity). generalize (skipn c l) as r. intros r. exists (length (idx (firstn c l) k)). symmetry. induction r as [|x r IH] using rev_ind; [rewrite app_nil_r; apply firstn_all|].
  rewrite app_assoc, idx_snoc. rewrite firstn_old; [exact IH|]. apply (f_equal (@length _)) in IH. rewrite length_firstn in IH. lia.
Qed.
Lemma idx_same l c k m : In m (idx (firstn c l) k) <-> In m (idx l k) /\ m < c.
Proof.
  rewrite !idx_in. split.
  - intros (x & E & N). rewrite nth_error_firstn in E. destruct (Nat.ltb_spec m c) as [Q|Q]; [eauto|discriminate E].
  - intros ((x & E & N) & L). exists x. rewrite nth_error_firstn. apply Nat.ltb_lt in L. rewrite L. auto.
Qed.

(** ** As HCC v1 has them *)
Definition ig_ev (l : list ev) : list (span * option nat) := map (fun x => (ev_at x, Some (ev_no x))) l.
Definition ic_ev (l : list ev) : list (nat * span) := map (fun x => (ev_no x, ev_at x)) l.
Lemma inst_ev l k : inst_at (ig_ev l) k = places_of l k.
Proof. unfold inst_at, ig_ev, places_of. induction l as [|x l IH]; [reflexivity|]. cbn. unfold isno at 1. destruct (ev_no x =? k); cbn; rewrite IH; reflexivity. Qed.
Lemma recs_ev l k : recs_at (ic_ev l) k = places_of l k.
Proof. unfold recs_at, ic_ev, places_of. induction l as [|x l IH]; [reflexivity|]. cbn. unfold isno at 1. destruct (ev_no x =? k); cbn; rewrite IH; reflexivity. Qed.
Lemma ig_spans l : map fst (ig_ev l) = map ev_at l. Proof. unfold ig_ev. rewrite map_map. reflexivity. Qed.
Lemma ic_spans l : map snd (ic_ev l) = map ev_at l. Proof. unfold ic_ev. rewrite map_map. reflexivity. Qed.
Lemma places_split a b k : places_of (a ++ b) k = places_of a k ++ places_of b k.
Proof. unfold places_of. rewrite filter_app, map_app. reflexivity. Qed.
Lemma prefix_split (a b : list span) : Prefix a (a ++ b).
Proof. unfold Prefix. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. Qed.

(** What the other side took are the first [c] of them: this is the
    attribution that HCC v1 asks of a connection. *)
Theorem ev_answers {V : Type} (o : @iobs V) w l c : Counted l -> ig o = ig_ev l -> ic o = ic_ev (firstn c l) -> LRespI o w.
Proof.
  intros C G I i _. rewrite G, I, recs_ev, inst_ev. split.
  - replace (places_of l i) with (places_of (firstn c l ++ skipn c l) i) by (rewrite firstn_skipn; reflexivity). rewrite places_split. apply prefix_split.
  - intros k s In L. unfold ic_ev in In. apply in_map_iff in In as (x & Q & In). injection Q as <- _. apply In_nth_error in In as (m & Em). pose proof Em as Em'. rewrite nth_error_firstn in Em. destruct (Nat.ltb_spec m c) as [Lm|]; [|discriminate Em].
    replace (places_of l i) with (places_of (firstn c l ++ skipn c l) i) by (rewrite firstn_skipn; reflexivity). rewrite places_split. replace (places_of (skipn c l) i) with (@nil span); [symmetry; apply app_nil_r|]. symmetry. unfold places_of.
    destruct (filter (isno i) (skipn c l)) as [|y r] eqn:F; [reflexivity|exfalso]. assert (Iy : In y (filter (isno i) (skipn c l))) by (rewrite F; left; reflexivity). apply filter_In in Iy as (Iy & Ny). apply Nat.eqb_eq in Ny.
    apply In_nth_error in Iy as (n & En). rewrite nth_error_skipn in En. pose proof (counted_mono l C m (c + n) x y Em En ltac:(lia)). lia.
Qed.
