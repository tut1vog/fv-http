(** * SD-2.0-X: facts of an HTTP/3 connection that say what a desync is

    [TRConn3.Conn3] says more than the messages: it has each frame for a
    claim, and every response for an answer to the request on its stream.
    By the first the core is broken where nothing is wrong
    ([TRDesyncThree.cuts_needed]), by the second it holds where a response
    was there before its request ([TRDesyncThree.ahead1_missed]).

    - [Wire3]: the facts without either.  A frame is no claim.  A response
      that its server began before it had read anything of a request is
      given to none.  Only the client names the exchange, as in
      [TRHop.Wire].  The seven conditions of the core are as they were.
    - [exact3]: the core holds of these facts exactly where there is no
      desync, if each end is of one mind with itself: a section is decoded
      in one way ([One_way]), a reader that took a message for whole reads
      no more there ([Done_then]), and no frame is empty ([Full_frames]).
      None of the three says anything of the two ends together.
    - [recut_right], [ahead1_seen]: the two executions named above, each
      judged as it should be. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation span3 := (nat * nat * bool * bool)%type.

Definition who3 (up reader : bool) (i : nat) : option nat := if Bool.eqb up reader then None else Some i.
Definition say3 (reader : bool) (i : nat) (up : bool) (m : span3) : @claim nat half := let '(f, z, l, h) := m in Claim (who3 up reader i) (i, up) f z (if h then Whole else Part) l.
Inductive Wire3 (t : list cev) : @fact nat half -> Prop :=
| Q_said up i t1 t2 m : is_req i -> t = t1 ++ t2 -> In m (msgs up false 0 (wrote3 up i t t1)) -> Wire3 t (Says (say3 false i up m))
| Q_fin up i t1 t2 m : is_req i -> t = t1 ++ CX (XFin (wr up) i) :: t2 -> In m (msgs up true 0 (wrote3 up i t t1)) -> Wire3 t (Says (say3 false i up m))
| Q_reset up i t1 t2 f z : is_req i -> t = t1 ++ CX (XReset (wr up) i) :: t2 -> ~ In (XFin (wr up) i) (xs t1) -> In (f, z, true, false) (msgs up false 0 (wrote3 up i t t1)) -> Wire3 t (Says (Claim (who3 up false i) (i, up) f z Broken true))
| Q_read up i t1 t2 d m : is_req i -> t = t1 ++ t2 -> Decodes (rdr up) i (xs t) d -> In m (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> Wire3 t (Says (say3 true i up m))
| Q_done up i t1 t2 d m : is_req i -> t = t1 ++ CDone (rdr up) i :: t2 -> Decodes (rdr up) i (xs t) d -> In m (msgs up true 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> Wire3 t (Says (say3 true i up m))
| Q_for i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> ~ Unasked_at t i f -> Wire3 t (Answers ((i, false), f) ((i, true), 0))
| Q_none i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> Unasked_at t i f -> Wire3 t (Stray ((i, false), f)).

Lemma answers3 t m q : Wire3 t (Answers m q) -> exists i f, m = ((i, false), f) /\ q = ((i, true), 0).
Proof. intros A. inversion A; subst. eauto. Qed.
Lemma stray3 t m : Wire3 t (Stray m) -> exists i f z l h, is_req i /\ In (f, z, l, h) (msgs false false 0 (full3 t false i)) /\ Unasked_at t i f /\ m = ((i, false), f).
Proof. intros A. inversion A; subst. eauto 10. Qed.

Definition One_way (t : list cev) : Prop := forall w s s' fs fs' f f' j, In (XDec w (Deliver s fs f) j) (xs t) -> In (XDec w (Deliver s' fs' f') j) (xs t) -> stream s = stream s' -> fs = fs'.
Definition Done_then (t : list cev) : Prop := forall w i t1 t2, t = t1 ++ CDone w i :: t2 -> heard w i (xs t2) = [].
Definition Full_frames (t : list cev) : Prop := forall w i x, In x (said w i (xs t)) -> fst x <> [].

(** All that a reader decoded there. *)
Definition finds (who : side) (i j : nat) (e : xev) : option (list field) := match e with XDec w (Deliver s fs _) k => if same_side w who && (stream s =? i) && (k =? j) then Some fs else None | _ => None end.
Fixpoint first_ {A B} (f : A -> option B) (l : list A) : option B := match l with [] => None | x :: l => match f x with Some y => Some y | None => first_ f l end end.
Lemma first_in {A B} (f : A -> option B) l y : first_ f l = Some y -> exists x, In x l /\ f x = Some y.
Proof. induction l as [|x l IH]; [discriminate|]. cbn. destruct (f x) as [z|] eqn:E; [intros [= ->]; eauto|]. intros H. destruct (IH H) as (x' & I & Q). eauto. Qed.
Lemma first_some {A B} (f : A -> option B) l x y : In x l -> f x = Some y -> exists z, first_ f l = Some z.
Proof. induction l as [|a l IH]; [intros []|]. cbn. intros [->|I] E; [rewrite E; eauto|]. destruct (f a); eauto. Qed.
Definition all_ (t : list cev) (who : side) (i j : nat) : option (list field) := first_ (finds who i j) (xs t).
Lemma finds_is who i j e fs : finds who i j e = Some fs -> exists s f, e = XDec who (Deliver s fs f) j /\ stream s = i.
Proof.
  destruct e as [| | |w op k| | | | |]; try discriminate. destruct op; try discriminate. cbn. destruct (same_side w who && (stream s =? i) && (k =? j)) eqn:Q; [|discriminate]. intros [= ->]. rewrite !andb_true_iff in Q. destruct Q as ((Q1 & Q2) & Q3). apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2, Q3. subst. eauto.
Qed.
Lemma all_most t who i d : One_way t -> Decodes who i (xs t) d -> forall j fs, d j = Some fs -> all_ t who i j = Some fs.
Proof.
  intros O D j fs E. destruct (D _ _ E) as (s & f & I & S). assert (F : finds who i j (XDec who (Deliver s fs f) j) = Some fs). { cbn. rewrite (proj2 (same_side_iff who who) eq_refl), S, !Nat.eqb_refl. reflexivity. }
  destruct (first_some _ _ _ _ I F) as (fs' & E'). unfold all_. rewrite E'. apply first_in in E' as (x & I' & F'). apply finds_is in F' as (s' & f' & -> & S'). f_equal. exact (O _ _ _ _ _ _ _ _ I' I ltac:(congruence)).
Qed.

Section Both.
Variables (t : list cev) (s : ist).
Hypothesis R : CRun t s.
Hypothesis Ow : One_way t.
Hypothesis Dt : Done_then t.
Hypothesis Ff : Full_frames t.
Local Abbreviation full up i := (full3 t up i).
Local Abbreviation got_ up i := (place 0 0 (all_ t (rdr up) i) (heard (rdr up) i (xs t))).
Definition Wrote_ (up : bool) (i : nat) (c : @claim nat half) : Prop := exists k z h, nth_error (msgs up false 0 (full up i)) k = Some (c_from c, z, c_last c, h) /\ c_to c <= z /\ (c_ext c = Whole -> c_to c = z /\ (c_last c = true -> In (XFin (wr up) i) (xs t))) /\
  (c_ext c = Broken -> c_last c = true /\ In (XReset (wr up) i) (xs t) /\ ~ In (XFin (wr up) i) (xs t)).
Definition Read_ (up : bool) (i : nat) (c : @claim nat half) : Prop := c_ext c <> Broken /\ (exists k z h, nth_error (msgs up false 0 (got_ up i)) k = Some (c_from c, z, c_last c, h) /\ c_to c <= z /\ (c_ext c = Whole -> c_to c = z)) /\
  (Some_unit c -> deeds3 t (Got (i, up) (c_from c) (c_to c) (match c_ext c with Whole => true | _ => false end)) /\ deeds3 t (Then_ true ((i, up), c_from c) (fate3 (c_last c)))).
Definition no_ {A} (Q : false = true) : A := False_rect _ (Bool.diff_false_true Q).
Lemma said_low up i t1 t2 : t = t1 ++ t2 -> Below (wrote3 up i t t1) (full up i).
Proof. intros E. unfold full3, wrote3. replace (said (wr up) i (xs t)) with (said (wr up) i (xs t1) ++ said (wr up) i (xs t2)) by (rewrite <- said_app, <- xs_app, <- E; reflexivity). apply place_below. auto. Qed.
Lemma read_low up i t1 t2 d : t = t1 ++ t2 -> Decodes (rdr up) i (xs t) d -> Below (place 0 0 d (heard (rdr up) i (xs t1))) (got_ up i).
Proof.
  intros E D. replace (heard (rdr up) i (xs t)) with (heard (rdr up) i (xs t1) ++ heard (rdr up) i (xs t2)) by (rewrite <- heard_app, <- xs_app, <- E; reflexivity). apply place_below. intros j fs _. exact (all_most _ _ _ _ Ow D j fs).
Qed.
Lemma nofin up i t1 t2 : t = t1 ++ CX (XReset (wr up) i) :: t2 -> ~ In (XFin (wr up) i) (xs t1) -> In (XReset (wr up) i) (xs t) /\ ~ In (XFin (wr up) i) (xs t).
Proof.
  intros E Nf. pose proof (crun_x _ _ R) as X. split; [rewrite E, xs_app; apply in_or_app; right; now left|].
  intros J. rewrite E, xs_app in J. apply in_app_or in J as [J|J]; [exact (Nf J)|]. change (In (XFin (wr up) i) (XReset (wr up) i :: xs t2)) in J. destruct J as [J|J]; [discriminate J|]. apply in_split in J as (a & b & J). rewrite E, xs_app in X. cbn [xs flat_map app] in X. fold (xs t2) in X. rewrite J in X.
  replace (xs t1 ++ XReset (wr up) i :: a ++ XFin (wr up) i :: b) with (((xs t1 ++ XReset (wr up) i :: a) ++ [XFin (wr up) i]) ++ b) in X by (rewrite <- !app_assoc; reflexivity). destruct (xrun_prefix _ _ _ X) as (s1 & X1). destruct (xrun_last _ _ _ X1) as (s2 & X2 & S).
  pose proof (proj2 (flags_run _ _ X2 (wr up) i) ltac:(apply in_or_app; right; now left)) as F. inversion S; subst. congruence.
Qed.
Lemma fin_said up i t1 t2 : t = t1 ++ CX (XFin (wr up) i) :: t2 -> wrote3 up i t t1 = full up i /\ In (XFin (wr up) i) (xs t).
Proof.
  intros E. pose proof (crun_x _ _ R) as X. split.
  - unfold full3, wrote3. f_equal. rewrite E, xs_app in *. cbn [xs flat_map app] in *. symmetry. exact (closed_after_fin _ _ _ _ _ X).
  - rewrite E, xs_app. apply in_or_app. right. now left.
Qed.
Lemma done_heard up i t1 t2 : t = t1 ++ CDone (rdr up) i :: t2 -> heard (rdr up) i (xs t1) = heard (rdr up) i (xs t).
Proof. intros E. pose proof (Dt _ _ _ _ E) as H. rewrite E, xs_app, heard_app. change (xs (CDone (rdr up) i :: t2)) with (xs t2). now rewrite H, app_nil_r. Qed.
Lemma says3 c : Wire3 t (Says c) -> exists up i, is_req i /\ c_line c = (i, up) /\ (c_who c = who3 up false i /\ Wrote_ up i c \/ c_who c = who3 up true i /\ Read_ up i c).
Proof.
  intros H. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E Nf I|up i t1 t2 d m Rq E D I|up i t1 t2 d m Rq E D I| |]; subst c; exists up, i; (split; [exact Rq|]); try destruct m as [[[f z] l] h]; (split; [reflexivity|]).
  - left. split; [reflexivity|]. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (said_low _ _ _ _ E) (place_sorted _ _ _ _) no_ N) as (z' & h' & N' & Le & Wh & Lt & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|].
    split; [|destruct h; discriminate]. intros Q. destruct h; [|discriminate Q]. split; [auto|]. intros La. discriminate (Lt La).
  - left. split; [reflexivity|]. destruct (fin_said _ _ _ _ E) as [Ef If]. rewrite Ef in I. apply In_nth_error in I as (k & N). destruct (ended3 _ _ _ _ _ _ _ N) as [-> N']. exists k, z, (negb l). cbn. split; [exact N'|]. split; [lia|]. split; [auto|discriminate].
  - left. split; [reflexivity|]. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (said_low _ _ _ _ E) (place_sorted _ _ _ _) no_ N) as (z' & h' & N' & Le & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|]. split; [discriminate|]. intros _. split; [reflexivity|]. exact (nofin _ _ _ _ E Nf).
  - right. split; [reflexivity|]. split; [cbn; destruct h; discriminate|]. split.
    + apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_low _ _ _ _ _ E D) (place_sorted _ _ _ _) no_ N) as (z' & h' & N' & Le & Wh & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|]. destruct h; [auto|discriminate].
    + unfold Some_unit. cbn. intros U. split; [|exact (T_then_r _ _ _ _ _ _ _ _ _ _ Rq E D I U)]. pose proof (T_got _ _ _ _ _ _ _ _ _ _ Rq E D I U) as G. destruct h; exact G.
  - right. split; [reflexivity|]. split; [cbn; destruct h; discriminate|]. apply In_nth_error in I as I'. destruct I' as (k & N). split.
    + pose proof (read_low _ _ _ _ _ E D) as B. assert (L : len (place 0 0 d (heard (rdr up) i (xs t1))) = len (got_ up i)) by (rewrite (done_heard _ _ _ _ E); apply place_length).
      destruct (msgs_up up true false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) B (place_sorted _ _ _ _) (fun _ => conj eq_refl L) N) as (z' & h' & N' & Le & Wh & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|]. destruct h; [auto|discriminate].
    + unfold Some_unit. cbn. intros U. pose proof (T_done _ _ _ _ _ _ _ _ _ _ Rq E D I U) as G. split; [destruct h; exact G|]. destruct (ended3 _ _ _ _ _ _ _ N) as [_ N']. exact (T_then_r _ up i t1 _ d f z l _ Rq E D (nth_error_In _ _ N') U).
Qed.
Lemma one_msg up l k k' f z la h f' z' la' h' : Sorted3 0 l -> nth_error (msgs up false 0 l) k = Some (f, z, la, h) -> nth_error (msgs up false 0 l) k' = Some (f', z', la', h') -> Nat.max f f' < Nat.min z z' -> f = f' /\ z = z' /\ la = la'.
Proof. intros S N N' M. destruct (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S N N') as [K _]. specialize (K M). subst k'. rewrite N in N'. injection N' as <- <- <- _. auto. Qed.
(** A message that was put has an octet. *)
Lemma place_strict d l : (forall x, In x l -> fst x <> []) -> forall a n b z p, In (b, z, p) (place a n d l) -> b < z.
Proof.
  induction l as [|[txt u] l IH]; intros H a n b z p; [intros []|]. cbn [place]. assert (Lt : 0 < len txt) by (specialize (H _ (or_introl eq_refl)); cbn in H; destruct txt; [now destruct H|cbn; lia]).
  assert (K : In (b, z, p) (place (a + len txt) (S n) d l) -> b < z) by (apply IH; intros x I; apply H; now right). destruct u as [ty|[]|c|f]; try exact K; (intros [E|I]; [injection E as <- <- _; lia|exact (K I)]).
Qed.
Lemma spans_strict e l : (forall b z p, In (b, z, p) l -> b < z) -> forall b0 f z la h, Sorted3 b0 l -> In (f, z, la, h) (spans3 e 0 l) -> f < z.
Proof.
  induction l as [|[[a z0] p] l IH]; intros H b0 f z la h S; [intros []|]. inversion S; subst. pose proof (H _ _ _ (or_introl eq_refl)) as L. pose proof (stop_far l z0 z0 ltac:(assumption) (le_n _)) as Fa. destruct p as [[fs|]|b1]; cbn [spans3].
  - destruct (HFXH2Front.interim_fields fs); (intros [E|I]; [injection E as <- <- _ _; lia|]); [|destruct I]. refine (IH _ _ _ _ _ _ ltac:(eassumption) I). intros. eapply H. right. eassumption.
  - intros [].
  - intros [E|[]]. injection E as <- <- _ _. lia.
Qed.
Lemma put_some up i f z l h : In (f, z, l, h) (msgs up false 0 (full up i)) -> f < z.
Proof.
  intros I. assert (St : forall b z p, In (b, z, p) (full up i) -> b < z) by (intros b z0 p J; exact (place_strict _ _ (Ff (wr up) i) _ _ _ _ _ J)). assert (So : Sorted3 0 (full up i)) by apply place_sorted. destruct up; [|exact (spans_strict _ _ St _ _ _ _ _ So I)].
  destruct (full true i) as [|[[a z0] p] l'] eqn:E; [destruct I|]. cbn [msgs] in I. destruct I as [I|[]]. injection I as <- <- _ _. pose proof (St _ _ _ (or_introl eq_refl)). inversion So; subst. pose proof (stop_far l' z0 z0 ltac:(assumption) (le_n _)). lia.
Qed.

(** What the client takes for a response it uses, octet by octet. *)
Lemma used_ c i : Wire3 t (Says c) -> c_line c = (i, false) -> c_who c <> None -> Some_unit c -> forall p, c_from c <= p < c_to c -> deeds3 t (Used ((i, false), p) i).
Proof.
  intros Q L W U p Lp. inversion Q as [up j t1 t2 m Rq E I|up j t1 t2 m Rq E I|up j t1 t2 f z Rq E Nf I|up j t1 t2 d m Rq E D I|up j t1 t2 d m Rq E D I| |]; subst c; try destruct m as [[[f z] l] h]; cbn in L, W, Lp; injection L as -> ->; try (now destruct W).
  - exact (T_used _ _ _ _ _ _ _ _ _ _ Rq E D I Lp).
  - apply In_nth_error in I as (k & N). destruct (ended3 _ _ _ _ _ _ _ N) as [_ N']. exact (T_used _ _ _ _ _ _ _ _ _ _ Rq E D (nth_error_In _ _ N') Lp).
Qed.
Theorem no_desync_exact : ~ Desync (deeds3 t) -> Core (Wire3 t).
Proof.
  intros No. assert (Nm : ~ D_message (deeds3 t)) by (intros D; apply No; now left).
  assert (WR : forall up i c d, is_req i -> Wrote_ up i c -> Read_ up i d -> Nat.max (c_from c) (c_from d) < Nat.min (c_to c) (c_to d) -> c_from c = c_from d /\ c_last c = c_last d /\ Within c d /\ Within d c).
  { intros up i c d Rq (k & z & h & N & Le & Wh & Br) (Nb & _ & G) M. destruct (G ltac:(unfold Some_unit; lia)) as [G1 G2]. destruct (put_got t No _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as (E1 & E2 & A1 & A2). split; [auto|]. split; [auto|]. rewrite E1 in G1. split.
    - intros Q. destruct (Wh Q) as [Ez If]. split; [|exact Nb]. rewrite Ez. destruct (c_last c) eqn:La.
      + pose proof (T_fin _ _ _ _ _ _ _ Rq (If eq_refl) (nth_error_In _ _ (ended3' _ _ _ _ _ _ N))) as P. destruct (Nat.le_gt_cases (c_to d) z) as [X|X]; [exact X|exfalso; apply Nm; refine (DM_long _ _ _ _ _ _ P G1 _); lia].
      + pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. subst h. exact (A1 eq_refl).
    - intros Q. rewrite Q in *. split; [specialize (A2 eq_refl); lia|]. intros B. destruct (Br B) as (La & Rs & Nf). rewrite La in N. pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. cbn in Fh. subst h. apply Nm. refine (DM_cut _ _ _ _ _ (T_cut _ _ _ _ _ Rq Rs Nf (nth_error_In _ _ N)) G1 _). lia. }
  constructor.
  - intros c d Hc Hd [ML M]. destruct (says3 _ Hc) as (up & i & Rq & Lc & Kc). destruct (says3 _ Hd) as (up' & i' & Rq' & Ld & Kd). rewrite Lc, Ld in ML. injection ML as <- <-.
    assert (Nm_ : forall x y, c_who c = Some x -> c_who d = Some y -> x = y). { assert (Q : forall b x, who3 up b i = Some x -> x = i) by (intros b x; unfold who3; destruct (Bool.eqb up b); congruence). intros x y X Y. destruct Kc as [[Wc _]|[Wc _]], Kd as [[Wd _]|[Wd _]]; rewrite Wc in X; rewrite Wd in Y; apply Q in X, Y; congruence. }
    split; [exact Nm_|]. destruct Kc as [[_ Kc]|[_ Kc]], Kd as [[_ Kd]|[_ Kd]].
    + destruct Kc as (k & z & h & N & Le & Wh & Br), Kd as (k' & z' & h' & N' & Le' & Wh' & Br'). destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(lia)) as (E1 & <- & E3). split; [exact E1|]. split; [exact E3|]. split; intros Q.
      * destruct (Wh Q) as [E If]. split; [lia|]. intros B. destruct (Br' B) as (La & _ & Nf). apply Nf, If. congruence.
      * destruct (Wh' Q) as [E If]. split; [lia|]. intros B. destruct (Br B) as (La & _ & Nf). apply Nf, If. congruence.
    + exact (WR _ _ _ _ Rq Kc Kd M).
    + destruct (WR _ _ _ _ Rq Kd Kc ltac:(lia)) as (E1 & E2 & W1 & W2). auto.
    + destruct Kc as (Nb & (k & z & h & N & Le & Wh) & _), Kd as (Nb' & (k' & z' & h' & N' & Le' & Wh') & _). destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(lia)) as (E1 & <- & E3). split; [exact E1|]. split; [exact E3|]. split; intros Q; [pose proof (Wh Q)|pose proof (Wh' Q)]; (split; [lia|assumption]).
  - intros m q c d x y A Hc Hd Ec Ed _ _ Wc Wd. apply answers3 in A as (i & f & -> & ->). assert (Q : forall c0 j up n x0, Wire3 t (Says c0) -> c_at c0 = ((j, up), n) -> c_who c0 = Some x0 -> x0 = j).
    { intros c0 j up n x0 Hq E W. destruct (says3 _ Hq) as (up' & i' & _ & L' & K). unfold c_at in E. rewrite L' in E. injection E as -> -> _. destruct K as [[K _]|[K _]]; rewrite K in W; unfold who3 in W; destruct (Bool.eqb up _); congruence. }
    rewrite (Q _ _ _ _ _ Hc Ec Wc), (Q _ _ _ _ _ Hd Ed Wd). reflexivity.
  - intros m q r q' _ H. inversion H.
  - intros m c A Hc Ec Uc. destruct (c_who c) as [x|] eqn:Wc; [exfalso|reflexivity]. apply stray3 in A as (i & f & z & l & h & Rq & I & U & ->). destruct (says3 _ Hc) as (up & j & _ & L & K). unfold c_at in Ec. rewrite L in Ec. injection Ec as -> -> Ef. destruct K as [[K _]|[_ (_ & _ & G)]]; [rewrite K in Wc; discriminate Wc|].
    pose proof (put_some _ _ _ _ _ _ I) as Lz. apply No. right. right. left. pose proof (used_ _ _ Hc L ltac:(congruence) Uc) as Us. refine (DA_none _ _ _ _ _ f _ (T_put _ _ _ _ _ _ _ Rq I) _ (T_unasked _ _ _ _ _ _ Rq I U) (Us f _)); unfold Some_unit in Uc; lia.
  - intros m r c d H. inversion H.
  - intros c d x Hc Hd Wc Wd El Uc Ud La. destruct (says3 _ Hc) as (up & i & Rq & Lc & Kc). destruct (says3 _ Hd) as (up' & i' & Rq' & Ld & Kd). rewrite Lc, Ld in El. injection El as <- <-. unfold who3 in *. destruct Kc as [[Kw Kc]|[Kw Kc]]; rewrite Kw in Wc; destruct Kd as [[Kw' Kd]|[Kw' Kd]]; rewrite Kw' in Wd; destruct up; try discriminate.
    + destruct Kc as (k & z & h & N & _), Kd as (k' & z' & h' & N' & _). exact (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') La).
    + destruct Kc as (_ & (k & z & h & N & _) & _), Kd as (_ & (k' & z' & h' & N' & _) & _). exact (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') La).
  - intros m b b' H. inversion H.
Qed.

(** And back. *)
Lemma at_event x t0 : In x (xs t0) -> exists t1 t2, t0 = t1 ++ CX x :: t2.
Proof. unfold xs. intros I. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (t1 & t2 & ->). exists t1, t2. destruct e as [y|w i|w i]; cbn in I; [destruct I as [->|[]]; reflexivity|destruct I|destruct I]. Qed.
Lemma reset_said up i t1 t2 : t = t1 ++ CX (XReset (wr up) i) :: t2 -> wrote3 up i t t1 = full up i.
Proof.
  intros E. pose proof (crun_x _ _ R) as X. unfold full3, wrote3. f_equal. rewrite E, xs_app in *. cbn [xs flat_map app] in *. fold (xs t2) in *. symmetry. rewrite said_app. change (said (wr up) i (XReset (wr up) i :: xs t2)) with (said (wr up) i (xs t2)).
  destruct (said (wr up) i (xs t2)) as [|[txt u] l] eqn:S; [apply app_nil_r|exfalso]. assert (I : In (txt, u) (said (wr up) i (xs t2))) by (rewrite S; now left). unfold said in I. apply in_flat_map in I as (e & Ie & I). destruct e as [w j x v fs| | | | | | | |]; try destruct I. destruct (same_side w (wr up) && (j =? i)) eqn:Q; [|destruct I].
  apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. apply in_split in Ie as (a & b & Eb). rewrite Eb in X.
  replace (xs t1 ++ XReset (wr up) i :: a ++ XSay (wr up) i x v fs :: b) with ((xs t1 ++ XReset (wr up) i :: a ++ [XSay (wr up) i x v fs]) ++ b) in X by (rewrite <- !app_assoc; cbn; rewrite <- app_assoc; reflexivity). destruct (xrun_prefix _ _ _ X) as (s1 & X1). exact (no_more_after_reset _ _ _ _ _ _ _ _ X1).
Qed.
Lemma put_claim l a z e : deeds3 t (Put l a z e) -> exists w x la, Wire3 t (Says (Claim w l a z x la)) /\ (e = Over -> x = Whole) /\ (e = Cut -> x = Broken).
Proof.
  intros P. inversion P as [up i f z0 la h Rq I|up i f z0 la h Rq If I|up i f z0 Rq Rs Nf I| | | | | | | |]; subst.
  - eexists _, _, la. split; [exact (Q_said _ up i t [] (_, _, _, h) Rq (eq_sym (app_nil_r t)) I)|]. destruct h; split; intros Q; (reflexivity || discriminate Q).
  - destruct (at_event _ _ If) as (t1 & t2 & E). destruct (fin_said _ _ _ _ E) as [Ef _]. assert (h = true) as -> by (apply In_nth_error in I as (k & N); exact (proj1 (ended3 _ _ _ _ _ _ _ N))).
    eexists _, _, la. split; [refine (Q_fin _ up i t1 t2 (_, _, _, true) Rq E _); rewrite Ef; exact I|]. split; [reflexivity|discriminate].
  - destruct (at_event _ _ Rs) as (t1 & t2 & E). eexists _, _, _. split; [refine (Q_reset _ up i t1 t2 _ _ Rq E _ _); [|rewrite (reset_said _ _ _ _ E); exact I]|split; [discriminate|reflexivity]]. intros J. apply Nf. rewrite E, xs_app. apply in_or_app. now left.
Qed.
Lemma got_claim l a z v : deeds3 t (Got l a z v) -> a < z /\ exists w la, Wire3 t (Says (Claim w l a z (if v then Whole else Part) la)).
Proof.
  intros G. inversion G as [| | | | | | |up i t1 t2 d f z0 la h Rq E D I L|up i t1 t2 d f z0 la h Rq E D I L| |]; subst l a z v; (split; [exact L|]); eexists _, la; [exact (Q_read _ up i t1 t2 d (f, z0, la, h) Rq E D I)|exact (Q_done _ up i t1 t2 d (f, z0, la, h) Rq E D I)].
Qed.
Lemma used_claim l p n : deeds3 t (Used (l, p) n) -> exists f z x la, l = (n, false) /\ f <= p < z /\ Wire3 t (Says (Claim (Some n) l f z x la)).
Proof. intros U. inversion U as [| | | | | | | | | |i t1 t2 d f z la h p' Rq E D I L]; subst l p' n. exists f, z, (if h then Whole else Part), la. split; [reflexivity|]. split; [exact L|]. exact (Q_read _ false i t1 t2 d (f, z, la, h) Rq E D I). Qed.
Lemma then_claim l a x : deeds3 t (Then_ true (l, a) x) -> exists w z e la, x = fate3 la /\ a < z /\ Wire3 t (Says (Claim w l a z e la)).
Proof. intros U. inversion U as [| | | | | | | | |up i t1 t2 d f z la h Rq E D I L|]; subst l a x. exists (who3 up true i), z, (if h then Whole else Part), la. split; [reflexivity|]. split; [exact L|]. exact (Q_read _ up i t1 t2 d (f, z, la, h) Rq E D I). Qed.
Lemma then_wrote l a x : deeds3 t (Then_ false (l, a) x) -> exists w z e la, x = fate3 la /\ a < z /\ Wire3 t (Says (Claim w l a z e la)).
Proof. intros U. inversion U as [| | |up i f z la h Rq I| | | | | | |]; subst l a x. exists (who3 up false i), z, (if h then Whole else Part), la. split; [reflexivity|]. split; [exact (put_some _ _ _ _ _ _ I)|]. exact (Q_said _ up i t [] (f, z, la, h) Rq (eq_sym (app_nil_r t)) I). Qed.
Lemma unasked_stray m : deeds3 t (Made_unasked m) -> Wire3 t (Stray m).
Proof. intros U. inversion U as [| | | | | |i f z la h Rq I Un| | | |]; subst m. exact (Q_none _ _ _ _ _ _ Rq I Un). Qed.
Theorem exact_no_desync : Core (Wire3 t) -> ~ Desync (deeds3 t).
Proof.
  intros C. assert (PG : forall l a z e a' z' v, deeds3 t (Put l a z e) -> deeds3 t (Got l a' z' v) -> Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Over -> z' <= z) /\ (v = true -> z <= z' /\ e <> Cut)).
  { intros l a z e a' z' v P G M. destruct (put_claim _ _ _ _ P) as (w & x & la & P1 & P2 & P3). destruct (got_claim _ _ _ _ G) as (_ & w' & la' & G1). destruct (k_line _ C _ _ P1 G1 (conj eq_refl M)) as (_ & E1 & _ & W1 & W2). cbn in E1, W1, W2. split; [exact E1|]. split.
    - intros Q. exact (proj1 (W1 (P2 Q))).
    - intros ->. destruct (W2 eq_refl) as [W3 W4]. cbn in W3, W4. split; [exact W3|]. intros Q. exact (W4 (P3 Q)). }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; pose proof (proj1 (got_claim _ _ _ _ G)) as L; destruct (PG _ _ _ _ _ _ _ P G ltac:(lia)) as (E1 & A1 & A2); try lia.
    destruct (A2 eq_refl) as [_ N]. now apply N.
  - exact (proj1 (by_stream t) D).
  - destruct D as [m q n n' M A U N|l a z e p n P Lp M U|m r q q' q0 P|m r q q' P|m r q P]; try (inversion P; fail).
    + exfalso. inversion M; subst m q. inversion A; subst n. inversion U; subst n'. congruence.
    + destruct (put_claim _ _ _ _ P) as (w & x & la & P1 & _ & _). apply unasked_stray in M. apply used_claim in U as (f & z' & x' & la' & -> & Lp' & G1). destruct (k_line _ C _ _ P1 G1 ltac:(split; [reflexivity|cbn; lia])) as (_ & E1 & _). cbn in E1. subst f.
      pose proof (k_stray _ C _ _ M G1 eq_refl ltac:(unfold Some_unit; cbn; lia)) as W. discriminate W.
  - destruct D as ([l a] & x & y & A & B & N). apply then_wrote in A as (w & z & e & la & -> & Lz & A). apply then_claim in B as (w' & z' & e' & la' & -> & Lz' & B).
    destruct (k_line _ C _ _ A B ltac:(split; [reflexivity|cbn; lia])) as (_ & _ & E1 & _). cbn in E1. subst la'. now apply N.
Qed.
Theorem exact3 : Core (Wire3 t) <-> ~ Desync (deeds3 t).
Proof. split; [exact exact_no_desync|exact no_desync_exact]. Qed.
End Both.


(** ** The two executions named above *)
Fixpoint doneb (t : list cev) : bool := match t with [] => true | CDone w i :: r => match heard w i (xs r) with [] => doneb r | _ => false end | _ :: r => doneb r end.
Lemma doneb_right t : doneb t = true -> Done_then t.
Proof.
  induction t as [|e t IH]; intros D w i t1 t2 E; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as -> E.
  - cbn in D. rewrite <- E. destruct (heard w i (xs t)); [reflexivity|discriminate D].
  - refine (IH _ _ _ _ _ E). destruct e1; try exact D. cbn in D. destruct (heard _ _ _); [exact D|discriminate D].
Qed.
Lemma full_right t : forallb (fun e => match e with XSay _ _ [] _ _ => false | _ => true end) (xs t) = true -> Full_frames t.
Proof.
  intros F w i x I. unfold said in I. apply in_flat_map in I as (e & Ie & I). rewrite forallb_forall in F. specialize (F _ Ie). destruct e; try destruct I. destruct (_ && _); [|destruct I]. destruct I as [<-|[]]. cbn. destruct txt; [discriminate F|discriminate].
Qed.
Ltac pick H := repeat match type of H with _ \/ _ => destruct H as [H|H]; [try discriminate H|] end; try contradiction.
Ltac one_way := intros w q q' fs fs' f f' j Ha Hb; vm_compute in Ha, Hb; pick Ha; pick Hb; inversion Ha; inversion Hb; subst; intros Q; try discriminate; reflexivity.
Theorem recut_right : Core (Wire3 recut) /\ ~ Core (Conn3 recut).
Proof.
  split; [|exact (proj1 (proj2 cuts_needed))]. apply (no_desync_exact _ _ recut_run); [one_way|apply doneb_right; vm_compute; reflexivity|apply full_right; vm_compute; reflexivity|exact recut_fine].
Qed.
Theorem ahead1_seen : ~ Core (Wire3 ahead1) /\ Core (Conn3 ahead1).
Proof.
  destruct ahead1_missed as (R & _ & _ & C & _ & D). split; [|exact C]. intros C'. refine (exact_no_desync _ _ R _ _ _ C' _); [one_way|apply doneb_right; vm_compute; reflexivity|apply full_right; vm_compute; reflexivity|]. right. right. now left.
Qed.

(** ** A response made for none, and the answer after it
    There is no desync, and none is found: it is the second response that is
    used, and it was made for the request ([TRDesyncThree.hinted_own]). *)
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
From Stdlib Require String. Import String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Lemma hinted_else w i : i <> 0 -> said w i (xs hinted) = [] /\ heard w i (xs hinted) = [].
Proof. intros N. destruct i as [|i]; [now destruct N|]. destruct w; split; reflexivity. Qed.
Lemma hinted_put up i e m : In m (msgs up e 0 (full3 hinted up i)) -> i = 0 /\ (up = true /\ m = (0, 13, true, e) \/ up = false /\ (m = (0, 5, false, true) \/ m = (5, 15, true, e))).
Proof.
  intros I. unfold full3, wrote3 in I. destruct (Nat.eq_dec i 0) as [->|N]; [|rewrite (proj1 (hinted_else _ _ N)) in I; destruct up; destruct I]. split; [reflexivity|]. destruct up; vm_compute in I; [destruct I as [<-|[]]; now left|]. right. split; [reflexivity|]. destruct I as [<-|[<-|[]]]; auto.
Qed.
Lemma hinted_dec i d fs : Decodes AtClient i (xs hinted) d -> d 1 = Some fs -> fs = fst (fst ans).
Proof. intros D E. destruct (D _ _ E) as (sc & f & I & _). vm_compute in I. repeat (destruct I as [I|I]; [try discriminate I|]); [|destruct I]. injection I as _ <- _. reflexivity. Qed.
Lemma hinted_got up i e t1 t2 d m : hinted = t1 ++ t2 -> (e = true -> heard (rdr up) i (xs t1) = heard (rdr up) i (xs hinted)) -> Decodes (rdr up) i (xs hinted) d -> In m (msgs up e 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> i = 0 /\ (up = true /\ m = (0, 13, true, e) \/ up = false /\ exists z, z <= 15 /\ (e = true -> z = 15) /\ m = (5, z, true, e)).
Proof.
  intros E W D I. pose proof (heard_app (rdr up) i (xs t1) (xs t2)) as H. rewrite <- xs_app, <- E in H.
  destruct (Nat.eq_dec i 0) as [->|N]; [split; [reflexivity|]|rewrite (proj2 (hinted_else _ _ N)) in H; symmetry in H; apply app_eq_nil in H as [H _]; rewrite H in I; destruct up; destruct I].
  destruct up; [left|right]; (split; [reflexivity|]).
  - change (rdr true) with AtServer in *. assert (X : exists txt b, heard AtServer 0 (xs hinted) = [(txt, UFrame (FHeaders b))] /\ len txt = 13) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]). destruct X as (txt & b & X & L). rewrite X in H.
    destruct (heard AtServer 0 (xs t1)) as [|y l]; [destruct I|]. injection H as <- H. symmetry in H. apply app_eq_nil in H as [-> _]. cbn in I. rewrite L in I. destruct I as [<-|[]]. reflexivity.
  - change (rdr false) with AtClient in *. assert (X : heard AtClient 0 (xs hinted) = [(hint_t, UFrame (FUnknown 1 blk_h)); (head_t, UFrame (FHeaders blk_ok)); (data_t, UFrame (FData (HFUri.B "abc")))]) by (vm_compute; reflexivity). rewrite X in H, W.
    remember (heard AtClient 0 (xs t1)) as l eqn:El. clear El. destruct l as [|y1 l]; [destruct I|]. injection H as <- H. destruct l as [|y2 l]; [destruct I|]. injection H as <- H. cbn [place] in I. destruct (d 1) as [fs|] eqn:Df; [|destruct I]. rewrite (hinted_dec _ _ _ D Df) in I.
    destruct l as [|y3 l]; [|injection H as <- H; symmetry in H; apply app_eq_nil in H as [-> _]]; vm_compute in I; destruct I as [<-|[]]; [exists 10|exists 15]; repeat split; try lia. intros Q. specialize (W Q). discriminate W.
Qed.
Theorem hinted_fine : ~ Desync (deeds3 hinted).
Proof.
  assert (Dn : forall w i t1 t2, hinted = t1 ++ CDone w i :: t2 -> heard w i (xs t1) = heard w i (xs hinted)).
  { intros w i t1 t2 E. assert (D : heard w i (xs t2) = []) by (refine (doneb_right hinted _ w i t1 t2 E); vm_compute; reflexivity). rewrite E, xs_app, heard_app. change (xs (CDone w i :: t2)) with (xs t2). now rewrite D, app_nil_r. }
  assert (P : forall l a z e, deeds3 hinted (Put l a z e) -> fst l = 0 /\ e <> Cut /\ (snd l = true /\ a = 0 /\ z = 13 \/ snd l = false /\ (a = 0 /\ z = 5 \/ a = 5 /\ z = 15))).
  { intros l a z e H. inversion H as [up i f z0 la h _ I|up i f z0 la h _ _ I|up i f z0 _ Rs _ I| | | | | | | |]; subst; cbn [fst snd]; [| |exfalso; vm_compute in Rs; repeat (destruct Rs as [Rs|Rs]; [discriminate Rs|]); exact Rs];
      apply hinted_put in I as (-> & [(-> & I)|(-> & [I|I])]); injection I; intros; subst; repeat split; auto; try discriminate; try (match goal with |- (if ?b then _ else _) <> _ => destruct b; discriminate end). }
  assert (G : forall l a z v, deeds3 hinted (Got l a z v) -> snd l = true /\ a = 0 /\ z = 13 \/ snd l = false /\ a = 5 /\ z <= 15 /\ (v = true -> z = 15)).
  { intros l a z v H. inversion H as [| | | | | | |up i t1 t2 d f z0 la h _ E D I _|up i t1 t2 d f z0 la h _ E D I _| |]; subst; cbn [snd].
    - apply (hinted_got _ _ _ _ _ _ _ E no_ D) in I as (_ & [(-> & I)|(-> & z1 & L & _ & I)]); injection I; intros; subst; [now left|right; repeat split; auto; discriminate].
    - pose proof (Dn _ _ _ _ E) as De. apply (hinted_got _ _ _ _ _ _ _ E (fun _ => De) D) in I as (_ & [(-> & I)|(-> & z1 & L & Q & I)]); injection I; intros; subst; [now left|right; repeat split; auto]. }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v H H'|l a z e a' z' v H H' ? ?|l a z e z' H H' ?|l a z z' v H H' ?|l a z z' H H' ?]; apply P in H as (_ & Nc & H); apply G in H'; try (now apply Nc); destruct H as [(S1 & -> & ->)|(S1 & [(-> & ->)|(-> & ->)])]; destruct H' as [(S2 & ? & ?)|(S2 & ? & ? & Q)]; try congruence; try lia; specialize (Q eq_refl); lia.
  - exact (proj1 (by_stream hinted) D).
  - destruct D as [m q n n' M A U N|l a z e p n H Lp M U|m r q q' q0 H|m r q q' H|m r q H]; try (inversion H; fail).
    + inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
    + destruct hinted_own as (_ & N5 & _). inversion M as [| | | | | |i f z1 la h _ I Un| | | |]; subst. inversion U as [| | | | | | | | | |i9 t1 t2 d f9 z2 la2 h2 p0 _ E D I2 L2]; subst.
      apply (hinted_got false _ _ _ _ _ _ E no_ D) in I2 as (_ & [(X & _)|(_ & z3 & _ & _ & I2)]); [discriminate X|]. injection I2 as -> -> _ _. apply P in H as (Z & _ & [(X & _)|(_ & [(-> & ->)|(-> & ->)])]); [discriminate X|lia|]. cbn in Z. subst n. exact (N5 Un).
  - destruct D as ([l a] & x & y & A & B & N). inversion A as [| | |up i f z la h _ I| | | | | | |]; subst. inversion B as [| | | | | | | | |up' i' t1 t2 d f' z' la' h' _ E D I' _|]; subst.
    apply hinted_put in I as (_ & I). apply (hinted_got _ _ _ _ _ _ _ E no_ D) in I' as (_ & I'). destruct I' as [(-> & I')|(-> & z3 & _ & _ & I')]; destruct I as [(X & I)|(X & [I|I])]; try discriminate X; injection I; injection I'; intros; subst; try congruence; try lia. all: now apply N.
Qed.
Theorem hinted_right : Core (Wire3 hinted).
Proof. apply (no_desync_exact _ _ hinted_run); [one_way|apply doneb_right; vm_compute; reflexivity|apply full_right; vm_compute; reflexivity|exact hinted_fine]. Qed.
