(** * DELTA-IV (B2): a connection whose two ends need not agree

    [EarlyConn.joint] takes two things for granted: a piece of a request
    keeps its number and its mark on the way (DELTA-O43), and so does an item
    of a response (DELTA-O44).  Here neither is taken.  Each end cuts what is
    on the wire by itself.

    - [crun]: the events of both ends in one list.  The source reads as a
      piece [q] what the proxy has put as [p]; it numbers the requests that
      it finds one after another ([row]).  The proxy reads as [k] what the
      source has written as [i].  Who has closed writes no more;
    - [Same_words]: the two that [joint] takes.  [crun_joint], [joint_crun]:
      with them, and only with them, it is a run of [joint];
    - [roots]: for each item, the place on the wire where the request begins
      that it was made for, as the source has cut it, of which something was
      read by then; [None] if there is no such request.  It comes from the
      history of the source alone. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
From DMAttr Require Import LineCuts.
Import ListNotations.
Set Default Goal Selector "!".

Definition ev := (pev + sev)%type.
Definition px (t : list ev) : list pev := flat_map (fun e => match e with inl e => [e] | inr _ => [] end) t.
Definition sc (t : list ev) : list sev := flat_map (fun e => match e with inl _ => [] | inr e => [e] end) t.
Lemma px_app a b : px (a ++ b) = px a ++ px b. Proof. apply flat_map_app. Qed.
Lemma sc_app a b : sc (a ++ b) = sc a ++ sc b. Proof. apply flat_map_app. Qed.

Section Run.
Variables (P : proxy) (S : source).
Inductive crun : list ev -> Prop :=
| C0 : crun []
| CPut t p : crun t -> P (px t ++ [Put p]) -> ~ In Leave (px t) -> crun (t ++ [inl (Put p)])
| CCome t i k : crun t -> P (px t ++ [Come k]) -> nth_error (emits (sc t)) (length (comes (px t))) = Some i -> crun (t ++ [inl (Come k)])
| CGot t j k : crun t -> P (px t ++ [Got j k]) -> nth_error (comes (px t)) (length (gots (px t))) = Some k -> crun (t ++ [inl (Got j k)])
| CLeave t : crun t -> P (px t ++ [Leave]) -> crun (t ++ [inl Leave])
| CTake t p q : crun t -> S (sc t ++ [Take q]) -> nth_error (puts (px t)) (length (takes (sc t))) = Some p -> row (takes (sc t) ++ [q]) -> crun (t ++ [inr (Take q)])
| CEmit t i : crun t -> S (sc t ++ [Emit i]) -> ~ In Shut (sc t) -> crun (t ++ [inr (Emit i)])
| CShut t : crun t -> S (sc t ++ [Shut]) -> crun (t ++ [inr Shut]).
End Run.

(** ** What the wire keeps *)
Definition Same_words (ph : list pev) (sh : list sev) : Prop :=
  (forall m p q, nth_error (puts ph) m = Some p -> nth_error (takes sh) m = Some q -> p = q) /\
  (forall m i k, nth_error (emits sh) m = Some i -> nth_error (comes ph) m = Some k -> i_kind i = k).
Lemma same_front a b a' b' : Same_words (a ++ b) (a' ++ b') -> Same_words a a'.
Proof.
  intros [H H']. rewrite puts_app, takes_app in H. rewrite emits_app, comes_app in H'. split; intros m; intros.
  - apply (H m); apply nth_app; assumption.
  - apply (H' m); apply nth_app; assumption.
Qed.
Record Sound (ph : list pev) (sh : list sev) : Prop := mkSound {
  so_puts : row (puts ph); so_takes : row (takes sh); so_read : length (takes sh) <= length (puts ph);
  so_come : length (comes ph) <= length (emits sh); so_got : exists z, comes ph = gots ph ++ z }.
Lemma claims_len ph : length (claims ph) = length (gots ph).
Proof. unfold claims, gots. induction ph as [|e ph IH]; [reflexivity|]. cbn [flat_map]. rewrite !length_app, IH. now destruct e. Qed.
Section Facts.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Lemma crun_said t : crun P S t -> (px t = [] \/ P (px t)) /\ (sc t = [] \/ S (sc t)).
Proof. induction 1; [cbn; auto|..]; rewrite px_app, sc_app; cbn [px sc flat_map app]; rewrite ?app_nil_r; intuition. Qed.
Lemma crun_sound t : crun P S t -> Sound (px t) (sc t).
Proof.
  induction 1 as [|t p R IH H L|t i k R IH H N|t j k R IH H N|t R IH H|t p q R IH H N W|t i R IH H L|t R IH H]; [repeat split; try apply Row0; cbn; auto; now exists []|..]; destruct IH as [A B C D (z & E)]; rewrite px_app, sc_app; cbn [px sc flat_map app]; rewrite ?app_nil_r;
    constructor; rewrite ?puts_app, ?takes_app, ?comes_app, ?emits_app, ?gots_app; cbn [puts takes comes emits gots flat_map app]; rewrite ?app_nil_r, ?length_app; cbn [length]; auto; try lia; try (now exists z).
  - pose proof (or_row _ O _ H) as Q. now rewrite puts_app in Q.
  - pose proof (nth_low _ _ _ N). lia.
  - exists (z ++ [k]). now rewrite E, app_assoc.
  - rewrite E in N |- *. rewrite nth_error_app2, Nat.sub_diag in N by lia. destruct z as [|k' z]; [discriminate N|]. injection N as ->. exists z. now rewrite <- app_assoc.
  - pose proof (nth_low _ _ _ N). lia.
Qed.
Lemma crun_front t t' : crun P S (t ++ t') -> crun P S t.
Proof. induction t' as [|e t' IH] using rev_ind; intros R; [now rewrite app_nil_r in R|]. rewrite app_assoc in R. apply IH. inversion R as [E|? ? R0 _ _ E|? ? ? R0 _ _ E|? ? ? R0 _ _ E|? R0 _ E|? ? ? R0 _ _ _ E|? ? R0 _ _ E|? R0 _ E]; [destruct (t ++ t'); discriminate E|..]; apply app_inj_tail in E as [-> _]; exact R0. Qed.
(** Who has closed writes no more. *)
Lemma crun_quit t t' : crun P S (t ++ t') -> (In Leave (px t) -> puts (px t') = []) /\ (In Shut (sc t) -> emits (sc t') = []).
Proof.
  induction t' as [|e t' IH] using rev_ind; intros R; [auto|]. rewrite app_assoc in R. destruct (IH (crun_front _ _ R)) as [A B]. rewrite px_app, sc_app, puts_app, emits_app.
  assert (U : forall x, In x (px t) -> In x (px (t ++ t'))) by (intros; rewrite px_app; apply in_or_app; now left). assert (V : forall x, In x (sc t) -> In x (sc (t ++ t'))) by (intros; rewrite sc_app; apply in_or_app; now left).
  split; intros I; [rewrite (A I)|rewrite (B I)]; cbn [app];
    inversion R as [E|? ? R0 ? L E|? ? ? R0 _ _ E|? ? ? R0 _ _ E|? R0 _ E|? ? ? R0 _ _ _ E|? ? R0 ? L E|? R0 _ E]; try (destruct (t ++ t'); discriminate E); apply app_inj_tail in E as [-> <-]; try reflexivity; destruct L; auto.
Qed.
Theorem crun_joint t : crun P S t -> Same_words (px t) (sc t) -> joint P S (px t) (sc t).
Proof.
  induction 1 as [|t p R IH H L|t i k R IH H N|t j k R IH H N|t R IH H|t p q R IH H N W|t i R IH H L|t R IH H]; intros K; [constructor|..]; rewrite px_app, sc_app in *; cbn [px sc flat_map app] in *; rewrite ?app_nil_r in *.
  - apply JPut; [apply IH|exact H]. now apply (same_front _ [Put p] _ []); rewrite app_nil_r.
  - assert (E : i_kind i = k) by (apply (proj2 K (length (comes (px t)))); [exact N|rewrite comes_app, nth_error_app2, Nat.sub_diag by lia; reflexivity]). subst k. apply (JCome _ _ _ _ i); [apply IH|exact H|exact N]. now apply (same_front _ [Come (i_kind i)] _ []); rewrite app_nil_r.
  - apply JGot; [apply IH|exact H|exact N]. now apply (same_front _ [Got j k] _ []); rewrite app_nil_r.
  - apply JLeave; [apply IH|exact H]. now apply (same_front _ [Leave] _ []); rewrite app_nil_r.
  - assert (E : p = q) by (apply (proj1 K (length (takes (sc t)))); [exact N|rewrite takes_app, nth_error_app2, Nat.sub_diag by lia; reflexivity]). subst q. apply JTake; [apply IH|exact H|exact N]. now apply (same_front _ [] _ [Take p]); rewrite app_nil_r.
  - apply JEmit; [apply IH|exact H]. now apply (same_front _ [] _ [Emit i]); rewrite app_nil_r.
  - apply JShut; [apply IH|exact H]. now apply (same_front _ [] _ [Shut]); rewrite app_nil_r.
Qed.
(** A side that has closed writes no more; every run of [joint] of which
    that holds is one here. *)
Definition ceases (ph : list pev) (sh : list sev) : Prop :=
  (forall a p b, ph = a ++ Put p :: b -> ~ In Leave a) /\ (forall a i b, sh = a ++ Emit i :: b -> ~ In Shut a).
Lemma ceases_front a b a' b' : ceases (a ++ b) (a' ++ b') -> ceases a a'.
Proof. intros [H H']. split; intros x y z ->; [apply (H x y (z ++ b))|apply (H' x y (z ++ b'))]; now rewrite <- app_assoc. Qed.
Theorem joint_crun ph sh : joint P S ph sh -> ceases ph sh -> exists t, crun P S t /\ px t = ph /\ sc t = sh.
Proof.
  intros J. induction J as [|ph sh p J IH H|ph sh i J IH H N|ph sh j k J IH H N|ph sh J IH H|ph sh p J IH H N|ph sh i J IH H|ph sh J IH H]; intros K; [exists []; split; [constructor|auto]|..].
  all: assert (K0 : ceases ph sh) by (split; [intros x y z ->; first [exact (proj1 K _ _ _ eq_refl)|exact (proj1 K _ _ _ (eq_sym (app_assoc x (Put y :: z) _)))]|intros x y z ->; first [exact (proj2 K _ _ _ eq_refl)|exact (proj2 K _ _ _ (eq_sym (app_assoc x (Emit y :: z) _)))]]).
  all: destruct (IH K0) as (t & R & Ep & Es); subst.
  - exists (t ++ [inl (Put p)]). split; [apply CPut; auto; exact (proj1 K _ _ [] eq_refl)|]. rewrite px_app, sc_app. cbn. now rewrite app_nil_r.
  - exists (t ++ [inl (Come (i_kind i))]). split; [now apply (CCome _ _ _ i)|]. rewrite px_app, sc_app. cbn. now rewrite app_nil_r.
  - exists (t ++ [inl (Got j k)]). split; [now apply CGot|]. rewrite px_app, sc_app. cbn. now rewrite app_nil_r.
  - exists (t ++ [inl Leave]). split; [now apply CLeave|]. rewrite px_app, sc_app. cbn. now rewrite app_nil_r.
  - exists (t ++ [inr (Take p)]). split; [|rewrite px_app, sc_app; cbn; now rewrite app_nil_r]. apply (CTake _ _ _ p); auto. exact (proj1 (take_row _ O _ _ _ (proj1 (joint_said _ _ _ _ J)) (joint_wire _ _ _ _ J) N)).
  - exists (t ++ [inr (Emit i)]). split; [apply CEmit; auto; exact (proj2 K _ _ [] eq_refl)|]. rewrite px_app, sc_app. cbn. now rewrite app_nil_r.
  - exists (t ++ [inr Shut]). split; [now apply CShut|]. rewrite px_app, sc_app. cbn. now rewrite app_nil_r.
Qed.
End Facts.
Lemma joint_same P S ph sh : joint P S ph sh -> Same_words ph sh.
Proof.
  intros J. pose proof (joint_wire _ _ _ _ J) as W. destruct W as [(z & A) (z' & B) _]. split.
  - intros m p q N N'. rewrite A in N. rewrite (nth_app _ z _ _ N') in N. congruence.
  - intros m i k N N'. apply (nth_app _ z') in N'. rewrite <- B, nth_error_map, N in N'. now injection N'.
Qed.

(** ** The marks *)
Definition is_last (g : stage) : bool := match g with Last => true | _ => false end.
Definition lasts (l : list piece) : list bool := map (fun p => is_last (p_at p)) l.
Definition finals (l : list kind) : list bool := map is_fin l.
Lemma lasts_app a b : lasts (a ++ b) = lasts a ++ lasts b. Proof. apply map_app. Qed.
Lemma finals_app a b : finals (a ++ b) = finals a ++ finals b. Proof. apply map_app. Qed.
Lemma trues_fins l : trues (finals l) = fins l.
Proof. unfold trues, finals, fins. induction l as [|k l IH]; [reflexivity|]. cbn. destruct (is_fin k); cbn; now rewrite ?IH. Qed.
(** The number of a piece is the count of the requests that are over before it. *)
Lemma row_number l : row l -> forall m p, nth_error l m = Some p -> trues (firstn m (lasts l)) = p_no p.
Proof.
  assert (E : forall (l : list piece) p x, firstn (length l) (lasts ((l ++ [p]) ++ x)) = lasts l) by (intros l0 p x; rewrite <- app_assoc, lasts_app; unfold lasts; rewrite <- (length_map (fun p => is_last (p_at p)) l0), firstn_app, Nat.sub_diag, firstn_all; cbn; apply app_nil_r).
  assert (G : forall l p, row (l ++ [p]) -> (forall m x, nth_error l m = Some x -> trues (firstn m (lasts l)) = p_no x) -> trues (lasts l) = p_no p -> forall m x, nth_error (l ++ [p]) m = Some x -> trues (firstn m (lasts (l ++ [p]))) = p_no x).
  { intros l0 p _ H Q m x N. destruct (Nat.lt_ge_cases m (length l0)) as [L|L].
    - rewrite nth_error_app1 in N by lia. rewrite lasts_app, firstn_app. unfold lasts at 2. rewrite length_map. replace (m - length l0) with 0 by lia. cbn. rewrite app_nil_r. exact (H _ _ N).
    - pose proof (nth_low _ _ _ N) as K. rewrite length_app in K. cbn in K. assert (m = length l0) as -> by lia. rewrite nth_error_app2, Nat.sub_diag in N by lia. injection N as <-. specialize (E l0 p []). rewrite app_nil_r in E. now rewrite E. }
  assert (Z : forall l p, (forall m x, nth_error (l ++ [p]) m = Some x -> trues (firstn m (lasts (l ++ [p]))) = p_no x) -> trues (lasts (l ++ [p])) = p_no p + if is_last (p_at p) then 1 else 0).
  { intros l0 p H. specialize (H (length l0) p). rewrite nth_error_app2, Nat.sub_diag in H by lia. specialize (H eq_refl). specialize (E l0 p []). rewrite app_nil_r in E. rewrite E in H. rewrite lasts_app, trues_app, H. unfold lasts, trues. cbn. now destruct (is_last (p_at p)). }
  induction 1 as [|g|l n g g' R IH N1 N2|l n g' R IH].
  - intros [|m] p N; discriminate N.
  - apply (G [] (Piece 0 g)); [constructor|intros [|m] x N; discriminate N|reflexivity].
  - apply G; [now constructor|exact IH|]. rewrite (Z _ _ IH). cbn. destruct g; cbn; [lia|lia|now destruct N1].
  - apply G; [now constructor|exact IH|]. rewrite (Z _ _ IH). cbn. lia.
Qed.

(** ** What an item was made for *)
Fixpoint spot_of (j : nat) (l : list piece) : option nat := match l with [] => None | p :: l => if p_no p =? j then Some 0 else option_map Datatypes.S (spot_of j l) end.
Lemma spot_some j l a : spot_of j l = Some a <-> (exists p, nth_error l a = Some p /\ p_no p = j) /\ forall m p, m < a -> nth_error l m = Some p -> p_no p <> j.
Proof.
  revert a. induction l as [|p l IH]; intros a; cbn [spot_of]; [split; [discriminate|intros [(x & N & _) _]; destruct a; discriminate N]|]. destruct (Nat.eqb_spec (p_no p) j) as [E|E].
  - split; [intros [= <-]; split; [exists p; auto|intros; lia]|]. intros [_ H]. destruct a as [|a]; [reflexivity|]. destruct (H 0 p ltac:(lia) eq_refl E).
  - destruct a as [|a].
    + split; [destruct (spot_of j l); discriminate|]. intros [(x & [= <-] & Q) _]. now destruct E.
    + destruct (spot_of j l) as [b|]; cbn.
      * split.
        { intros [= <-]. destruct (proj1 (IH b) eq_refl) as [A B]. split; [exact A|]. intros [|m] x L N; [injection N as <-; exact E|apply (B m x); [lia|exact N]]. }
        { intros [A B]. f_equal. f_equal. enough (Q : Some b = Some a) by now injection Q. apply IH. split; [exact A|]. intros m x L N. exact (B (Datatypes.S m) x ltac:(lia) N). }
      * split; [discriminate|]. intros [A B]. enough (Q : @None nat = Some a) by discriminate Q. apply IH. split; [exact A|]. intros m x L N. exact (B (Datatypes.S m) x ltac:(lia) N).
Qed.
Lemma spot_none j l : spot_of j l = None <-> forall p, In p l -> p_no p <> j.
Proof.
  induction l as [|p l IH]; cbn [spot_of]; [split; [intros _ q []|auto]|]. destruct (Nat.eqb_spec (p_no p) j) as [E|E]; [split; [discriminate|intros H; destruct (H p (or_introl eq_refl) E)]|].
  destruct (spot_of j l) as [b|]; cbn; [split; [discriminate|intros H; enough (Q : Some b = None) by discriminate Q; apply IH; intros q I; apply H; now right]|]. split; [intros _ q [<-|I]; [exact E|now apply (proj1 IH eq_refl)]|auto].
Qed.
Definition root (seen : list piece) (c : option nat) : option nat := match c with Some j => spot_of j seen | None => None end.
Fixpoint roots (seen : list piece) (h : list sev) : list (option nat) := match h with
  | [] => [] | Take p :: h => roots (seen ++ [p]) h | Emit i :: h => root seen (i_cause i) :: roots seen h | Shut :: h => roots seen h end.
Lemma roots_app a b : forall s, roots s (a ++ b) = roots s a ++ roots (s ++ takes a) b.
Proof.
  induction a as [|e a IH]; intros s; [cbn; now rewrite app_nil_r|]. destruct e as [p|i|]; cbn [app roots]; rewrite IH; [|reflexivity|reflexivity]. change (takes (Take p :: a)) with ([p] ++ takes a). now rewrite app_assoc.
Qed.
Lemma roots_len h : forall s, length (roots s h) = length (emits h).
Proof. induction h as [|e h IH]; intros s; [reflexivity|]. destruct e; cbn [roots length]; rewrite IH; reflexivity. Qed.
(** Each has its item, and the source had read by then what is at the place. *)
Lemma roots_at h : forall m r, nth_error (roots [] h) m = Some r -> exists a i b, h = a ++ Emit i :: b /\ nth_error (emits h) m = Some i /\ length (emits a) = m /\ r = root (takes a) (i_cause i).
Proof.
  induction h as [|e h IH] using rev_ind; intros m r N; [destruct m; discriminate N|]. rewrite roots_app in N. destruct (Nat.lt_ge_cases m (length (roots [] h))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. destruct (IH _ _ N) as (a & i & b & -> & E & La & Er). exists a, i, (b ++ [e]). split; [now rewrite <- app_assoc|]. split; [|auto]. rewrite emits_app. now apply nth_app.
  - rewrite nth_error_app2 in N by exact L. rewrite roots_len in N, L. destruct e as [p|i|]; [now destruct (m - _)| |now destruct (m - _)]. cbn [roots app] in N. destruct (m - length (emits h)) as [|k] eqn:D; [|now destruct k]. cbn in N. injection N as <-.
    exists h, i, []. repeat split; [|lia]. rewrite emits_app, nth_error_app2, D by lia. reflexivity.
Qed.
Lemma root_place h m a : row (takes h) -> nth_error (roots [] h) m = Some (Some a) -> exists i j, nth_error (emits h) m = Some i /\ i_cause i = Some j /\ a < length (takes h) /\ opens (lasts (takes h)) a /\ trues (firstn a (lasts (takes h))) = j.
Proof.
  intros R N. destruct (roots_at _ _ _ N) as (x & i & y & -> & E & _ & Q). unfold root in Q. destruct (i_cause i) as [j|] eqn:C; [|discriminate Q]. symmetry in Q. apply spot_some in Q as [(p & Np & Ep) F]. exists i, j. rewrite takes_app in R |- *.
  split; [exact E|]. split; [exact C|]. pose proof (nth_low _ _ _ Np) as L. split; [rewrite length_app; lia|]. assert (T : trues (firstn a (lasts (takes x ++ takes (Emit i :: y)))) = j) by (rewrite <- Ep; apply row_number; [exact R|now apply nth_app]). split; [|exact T].
  destruct a as [|m0]; [exact I|]. cbn. destruct (nth_in (takes x) m0 ltac:(lia)) as [q Nq]. unfold lasts. rewrite nth_error_map. rewrite (nth_app _ _ _ _ Nq). cbn. destruct (is_last (p_at q)) eqn:Lq; [reflexivity|exfalso]. apply (F m0 q ltac:(lia) Nq).
  pose proof (row_number _ R m0 q (nth_app _ _ _ _ Nq)) as T0. rewrite <- T0, <- T. assert (H : nth_error (lasts (takes x ++ takes (Emit i :: y))) m0 = Some false) by (unfold lasts; rewrite nth_error_map, (nth_app _ _ _ _ Nq); cbn; now rewrite Lq).
  clear - H. revert m0 H. induction (lasts (takes x ++ takes (Emit i :: y))) as [|b l IH]; intros [|m0] H; try discriminate H; cbn [firstn].
  - injection H as ->. reflexivity.
  - cbn in H. unfold trues in *. cbn [filter]. destruct b; cbn [length]; now rewrite (IH _ H).
Qed.
