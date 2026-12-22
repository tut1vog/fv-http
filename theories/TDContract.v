(** * TD27, TD29 (file TDContract): a contract whose parameter is a set of messages

    docs/td-ii-b-v1.md.  A research object, not a candidate.  Every reader
    here is [Valid] and [Tight] ([TDLayer]).

    - The writer: every message is in [M] ([Writes]).  The reader: at the
      start of a message of [M] that messages of [M] follow, it refuses or
      takes that message ([Reads]).  Neither names the other component, an
      execution, or a target.
    - [contract_sound], [contract_all]: safe from both targets, with one
      proof a component and none a pair.  [contract_exact]: the demand on
      the reader is exactly safety with every writer of [M].
      [contract_mono]: a larger [M] admits more writers and fewer readers.
    - Coverage.  [covered_iff]: a pair has some contract exactly when the
      reader is safe with every sequence of the messages of [w].
      [stream_covered]: always so for a reader that decides on what it takes
      and whose starts and ends on [w] are those of [w], message by
      message.  A refusal meets [Reads]: safe, not served.  Lost: [early_stop_lost],
      [order_lost].
    - [contract_joint]: under a contract the joint observation has no flag
      set and is known up to one number, how many messages were read; the
      contract does not give that number ([TDAlpha.count_open]).
    - Instances in the synthetic language: [line_reads], [counted_reads],
      [headed_reads]; [counted_not_line]: the demand can fail.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes MTSufficiency JDDomain JDProfile JCLocal JCComp TDContext TDJoint TDLayer.
Import ListNotations.

Definition Safe (w : list bytes) (r : rdesc) : Prop := ~ QCross (sys w r) /\ ~ QEnd (sys w r).

(** ** The contract *)
(** The parameter is a set of messages.  The writer writes messages of the
    set.  The reader, at the start of a message of the set followed by
    messages of the set, refuses or takes that message. *)
Definition Lang (M : bytes -> Prop) : Prop := forall x, M x -> x <> [].
Definition Reads (M : bytes -> Prop) (r : rdesc) : Prop := forall x ts, M x -> Forall M ts ->
  match r (concat (x :: ts)) with Some (m, _, _) => m = length x | None => True end.
Definition Writes (M : bytes -> Prop) (w : list bytes) : Prop := Forall M w.

Lemma writes_ok M w : Lang M -> Writes M w -> WOk w.
Proof. intros L W. eapply Forall_impl; [|exact W]. exact L. Qed.

Lemma reads_walk M r w : Reads M r -> Writes M w -> walk r w = false.
Proof.
  intros R W. induction W as [|x w Mx W IH]; [reflexivity|]. cbn [walk]. specialize (R x w Mx W).
  destruct (r (concat (x :: w))) as [((m, c), k)|]; [|reflexivity]. rewrite R, Nat.eqb_refl, IH. destruct k; reflexivity.
Qed.

Theorem contract_sound M w r : Lang M -> Valid r -> Tight r -> Writes M w -> Reads M r -> Safe w r.
Proof. intros L V T W R. apply (walk_safe w r (writes_ok M w L W) V T). exact (reads_walk M r w R W). Qed.

(** One proof a component: [length ws + length rs] of them for all pairs. *)
Corollary contract_all M ws rs : Lang M -> Forall (Writes M) ws -> Forall (fun r => Valid r /\ Tight r /\ Reads M r) rs ->
  forall w r, In w ws -> In r rs -> Safe w r.
Proof.
  intros L W R w r Iw Ir. rewrite Forall_forall in W, R. destruct (R r Ir) as (V & T & Rr). exact (contract_sound M w r L V T (W w Iw) Rr).
Qed.

(** The demand on the reader is exactly safety with every writer of the set. *)
Theorem contract_exact M r : Lang M -> Valid r -> Tight r -> (Reads M r <-> forall w, Writes M w -> Safe w r).
Proof.
  intros L V T. split; [intros R w W; exact (contract_sound M w r L V T W R)|]. intros H x ts Mx Mts.
  assert (W : Writes M (x :: ts)) by (constructor; assumption). pose proof (proj2 (walk_safe _ r (writes_ok M _ L W) V T) (H _ W)) as K. cbn [walk] in K.
  destruct (r (concat (x :: ts))) as [((m, c), k)|]; [|exact I]. apply orb_false_iff in K as (K & _). apply negb_false_iff, Nat.eqb_eq in K. exact K.
Qed.

Theorem contract_mono (M M' : bytes -> Prop) r w : (forall x, M x -> M' x) -> (Reads M' r -> Reads M r) /\ (Writes M w -> Writes M' w).
Proof.
  intros S. split; [|intros W; eapply Forall_impl; [exact S|exact W]]. intros R x ts Mx Mts. apply R; [exact (S x Mx)|]. eapply Forall_impl; [exact S|exact Mts].
Qed.

(** ** Coverage *)
Definition Covered (w : list bytes) (r : rdesc) : Prop := exists M, Lang M /\ Writes M w /\ Reads M r.

(** A pair has a contract exactly when the reader is safe with every
    sequence of the messages of [w], in any order and number. *)
Theorem covered_iff w r : WOk w -> Valid r -> Tight r -> (Covered w r <-> forall w', Forall (fun x => In x w) w' -> Safe w' r).
Proof.
  intros O V T. assert (L : Lang (fun x => In x w)) by (intros x I; unfold WOk in O; rewrite Forall_forall in O; exact (O x I)). split.
  - intros (M & LM & W & R) w' F. apply (contract_sound M w' r LM V T); [|exact R]. unfold Writes in *. rewrite Forall_forall in *. auto.
  - intros H. exists (fun x => In x w). split; [exact L|]. split; [apply Forall_forall; auto|]. exact (proj2 (contract_exact _ r L V T) H).
Qed.

(** A reader that decides on what it takes, and reads everything [w] wrote as
    [w] wrote it, always has one. *)
Lemma reads_each r : Valid r -> Tight r -> forall w f p, length (concat w) <= f -> marks (go f r p (concat w)) = wmsgs p w ->
  forall x, In x w -> exists k t, r (x ++ t) = Some (length x, length x, k).
Proof.
  intros V T. induction w as [|x w IH]; intros f p L E y I; [destruct I|]. destruct f as [|f]; [discriminate E|]. cbn [go wmsgs] in E.
  destruct (r (concat (x :: w))) as [((m, c), k)|] eqn:R; [|discriminate E]. unfold marks in E. cbn [map fst] in E. injection E as Em E.
  assert (m = length x) by lia. subst m. destruct (V _ _ _ _ R) as (Lx & Lc & Ls).
  assert (Lw : length (concat (x :: w)) = length x + length (concat w)) by (cbn; apply length_app).
  destruct k.
  - destruct w as [|z w]; [|discriminate E]. destruct I as [<-|[]]. cbn in Ls. rewrite app_nil_r in Ls. exists true, []. cbn [concat] in R. rewrite R. repeat f_equal. lia.
  - pose proof (T _ _ _ _ R eq_refl) as ->. destruct I as [<-|I]; [exists false, (concat w); exact R|].
    apply (IH f (p + length x)); [lia| |exact I]. unfold marks. replace (concat w) with (skipn (length x) (concat (x :: w))) at 1
      by (cbn; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity). exact E.
Qed.

Theorem stream_covered w r : WOk w -> Stream r -> marks (run r (concat w)) = wmsgs 0 w -> Covered w r.
Proof.
  intros O S E. pose proof (stream_tight r S) as T. destruct S as (V & P). exists (fun x => In x w).
  split; [intros x I; unfold WOk in O; rewrite Forall_forall in O; exact (O x I)|]. split; [apply Forall_forall; auto|]. intros x ts I _.
  destruct (reads_each r V T w _ 0 (le_n _) E x I) as (k & t & R). destruct (P _ _ _ _ R) as (_ & Q). cbn [concat].
  rewrite (Q (x ++ concat ts)); [reflexivity| |rewrite length_app; lia]. rewrite !firstn_app, !firstn_all, !Nat.sub_diag. reflexivity.
Qed.

(** What is lost: a reader that is safe because it stops early. *)
Theorem early_stop_lost : let w := [[ax]; [ax; ax]] in Stream (probe [ax]) /\ WOk w /\ Safe w (probe [ax]) /\ ~ Covered w (probe [ax]).
Proof.
  cbn zeta. assert (S : Stream (probe [ax])) by apply probe_stream. assert (O : WOk [[ax]; [ax; ax]]) by (repeat constructor; discriminate).
  split; [exact S|]. split; [exact O|]. split; [split; byb|]. intros C.
  pose proof (proj1 (covered_iff _ _ O (proj1 S) (stream_tight _ S)) C) as K. destruct (K [[ax; ax]] ltac:(constructor; [right; left; reflexivity|constructor])) as (_ & N). apply N. byb.
Qed.

(** Or one that decides by the length of the whole input: it reads all of
    [w] correctly, and the same messages in another order wrongly. *)
Theorem order_lost : exists w r, WOk w /\ Valid r /\ Tight r /\ marks (run r (concat w)) = wmsgs 0 w /\ Safe w r /\ ~ Covered w r.
Proof.
  set (w := [[ax]; [ax; ax]]). set (r := replay 3 [(0, 1, 1); (1, 3, 3)]). assert (O : WOk w) by (repeat constructor; discriminate).
  assert (V : Valid r). { apply replay_valid; [cbn; repeat split; lia|]. intros s m c [E|[E|[]]]; injection E as <- <- <-; lia. }
  assert (T : Tight r). { intros s m c k E _. unfold r, replay in E. cbn [find fst] in E. destruct (0 =? _); [injection E as <- <- _; reflexivity|].
    destruct (1 =? _); [injection E as <- <- _; reflexivity|discriminate]. }
  exists w, r. split; [exact O|]. split; [exact V|]. split; [exact T|]. split; [reflexivity|]. split; [split; byb|]. intros C.
  pose proof (proj1 (covered_iff _ _ O V T) C) as K. destruct (K [[ax; ax]; [ax]] ltac:(constructor; [right; left; reflexivity|constructor; [left; reflexivity|constructor]])) as (_ & N). apply N. byb.
Qed.

(** ** The joint observation of a pair with a contract *)
(** No flag, and the messages not yet read: one number about the pair. *)
Theorem contract_joint M w r : Lang M -> (forall s m c k, r s = Some (m, c, k) -> c = m) -> Valid r -> Writes M w -> Reads M r ->
  exists n, joint (sys w r) = ((false, false), lens (skipn n (wmsgs 0 w))).
Proof.
  intros L T V W R. unfold joint, sys, run. cbn [wr rd].
  assert (G : forall w, Writes M w -> forall f p, exists n, fold_left step (map rel (go f r p (concat w))) ((false, false), lens (wmsgs p w)) = ((false, false), lens (skipn n (wmsgs p w)))).
  { clear w W. intros w W. induction W as [|x w Mx W IH]; intros f p; [exists 0; cbn [concat]; rewrite (go_nil r f p V); reflexivity|].
    destruct f as [|f]; [exists 0; reflexivity|]. cbn [go]. specialize (R x w Mx W).
    destruct (r (concat (x :: w))) as [((m, c), k)|] eqn:E; [|exists 0; reflexivity]. subst m. pose proof (T _ _ _ _ E) as ->.
    assert (Px : 0 < length x) by (specialize (L x Mx); destruct x; [congruence|cbn; lia]).
    assert (St : step ((false, false), lens (wmsgs p (x :: w))) (rel (p, p + length x, p + length x)) = ((false, false), lens (wmsgs (p + length x) w))).
    { cbn [wmsgs lens map fst snd rel step]. replace (p + length x - p) with (length x) by lia. cbn [fits off drop]. rewrite Nat.leb_refl, Nat.eqb_refl, Nat.ltb_irrefl, Nat.sub_diag, drop0.
      replace (length x =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
    cbn [map fold_left]. rewrite St. destruct k; [exists 1; reflexivity|]. replace (skipn (length x) (concat (x :: w))) with (concat w)
      by (cbn; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity). destruct (IH f (p + length x)) as (n & H). exists (S n). exact H. }
  exact (G w W _ 0).
Qed.

(** ** Instances in the synthetic language *)
(** Lines: the delimiter ends the message and occurs nowhere else in it. *)
Definition Line (d : byte) (x : bytes) : Prop := exists h, ~ In d h /\ x = h ++ [d].
(** A length byte and that many bytes. *)
Definition Counted (x : bytes) : Prop := exists n y, x = n :: y /\ length y = N.to_nat (Byte.to_N n).
(** A length byte, the end of the head, and that many bytes. *)
Definition Headed (b : byte) (x : bytes) : Prop := exists n y, n <> b /\ x = n :: b :: y /\ length y = N.to_nat (Byte.to_N n).

Lemma idx_line d h t : ~ In d h -> idx d (h ++ d :: t) = Some (length h).
Proof.
  induction h as [|x h IH]; intros N; cbn; [rewrite beq_refl; reflexivity|]. rewrite (beq_ne x d) by (intros ->; apply N; left; reflexivity).
  rewrite IH by (intros I; apply N; right; exact I). reflexivity.
Qed.

Theorem line_reads d : Lang (Line d) /\ Reads (Line d) (interp (Delim d)).
Proof.
  split; [intros x (h & _ & ->) E; destruct h; discriminate E|]. intros x ts (h & N & ->) _. cbn [concat interp]. rewrite <- app_assoc. cbn [app].
  rewrite (idx_line d h _ N), length_app. cbn. lia.
Qed.
Theorem counted_reads : Lang Counted /\ Reads Counted lenb.
Proof.
  split; [intros x (n & y & -> & _); discriminate|]. intros x ts (n & y & -> & E) _. cbn [concat app lenb]. rewrite <- E.
  destruct (_ <=? _); [reflexivity|exact I].
Qed.
Theorem headed_reads b : Lang (Headed b) /\ Reads (Headed b) (hlen b).
Proof.
  split; [intros x (n & y & _ & -> & _); discriminate|]. intros x ts (n & y & N & -> & E) _. cbn [concat app hlen].
  rewrite (beq_ne n b N), beq_refl, <- E. destruct (_ <=? _); [reflexivity|exact I].
Qed.

(** The contract is not empty of content: with the set of the other reader
    the demand fails, and some writer shows it. *)
Theorem counted_not_line : ~ Reads (Line dx) lenb /\ Writes (Line dx) [[one; ax; dx]] /\ QEnd (sys [[one; ax; dx]] lenb).
Proof.
  assert (X : Line dx [one; ax; dx]) by (exists [one; ax]; split; [intros [E|[E|[]]]; discriminate E|reflexivity]).
  split; [intros R; specialize (R _ [] X (Forall_nil _)); vm_compute in R; discriminate R|]. split; [repeat constructor; exact X|byb].
Qed.
