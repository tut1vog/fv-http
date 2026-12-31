(** * DELTA-IV (B3): what has to be shown of two programs, one duty at a time

    [EarlyConn.joint] takes two things for granted, that the words of the
    requests and of the responses are the same at both ends (DELTA-O43,
    DELTA-O44).  Here each is taken apart into duties that can be shown of an
    implementation, each by itself.

    - [Kept], [Real], [Cut]: an end that the writer made is found, if the
      reader goes on behind it; an end that the reader finds is one that the
      writer made, if the writer went on; and also if he gave up there.
      [fit_duties]: these three are the agreement of a line in SD 2.1;
    - [starts_follow] (B3-01): that the beginnings are the same, and that the
      requests have the same numbers, is no duty beside [Kept] and [Real]:
      it follows;
    - [req_head], [same_requests] (B3-01): the end of the head is one, and
      SD 2.1 does not see it.  [response_duties] (B3-02): the three for the
      responses;
    - [inter_ok], [same_kinds] (B3-06): which octets are of an interim
      response.  [mute_same]: SD 2.1 does not see this either;
      [full_line]: an agreement of all the ends, those of interim responses
      too, with [inter_ok], has the agreement of SD 2.1 in it, and
      [hint_taken] is not a consequence of that one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRRelay.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe.
Import ListNotations.
Set Default Goal Selector "!".

(** ** One line *)
Definition Kept (w r : list bool) : Prop := forall m, nth_error w m = Some true -> S m < length r -> nth_error r m = Some true.
Definition Real (w r : list bool) : Prop := forall m, nth_error r m = Some true -> S m < length w -> nth_error w m = Some true.
Definition Cut (w r : list bool) (q : Prop) : Prop := q -> forall m, nth_error r m = Some true -> S m = length w -> nth_error w m = Some true.
Theorem fit_duties w r q : length r <= length w -> (Fit w r q <-> Kept w r /\ Real w r /\ Cut w r q).
Proof.
  intros L. split.
  - intros F. split; [|split].
    + intros m N Lm. exact (proj2 (F m ltac:(lia)) N Lm).
    + intros m N Lm. exact (proj1 (F m (nth_low _ _ _ N)) N (or_introl Lm)).
    + intros Q m N _. exact (proj1 (F m (nth_low _ _ _ N)) N (or_intror Q)).
  - intros (K & R & C) m Lm. split; [|exact (fun N => K m N)]. intros N [G|G]; [exact (R m N G)|]. destruct (Nat.eq_dec (S m) (length w)) as [E|E]; [exact (C G m N E)|apply R; [exact N|lia]].
Qed.
(** The beginnings are no duty of their own. *)
Theorem starts_follow w r : length r <= length w -> Kept w r -> Real w r -> forall a, a < length r -> (opens w a <-> opens r a) /\ trues (firstn a w) = trues (firstn a r).
Proof.
  intros L K R a La. assert (F : Fit w r False) by (apply fit_duties; [exact L|]; split; [exact K|]; split; [exact R|intros []]). split; [exact (fit_opens _ _ _ L a F La)|]. now rewrite (fit_firstn _ _ _ a L F La).
Qed.
(** Each of the three is needed. *)
Theorem duties_apart :
  (Real [true; false] [false; false] /\ Cut [true; false] [false; false] True /\ ~ Fit [true; false] [false; false] True) /\
  (Kept [false; false] [true; false] /\ Cut [false; false] [true; false] True /\ ~ Fit [false; false] [true; false] True) /\
  (Kept [false] [true] /\ Real [false] [true] /\ ~ Fit [false] [true] True).
Proof.
  split; [|split]; (split; [|split]).
  - intros [|[|[|m]]] N _; discriminate N.
  - intros _ [|[|[|m]]] N _; discriminate N.
  - intros F. pose proof (proj2 (F 0 ltac:(cbn; lia)) eq_refl ltac:(cbn; lia)) as X. discriminate X.
  - intros [|[|[|m]]] N _; discriminate N.
  - intros _ [|[|[|m]]] N E; try discriminate N. discriminate E.
  - intros F. pose proof (proj1 (F 0 ltac:(cbn; lia)) eq_refl ltac:(now right)) as X. discriminate X.
  - intros [|[|m]] N _; discriminate N.
  - intros [|[|m]] N E; [cbn in E; lia|discriminate N|discriminate N].
  - intros F. pose proof (proj1 (F 0 ltac:(cbn; lia)) eq_refl ltac:(now right)) as X. discriminate X.
Qed.

(** ** The requests: DELTA-O43 *)
Section Two.
Variables (ph : list pev) (sh : list sev).
Hypothesis So : Sound ph sh.
Definition req_kept : Prop := Kept (put_marks ph) (read_marks sh).
Definition req_real : Prop := Real (put_marks ph) (read_marks sh).
Definition req_cut : Prop := Cut (put_marks ph) (read_marks sh) (In Leave ph).
(** The head is over for both at the same unit. *)
Definition req_head : Prop := forall m p q, nth_error (puts ph) m = Some p -> nth_error (takes sh) m = Some q -> (p_at p = Early <-> p_at q = Early).
Theorem request_duties : line_ok ph sh true <-> req_kept /\ req_real /\ req_cut.
Proof. unfold line_ok. cbn [wrote read gone]. apply fit_duties, (sound_marks _ _ So). Qed.
Theorem request_starts : req_kept -> req_real -> forall a, a < length (takes sh) -> (opens (put_marks ph) a <-> opens (read_marks sh) a) /\
  forall p q, nth_error (puts ph) a = Some p -> nth_error (takes sh) a = Some q -> p_no p = p_no q.
Proof.
  intros K R a La. assert (La' : a < length (read_marks sh)) by (unfold read_marks, lasts; now rewrite length_map). destruct (starts_follow _ _ (proj1 (sound_marks _ _ So)) K R a La') as [A B]. split; [exact A|].
  intros p q N N'. rewrite <- (row_number _ (so_puts _ _ So) _ _ N), <- (row_number _ (so_takes _ _ So) _ _ N'). exact B.
Qed.
Lemma mark_at l m p : nth_error l m = Some p -> nth_error (lasts l) m = Some (is_last (p_at p)).
Proof. intros N. unfold lasts. now rewrite nth_error_map, N. Qed.
(** What [Same_words] has of the requests: the ends, unit by unit, and the head. *)
Theorem same_requests : (forall m p q, nth_error (puts ph) m = Some p -> nth_error (takes sh) m = Some q -> p = q) <->
  (forall m b, nth_error (read_marks sh) m = Some b -> nth_error (put_marks ph) m = Some b) /\ req_head.
Proof.
  pose proof (so_read _ _ So) as Le. split.
  - intros H. split.
    + intros m b N. unfold read_marks, lasts in N. rewrite nth_error_map in N. destruct (nth_error (takes sh) m) as [q|] eqn:Q; [|discriminate N]. injection N as <-. destruct (nth_in (puts ph) m) as [p P]; [pose proof (nth_low _ _ _ Q); lia|]. rewrite <- (H _ _ _ P Q). exact (mark_at _ _ _ P).
    + intros m p q P Q. now rewrite (H _ _ _ P Q).
  - intros [A B] m p q P Q. assert (F : Fit (put_marks ph) (read_marks sh) False) by (apply fit_same_marks; exact A). apply fit_duties in F as (K & R & _); [|apply (sound_marks _ _ So)].
    pose proof (proj2 (request_starts K R m (nth_low _ _ _ Q)) _ _ P Q) as E. pose proof (A _ _ (mark_at _ _ _ Q)) as M. unfold put_marks in M. rewrite (mark_at _ _ _ P) in M. injection M as M. pose proof (B _ _ _ P Q) as H.
    destruct p as [n g], q as [n' g']. cbn [p_no p_at] in *. subst n'. f_equal. destruct g, g'; cbn in M; try discriminate M; try reflexivity; destruct H as [H H']; solve [discriminate (H eq_refl)|discriminate (H' eq_refl)].
Qed.

(** ** The responses: DELTA-O44 *)
Definition resp_kept : Prop := Kept (made_marks sh) (used_marks ph).
Definition resp_real : Prop := Real (made_marks sh) (used_marks ph).
Definition resp_cut : Prop := Cut (made_marks sh) (used_marks ph) (In Shut sh).
Theorem response_duties : line_ok ph sh false <-> resp_kept /\ resp_real /\ resp_cut.
Proof. unfold line_ok. cbn [wrote read gone]. apply fit_duties, (sound_marks _ _ So). Qed.
(** The order of the responses: a unit is of the response with the same
    number at both ends. *)
Theorem response_order : resp_kept -> resp_real -> forall m, m < length (gots ph) -> fins (firstn m (map i_kind (emits sh))) = fins (firstn m (gots ph)).
Proof.
  intros K R m L. assert (L' : m < length (used_marks ph)) by (unfold used_marks, finals; now rewrite length_map). pose proof (proj2 (starts_follow _ _ (proj2 (sound_marks _ _ So)) K R m L')) as E. rewrite <- !trues_fins. unfold finals. rewrite <- !firstn_map. exact E.
Qed.

(** ** Interim responses: DELTA-O50 *)
Definition inter_ok : Prop := forall m k i, nth_error (gots ph) m = Some k -> nth_error (emits sh) m = Some i -> (k = Inter <-> i_kind i = Inter).
Lemma fin_at l m k : nth_error l m = Some k -> nth_error (finals l) m = Some (is_fin k).
Proof. intros N. unfold finals. now rewrite nth_error_map, N. Qed.
Lemma kind_at m i : nth_error (emits sh) m = Some i -> nth_error (made_marks sh) m = Some (is_fin (i_kind i)).
Proof. intros N. unfold made_marks. apply fin_at. now rewrite nth_error_map, N. Qed.
(** With it each unit that the proxy has gone past is what the source wrote. *)
Theorem same_kinds : line_ok ph sh false -> inter_ok -> forall m k i, nth_error (gots ph) m = Some k -> nth_error (emits sh) m = Some i -> S m < length (gots ph) -> i_kind i = k.
Proof.
  intros F I m k i G E L. apply response_duties in F as (K & R & _). pose proof (I _ _ _ G E) as H. pose proof (fin_at _ _ _ G) as G'. pose proof (kind_at _ _ E) as E'. fold (used_marks ph) in G'.
  assert (Lu : length (used_marks ph) = length (gots ph)) by (unfold used_marks, finals; apply length_map). pose proof (proj2 (sound_marks _ _ So)) as Lw. rewrite Lu in Lw.
  assert (Q : is_fin k = is_fin (i_kind i)).
  { destruct (is_fin k) eqn:A, (is_fin (i_kind i)) eqn:B; try reflexivity.
    - specialize (R m G' ltac:(lia)). congruence.
    - specialize (K m E' ltac:(lia)). congruence. }
  destruct k, (i_kind i); cbn in Q; try discriminate Q; try reflexivity; destruct H as [H H']; solve [discriminate (H eq_refl)|discriminate (H' eq_refl)].
Qed.
(** The ends of all responses, the interim ones too: [ew] and [er] say where
    a response ends for the source and for the proxy. *)
Definition Ends_of (l : list kind) (e : list bool) : Prop := length e = length l /\ forall m k, nth_error l m = Some k -> k <> Inter -> nth_error e m = Some (is_fin k).
Theorem full_line ew er : Ends_of (map i_kind (emits sh)) ew -> Ends_of (gots ph) er -> Fit ew er (In Shut sh) -> inter_ok -> line_ok ph sh false.
Proof.
  intros [Lw Ew] [Lr Er] F I. rewrite length_map in Lw. pose proof (proj2 (sound_marks _ _ So)) as Le.
  assert (Lu : length (used_marks ph) = length (gots ph)) by (unfold used_marks, finals; apply length_map). assert (Lm : length (made_marks sh) = length (emits sh)) by (unfold made_marks, finals; now rewrite !length_map).
  apply fit_duties in F as (K & R & C); [|lia]. apply response_duties.
  assert (Un : forall m, nth_error (used_marks ph) m = Some true -> nth_error (gots ph) m = Some Fin) by (intros m N; unfold used_marks, finals in N; rewrite nth_error_map in N; destruct (nth_error (gots ph) m) as [[]|]; try discriminate N; reflexivity).
  assert (Mn : forall m, nth_error (made_marks sh) m = Some true -> exists i, nth_error (emits sh) m = Some i /\ i_kind i = Fin) by (intros m N; unfold made_marks, finals in N; rewrite !nth_error_map in N; destruct (nth_error (emits sh) m) as [[c []]|]; try discriminate N; eexists; split; reflexivity).
  assert (Back : forall m, nth_error (used_marks ph) m = Some true -> nth_error ew m = Some true -> nth_error (made_marks sh) m = Some true).
  { intros m N W. apply Un in N. destruct (nth_in (emits sh) m) as [i E]; [pose proof (nth_low _ _ _ W); lia|]. rewrite (kind_at _ _ E). f_equal. pose proof (I _ _ _ N E) as H. assert (Ne : i_kind i <> Inter) by (intros X; apply H in X; discriminate X). rewrite (Ew m (i_kind i)) in W; [now injection W|now rewrite nth_error_map, E|exact Ne]. }
  assert (Up : forall m, nth_error (used_marks ph) m = Some true -> nth_error er m = Some true) by (intros m N; apply Un in N; exact (Er _ _ N ltac:(discriminate))).
  split; [|split].
  - intros m N L. destruct (Mn _ N) as (i & E & Fi). destruct (nth_in (gots ph) m ltac:(lia)) as [k G]. pose proof (I _ _ _ G E) as H. assert (Ne : k <> Inter) by (intros X; apply H in X; congruence).
    assert (W : nth_error ew m = Some true) by (rewrite (Ew m Fin); [reflexivity|rewrite nth_error_map, E; cbn; now rewrite Fi|discriminate]). specialize (K m W ltac:(lia)). rewrite (Er _ _ G Ne) in K. unfold used_marks. rewrite (fin_at _ _ _ G). exact K.
  - intros m N L. apply Back; [exact N|]. apply R; [now apply Up|lia].
  - intros Q m N L. apply Back; [exact N|]. apply (C Q); [now apply Up|lia].
Qed.
End Two.

(** *** SD 2.1 does not tell them apart *)
Definition mute (k : kind) : kind := match k with Inter => Part | k => k end.
Definition mute_p (e : pev) : pev := match e with Come k => Come (mute k) | Got j k => Got j (mute k) | e => e end.
Definition mute_s (e : sev) : sev := match e with Emit i => Emit (Item (i_cause i) (mute (i_kind i))) | e => e end.
Lemma mute_fin k : is_fin (mute k) = is_fin k. Proof. now destruct k. Qed.
Lemma mute_puts ph : puts (map mute_p ph) = puts ph. Proof. induction ph as [|e ph IH]; [reflexivity|]. destruct e; first [exact IH|exact (f_equal (cons _) IH)]. Qed.
Lemma mute_claims ph : claims (map mute_p ph) = claims ph. Proof. induction ph as [|e ph IH]; [reflexivity|]. destruct e; first [exact IH|exact (f_equal (cons _) IH)]. Qed.
Lemma mute_gots ph : gots (map mute_p ph) = map mute (gots ph). Proof. induction ph as [|e ph IH]; [reflexivity|]. destruct e; first [exact IH|exact (f_equal (cons _) IH)]. Qed.
Lemma mute_comes ph : comes (map mute_p ph) = map mute (comes ph). Proof. induction ph as [|e ph IH]; [reflexivity|]. destruct e; first [exact IH|exact (f_equal (cons _) IH)]. Qed.
Lemma mute_takes sh : takes (map mute_s sh) = takes sh. Proof. induction sh as [|e sh IH]; [reflexivity|]. destruct e; first [exact IH|exact (f_equal (cons _) IH)]. Qed.
Lemma mute_emits sh : map i_kind (emits (map mute_s sh)) = map mute (map i_kind (emits sh)). Proof. induction sh as [|e sh IH]; [reflexivity|]. destruct e; first [exact IH|exact (f_equal (cons _) IH)]. Qed.
Lemma mute_roots sh : forall s, roots s (map mute_s sh) = roots s sh. Proof. induction sh as [|e sh IH]; intros s; [reflexivity|]. destruct e; first [exact (IH _)|exact (f_equal (cons _) (IH _))]. Qed.
Lemma mute_finals l : finals (map mute l) = finals l. Proof. unfold finals. rewrite map_map. apply map_ext. exact mute_fin. Qed.
Lemma mute_leave ph : In Leave (map mute_p ph) <-> In Leave ph.
Proof. rewrite in_map_iff. split; [intros (e & E & I); destruct e; try discriminate E; exact I|intros I; now exists Leave]. Qed.
Lemma mute_shut sh : In Shut (map mute_s sh) <-> In Shut sh.
Proof. rewrite in_map_iff. split; [intros (e & E & I); destruct e; try discriminate E; exact I|intros I; now exists Shut]. Qed.
Lemma mute_sound ph sh : Sound ph sh -> Sound (map mute_p ph) (map mute_s sh).
Proof.
  intros [A B C D (z & E)]. assert (Le : length (emits (map mute_s sh)) = length (emits sh)) by (rewrite <- (length_map i_kind), mute_emits; now rewrite !length_map).
  constructor; rewrite ?mute_puts, ?mute_takes, ?mute_comes, ?mute_gots, ?length_map, ?Le; auto. exists (map mute z). now rewrite E, map_app.
Qed.
Lemma fit_gone w r (q q' : Prop) : (q <-> q') -> Fit w r q -> Fit w r q'.
Proof. intros Q F m L. destruct (F m L) as [A B]. split; [|exact B]. intros N [X|X]; apply A; auto. right. now apply Q. Qed.
Theorem mute_line ph sh l : line_ok (map mute_p ph) (map mute_s sh) l <-> line_ok ph sh l.
Proof.
  unfold line_ok. destruct l; cbn [wrote read gone]; unfold put_marks, read_marks, made_marks, used_marks.
  - rewrite mute_puts, mute_takes. split; apply fit_gone; rewrite mute_leave; tauto.
  - rewrite mute_gots, mute_emits, !mute_finals. split; apply fit_gone; rewrite mute_shut; tauto.
Qed.
Theorem mute_same ph sh : Sound ph sh -> (Conn_desync (map mute_p ph) (map mute_s sh) <-> Conn_desync ph sh).
Proof.
  intros So. pose proof (mute_sound _ _ So) as So'. rewrite (desync_is _ _ So), (desync_is _ _ So').
  assert (L : forall l, line_desync (map mute_p ph) (map mute_s sh) l <-> line_desync ph sh l).
  { intros l. pose proof (ok_line _ _ l So). pose proof (ok_line _ _ l So'). pose proof (mute_line ph sh l). pose proof (ok_or _ _ l So). pose proof (ok_or _ _ l So'). tauto. }
  assert (As : forall a, asks (map mute_p ph) a <-> asks ph a) by (intros a; unfold asks, put_marks; now rewrite mute_puts). assert (Nu : forall a, number (map mute_p ph) a = number ph a) by (intros a; unfold number, put_marks; now rewrite mute_puts).
  assert (Sl : sourceless (map mute_p ph) (map mute_s sh) <-> sourceless ph sh).
  { unfold sourceless, used_for, made_none. setoid_rewrite mute_claims. setoid_rewrite mute_roots. setoid_rewrite As. tauto. }
  assert (Mg : misgiven (map mute_p ph) (map mute_s sh) <-> misgiven ph sh).
  { unfold misgiven, used_for, made_for. setoid_rewrite mute_claims. setoid_rewrite mute_roots. setoid_rewrite As. setoid_rewrite Nu. tauto. }
  rewrite !L, Sl, Mg. tauto.
Qed.
(** An interim response that the proxy takes for the first part of the final
    one: nothing is wrong for SD 2.1, and [inter_ok] fails. *)
Definition hint_p : list pev := [Put (Piece 0 Last); Come Part; Got 0 Part; Come Fin; Got 0 Fin].
Definition hint_s : list sev := [Take (Piece 0 Last); Emit (Item (Some 0) Inter); Emit (Item (Some 0) Fin)].
Theorem hint_taken : Sound hint_p hint_s /\ ~ Conn_desync hint_p hint_s /\ ~ inter_ok hint_p hint_s.
Proof.
  assert (So : Sound hint_p hint_s) by (constructor; cbn; try lia; try apply (RowFirst Last); now exists []). split; [exact So|]. split.
  - apply (safe_is _ _ So). assert (K : forall w r q, (forall m b, nth_error r m = Some b -> nth_error w m = Some b) -> Fit w r q) by (intros; now apply fit_same_marks). split; [|split].
    + apply K. cbn. intros m b N. exact N.
    + apply K. cbn. intros m b N. exact N.
    + intros [|[|[|m]]] j C; try discriminate C; injection C as <-; exists 0; (split; [split; [reflexivity|]; split; [reflexivity|]; split; [exact I|cbn; lia]|reflexivity]).
  - intros H. pose proof (proj2 (H 0 Part _ eq_refl eq_refl) eq_refl) as X. discriminate X.
Qed.
