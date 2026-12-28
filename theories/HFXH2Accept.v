(** * HF-X-V, HFX48 (file HFXH2Accept): what one end may say, the other
      can read

    The two ends of a connection have each their own book of the streams,
    and the books differ as long as something is under way.  Here: that
    never makes a reader refuse.

    - [can_read]: in every execution, the next item that was said is one
      that the reader takes: kept, or, on a stream that is over for it,
      read and dropped.  Only of GOAWAY something is asked of the one
      that says it: that the identifiers do not go up ([Descends],
      RFC 9113 §6.8), which HF-X-IV leaves open;
    - so an error of the streams ([HFXH2Free.NoStream]) says that some
      end did not conform, never that the two were out of step. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit.
From FvHttp Require HFH2Frames.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

(** ** What was said of a stream *)
Local Abbreviation said := (list (nat * item)).
Definition is_rst (x : item) : bool := match x with Rst => true | _ => false end.
Definition acts (x : item) : bool := match x with Bye _ => false | _ => true end.
Definition Has (f : item -> bool) (i : nat) (l : said) : Prop := exists x, In (i, x) l /\ f x = true.
Lemma has_more f i l r : Has f i l -> Has f i (l ++ r).
Proof. intros (x & I & F). exists x. split; [apply in_or_app; auto|exact F]. Qed.
Lemma has_last f i l y x : Has f i (l ++ [(y, x)]) <-> Has f i l \/ y = i /\ f x = true.
Proof.
  split.
  - intros (z & I & F). apply in_app_or in I as [I|[[= <- <-]|[]]]; [left; exists z; auto|auto].
  - intros [H|[<- F]]; [apply has_more, H|exists x; split; [apply in_or_app; right; left; reflexivity|exact F]].
Qed.
Lemma has_acts f i l : (forall x, f x = true -> acts x = true) -> Has f i l -> Has acts i l.
Proof. intros H (x & I & F). exists x. auto. Qed.
Lemma fin_acts x : fin_of x = true -> acts x = true. Proof. destruct x; [reflexivity|reflexivity|discriminate]. Qed.
Lemma rst_acts x : is_rst x = true -> acts x = true. Proof. destruct x; [discriminate|reflexivity|discriminate]. Qed.
Definition last_bye (l : said) : option notice := fold_left (fun o y => match snd y with Bye g => Some g | _ => o end) l None.
Lemma last_bye_app l y : last_bye (l ++ [y]) = match snd y with Bye g => Some g | _ => last_bye l end.
Proof. unfold last_bye. rewrite fold_left_app. reflexivity. Qed.

(** ** One end *)
(** The book of an end, by what it said ([O]), what it read ([P]), and
    what of that the client said ([V]): only the client opens streams. *)
Record Inv who (p : peer) (V O P : said) : Prop := {
  iv_idle i : Has acts i O \/ Has acts i P \/ Has acts i V -> view (p_book p) i <> Idle;
  iv_kind i : match view (p_book p) i with ReservedLocal | ReservedRemote => False | Open | HalfLocal => Has acts i V | HalfRemote => Has acts i V /\ Has fin_of i P | _ => True end;
  iv_closed i : view (p_book p) i = Closed -> In i (p_rst p) \/ Has is_rst i P \/ Has fin_of i P \/ ~ Has acts i V /\ exists j, i < j /\ Nat.odd j = Nat.odd i /\ Has acts j V;
  iv_seen j : In j (seen (p_book p)) -> Has acts j V /\ Nat.odd j = true;
  iv_fin i : Has fin_of i O -> done_local (view (p_book p) i);
  iv_rst i : Has is_rst i O -> view (p_book p) i = Closed;
  iv_said j : who = Client -> Has acts j V -> In j (seen (p_book p));
  iv_bye : p_bye p = last_bye P }.
Definition vis who (O P : said) := match who with Client => O | Server => P end.
Lemma inv_start who V : V = [] -> Inv who peer0 V [] [].
Proof. intros ->. assert (N : forall f i, ~ Has f i []) by (intros f i (x & [] & _)). constructor; cbn; try discriminate; try reflexivity; try tauto.
  - intros i [H|[H|H]]; destruct (N _ _ H).
  - intros i H; destruct (N _ _ H).
  - intros i H; destruct (N _ _ H).
  - intros i _ H; destruct (N _ _ H).
Qed.

(** What a taken item does to its stream. *)
Lemma took who d st x op t : op_of x = Some op -> advance who st d op = Some t -> match st with ReservedLocal | ReservedRemote => False | _ => True end ->
  acts x = true /\ st <> Closed /\ t <> Idle /\ (st = Idle -> initiator who d = Client /\ is_rst x = false /\ t <> Closed /\ (exists f, op = Headers f)) /\
  (is_rst x = true -> t = Closed) /\ (is_rst x = false -> is_msg x = true /\ t = ending (match st with Idle => Open | s => s end) d (fin_of x) /\ (match d with Local => ~ done_local st | Remote => ~ done_remote st end)).
Proof.
  intros Q A N. destruct x as [[[f|id] fs|f c z|]| |g]; try discriminate Q; injection Q as <-; destruct st; try destruct N; destruct d; cbn in A; try discriminate A; try (destruct who; cbn in A; try discriminate A); injection A as <-;
    cbn; (split; [reflexivity|]); repeat split; try discriminate; try (destruct f; discriminate); eauto; try (intros []).
Qed.
Lemma odd_client i : proper Client i <-> in_range i /\ Nat.odd i = true.
Proof. unfold proper, owner. destruct (Nat.odd i); split; intros [H E]; split; auto; discriminate. Qed.

(** ** One more item *)
Definition o_with d i x (O : said) := match d with Local => O ++ [(i, x)] | Remote => O end.
Definition p_with d i x (P : said) := match d with Local => P | Remote => P ++ [(i, x)] end.
Lemma o_new d i x O f j : Has f j (o_with d i x O) <-> Has f j O \/ d = Local /\ i = j /\ f x = true.
Proof. destruct d; cbn; [rewrite has_last; tauto|split; [auto|intros [H|[E _]]; [exact H|discriminate E]]]. Qed.
Lemma p_new d i x P f j : Has f j (p_with d i x P) <-> Has f j P \/ d = Remote /\ i = j /\ f x = true.
Proof. destruct d; cbn; [split; [auto|intros [H|[E _]]; [exact H|discriminate E]]|rewrite has_last; tauto]. Qed.
Lemma v_new who d i x O P f j : Has f j (vis who (o_with d i x O) (p_with d i x P)) <-> Has f j (vis who O P) \/ initiator who d = Client /\ i = j /\ f x = true.
Proof. destruct who; cbn [vis]; [rewrite o_new|rewrite p_new]; destruct d; cbn; intuition discriminate. Qed.
(** The other streams of the book. *)
Lemma write_view b i t j : (allocate (view b i) t = true -> Nat.odd i = true) -> j <> i -> view (write b i t) j = view b j \/ view b j = Idle /\ view (write b i t) j = Closed /\ allocate (view b i) t = true /\ j < i /\ Nat.odd j = Nat.odd i.
Proof.
  intros _ N. cbn [view write]. rewrite (proj2 (Nat.eqb_neq _ _) N). destruct (allocate _ _); [|auto]. cbn [andb]. destruct (j <? i) eqn:L; [|auto]. cbn [andb]. destruct (Bool.eqb _ _) eqn:E; [|auto]. apply eqb_prop in E. apply Nat.ltb_lt in L. destruct (view b j); auto 6.
Qed.
Lemma inv_take who d p i x t rst O P : Inv who p (vis who O P) O P -> Moves who d (p_book p) i x t -> incl (p_rst p) rst -> (d = Local -> is_rst x = true -> In i rst) ->
  Inv who (moved p i t rst) (vis who (o_with d i x O) (p_with d i x P)) (o_with d i x O) (p_with d i x P).
Proof.
  intros [I1 I2 I3 I4 I5 I6 I8 I7] (op & Q & A & R & Id) Rs Rl.
  assert (K : match view (p_book p) i with ReservedLocal | ReservedRemote => False | _ => True end) by (specialize (I2 i); destruct (view (p_book p) i); auto).
  destruct (took _ _ _ _ _ _ Q A K) as (T1 & T2 & T3 & T4 & T5 & T6).
  assert (Al : allocate (view (p_book p) i) t = true -> view (p_book p) i = Idle) by (destruct (view (p_book p) i); try discriminate; reflexivity).
  assert (Od : allocate (view (p_book p) i) t = true -> Nat.odd i = true).
  { intros H. specialize (Id H). rewrite (proj1 (T4 (Al H))) in Id. destruct Id as [Id _]. apply odd_client, Id. }
  assert (Vn : view (p_book p) i <> Idle -> Has acts i (vis who O P)).
  { intros H. specialize (I2 i). destruct (view (p_book p) i); tauto. }
  assert (Vi : Has acts i (vis who (o_with d i x O) (p_with d i x P))).
  { apply v_new. destruct (view (p_book p) i) eqn:E; [right; destruct (T4 eq_refl); auto|left; apply Vn; discriminate..]. }
  assert (Wh : view (write (p_book p) i t) i = t) by apply write_here.
  constructor; cbn [moved p_book p_rst p_bye].
  - intros j H. destruct (Nat.eq_dec j i) as [->|N]; [rewrite Wh; exact T3|]. rewrite o_new, p_new, v_new in H.
    assert (H' : view (p_book p) j <> Idle) by (apply I1; intuition congruence). destruct (write_view (p_book p) i t j Od N) as [E|(E & _)]; [rewrite E; exact H'|contradiction].
  - intros j. destruct (Nat.eq_dec j i) as [->|N].
    + rewrite Wh. destruct (is_rst x) eqn:Rx; [rewrite T5 by reflexivity; exact Logic.I|]. destruct (T6 eq_refl) as (_ & Et & Nd). specialize (I2 i).
      destruct (view (p_book p) i) eqn:E; destruct (fin_of x) eqn:F, d; cbn in Et, Nd; subst t; try exact Logic.I; try (destruct Nd; exact Logic.I); try (destruct I2; fail); try exact Vi; (split; [exact Vi|]); apply p_new; tauto.
    + destruct (write_view (p_book p) i t j Od N) as [E|(_ & E & _)]; rewrite E; [|exact Logic.I]. specialize (I2 j). destruct (view (p_book p) j); rewrite ?p_new, ?v_new; tauto.
  - intros j C. destruct (Nat.eq_dec j i) as [->|N].
    + rewrite Wh in C. destruct (is_rst x) eqn:Rx; [destruct d; [left; auto|right; left; apply p_new; auto]|]. destruct (T6 eq_refl) as (_ & Et & Nd). specialize (I2 i). right. right. left. apply p_new.
      destruct (view (p_book p) i) eqn:E; destruct (fin_of x) eqn:F, d; cbn in Et, Nd; rewrite Et in C; try discriminate C; try (destruct T2; reflexivity); try (destruct Nd; exact Logic.I); tauto.
    + destruct (write_view (p_book p) i t j Od N) as [E|(E0 & E & Ha & Lt & Eo)]; rewrite E in C.
      * destruct (I3 _ C) as [H|[H|[H|(H & k & H1 & H2 & H3)]]]; [left; auto|right; left; apply p_new; auto|right; right; left; apply p_new; auto|]. right; right; right. split; [rewrite v_new; intuition congruence|]. exists k. rewrite v_new. auto.
      * right; right; right. split; [rewrite v_new; intros [H|(_ & H & _)]; [exact (I1 j (or_intror (or_intror H)) E0)|congruence]|]. exists i. auto.
  - intros j H. rewrite v_new. cbn [seen write] in H. destruct (allocate _ _) eqn:Ha; [destruct H as [<-|H]|].
    + split; [right; split; [exact (proj1 (T4 (Al eq_refl)))|auto]|auto].
    + destruct (I4 _ H). auto.
    + destruct (I4 _ H). auto.
  - intros j H. rewrite o_new in H. destruct (Nat.eq_dec j i) as [->|N].
    + rewrite Wh. destruct (is_rst x) eqn:Rx; [rewrite T5 by reflexivity; exact Logic.I|]. destruct (T6 eq_refl) as (_ & Et & Nd). destruct H as [H|(-> & _ & F)].
      * specialize (I5 _ H). destruct (view (p_book p) i) eqn:E; try destruct I5; [|destruct T2; reflexivity]. destruct d; [destruct Nd; exact Logic.I|]. rewrite Et. destruct (fin_of x); exact Logic.I.
      * rewrite F in Et. destruct (view (p_book p) i); subst t; try exact Logic.I; try destruct K; destruct Nd; exact Logic.I.
    + destruct H as [H|(_ & H & _)]; [|congruence]. specialize (I5 _ H). destruct (write_view (p_book p) i t j Od N) as [E|(_ & E & _)]; rewrite E; [exact I5|exact Logic.I].
  - intros j H. rewrite o_new in H. destruct (Nat.eq_dec j i) as [->|N].
    + rewrite Wh. destruct H as [H|(_ & _ & F)]; [destruct T2; auto|auto].
    + destruct H as [H|(_ & H & _)]; [|congruence]. specialize (I6 _ H). destruct (write_view (p_book p) i t j Od N) as [E|(_ & E & _)]; rewrite E; auto.
  - intros j -> H. rewrite v_new in H. cbn [seen write]. destruct H as [H|(_ & <- & _)].
    + specialize (I8 _ eq_refl H). destruct (allocate _ _); [right|]; exact I8.
    + destruct (allocate _ _) eqn:Ha; [left; reflexivity|]. apply I8; [reflexivity|]. apply Vn. intros E. rewrite E in Ha. destruct t; try discriminate Ha. destruct T3; reflexivity.
  - destruct d; cbn [p_with]; [exact I7|]. rewrite last_bye_app. cbn [snd]. destruct x; [exact I7|exact I7|discriminate Q].
Qed.
(** What changes no stream. *)
Lemma inv_same who p q V O P : p_book q = p_book p -> p_bye q = p_bye p -> p_rst q = p_rst p -> Inv who p V O P -> Inv who q V O P.
Proof. intros E1 E2 E3 [I1 I2 I3 I4 I5 I6 I8 I7]. constructor; rewrite ?E1, ?E2, ?E3; assumption. Qed.
Lemma inv_late who p i x O P : Inv who p (vis who O P) O P -> view (p_book p) i = Closed -> In i (p_rst p) /\ is_msg x = true \/ x = Rst ->
  Inv who p (vis who O (p_with Remote i x P)) O (p_with Remote i x P).
Proof.
  intros [I1 I2 I3 I4 I5 I6 I8 I7] C D. assert (Vn : forall f j, Has f j (vis who O (p_with Remote i x P)) <-> Has f j (vis who O P) \/ who = Server /\ i = j /\ f x = true).
  { intros f j. pose proof (v_new who Remote i x O P f j) as H. cbn [o_with] in H. rewrite H. destruct who; cbn; intuition discriminate. }
  constructor.
  - intros j H. rewrite Vn, p_new in H. destruct (Nat.eq_dec i j) as [<-|N]; [congruence|]. apply I1. intuition congruence.
  - intros j. specialize (I2 j). destruct (view (p_book p) j); rewrite ?Vn, ?p_new; tauto.
  - intros j Cj. rewrite !p_new. destruct (Nat.eq_dec i j) as [<-|N].
    + destruct D as [[D _]| ->]; [auto|right; left; right; auto].
    + destruct (I3 _ Cj) as [H|[H|[H|(H & k & H1 & H2 & H3)]]]; auto. right; right; right. split; [rewrite Vn; intuition congruence|]. exists k. rewrite Vn. auto.
  - intros j H. rewrite Vn. destruct (I4 _ H). auto.
  - exact I5.
  - exact I6.
  - intros j E H. rewrite Vn in H. apply I8; [exact E|]. destruct H as [H|(H & _)]; [exact H|congruence].
  - cbn [p_with]. rewrite last_bye_app. cbn [snd]. destruct D as [[_ D]| ->]; [destruct x; try discriminate D|]; exact I7.
Qed.
Lemma no_bye f i l g j : (forall x, f x = true -> acts x = true) -> Has f i (l ++ [(j, Bye g)]) <-> Has f i l.
Proof. intros H. rewrite has_last. split; [intros [X|[_ X]]; [exact X|apply H in X; discriminate X]|auto]. Qed.
Lemma inv_byes who p q V V' O O' P P' : (forall f i, (forall x, f x = true -> acts x = true) -> (Has f i V' <-> Has f i V) /\ (Has f i O' <-> Has f i O) /\ (Has f i P' <-> Has f i P)) ->
  p_book q = p_book p -> p_rst q = p_rst p -> p_bye q = last_bye P' -> Inv who p V O P -> Inv who q V' O' P'.
Proof.
  intros H E1 E3 E2 [I1 I2 I3 I4 I5 I6 I8 I7]. pose proof (fun i => H acts i (fun _ X => X)) as Ha. pose proof (fun i => H fin_of i fin_acts) as Hf. pose proof (fun i => H is_rst i rst_acts) as Hr.
  constructor; rewrite ?E1, ?E3; try exact E2; intros i.
  - intros X. apply I1. specialize (Ha i). tauto.
  - specialize (I2 i). specialize (Ha i). specialize (Hf i). destruct (view (p_book p) i); tauto.
  - intros C. specialize (I3 i C). destruct I3 as [X|[X|[X|(X & k & X1 & X2 & X3)]]]; [auto|right; left; apply Hr, X|right; right; left; apply Hf, X|]. right; right; right. split; [intros Y; apply X, Ha, Y|]. exists k. split; [exact X1|]. split; [exact X2|]. apply Ha, X3.
  - intros X. destruct (I4 _ X). split; [apply Ha|]; assumption.
  - intros X. apply I5, Hf, X.
  - intros X. apply I6, Hr, X.
  - intros E X. apply I8; [exact E|]. apply Ha, X.
Qed.

(** ** What one end says *)
Definition fits_ who (C L1 : said) i x : Prop :=
  (exists g, i = 0 /\ x = Bye g) \/
  op_of x <> None /\ in_range i /\ ~ Has is_rst i L1 /\ (is_msg x = true -> ~ Has fin_of i L1) /\
  match who with
  | Client => Has acts i L1 \/ (exists f, op_of x = Some (Headers f)) /\ Nat.odd i = true /\ forall j, Has acts j L1 -> j < i
  | Server => Has acts i C end.
Definition Sound who (C L : said) : Prop := forall L1 i x L2, L = L1 ++ (i, x) :: L2 -> fits_ who C L1 i x.
Lemma sound_more who C C' L i x : (forall j, Has acts j C -> Has acts j C') -> Sound who C L -> fits_ who C' L i x -> Sound who C' (L ++ [(i, x)]).
Proof.
  intros M S F L1 j y L2 E. destruct L2 as [|z L2 _] using rev_ind.
  - apply app_inj_tail in E as [<- [= <- <-]]. exact F.
  - change (L1 ++ (j, y) :: L2 ++ [z]) with (L1 ++ ((j, y) :: L2) ++ [z]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _]. destruct (S _ _ _ _ E) as [B|(A1 & A2 & A3 & A4 & A5)]; [left; exact B|]. right. repeat split; auto; try (apply A2). destruct who; auto.
Qed.
Lemma sound_grow who C C' L : (forall j, Has acts j C -> Has acts j C') -> Sound who C L -> Sound who C' L.
Proof. intros M S L1 i x L2 E. destruct (S _ _ _ _ E) as [B|(A1 & A2 & A3 & A4 & A5)]; [left; exact B|]. right. repeat split; auto; try (apply A2). destruct who; auto. Qed.
Lemma say_fits who p i x t O P C : Inv who p (vis who O P) O P -> Moves who Local (p_book p) i x t -> (forall j, who = Server -> Has acts j P -> Has acts j C) -> fits_ who C O i x.
Proof.
  intros [I1 I2 I3 I4 I5 I6 I8 I7] (op & Q & A & R & Id) M. right. specialize (I2 i).
  assert (K : match view (p_book p) i with ReservedLocal | ReservedRemote => False | _ => True end) by (destruct (view (p_book p) i); auto).
  destruct (took _ _ _ _ _ _ Q A K) as (T1 & T2 & T3 & T4 & T5 & T6).
  split; [congruence|]. split; [exact R|]. split; [intros H; exact (T2 (I6 _ H))|]. split.
  { intros Mx H. destruct x; try discriminate Mx. destruct (T6 eq_refl) as (_ & _ & N). exact (N (I5 _ H)). }
  destruct (view (p_book p) i) eqn:E; try (destruct I2; fail); try apply proj1 in I2; try (destruct who; cbn [vis] in *; [left|apply M; [reflexivity|]]; assumption); try (destruct T2; reflexivity).
  destruct (T4 eq_refl) as (Ic & _ & Nc & (f & ->)). cbn in Ic. subst who. right. split; [eauto|].
  assert (Al : allocate Idle t = true) by (destruct t; try reflexivity; destruct T3; reflexivity). destruct (Id Al) as [Pi Mi]. split; [apply odd_client, Pi|].
  intros j H. apply Mi; [exact (I8 _ eq_refl H)|]. unfold owner. rewrite (proj2 (I4 _ (I8 _ eq_refl H))). reflexivity.
Qed.

(** ** The execution *)
Definition got_ (s : ust) who : said := firstn (u_read s who) (u_said s (other who)).
Definition Books (s : ust) : Prop :=
  (forall who, Inv who (u_end s who) (vis who (u_said s who) (got_ s who)) (u_said s who) (got_ s who)) /\
  forall who, Sound who (u_said s Client) (u_said s who).
Theorem books t s : URun t s -> Books s.
Proof.
  induction 1 as [|t s e s' R [IH IS] S]; [split; intros who; [apply (inv_start who); destruct who; reflexivity|intros L1 i x L2 E; destruct L1; discriminate E]|].
  pose proof (fun who => proj2 (proj2 (proj2 (read_said _ _ who R)))) as Le.
  assert (Gs : forall who w y, firstn (u_read s who) (at_end (u_said s) w (u_said s w ++ [y]) (other who)) = got_ s who).
  { intros who w y. unfold at_end, got_. destruct (is_end (other who) w) eqn:E; [|reflexivity]. apply is_end_eq in E as <-. rewrite firstn_app. replace (u_read s who - length (u_said s (other who))) with 0 by (specialize (Le who); lia). cbn [firstn]. apply app_nil_r. }
  assert (Cs : forall j, Has acts j (got_ s Server) -> Has acts j (u_said s Client)).
  { intros j (y & I & F). exists y. split; [|exact F]. unfold got_ in I. cbn [other] in I. rewrite <- (firstn_skipn (u_read s Server)). apply in_or_app; auto. }
  assert (Sy : forall w i x, fits_ w (u_said s Client) (u_said s w) i x -> forall who, Sound who (at_end (u_said s) w (u_said s w ++ [(i, x)]) Client) (at_end (u_said s) w (u_said s w ++ [(i, x)]) who)).
  { intros w i x F who. assert (Mo : forall j, Has acts j (u_said s Client) -> Has acts j (at_end (u_said s) w (u_said s w ++ [(i, x)]) Client)) by (intros j H; destruct w; cbn; [apply has_more, H|exact H]).
    unfold at_end at 2. destruct (is_end who w) eqn:E; [apply is_end_eq in E as ->; apply (sound_more _ (u_said s Client)); auto|exact (sound_grow _ _ _ _ Mo (IS who))].
    destruct F as [F|(A1 & A2 & A3 & A4 & A5)]; [left; exact F|right; repeat split; auto; try apply A2; destruct w; auto]. }
  destruct S as [w i x t0 P M Op|w g P|w i x t0 P N M|w i x P N C L|w g P N L|w P|w P].
  - split; [|apply (Sy w i x), (say_fits _ _ _ _ _ _ _ _ (IH w) M); intros j -> ; apply Cs]. intros who. unfold got_. cbn [say_ u_end u_said u_read]. rewrite Gs. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->.
    apply (inv_take _ _ _ _ _ _ _ _ _ (IH w) M); [destruct x; try apply incl_refl; apply incl_tl, incl_refl|intros _; destruct x; try discriminate; left; reflexivity].
  - split; [|apply (Sy w 0 (Bye g)); left; eauto]. intros who. unfold got_. cbn [say_ u_end u_said u_read]. rewrite Gs. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->.
    apply (inv_byes w (u_end s w) _ (vis w (u_said s w) (got_ s w)) _ (u_said s w) _ (got_ s w)); [intros f j H; destruct w; cbn [vis]; rewrite ?no_bye by exact H; tauto|reflexivity|reflexivity|exact (iv_bye _ _ _ _ _ (IH w))|apply IH].
  - split; [|exact IS]. intros who. unfold got_. cbn [read_ u_end u_said u_read]. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->. rewrite (firstn_snoc _ _ _ N).
    apply (inv_take _ _ _ _ _ _ _ _ _ (IH w) M); [apply incl_refl|discriminate].
  - split; [|exact IS]. intros who. unfold got_. cbn [read_ u_end u_said u_read]. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->. rewrite (firstn_snoc _ _ _ N).
    exact (inv_late _ _ _ _ _ _ (IH w) C L).
  - split; [|exact IS]. intros who. unfold got_. cbn [read_ u_end u_said u_read]. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->. rewrite (firstn_snoc _ _ _ N).
    apply (inv_byes w (u_end s w) _ (vis w (u_said s w) (got_ s w)) _ (u_said s w) _ (got_ s w)); [intros f j H; destruct w; cbn [vis]; unfold got_; rewrite ?no_bye by exact H; tauto|reflexivity|reflexivity|rewrite last_bye_app; reflexivity|apply IH].
  - split; [|exact IS]. intros who. unfold got_. cbn [put_ u_end u_said u_read]. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->. eapply inv_same; [..|apply IH]; reflexivity.
  - split; [|exact IS]. intros who. unfold got_. cbn [put_ u_end u_said u_read]. unfold now_, at_end. destruct (is_end who w) eqn:E; [|apply IH]. apply is_end_eq in E as ->. eapply inv_same; [..|apply IH]; reflexivity.
Qed.

(** ** The next item *)
(** The last identifiers of an end's GOAWAYs do not go up. *)
Definition Descends (l : said) : Prop := forall L1 g L2, l = L1 ++ (0, Bye g) :: L2 -> (0 <= last g <= limit_of (last_bye L1))%Z.
Theorem can_read t s who i x : URun t s -> Descends (u_said s (other who)) -> p_hears (u_end s who) = true -> nth_error (u_said s (other who)) (u_read s who) = Some (i, x) ->
  exists kept s', UStep s (URead who (u_read s who) i x kept) s'.
Proof.
  intros R D H N. destruct (books _ _ R) as [B S]. specialize (B who). specialize (S (other who)).
  assert (E : u_said s (other who) = got_ s who ++ (i, x) :: skipn (Datatypes.S (u_read s who)) (u_said s (other who))).
  { unfold got_. clear - N. revert N. generalize (u_said s (other who)) (u_read s who). intros l n. revert l. induction n as [|n IH]; intros [|y l] N; try discriminate N; [injection N as ->; reflexivity|]. cbn [firstn skipn app]. f_equal. exact (IH _ N). }
  destruct (S _ _ _ _ E) as [(g & -> & ->)|(F1 & F2 & F3 & F4 & F5)].
  { exists true. eexists. apply US_told; [exact H|exact N|]. rewrite (iv_bye _ _ _ _ _ B). exact (D _ _ _ E). }
  destruct B as [I1 I2 I3 I4 I5 I6 I8 I7]. specialize (I1 i). specialize (I2 i). specialize (I3 i).
  destruct (op_of x) as [op|] eqn:Q; [|destruct F1; reflexivity].
  assert (Tk : forall t0, advance who (view (p_book (u_end s who)) i) Remote op = Some t0 -> (view (p_book (u_end s who)) i <> Idle \/ next_id (other who) (seen (p_book (u_end s who))) i) -> exists kept s', UStep s (URead who (u_read s who) i x kept) s').
  { intros t0 A I. exists true. eexists. apply US_read with (t := t0); [exact H|exact N|]. exists op. split; [exact Q|]. split; [exact A|]. split; [exact F2|]. intros Al. destruct I as [I|I]; [|exact I]. destruct (view (p_book (u_end s who)) i); try discriminate Al. destruct I; reflexivity. }
  destruct (view (p_book (u_end s who)) i) eqn:V; try (destruct I2; fail).
  - (* idle *)
    destruct who; cbn [other] in F5; cbn [vis] in *.
    + destruct I1; auto.
    + destruct F5 as [F5|((f & Ef) & Od & Up)]; [destruct I1; auto|]. injection Ef as ->. eapply Tk; [reflexivity|]. right. split; [apply odd_client; auto|]. intros j J _. apply Up. exact (proj1 (I4 _ J)).
  - destruct x as [[[f|id] fs|f c z|]| |g]; try discriminate Q; injection Q as <-; (eapply Tk; [reflexivity|left; discriminate]).
  - destruct x as [[[f|id] fs|f c z|]| |g]; try discriminate Q; injection Q as <-; (eapply Tk; [reflexivity|left; discriminate]).
  - destruct x as [e| |g]; [destruct (F4 eq_refl (proj2 I2))| |discriminate Q]. injection Q as <-. eapply Tk; [reflexivity|left; discriminate].
  - (* over for the reader *)
    exists false. eexists. apply US_late; [exact H|exact N|exact V|]. destruct x as [e| |g]; [|right; reflexivity|discriminate Q]. left. split; [|reflexivity].
    destruct (I3 eq_refl) as [X|[X|[X|(X & k & X1 & X2 & X3)]]]; [exact X|destruct (F3 X)|destruct (F4 eq_refl X)|]. exfalso.
    destruct who; cbn [other vis] in *; [exact (X F5)|]. destruct F5 as [F5|(_ & _ & Up)]; [exact (X F5)|]. specialize (Up _ X3). lia.
Qed.
