(** * QA-II-B: the boundaries of an intermediary and those of SD-2.0 (QA29)

    [TRJoint.Boundary] is said of the account that SD-2.0's machine keeps
    of a history.  [QABound.Cuts] is said of the events of an execution of
    an intermediary, with any rules.  Here is how the two are joined.

    - [upflow]: what the events of some connections come to on the way of
      the requests, in the acts of [TRGround]: a request begun is written;
      a header section read is a request begun, of which one octet is
      counted; a request taken is read to its end; whatever else is gone
      over is passed;
    - [Told_as] (R of B4): a history says this of the events: its acts on
      that way are these, in this order.  What it says of the responses,
      of the exchanges and of the streams is free, and so are the names of
      the exchanges;
    - [told_some]: there is always one;
    - [boundary_events]: under [Told_as] [Boundary] is [Cutting] of every
      connection.  Any rules, one for each connection, as long as they are
      [Solid];
    - [boundary_up], [boundary_all] (B4): of an intermediary: its upstream
      connections alone, and with the downstream one as connection 0;
    - [cut_told]: the histories of [TRCut] are such histories of their own
      wires, so that system is an instance and not what is relied on. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound.
From FvHttp Require RTSys TREarly TRGround TRConsume TRBound TRJoint TRCut.
Import ListNotations.
Import TREarly TRGround TRConsume TRBound TRJoint.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Run := QARead.Run.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

(** ** What a history says of the way of the requests *)
Definition upward (x : act) : bool := match x with Write _ _ _ | Pass _ _ | Begin _ _ | More _ _ | End _ => true | _ => false end.
Definition anon (x : act) : act := match x with Write _ c n => Write 0 c n | _ => x end.
Definition ways (e : list act) : list act := map anon (filter upward e).
Record tal := Tal { y_up : nat; y_pos : nat; y_eps : list (nat * nat); y_sent : list (nat * nat); y_ends : list (nat * nat) }.
Definition tal1 (c : nat) (t : tal) (x : act) : tal := match x with
  | Write _ c' n => if c' =? c then Tal (y_up t + n) (y_pos t) (y_eps t) (y_sent t ++ [(y_up t, y_up t + n)]) (y_ends t) else t
  | Pass c' n => if c' =? c then Tal (y_up t) (y_pos t + n) (y_eps t) (y_sent t) (y_ends t) else t
  | Begin c' n => if c' =? c then Tal (y_up t) (y_pos t + n) (y_eps t ++ [(y_pos t, n)]) (y_sent t) (y_ends t) else t
  | More c' n => if c' =? c then match rev (y_eps t) with (a, m) :: e => Tal (y_up t) (y_pos t + n) (rev e ++ [(a, m + n)]) (y_sent t) (y_ends t) | [] => t end else t
  | End c' => if c' =? c then match len (y_eps t) with S j => Tal (y_up t) (y_pos t) (y_eps t) (y_sent t) (y_ends t ++ [(j, y_pos t)]) | 0 => t end else t
  | _ => t end.
Definition tal0 := Tal 0 0 [] [] [].
Definition tally (c : nat) (e : list act) : tal := fold_left (tal1 c) e tal0.
Lemma tally_app c e e' : tally c (e ++ e') = fold_left (tal1 c) e' (tally c e).
Proof. apply fold_left_app. Qed.
Theorem tally_ways c e : tally c (ways e) = tally c e.
Proof.
  unfold tally, ways. generalize tal0. induction e as [|x e IH]; intros t; [reflexivity|]. destruct x; cbn [filter upward map anon fold_left]; try apply IH.
Qed.
Record Says (s : state) (c : nat) (t : tal) : Prop := {
  sa_up : len (p_up (st_pipe s c)) = y_up t; sa_pos : p_pos (st_pipe s c) = y_pos t; sa_eps : eps s c = y_eps t;
  sa_sent : forall a b, (exists i, In (Sent i c a b) (st_log s)) <-> In (a, b) (y_sent t);
  sa_ends : forall j x, In (Consumed c j x) (st_log s) <-> In (j, x) (y_ends t) }.
Lemma says_step s x s' c t : Says s c t -> does s x = Some s' -> Says s' c (tal1 c t x).
Proof.
  destruct s as [f o l r]. intros [H1 H2 H3 H4 H5] D. cbn [st_pipe st_log] in *.
  assert (Gr : forall l' f' o' r', p_up (f' c) = p_up (f c) -> p_pos (f' c) = p_pos (f c) -> p_eps (f' c) = p_eps (f c) -> (forall y, In y l' -> match y with Sent _ c' _ _ | Consumed c' _ _ => c' <> c | _ => True end) -> Says (St f' o' (l ++ l') r') c t).
  { intros l' f' o' r' E1 E2 E3 N. constructor; cbn [st_pipe st_log]; try congruence.
    - intros a b. rewrite <- H4. split; intros (i & I0); exists i; [|apply in_or_app; now left]. apply in_app_or in I0 as [I0|I0]; [exact I0|]. destruct (N _ I0 eq_refl).
    - intros j y. rewrite <- H5, in_app_iff. split; [|auto]. intros [I0|I0]; [exact I0|]. destruct (N _ I0 eq_refl). }
  assert (Gr0 : forall f' o' r', p_up (f' c) = p_up (f c) -> p_pos (f' c) = p_pos (f c) -> p_eps (f' c) = p_eps (f c) -> Says (St f' o' l r') c t).
  { intros f' o' r' E1 E2 E3. rewrite <- (app_nil_r l). apply Gr; auto. intros y []. }
  assert (Pl : forall i l', (forall y, In y (l' ++ place_ i (St f o l r)) -> In y l' \/ y = Place i)) by (intros i l' y I0; apply in_app_or in I0 as [I0|I0]; [auto|right; exact (place_only _ _ _ I0)]).
  destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 j n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does tal1] in *;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q eqn:?; [|discriminate D] | match ?q with _ => _ end = _ => destruct q eqn:?; try discriminate D end; injection D as <-;
    try (destruct (Nat.eqb_spec c0 c) as [->|Nc];
      [|first [apply Gr|apply Gr0]; try (rewrite set_other by congruence; reflexivity); try reflexivity; try (intros y I0; first [now rewrite (place_only _ _ _ I0)|destruct I0 as [<-|[]]; first [exact Nc|exact I]])]);
    try solve [first [apply Gr0|apply Gr]; rewrite ?set_same; try reflexivity; intros y I0; first [now rewrite (place_only _ _ _ I0)|destruct I0 as [<-|[]]; exact I]].
  - constructor; cbn [st_pipe st_log y_up y_pos y_eps y_sent y_ends]; rewrite ?set_same; cbn [p_up p_pos p_eps]; try congruence.
    + rewrite length_app, repeat_length. congruence.
    + intros a b. rewrite in_app_iff, <- H4. split.
      * intros (i & I0). apply in_app_or in I0 as [I0|[I0|[]]]; [left; eauto|]. injection I0 as _ <- <-. right. left. congruence.
      * intros [(i & I0)|[I0|[]]]; [exists i; apply in_or_app; now left|]. injection I0 as <- <-. exists i0. apply in_or_app. right. left. rewrite H1. reflexivity.
    + intros j x. rewrite in_app_iff, <- H5. split; [intros [I0|[I0|[]]]; [exact I0|discriminate I0]|auto].
  - constructor; cbn [st_pipe st_log y_up y_pos y_eps y_sent y_ends]; rewrite ?set_same; cbn [p_up p_pos p_eps]; congruence || assumption.
  - constructor; cbn [st_pipe st_log y_up y_pos y_eps y_sent y_ends]; rewrite ?set_same; cbn [p_up p_pos p_eps]; try congruence.
    + intros a b. rewrite <- H4. split; intros (i & I0); exists i; [|apply in_or_app; now left]. apply in_app_or in I0 as [I0|[I0|[]]]; [exact I0|discriminate I0].
    + intros j x. rewrite <- H5, in_app_iff. split; [|auto]. intros [I0|[I0|[]]]; [exact I0|discriminate I0].
  - rewrite <- H3. match goal with E : rev _ = _ |- _ => rewrite E end. constructor; cbn [st_pipe st_log y_up y_pos y_eps y_sent y_ends]; rewrite ?set_same; cbn [p_up p_pos p_eps]; congruence || assumption.
  - rewrite <- H3. match goal with E : len _ = _ |- _ => rewrite E end. constructor; cbn [st_pipe st_log y_up y_pos y_eps y_sent y_ends]; try congruence.
    + intros a b. rewrite <- H4. split; intros (i & I0); exists i; [|apply in_or_app; now left]. apply in_app_or in I0 as [I0|[I0|[]]]; [exact I0|discriminate I0].
    + intros j x. rewrite !in_app_iff, <- H5. split; (intros [I0|[I0|[]]]; [now left|right; left; injection I0; intros; congruence]).
Qed.
Theorem says_play e s c : play false start e = Some s -> Says s c (tally c e).
Proof.
  revert s. induction e as [|x e IH] using rev_ind; intros s P.
  - injection P as <-. constructor; try reflexivity; cbn. intros a b; split; [intros (i & [])|intros []].
  - rewrite play_app in P. destruct (play false start e) as [s0|] eqn:P0; [|discriminate P]. cbn [play negb orb] in P. destruct (does s0 x) as [s1|] eqn:D; [|discriminate P]. injection P as <-.
    rewrite tally_app. exact (says_step _ _ _ _ _ (IH _ eq_refl) D).
Qed.
(** [BoundaryOK], of the account on that way alone. *)
Definition TalOK (t : tal) : Prop := forall j a m, nth_error (y_eps t) j = Some (a, m) -> exists b, In (a, b) (y_sent t) /\ a + m <= b /\ forall x, In (j, x) (y_ends t) -> x = b.
Theorem bound_tally e s : play false start e = Some s -> (BoundaryOK s <-> forall c, TalOK (tally c e)).
Proof.
  intros P. pose proof (play_run false _ _ _ (R_start false) P) as R. split.
  - intros (H1 & H2 & H3) c j a m N. destruct (says_play _ _ c P) as [_ _ E3 E4 E5]. rewrite <- E3 in N. destruct (H1 _ _ _ _ N) as (i & b & J). pose proof (sent_in _ _ R _ _ _ _ J) as Lt. exists b.
    split; [apply E4; eauto|]. split; [exact (H2 _ _ _ _ _ _ _ N J ltac:(lia))|]. intros x I0. apply E5 in I0. exact (H3 _ _ _ _ _ _ _ _ I0 N J ltac:(lia)).
  - intros H. assert (K : forall c j a m i a' b, nth_error (eps s c) j = Some (a, m) -> In (Sent i c a' b) (st_log s) -> a' <= a < b -> a + m <= b /\ forall x, In (Consumed c j x) (st_log s) -> x = b).
    { intros c j a m i a' b N J L. destruct (says_play _ _ c P) as [_ _ E3 E4 E5]. rewrite E3 in N. destruct (H c _ _ _ N) as (b' & I0 & L1 & En). apply E4 in I0 as (i' & J'). pose proof (sent_in _ _ R _ _ _ _ J') as Lt.
      destruct (sent_apart _ _ R _ _ _ _ _ _ _ J J') as [(_ & _ & ->)|[Q|Q]]; [|lia..]. split; [exact L1|]. intros x I0. apply En, E5, I0. }
    split; [|split].
    + intros c j a m N. destruct (says_play _ _ c P) as [_ _ E3 E4 _]. rewrite E3 in N. destruct (H c _ _ _ N) as (b & I0 & _). apply E4 in I0 as (i & J). eauto.
    + intros c j a m i a' b N J L. exact (proj1 (K _ _ _ _ _ _ _ N J L)).
    + intros c j x a m i a' b I0 N J L. exact (proj2 (K _ _ _ _ _ _ _ N J L) _ I0).
Qed.

(** ** What the events come to *)
Definition deed (c : nat) (h : bool) (e : xev) : list act := match e with
  | XcStart i _ u _ => [Write 0 c (len u)]
  | XsHead _ _ => if h then [] else [Begin c 1]
  | XsTake _ (Took _) a z _ _ => if h then [More c (z - a - 1); End c] else [Begin c (z - a); End c]
  | XsTake _ _ a z _ _ | XsPass a z _ => [Pass c (if h then z - a - 1 else z - a)]
  | _ => [] end.
Definition flow1 (p : list (nat * xev) * list act) (x : nat * xev) := (fst p ++ [x], snd p ++ deed (fst x) (ahead (on_wire (fst x) (fst p))) (snd x)).
Definition upflow (l : list (nat * xev)) : list act := snd (fold_left flow1 l ([], [])).
Lemma flow_all l : fold_left flow1 l ([], []) = (l, upflow l).
Proof. unfold upflow. induction l as [|x l IH] using rev_ind; [reflexivity|]. rewrite fold_left_app, IH. reflexivity. Qed.
Lemma upflow_one l c e : upflow (l ++ [(c, e)]) = upflow l ++ deed c (ahead (on_wire c l)) e.
Proof. unfold upflow at 1. rewrite fold_left_app, flow_all. reflexivity. Qed.
Lemma on_wire_app c l l' : on_wire c (l ++ l') = on_wire c l ++ on_wire c l'.
Proof. apply flat_map_app. Qed.
Lemma deed_ways c h e : ways (deed c h e) = deed c h e.
Proof. destruct e; try reflexivity; [destruct en|]; cbn; destruct h; reflexivity. Qed.
Lemma upflow_ways l : ways (upflow l) = upflow l.
Proof.
  induction l as [|[c e] l IH] using rev_ind; [reflexivity|]. rewrite upflow_one. unfold ways in *. rewrite filter_app, map_app, IH. f_equal. apply deed_ways.
Qed.
Lemma deed_other c c' h e t : c' <> c -> fold_left (tal1 c) (deed c' h e) t = t.
Proof. intros N. apply Nat.eqb_neq in N. destruct e; try reflexivity; [|destruct en| |]; cbn [deed]; try destruct h; cbn [fold_left tal1]; rewrite ?N; reflexivity. Qed.

(** R: the history says this of the events. *)
Definition Told_as (l : list (nat * xev)) (h : hist) : Prop := account h <> None /\ ways (deeds h) = upflow l.

(** ** One connection's account and [seen] *)
Definition ep (v : nat * option nat) : nat * nat := (fst v, match snd v with Some z => z - fst v | None => 1 end).
Record Same (t : list xev) (b : cconn * sconn) (y : tal) : Prop := {
  sm_up : y_up y = len (outs ToServer t ++ to_go ToServer b);
  sm_pos : y_pos y = reached t + (if ahead t then 1 else 0);
  sm_room : y_pos y <= len (ins ToServer t);
  sm_eps : y_eps y = map ep (seen t);
  sm_sent : y_sent y = written t;
  sm_ends : forall j x, In (j, x) (y_ends y) <-> exists a, nth_error (seen t) j = Some (a, Some x) }.
Section Same.
Variables (r : rule) (c : ccfg) (d : scfg) (k : nat).
Hypothesis So : Solid r.
Lemma puts_one t e : len (outs ToServer (t ++ [e])) = len (outs ToServer t) + len (put ToServer e).
Proof. unfold outs. rewrite snoc_flat, length_app. reflexivity. Qed.
Lemma up_one t b e b' : Run r c d t b -> Step r c d b e b' -> len (outs ToServer (t ++ [e]) ++ to_go ToServer b') = len (outs ToServer t ++ to_go ToServer b) + list_sum (map (fun y => len (qi_text y)) (ev_begun e)).
Proof.
  destruct b as [kc s]. intros R (_ & -> & Fa). rewrite !length_app, puts_one. destruct e; cbn [put ev_begun map list_sum fold_right to_go xapply fst snd kapply with_mode c_left qi_text length xfacts] in *; try lia.
  - destruct Fa as (_ & _ & -> & _). cbn. lia.
  - destruct Fa as (u & ->). rewrite skipn_app, skipn_all, Nat.sub_diag, length_app. cbn in *. rewrite ?length_app in *. cbn in *. lia.
Qed.
Lemma same_one t b e b' y : Run r c d t b -> Step r c d b e b' -> Same t b y -> Same (t ++ [e]) b' (fold_left (tal1 k) (deed k (ahead t) e) y).
Proof.
  intros R S [H1 H2 H3 H4 H5 H6]. pose proof (Run_step _ _ _ _ _ _ _ R S) as R'. pose proof (up_one _ _ _ _ R S) as Up. destruct (reached_low _ _ _ _ _ R') as (Lr & _). pose proof (reached_run _ _ _ _ _ R) as P. pose proof (ahead_last _ _ _ _ _ R) as La.
  pose proof (ins_one ToServer t e) as Li. apply (f_equal (@length _)) in Li. rewrite length_app in Li. rewrite reached_one in Lr.
  assert (W : written (t ++ [e]) = written t ++ map (fun y => (qi_at y, qi_at y + len (qi_text y))) (ev_begun e)) by (unfold written, begun; rewrite snoc_flat, map_app; reflexivity).
  assert (Quiet : deed k (ahead t) e = [] -> ev_begun e = [] -> ahead1 (ahead t) e = ahead t -> last (map snd (over ToServer e)) (reached t) = reached t -> seen (t ++ [e]) = seen t -> Same (t ++ [e]) b' (fold_left (tal1 k) (deed k (ahead t) e) y)).
  { intros -> E1 E2 E3 E4. rewrite E1 in Up, W. cbn [map list_sum fold_right] in Up, W. rewrite app_nil_r in W. constructor; cbn [fold_left]; rewrite ?reached_one, ?ahead_one, ?E2, ?E3, ?E4, ?W; try assumption; try lia. }
  pose proof S as S0. destruct S as (S & Sb & Fa). destruct e; try (apply Quiet; try reflexivity; rewrite seen_one; reflexivity); clear Quiet.
  - (* a request is written *)
    cbn [deed fold_left tal1]. rewrite Nat.eqb_refl. cbn [ev_begun map qi_text qi_at list_sum fold_right] in Up, W. constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W; cbn [over map last ahead1]; try assumption; try lia.
    rewrite H5, H1. destruct Fa as (_ & -> & Z & _). cbn [to_go fst snd]. rewrite <- (state_outs _ _ _ ToServer _ _ R), length_app, Z. cbn. rewrite !Nat.add_0_r. reflexivity.
  - (* a request, or something else, is taken *)
    cbn [xfacts] in Fa. destruct Fa as (_ & Ea & Le & _). rewrite P in Ea. subst a. cbn [ev_begun map list_sum fold_right] in Up, W. rewrite app_nil_r in W. cbn [over map last snd got] in Lr, Li.
    destruct en as [q|st m0|m0].
    + assert (Lt : reached t < e) by (exact (solid_step _ _ _ So _ _ _ _ _ _ _ _ _ R S0)). destruct (ahead t) eqn:Ah.
      * destruct (La eq_refl) as (l & El). cbn [deed fold_left tal1]. rewrite Nat.eqb_refl, H4, El, map_app, rev_app_distr. cbn [map rev app ep fst snd]. rewrite rev_involutive. cbn [y_eps y_pos y_ends y_up y_sent]. rewrite length_app, length_map, Nat.add_1_r.
        constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W, ?Ah, ?El, ?removelast_last; cbn [over map last snd ahead1]; try assumption; try lia.
        -- rewrite map_app. cbn [map]. do 2 f_equal. unfold ep. cbn [fst snd]. f_equal. lia.
        -- intros j x. rewrite in_app_iff, H6, El. replace (y_pos y + (e - reached t - 1)) with e by lia. split.
           ++ intros [(a & N)|[I0|[]]]; [|injection I0 as <- <-; exists (reached t); rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity]. exists a.
              destruct (Nat.lt_ge_cases j (len l)) as [L|L]; [rewrite nth_error_app1 in * by exact L; exact N|]. rewrite nth_error_app2 in N by exact L. destruct (j - len l) as [|[|?]]; discriminate N.
           ++ intros (a & N). destruct (Nat.lt_ge_cases j (len l)) as [L|L]; [left; exists a; rewrite nth_error_app1 in * by exact L; exact N|]. rewrite nth_error_app2 in N by exact L. destruct (j - len l) as [|[|?]] eqn:J; try discriminate N. injection N as _ <-. right. left. f_equal. lia.
      * cbn [deed fold_left tal1]. rewrite Nat.eqb_refl. cbn [y_eps y_pos y_ends y_up y_sent]. rewrite length_app, H4, length_map, Nat.add_1_r.
        constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W, ?Ah; cbn [over map last snd ahead1]; try assumption; try lia.
        -- rewrite map_app. cbn [map]. do 2 f_equal. unfold ep. cbn [fst snd]. f_equal. lia.
        -- intros j x. rewrite in_app_iff, H6. replace (y_pos y + (e - reached t)) with e by lia. split.
           ++ intros [(a & N)|[I0|[]]]; [exists a; rewrite nth_error_app1; [exact N|apply nth_error_Some; congruence]|]. injection I0 as <- <-. exists (reached t). rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
           ++ intros (a & N). destruct (Nat.lt_ge_cases j (len (seen t))) as [L|L]; [left; exists a; rewrite nth_error_app1 in * by exact L; exact N|]. rewrite nth_error_app2 in N by exact L. destruct (j - len (seen t)) as [|[|?]] eqn:J; try discriminate N. injection N as _ <-. right. left. f_equal. lia.
    + cbn [deed fold_left tal1]. rewrite Nat.eqb_refl. constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W; cbn [over map last snd ahead1]; try assumption; try lia; destruct (ahead t), (Nat.eqb_spec e (reached t)); lia.
    + cbn [deed fold_left tal1]. rewrite Nat.eqb_refl. constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W; cbn [over map last snd ahead1]; try assumption; try lia; destruct (ahead t), (Nat.eqb_spec e (reached t)); lia.
  - (* a header section is read *)
    assert (Lt : reached t < len (ins ToServer t)) by (exact (solid_head _ _ _ So _ _ _ _ _ R S0)). cbn [ev_begun map list_sum fold_right] in Up, W. rewrite app_nil_r in W. cbn [over map last snd got length] in Lr, Li.
    destruct (ahead t) eqn:Ah; cbn [deed fold_left tal1]; rewrite ?Nat.eqb_refl; constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W, ?Ah; cbn [over map last snd ahead1]; try assumption; try lia.
    + rewrite H4, map_app. cbn [map]. do 2 f_equal. unfold ep. cbn [fst snd]. f_equal. lia.
    + intros j x. rewrite H6. split; intros (a & N); exists a; [rewrite nth_error_app1; [exact N|apply nth_error_Some; congruence]|].
      destruct (Nat.lt_ge_cases j (len (seen t))) as [L|L]; [rewrite nth_error_app1 in N by exact L; exact N|]. rewrite nth_error_app2 in N by exact L. destruct (j - len (seen t)) as [|[|?]]; discriminate N.
  - (* something is passed *)
    cbn [xfacts] in Fa. destruct Fa as (Ea & Le & _). rewrite P in Ea. subst a. cbn [ev_begun map list_sum fold_right] in Up, W. rewrite app_nil_r in W. cbn [over map last snd got length] in Lr, Li.
    cbn [deed fold_left tal1]. rewrite Nat.eqb_refl. constructor; cbn [y_up y_pos y_eps y_sent y_ends]; rewrite ?reached_one, ?ahead_one, ?seen_one, ?W; cbn [over map last snd ahead1]; try assumption; try lia; destruct (ahead t), (Nat.eqb_spec e (reached t)); lia.
Qed.
(** The machine does what the event comes to. *)
Lemma deed_done t b e b' y s : Run r c d t b -> Step r c d b e b' -> Same t b y -> Says s k y -> play true s (deed k (ahead t) e) <> None.
Proof.
  intros R S [H1 H2 H3 H4 _ _] [E1 E2 E3 _ _]. pose proof (Run_step _ _ _ _ _ _ _ R S) as R'. destruct (reached_low _ _ _ _ _ R) as (_ & Lo). destruct (reached_low _ _ _ _ _ R') as (Lr & _). pose proof (reached_run _ _ _ _ _ R) as P. pose proof (ahead_last _ _ _ _ _ R) as La.
  rewrite reached_one, ins_one, length_app in Lr. rewrite length_app in H1. destruct s as [f o l rr]. cbn [st_pipe] in *. pose proof S as (_ & _ & Fa).
  destruct e; try discriminate; cbn [deed].
  - destruct Fa as (_ & _ & _ & cl & (Nu & _)). cbn [play negb orb true_put does]. destruct u; [contradiction|]. discriminate.
  - cbn [xfacts] in Fa. destruct Fa as (_ & Ea & Le & _). rewrite P in Ea. subst a. cbn [over map last snd got length] in Lr. destruct en as [q|st m0|m0].
    + pose proof (solid_step _ _ _ So _ _ _ _ _ _ _ _ _ R S) as Lt. destruct (ahead t) eqn:Ah; cbn [play negb orb true_put does].
      * destruct (La eq_refl) as (l0 & El). rewrite E3, H4, El, map_app, rev_app_distr. cbn [map rev app ep fst snd]. rewrite E2, (proj2 (Nat.eqb_eq _ _)), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb does]. rewrite set_same. cbn [p_eps]. rewrite length_app, Nat.add_1_r. discriminate.
      * rewrite E2, (proj2 (Nat.ltb_lt _ _)), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb does]. rewrite set_same. cbn [p_eps]. rewrite length_app, Nat.add_1_r. discriminate.
    + cbn [play negb orb true_put does]. rewrite E2, (proj2 (Nat.leb_le _ _)); [discriminate|]. destruct (ahead t); lia.
    + cbn [play negb orb true_put does]. rewrite E2, (proj2 (Nat.leb_le _ _)); [discriminate|]. destruct (ahead t); lia.
  - pose proof (solid_head _ _ _ So _ _ _ _ _ R S) as Lt. destruct (ahead t) eqn:Ah; [discriminate|]. cbn [play negb orb true_put does]. rewrite E2, (proj2 (Nat.leb_le _ _)) by lia. discriminate.
  - cbn [xfacts] in Fa. destruct Fa as (Ea & Le & _). rewrite P in Ea. subst a. cbn [over map last snd got length] in Lr. cbn [play negb orb true_put does]. rewrite E2, (proj2 (Nat.leb_le _ _)); [discriminate|]. destruct (ahead t); lia.
Qed.
(** One connection: its account is good exactly if it was cut right. *)
Lemma same_ok t b y : Run r c d t b -> Same t b y -> (TalOK y <-> Cutting t).
Proof.
  intros R [_ _ _ H4 H5 H6]. rewrite (cutting_seen _ _ _ _ _ R), Forall_forall. unfold TalOK, Fits. rewrite H4, H5.
  assert (Lt : forall a z, In (a, Some z) (seen t) -> a < z).
  { intros a z I0. apply (seen_from _ _ _ _ _ R) in I0 as (x & q & I0 & T & <- & <-). unfold takes in I0. apply in_flat_map in I0 as (e & Ie & I0). apply in_split in Ie as (t1 & t2 & ->). destruct e; try destruct I0 as [<-|[]]; try destruct I0. cbn [tk_entry] in T. subst en.
    destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). exact (solid_step _ _ _ So _ _ _ _ _ _ _ _ _ R0 S). }
  assert (Wd : forall a z, In (a, z) (written t) -> a < z).
  { intros a z I0. unfold written in I0. apply in_map_iff in I0 as (y0 & [= <- <-] & Iy). unfold begun in Iy. apply in_flat_map in Iy as (e & Ie & Iy). apply in_split in Ie as (t1 & t2 & ->). destruct e; try destruct Iy as [<-|[]]; try destruct Iy.
    destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & _ & (_ & _ & Fa)). destruct Fa as (_ & _ & _ & cl & (Nu & _)). cbn [qi_text qi_at]. destruct u; [contradiction|cbn; lia]. }
  split.
  - intros H (a & o) I0. apply In_nth_error in I0 as (j & N). destruct (H j a (snd (ep (a, o)))) as (z & Iz & _ & En); [rewrite nth_error_map, N; reflexivity|]. exists z. split; [exact Iz|]. destruct o as [z'|]; [|exact I]. apply En, H6. eauto.
  - intros H j a m N. rewrite nth_error_map in N. destruct (nth_error (seen t) j) as [(a' & o)|] eqn:N'; [|discriminate N]. injection N as <- <-. destruct (H _ (nth_error_In _ _ N')) as (z & Iz & Ez). cbn [fst snd] in *. exists z. split; [exact Iz|]. pose proof (Wd _ _ Iz). split.
    + destruct o as [z'|]; [subst z'|]; lia.
    + intros x I0. apply H6 in I0 as (a2 & N2). rewrite N' in N2. injection N2 as _ ->. exact Ez.
Qed.
End Same.

(** ** Many connections *)
(** Each connection by a rule of its own. *)
Definition Each (l : list (nat * xev)) : Prop := forall k, exists r c d b, Solid r /\ Run r c d (on_wire k l) b.
Lemma each_before l1 l2 : Each (l1 ++ l2) -> Each l1.
Proof.
  intros H k. destruct (H k) as (r & c & d & b & So & R). rewrite on_wire_app in R. exists r, c, d.
  assert (K : exists b0, Run r c d (on_wire k l1) b0); [|destruct K as (b0 & R0); eauto].
  revert b R. induction (on_wire k l2) as [|e t IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (run_last _ _ _ _ _ _ R) as (b0 & R0 & _). exact (IH _ R0).
Qed.
Theorem flow_same l : Each l -> forall k r c d b, Solid r -> Run r c d (on_wire k l) b -> Same (on_wire k l) b (tally k (upflow l)).
Proof.
  induction l as [|[k' e] l0 IH] using rev_ind; intros Ev k r c d b So R.
  - inversion R as [|t0 b0 e0 b1 _ _ E]; [|destruct t0; discriminate E]. constructor; try reflexivity. cbn. intros j x. split; [intros []|intros (a & N); destruct j; discriminate N].
  - specialize (IH (each_before _ _ Ev)). rewrite upflow_one, tally_app. rewrite on_wire_app in *. cbn [on_wire flat_map fst snd] in *. destruct (Nat.eqb_spec k' k) as [->|N]; cbn [app] in *.
    + destruct (run_last _ _ _ _ _ _ R) as (b0 & R0 & S). exact (same_one _ _ _ k So _ _ _ _ _ R0 S (IH _ _ _ _ _ So R0)).
    + rewrite app_nil_r in *. rewrite deed_other by exact N. exact (IH _ _ _ _ _ So R).
Qed.
Lemma play_up e : forall s, forallb upward e = true -> play true s e = play false s e.
Proof. induction e as [|x e IH]; intros s U; [reflexivity|]. cbn [forallb] in U. apply andb_true_iff in U as [U1 U2]. cbn [play negb orb]. replace (true_put s x) with true by (destruct x; try discriminate U1; reflexivity). destruct (does s x); [exact (IH _ U2)|reflexivity]. Qed.
Theorem flow_runs l : Each l -> play true start (upflow l) <> None.
Proof.
  induction l as [|[k e] l0 IH] using rev_ind; intros Ev; [discriminate|]. pose proof (each_before _ _ Ev) as Ev0. specialize (IH Ev0). rewrite upflow_one, play_app. destruct (play true start (upflow l0)) as [s|] eqn:P; [|contradiction].
  destruct (Ev k) as (r & c & d & b & So & R). rewrite on_wire_app in R. cbn [on_wire flat_map fst snd] in R. rewrite Nat.eqb_refl in R. cbn [app] in R. destruct (run_last _ _ _ _ _ _ R) as (b0 & R0 & S).
  exact (deed_done _ _ _ k So _ _ _ _ _ _ R0 S (flow_same _ Ev0 _ _ _ _ _ So R0) (says_play _ _ k (play_free _ _ _ _ P))).
Qed.

(** *** The correspondence *)
Theorem boundary_events l h : Each l -> Told_as l h -> (Boundary h <-> forall k, Cutting (on_wire k l)).
Proof.
  intros Ev (A & W). unfold Boundary. destruct (account h) as [s|] eqn:P; [|contradiction]. pose proof (play_free _ _ _ _ P) as Q.
  assert (E : BoundaryOK s <-> forall k, Cutting (on_wire k l)).
  { rewrite (bound_tally _ _ Q). split; intros H k; specialize (H k); destruct (Ev k) as (r & c & d & b & So & R); pose proof (flow_same _ Ev _ _ _ _ _ So R) as Sm; rewrite <- (tally_ways k (deeds h)), W in *; now apply (same_ok _ _ _ So _ _ _ R Sm). }
  rewrite <- E. split; [intros (s1 & [= <-] & B); exact B|eauto].
Qed.
(** There is always a history, with these very events on its wires. *)
Theorem told_some l : Each l -> exists h, Told_as l h /\ forall c, wire c h = on_wire c l.
Proof.
  intros Ev. assert (H : exists h, deeds h = upflow l /\ forall c, wire c h = on_wire c l).
  { clear Ev. induction l as [|[k e] l (h & D & Wi)] using rev_ind; [exists []; split; reflexivity|]. exists (h ++ [Turn (deed k (ahead (on_wire k l)) e) [(k, e)] []]). split.
    - rewrite deeds_app, deeds_one, D, upflow_one. reflexivity.
    - intros c. rewrite wire_app, wire_one, Wi, on_wire_app. reflexivity. }
  destruct H as (h & D & Wi). exists h. split; [|exact Wi]. unfold Told_as, account. rewrite D. split; [exact (flow_runs _ Ev)|apply upflow_ways].
Qed.
(** Of one connection. *)
Lemma on_wire_pair k c t : on_wire k (map (pair c) t) = if c =? k then t else [].
Proof. induction t as [|e t IH]; [now destruct (c =? k)|]. cbn [map on_wire flat_map fst snd]. fold (on_wire k (map (pair c) t)). rewrite IH. now destruct (c =? k). Qed.
Lemma cutting_none : Cutting [].
Proof. split; [intros x q []|intros [|? ?] i q t2 E; discriminate E]. Qed.
Corollary boundary_one r c d t b h : Solid r -> Run r c d t b -> Told_as (map (pair 0) t) h -> (Boundary h <-> Cutting t).
Proof.
  intros So R T. rewrite (boundary_events (map (pair 0) t) h); [|intros k; exists r, c, d; rewrite on_wire_pair; destruct (0 =? k); [exists b; auto|exists jfresh; split; [exact So|apply Run_here]]|exact T].
  split; [intros H; specialize (H 0); rewrite on_wire_pair in H; exact H|intros H k; rewrite on_wire_pair; destruct (0 =? k); [exact H|exact cutting_none]].
Qed.

(** ** B4: the intermediary *)
Section Between.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Hypotheses (Sd : Solid rd) (Su : Solid ru).
(** Its upstream connections, by their own numbers; and all of them, the
    downstream one being number 0. *)
Definition tag_up (t : list (pev F)) : list (nat * xev) := flat_map (fun e : pev F => match e with PUp c e | PSend c e _ => [(c, e)] | _ => [] end) t.
Definition tag_all (t : list (pev F)) : list (nat * xev) := flat_map (fun e : pev F => match e with PDown e => [(0, e : xev)] | PGive e _ => [(0, e : xev)] | PUp c e | PSend c e _ => [(S c, e)] | _ => [] end) t.
Lemma wire_up c t : on_wire c (tag_up t) = up_ev c t.
Proof.
  unfold tag_up, up_ev. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite on_wire_app, IH. f_equal. destruct e; try reflexivity; cbn [ev_up on_wire flat_map fst snd]; destruct (_ =? c); reflexivity.
Qed.
Lemma wire_all c t : on_wire c (tag_all t) = match c with 0 => down_ev (F := F) t | S c => up_ev c t end.
Proof.
  unfold tag_all, up_ev, down_ev. induction t as [|e t IH]; [now destruct c|]. cbn [flat_map]. rewrite on_wire_app, IH. destruct c as [|c]; (f_equal; destruct e; try reflexivity; cbn [ev_up on_wire flat_map fst snd Nat.eqb]; destruct (_ =? c); reflexivity).
Qed.
Lemma each_up t s : Pair rd ru cd sd cu su G t s -> Each (tag_up t).
Proof. intros R k. rewrite wire_up. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ k R) as (b & Rb). exists ru, cu, su, b. auto. Qed.
Lemma each_all t s : Pair rd ru cd sd cu su G t s -> Each (tag_all t).
Proof.
  intros R k. rewrite wire_all. destruct k as [|k]; [exists rd, cd, sd, (p_dn s); split; [exact Sd|exact (qa_pair_down _ _ _ _ _ _ _ _ _ R)]|]. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ k R) as (b & Rb). exists ru, cu, su, b. auto.
Qed.
Theorem boundary_up t s h : Pair rd ru cd sd cu su G t s -> Told_as (tag_up t) h -> (Boundary h <-> forall c, Cutting (up_ev c t)).
Proof. intros R T. rewrite (boundary_events _ _ (each_up _ _ R) T). split; intros H c; specialize (H c); rewrite wire_up in *; exact H. Qed.
Theorem boundary_all t s h : Pair rd ru cd sd cu su G t s -> Told_as (tag_all t) h -> (Boundary h <-> Cuts t).
Proof.
  intros R T. rewrite (boundary_events _ _ (each_all _ _ R) T). unfold Cuts. split; [intros H; split; [specialize (H 0)|intros c; specialize (H (S c))]; rewrite wire_all in H; exact H|]. intros (A & B) [|c]; rewrite wire_all; [exact A|apply B].
Qed.
Theorem told_up t s : Pair rd ru cd sd cu su G t s -> exists h, Told_as (tag_up t) h /\ forall c, wire c h = up_ev c t.
Proof. intros R. destruct (told_some _ (each_up _ _ R)) as (h & T & W). exists h. split; [exact T|]. intros c. rewrite W. apply wire_up. Qed.
Theorem told_all t s : Pair rd ru cd sd cu su G t s -> exists h, Told_as (tag_all t) h /\ wire 0 h = down_ev (F := F) t /\ forall c, wire (S c) h = up_ev c t.
Proof. intros R. destruct (told_some _ (each_all _ _ R)) as (h & T & W). exists h. split; [exact T|]. split; [rewrite W; exact (wire_all 0 t)|]. intros c. rewrite W. exact (wire_all (S c) t). Qed.
End Between.
(** With HF's rule on both sides no history of an execution fails here. *)
Corollary boundary_std cd sd cu su G t s h : PRun (F := h1_front cd sd) G cu su jfresh t s -> Told_as (tag_all cd sd t) h -> Boundary h.
Proof. intros R T. apply (boundary_all _ _ _ _ _ _ _ (solid_std _) (solid_std _) _ _ _ (proj2 (qa_pair_std _ _ _ _ _ _ _) R) T). exact (cuts_std _ _ _ _ _ _ _ R). Qed.

(** ** The system of [TRCut] says of its own wire what is asked here *)
Section Cut.
Variables (job : nat -> request) (txt : nat -> bytes) (cut : nat -> nat) (rsp : nat -> response) (rtx : nat -> bytes).
Fixpoint deeds_of (c : nat) (h : bool) (t : list xev) : list act := match t with [] => [] | e :: t => deed c h e ++ deeds_of c (ahead1 h e) t end.
Lemma deeds_of_app c t t' : forall h, deeds_of c h (t ++ t') = deeds_of c h t ++ deeds_of c (fold_left ahead1 t h) t'.
Proof. induction t as [|e t IH]; intros h; [reflexivity|]. cbn [app deeds_of fold_left]. now rewrite IH, app_assoc. Qed.
Lemma flow_one c t : upflow (map (pair c) t) = deeds_of c false t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite map_app, deeds_of_app, <- IH. cbn [map deeds_of]. rewrite upflow_one, on_wire_pair, Nat.eqb_refl, app_nil_r. reflexivity.
Qed.
Lemma cut_flow e h : TRCut.Realizes job txt cut rsp rtx e h -> ahead (wire 0 h) = false /\ ways (deeds h) = upflow (map (pair 0) (wire 0 h)).
Proof.
  induction 1 as [|e h m e' _ (A & W) S]; [split; reflexivity|]. rewrite flow_one in *. rewrite wire_app, wire_one, deeds_app, deeds_one, deeds_of_app. unfold ahead in *. rewrite fold_left_app, A. unfold ways in *. rewrite filter_app, map_app, W.
  destruct m; (split; [reflexivity|]); f_equal; cbn; try reflexivity. do 2 f_equal. lia.
Qed.
Theorem cut_told e h : (forall i, txt i <> []) -> (forall j, 0 < cut j) -> (forall j, 0 < len (rtx j)) ->
  TRCut.Realizes job txt cut rsp rtx e h -> Told_as (map (pair 0) (wire 0 h)) h.
Proof.
  intros T C Rl R. split; [|exact (proj2 (cut_flow _ _ R))]. destruct (TRCut.follow job txt cut rsp rtx T C Rl e h R) as (s & I0). rewrite (actual_account _ _ (TRCut.in_real _ _ _ _ _ _ I0)). discriminate.
Qed.
End Cut.
