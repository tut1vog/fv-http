(** * FS-VI-C, FS118 to FS120, FS124 (file FS23Move): what was found through
      an intermediary is found with other accounts of its connections

    SD 2.3 has its own executions for HTTP/2 and HTTP/3, and its own numbers
    for the requests.  [Moves] says what it takes that an execution of one
    kind of connection is one of another, event for event, with the same
    sources under other numbers.

    - [move]: an execution with an intermediary goes along, with what it has
      on record;
    - [move_run], [move_goods]: it is an execution there;
    - [move_viol]: and has a desync there exactly where it had one: on a
      connection, by a wrong taking, or by one that came too soon;
    - [moves_id]: what stays as it is moves.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRLink FSJoin FSFinal.
Import ListNotations.
Set Default Goal Selector "!".

(** An octet was made for request [j]. *)
Definition For_ask {L X} (a : side L X) (x : X) (p j : nat) : Prop := exists q, s_for a x p q /\ s_deeds a (Asked q j).
Record Moves (g g' : engine) (s : list (g_ev g) -> side (g_L g) (g_X g)) (s' : list (g_ev g') -> side (g_L g') (g_X g')) (Ok : list (g_ev g) -> Prop) := {
  mv : g_ev g -> g_ev g'; mx : g_X g -> g_X g'; mb : g_X g' -> g_X g; mi : nat -> nat; mk : nat -> option nat; mg : nat -> Prop;
  mv_bx : forall x, mb (mx x) = x; mv_xb : forall x, mx (mb x) = x;
  mv_ki : forall j, mg j -> mk (mi j) = Some j; mv_ik : forall n j, mk n = Some j -> n = mi j /\ mg j;
  mv_dom : forall t j, g_run g t -> Ok t -> Is_asked (g_side g t) j \/ Is_asked (s t) j -> mg j;
  mv_front : forall t t', Ok (t ++ t') -> Ok t;
  mv_run : forall t, g_run g t -> Ok t -> g_run g' (map mv t);
  mv_good : forall t, g_run g t -> Ok t -> g_good g t -> g_good g' (map mv t);
  mv_made : forall t x p, g_run g t -> Ok t -> (Is_made (g_side g' (map mv t)) (mx x) p <-> Is_made (g_side g t) x p);
  mv_asked : forall t j, g_run g t -> Ok t -> mg j -> (Is_asked (g_side g' (map mv t)) (mi j) <-> Is_asked (g_side g t) j);
  mv_came : forall t x p, g_run g t -> Ok t -> g_came g t x p -> g_came g' (map mv t) (mx x) p;
  mv_for : forall t x p n, g_run g t -> Ok t -> (For_ask (s' (map mv t)) (mx x) p n <-> exists j, n = mi j /\ For_ask (s t) x p j);
  mv_none : forall t x p, g_run g t -> Ok t -> (s_none (s' (map mv t)) (mx x) p <-> s_none (s t) x p);
  mv_viol : forall t, g_run g t -> Ok t -> g_good g t -> (Desync_on (s' (map mv t)) <-> Desync_on (s t)) }.
Lemma mv_inj {g g' s s' Ok} (M : Moves g g' s s' Ok) i j : mg _ _ _ _ _ M i -> mg _ _ _ _ _ M j -> mi _ _ _ _ _ M i = mi _ _ _ _ _ M j -> i = j.
Proof. intros Gi Gj E. pose proof (mv_ki _ _ _ _ _ M i Gi) as A. rewrite E, (mv_ki _ _ _ _ _ M j Gj) in A. now injection A. Qed.
Lemma mv_for_dom {g g' s s' Ok} (M : Moves g g' s s' Ok) t x p j : g_run g t -> Ok t -> For_ask (s t) x p j -> mg _ _ _ _ _ M j.
Proof. intros R O (q & _ & A). apply (mv_dom _ _ _ _ _ M t j R O). right. now exists q. Qed.
Theorem moves_id g s : Moves g g s s (fun _ => True).
Proof.
  refine (Build_Moves g g s s (fun _ => True) (fun e => e) (fun x => x) (fun x => x) (fun j => j) Some (fun _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _); intros; rewrite ?map_id in *; auto; try reflexivity.
  - split; [congruence|exact I].
  - split; [eauto|now intros (j0 & -> & Hj0)].
Defined.

Section Relay.
Variables (a b a' b' : engine).
Variables (sa : list (g_ev a) -> side (g_L a) (g_X a)) (sb : list (g_ev b) -> side (g_L b) (g_X b)) (sa' : list (g_ev a') -> side (g_L a') (g_X a')) (sb' : list (g_ev b') -> side (g_L b') (g_X b')).
Variables (OkA : list (g_ev a) -> Prop) (OkB : list (g_ev b) -> Prop).
Variables (Ma : Moves a a' sa sa' OkA) (Mb : Moves b b' sb sb' OkB).
Hypotheses (La : Lawful a) (Lb : Lawful b) (La2 : Lawful (with_side a sa)) (Lb2 : Lawful (with_side b sb)) (Wa : Wider a sa).
Hypotheses (La' : Lawful a') (Lb' : Lawful b') (La2' : Lawful (with_side a' sa')) (Lb2' : Lawful (with_side b' sb')) (Wa' : Wider a' sa').
Local Abbreviation va := (mv _ _ _ _ _ Ma).
Local Abbreviation vb := (mv _ _ _ _ _ Mb).
Local Abbreviation xa := (mx _ _ _ _ _ Ma).
Local Abbreviation xb := (mx _ _ _ _ _ Mb).
Local Abbreviation ia := (mi _ _ _ _ _ Ma).
Local Abbreviation ib := (mi _ _ _ _ _ Mb).
Definition move_o (o : Origin nat) : Origin nat := match o with ProxyOwn => ProxyOwn | ClientRequest i => ClientRequest (ia i) end.
Definition move_w (w : nat * (g_X b * nat)) : nat * (g_X b' * nat) := (fst w, (xb (fst (snd w)), snd (snd w))).
Definition move1 (e : jev a b) : jev a' b' := match e with
  | JDn _ _ e ds => JDn a' b' (va e) (fun x p => option_map (map move_w) (ds (mb _ _ _ _ _ Ma x) p))
  | JUp _ _ c e o => JUp a' b' c (vb e) (fun n => match mk _ _ _ _ _ Mb n with Some j => option_map move_o (o j) | None => None end) end.
Definition move (t : list (jev a b)) : list (jev a' b') := map move1 t.
Definition Ok_all (t : list (jev a b)) : Prop := OkA (dn a b t) /\ forall c, OkB (ups a b c t).
Lemma move_app t t' : move (t ++ t') = move t ++ move t'. Proof. apply map_app. Qed.
Lemma move_dn t : dn a' b' (move t) = map va (dn a b t).
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e as [e ds|c e o]; cbn; [f_equal; exact IH|exact IH]. Qed.
Lemma move_ups c t : ups a' b' c (move t) = map vb (ups a b c t).
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e as [e ds|c' e o]; cbn; [exact IH|]. destruct (c' =? c); cbn; [f_equal; exact IH|exact IH]. Qed.
Lemma ok_front t t' : Ok_all (t ++ t') -> Ok_all t.
Proof. intros [A B]. split; [rewrite dn_app in A; exact (mv_front _ _ _ _ _ Ma _ _ A)|intros c; specialize (B c); rewrite ups_app in B; exact (mv_front _ _ _ _ _ Mb _ _ B)]. Qed.
Lemma new_made_move l e x p : g_run a (l ++ [e]) -> OkA (l ++ [e]) -> (New_made a' (map va l) (va e) (xa x) p <-> New_made a l e x p).
Proof.
  intros R O. unfold New_made. change [va e] with (map va [e]). rewrite <- map_app, (mv_made _ _ _ _ _ Ma _ _ _ R O), (mv_made _ _ _ _ _ Ma _ _ _ (g_front _ La _ _ R) (mv_front _ _ _ _ _ Ma _ _ O)). reflexivity.
Qed.
Lemma new_asked_dom l e j : g_run b (l ++ [e]) -> OkB (l ++ [e]) -> New_asked b l e j -> mg _ _ _ _ _ Mb j.
Proof. intros R O [A _]. apply (mv_dom _ _ _ _ _ Mb _ _ R O). now left. Qed.
Lemma new_asked_move l e j : mg _ _ _ _ _ Mb j -> g_run b (l ++ [e]) -> OkB (l ++ [e]) -> (New_asked b' (map vb l) (vb e) (ib j) <-> New_asked b l e j).
Proof.
  intros Gj R O. unfold New_asked. change [vb e] with (map vb [e]). rewrite <- map_app, (mv_asked _ _ _ _ _ Mb _ _ R O Gj), (mv_asked _ _ _ _ _ Mb _ _ (g_front _ Lb _ _ R) (mv_front _ _ _ _ _ Mb _ _ O) Gj). reflexivity.
Qed.
Lemma in_move w l : In w (map move_w l) -> exists c y p', w = (c, (xb y, p')) /\ In (c, (y, p')) l.
Proof. intros I. apply in_map_iff in I as ([c [y p']] & <- & I). now exists c, y, p'. Qed.
Lemma in_move_back c y p' l : In (c, (xb y, p')) (map move_w l) -> In (c, (y, p')) l.
Proof. intros I. apply in_move in I as (c0 & y0 & p0 & E & I). injection E as -> E ->. apply (f_equal (mb _ _ _ _ _ Mb)) in E. rewrite !(mv_bx _ _ _ _ _ Mb) in E. now subst. Qed.
Theorem move_run t : JRun a b t -> Ok_all t -> JRun a' b' (move t).
Proof.
  induction 1 as [|t e ds R IH S C|t c e o R IH S C]; intros O; [constructor|..]; pose proof (ok_front _ _ O) as O0; specialize (IH O0); rewrite move_app; cbn [move map move1].
  - destruct O as [Oa _]. rewrite dn_app in Oa. cbn in Oa. apply JR_dn; [exact IH| |].
    + rewrite move_dn. change [va e] with (map va [e]). rewrite <- map_app. exact (mv_run _ _ _ _ _ Ma _ S Oa).
    + intros x' p l c y' p' M E I. rewrite <- (mv_xb _ _ _ _ _ Ma x') in M. rewrite move_dn in M. apply (new_made_move _ _ _ _ S Oa) in M. destruct (ds (mb _ _ _ _ _ Ma x') p) as [l0|] eqn:El; [|discriminate E]. injection E as <-. apply in_move in I as (c0 & y & p0 & E & I). injection E as -> -> ->.
      rewrite move_ups. apply (mv_came _ _ _ _ _ Mb); [exact (jrun_up _ _ Lb _ c0 R)|exact (proj2 O0 c0)|]. exact (C _ _ _ _ _ _ M El I).
  - destruct O as [_ Ob]. specialize (Ob c). rewrite ups_app in Ob. cbn in Ob. rewrite Nat.eqb_refl in Ob. apply JR_up; [exact IH| |].
    + rewrite move_ups. change [vb e] with (map vb [e]). rewrite <- map_app. exact (mv_run _ _ _ _ _ Mb _ S Ob).
    + intros n i M E. destruct (mk _ _ _ _ _ Mb n) as [j|] eqn:Ek; [|discriminate E]. apply (mv_ik _ _ _ _ _ Mb) in Ek as [-> Gj]. rewrite move_ups in M. apply (new_asked_move _ _ _ Gj S Ob) in M. destruct (o j) as [[|i0]|] eqn:Eo; try discriminate E. injection E as <-.
      rewrite move_dn. pose proof (C _ _ M Eo) as Ai. apply (mv_asked _ _ _ _ _ Ma); [exact (jrun_dn _ _ La _ R)|exact (proj1 O0)| |exact Ai]. apply (mv_dom _ _ _ _ _ Ma _ _ (jrun_dn _ _ La _ R) (proj1 O0)). now left.
Qed.
Theorem move_goods t : JRun a b t -> Ok_all t -> Goods a b t -> Goods a' b' (move t).
Proof.
  intros R [Oa Ob] [Ga Gb]. split; [rewrite move_dn; exact (mv_good _ _ _ _ _ Ma _ (jrun_dn _ _ La _ R) Oa Ga)|intros c; rewrite move_ups; exact (mv_good _ _ _ _ _ Mb _ (jrun_up _ _ Lb _ c R) (Ob c) (Gb c))].
Qed.
Lemma move_split t u1 y u2 : move t = u1 ++ y :: u2 -> exists t1 x t2, t = t1 ++ x :: t2 /\ u1 = move t1 /\ y = move1 x.
Proof.
  revert u1. unfold move. induction t as [|x t IH]; intros u1 E; [destruct u1; discriminate E|]. destruct u1 as [|z u1]; cbn in E; injection E as <- E; [exists [], x, t; auto|]. destruct (IH _ E) as (t1 & x1 & t2 & -> & -> & ->). exists (x :: t1), x1, t2. auto.
Qed.

Section Of.
Variable t : list (jev a b).
Hypothesis R : JRun a b t.
Hypothesis O : Ok_all t.
Lemma at_dn t1 e ds t2 : t = t1 ++ JDn a b e ds :: t2 -> JRun a b t1 /\ Ok_all t1 /\ g_run a (dn a b t1 ++ [e]) /\ OkA (dn a b t1 ++ [e]).
Proof.
  intros E. rewrite E in R, O. split; [exact (jrun_front _ _ _ _ R)|]. split; [exact (ok_front _ _ O)|]. change (JDn a b e ds :: t2) with ([JDn a b e ds] ++ t2) in *. rewrite app_assoc in *. pose proof (jrun_dn _ _ La _ (jrun_front _ _ _ _ R)) as Q. pose proof (proj1 (ok_front _ _ O)) as Q'. rewrite dn_app in Q, Q'. auto.
Qed.
Lemma at_up t1 c e o t2 : t = t1 ++ JUp a b c e o :: t2 -> g_run b (ups a b c t1 ++ [e]) /\ OkB (ups a b c t1 ++ [e]).
Proof.
  intros E. rewrite E in R, O. change (JUp a b c e o :: t2) with ([JUp a b c e o] ++ t2) in *. rewrite app_assoc in *. pose proof (jrun_up _ _ Lb _ c (jrun_front _ _ _ _ R)) as Q. pose proof (proj2 (ok_front _ _ O) c) as Q'. rewrite ups_app in Q, Q'. cbn in Q, Q'. rewrite Nat.eqb_refl in Q, Q'. auto.
Qed.
Theorem move_drew x p c y p' : drew_ a' b' (move t) (xa x) p c (xb y) p' <-> drew_ a b t x p c y p'.
Proof.
  split.
  - intros (l & (u1 & e' & ds' & u2 & E & M & El) & I). apply move_split in E as (t1 & z & t2 & E & -> & Ez). destruct z as [e ds|]; [|discriminate Ez]. injection Ez as -> ->. destruct (at_dn _ _ _ _ E) as (_ & _ & R1 & O1). rewrite move_dn in M. apply (new_made_move _ _ _ _ R1 O1) in M.
    rewrite (mv_bx _ _ _ _ _ Ma) in El. destruct (ds x p) as [l0|] eqn:E0; [|discriminate El]. injection El as ->. exists l0. split; [exists t1, e, ds, t2; auto|exact (in_move_back _ _ _ _ I)].
  - intros (l & (t1 & e & ds & t2 & E & M & El) & I). destruct (at_dn _ _ _ _ E) as (_ & _ & R1 & O1). exists (map move_w l). split.
    + exists (move t1), (va e), (fun x p => option_map (map move_w) (ds (mb _ _ _ _ _ Ma x) p)), (move t2). split; [rewrite E, move_app; reflexivity|]. split; [rewrite move_dn; now apply (new_made_move _ _ _ _ R1 O1)|]. now rewrite (mv_bx _ _ _ _ _ Ma), <- El.
    + apply in_map_iff. now exists (c, (y, p')).
Qed.
Theorem move_sent c j o : mg _ _ _ _ _ Mb j -> snt_ a' b' (move t) c (ib j) o <-> exists o0, o = move_o o0 /\ snt_ a b t c j o0.
Proof.
  intros Gj. split.
  - intros (u1 & e' & r & u2 & E & M & Eo). apply move_split in E as (t1 & z & t2 & E & -> & Ez). destruct z as [|c0 e r0]; [discriminate Ez|]. injection Ez as <- -> ->. destruct (at_up _ _ _ _ _ E) as (R1 & O1). rewrite move_ups in M. apply (new_asked_move _ _ _ Gj R1 O1) in M.
    rewrite (mv_ki _ _ _ _ _ Mb _ Gj) in Eo. destruct (r0 j) as [o0|] eqn:E0; [|discriminate Eo]. injection Eo as ->. exists o0. split; [reflexivity|]. exists t1, e, r0, t2. auto.
  - intros (o0 & -> & t1 & e & r0 & t2 & E & M & Eo). destruct (at_up _ _ _ _ _ E) as (R1 & O1). exists (move t1), (vb e), (fun n => match mk _ _ _ _ _ Mb n with Some j => option_map move_o (r0 j) | None => None end), (move t2). split; [rewrite E, move_app; reflexivity|].
    split; [rewrite move_ups; now apply (new_asked_move _ _ _ Gj R1 O1)|]. now rewrite (mv_ki _ _ _ _ _ Mb _ Gj), <- Eo.
Qed.
Definition Seen_o (o : Origin nat) : Prop := match o with ProxyOwn => True | ClientRequest i => mg _ _ _ _ _ Ma i end.
Lemma move_o_inj o o' : Seen_o o -> Seen_o o' -> move_o o = move_o o' -> o = o'.
Proof. destruct o, o'; cbn; try discriminate; [auto|]. intros Gi Gj E. injection E as E. now rewrite (mv_inj Ma _ _ Gi Gj E). Qed.
Lemma sent_seen c j o : snt_ a b t c j o -> Seen_o o.
Proof. intros S. destruct o as [|i]; [exact I|]. apply (mv_dom _ _ _ _ _ Ma _ _ (jrun_dn _ _ La _ R) (proj1 O)). left. destruct (sent_asked _ _ Lb _ _ _ _ R S) as (q & A). exact (sent_for_asked _ _ La _ _ _ _ _ R A S). Qed.
(** Not settled by the numbers: which octet, from where, and for whom. *)
Lemma misdrawn_ask {L X L' X'} (d : side L X) (u : nat -> side L' X') snt drew : Misdrawn d u snt drew <-> exists x p i c y p', For_ask d x p i /\ drew x p c y p' /\ (s_none (u c) y p' \/ exists j o, For_ask (u c) y p' j /\ snt c j o /\ o <> ClientRequest i).
Proof.
  split.
  - intros (x & p & q & i & c & y & p' & F & A & Dr & H). exists x, p, i, c, y, p'. split; [now exists q|]. split; [exact Dr|]. destruct H as [Z|(q' & j & o & F' & A' & S & N)]; [now left|right; exists j, o; split; [now exists q'|auto]].
  - intros (x & p & i & c & y & p' & (q & F & A) & Dr & H). exists x, p, q, i, c, y, p'. repeat (split; [assumption|]). destruct H as [Z|(j & o & (q' & F' & A') & S & N)]; [now left|right; exists q', j, o; auto].
Qed.
Lemma move_mis : FL_mis0 a' b' sa' sb' (move t) <-> FL_mis0 a b sa sb t.
Proof.
  pose proof (jrun_dn _ _ La _ R) as Rd. pose proof (fun c => jrun_up _ _ Lb _ c R) as Ru. unfold FL_mis0. rewrite !misdrawn_ask. split.
  - intros (x' & p & n & c & y' & p' & F & Dr & H). rewrite <- (mv_xb _ _ _ _ _ Ma x') in F, Dr. rewrite <- (mv_xb _ _ _ _ _ Mb y') in Dr, H. rewrite move_dn in F. rewrite move_ups in H. apply (mv_for _ _ _ _ _ Ma _ _ _ _ Rd (proj1 O)) in F as (i & -> & F). apply move_drew in Dr.
    eexists _, p, i, c, _, p'. split; [exact F|]. split; [exact Dr|]. destruct H as [Z|(m & o & F' & S & N)]; [left; now apply (mv_none _ _ _ _ _ Mb _ _ _ (Ru c) (proj2 O c))|right].
    apply (mv_for _ _ _ _ _ Mb _ _ _ _ (Ru c) (proj2 O c)) in F' as (j & -> & F'). apply (move_sent _ _ _ (mv_for_dom Mb _ _ _ _ (Ru c) (proj2 O c) F')) in S as (o0 & -> & S). exists j, o0. split; [exact F'|]. split; [exact S|]. intros ->. now apply N.
  - intros (x & p & i & c & y & p' & F & Dr & H). exists (xa x), p, (ia i), c, (xb y), p'. rewrite move_dn, move_ups. split; [apply (mv_for _ _ _ _ _ Ma _ _ _ _ Rd (proj1 O)); eauto|]. split; [now apply move_drew|]. destruct H as [Z|(j & o & F' & S & N)]; [left; now apply (mv_none _ _ _ _ _ Mb _ _ _ (Ru c) (proj2 O c))|right].
    exists (ib j), (move_o o). split; [apply (mv_for _ _ _ _ _ Mb _ _ _ _ (Ru c) (proj2 O c)); eauto|]. split; [apply (move_sent _ _ _ (mv_for_dom Mb _ _ _ _ (Ru c) (proj2 O c) F')); eauto|]. intros E. change (ClientRequest (ia i)) with (move_o (ClientRequest i)) in E. apply move_o_inj in E; [exact (N E)|exact (sent_seen _ _ _ S)|exact (mv_for_dom Ma _ _ _ _ Rd (proj1 O) F)].
Qed.
(** What is on record stays so, if every request upstream is one of those
    that came along. *)
Theorem move_record : (forall c n, Is_asked (g_side b' (map vb (ups a b c t))) n -> exists j, mg _ _ _ _ _ Mb j /\ n = ib j) -> (On_record a' b' (move t) <-> On_record a b t).
Proof.
  intros All. split; intros [A B]; split.
  - intros x p (t1 & e & ds & t2 & E & M & El). destruct (at_dn _ _ _ _ E) as (_ & _ & R1 & O1). apply (A (xa x) p). exists (move t1), (va e), (fun x p => option_map (map move_w) (ds (mb _ _ _ _ _ Ma x) p)), (move t2).
    split; [rewrite E, move_app; reflexivity|]. split; [rewrite move_dn; now apply (new_made_move _ _ _ _ R1 O1)|]. now rewrite (mv_bx _ _ _ _ _ Ma), <- El.
  - intros c j (t1 & e & r0 & t2 & E & M & Eo). destruct (at_up _ _ _ _ _ E) as (R1 & O1). pose proof (new_asked_dom _ _ _ R1 O1 M) as Gj. apply (B c (ib j)). exists (move t1), (vb e), (fun n => match mk _ _ _ _ _ Mb n with Some j => option_map move_o (r0 j) | None => None end), (move t2).
    split; [rewrite E, move_app; reflexivity|]. split; [rewrite move_ups; now apply (new_asked_move _ _ _ Gj R1 O1)|]. now rewrite (mv_ki _ _ _ _ _ Mb _ Gj), <- Eo.
  - intros x' p (u1 & e' & ds' & u2 & E & M & El). apply move_split in E as (t1 & z & t2 & E & -> & Ez). destruct z as [e ds|]; [|discriminate Ez]. injection Ez as -> ->. destruct (at_dn _ _ _ _ E) as (_ & _ & R1 & O1). rewrite move_dn in M. rewrite <- (mv_xb _ _ _ _ _ Ma x') in M. apply (new_made_move _ _ _ _ R1 O1) in M.
    apply (A (mb _ _ _ _ _ Ma x') p). exists t1, e, ds, t2. split; [exact E|]. split; [exact M|]. destruct (ds (mb _ _ _ _ _ Ma x') p); [discriminate El|reflexivity].
  - intros c n (u1 & e' & r & u2 & E & M & Eo). apply move_split in E as (t1 & z & t2 & E & -> & Ez). destruct z as [|c0 e r0]; [discriminate Ez|]. injection Ez as <- -> ->. destruct (at_up _ _ _ _ _ E) as (R1 & O1). rewrite move_ups in M.
    assert (X : exists j, mg _ _ _ _ _ Mb j /\ n = ib j).
    { apply (All c). destruct M as [[q M] _]. exists q. rewrite E. change (JUp a b c e r0 :: t2) with ([JUp a b c e r0] ++ t2). rewrite app_assoc, ups_app, map_app. rewrite ups_app. cbn [ups flat_map app]. rewrite Nat.eqb_refl. rewrite map_app. cbn [map app].
      refine (gr_asked _ _ (g_grows _ Lb' _ _ _) _ _ M). change [vb e] with (map vb [e]). rewrite <- !map_app. apply (mv_run _ _ _ _ _ Mb).
      - pose proof (jrun_up _ _ Lb _ c R) as Q. rewrite E in Q. change (JUp a b c e r0 :: t2) with ([JUp a b c e r0] ++ t2) in Q. rewrite app_assoc, !ups_app in Q. cbn [ups flat_map app] in Q. rewrite Nat.eqb_refl in Q. exact Q.
      - pose proof (proj2 O c) as Q. rewrite E in Q. change (JUp a b c e r0 :: t2) with ([JUp a b c e r0] ++ t2) in Q. rewrite app_assoc, !ups_app in Q. cbn [ups flat_map app] in Q. rewrite Nat.eqb_refl in Q. exact Q. }
    destruct X as (j & Gj & ->). apply (new_asked_move _ _ _ Gj R1 O1) in M. apply (B c j). exists t1, e, r0, t2. split; [exact E|]. split; [exact M|]. rewrite (mv_ki _ _ _ _ _ Mb _ Gj) in Eo. destruct (r0 j); [discriminate Eo|reflexivity].
Qed.
Hypothesis G : Goods a b t.
(** An octet is for some request. *)
Lemma some_ask {g s} (Lg : Lawful (with_side g s)) w x p : g_run g w -> g_good g w -> ((exists q, s_for (s w) x p q) <-> exists i, For_ask (s w) x p i).
Proof. intros Rw Gw. split; [intros (q & F); destruct (f_req _ (g_fair _ Lg w Rw Gw) _ _ _ F) as (i & A & _); exists i, q; auto|intros (i & q & F & _); eauto]. Qed.
Lemma early_ask {g h sg sh} e l ds u c j : Early_at g h sg sh l e ds u c j <-> exists x p l0 y p', New_made g l e x p /\ (exists q, s_for (sg (l ++ [e])) x p q) /\ ds x p = Some l0 /\ In (c, (y, p')) l0 /\ For_ask (sh u) y p' j /\ ~ Is_asked (g_side h u) j.
Proof. split; [intros (x & p & l0 & y & p' & q' & M & F & El & I & F' & A & N); exists x, p, l0, y, p'; repeat (split; [assumption|]); split; [now exists q'|exact N]|intros (x & p & l0 & y & p' & M & F & El & I & (q' & F' & A) & N); exists x, p, l0, y, p', q'; auto 9]. Qed.
Lemma move_early c : (exists n, Early a' b' sa' sb' (move t) c n) <-> exists j, Early a b sa sb t c j.
Proof.
  split.
  - intros (n & u1 & e' & ds' & u2 & E & H). apply move_split in E as (t1 & z & t2 & E & -> & Ez). destruct z as [e ds|]; [|discriminate Ez]. injection Ez as -> ->. destruct (at_dn _ _ _ _ E) as (Rj & Oj & R1 & O1). pose proof (jrun_up _ _ Lb _ c Rj) as Ru.
    assert (G1 : g_good a (dn a b t1 ++ [e])) by (pose proof (proj1 G) as Q; rewrite E in Q; change (JDn a b e ds :: t2) with ([JDn a b e ds] ++ t2) in Q; rewrite app_assoc, dn_app in Q; apply (g_good_front _ La) in Q; rewrite dn_app in Q; exact Q).
    apply early_ask in H as (x' & p & l0 & y' & p' & M & F & El & I & F' & N). rewrite move_dn, move_ups in *. rewrite <- (mv_xb _ _ _ _ _ Ma x') in M, F. rewrite <- (mv_xb _ _ _ _ _ Mb y') in I, F'. apply (new_made_move _ _ _ _ R1 O1) in M.
    change [va e] with (map va [e]) in F. rewrite <- map_app in F. apply (some_ask La2' _ _ _ (mv_run _ _ _ _ _ Ma _ R1 O1) (mv_good _ _ _ _ _ Ma _ R1 O1 G1)) in F as (i & F). apply (mv_for _ _ _ _ _ Ma _ _ _ _ R1 O1) in F as (i0 & _ & F).
    destruct (ds (mb _ _ _ _ _ Ma x') p) as [l1|] eqn:E1; [|discriminate El]. injection El as <-. apply in_move_back in I. apply (mv_for _ _ _ _ _ Mb _ _ _ _ Ru (proj2 Oj c)) in F' as (j & -> & F'). exists j, t1, e, ds, t2. split; [exact E|]. apply early_ask.
    eexists _, p, l1, _, p'. split; [exact M|]. split; [apply (some_ask La2 _ _ _ R1 G1); eauto|]. split; [exact E1|]. split; [exact I|]. split; [exact F'|]. intros A. apply N. now apply (mv_asked _ _ _ _ _ Mb _ _ Ru (proj2 Oj c) (mv_for_dom Mb _ _ _ _ Ru (proj2 Oj c) F')).
  - intros (j & t1 & e & ds & t2 & E & H). destruct (at_dn _ _ _ _ E) as (Rj & Oj & R1 & O1). pose proof (jrun_up _ _ Lb _ c Rj) as Ru.
    assert (G1 : g_good a (dn a b t1 ++ [e])) by (pose proof (proj1 G) as Q; rewrite E in Q; change (JDn a b e ds :: t2) with ([JDn a b e ds] ++ t2) in Q; rewrite app_assoc, dn_app in Q; apply (g_good_front _ La) in Q; rewrite dn_app in Q; exact Q).
    apply early_ask in H as (x & p & l0 & y & p' & M & F & El & I & F' & N). exists (ib j), (move t1), (va e), (fun x p => option_map (map move_w) (ds (mb _ _ _ _ _ Ma x) p)), (move t2). split; [rewrite E, move_app; reflexivity|]. apply early_ask. rewrite move_dn, move_ups.
    exists (xa x), p, (map move_w l0), (xb y), p'. split; [now apply (new_made_move _ _ _ _ R1 O1)|]. split.
    { change [va e] with (map va [e]). rewrite <- map_app. apply (some_ask La2 _ _ _ R1 G1) in F as (i & F). assert (Q : For_ask (sa' (map va (dn a b t1 ++ [e]))) (xa x) p (ia i)) by (apply (mv_for _ _ _ _ _ Ma _ _ _ _ R1 O1); eauto). destruct Q as (q & Q & _). eauto. }
    split; [now rewrite (mv_bx _ _ _ _ _ Ma), El|]. split; [apply in_map_iff; now exists (c, (y, p'))|]. split; [apply (mv_for _ _ _ _ _ Mb _ _ _ _ Ru (proj2 Oj c)); eauto|]. intros A. apply N. now apply (mv_asked _ _ _ _ _ Mb _ _ Ru (proj2 Oj c) (mv_for_dom Mb _ _ _ _ Ru (proj2 Oj c) F')) in A.
Qed.
Theorem move_viol : FL_desync a' b' sa' sb' (move t) <-> FL_desync a b sa sb t.
Proof.
  pose proof (jrun_dn _ _ La _ R) as Rd. pose proof (fun c => jrun_up _ _ Lb _ c R) as Ru.
  rewrite (finalg_is _ _ _ _ La' Lb' La2' Lb2' Wa' _ (move_run _ R O) (move_goods _ R O G)), (finalg_is _ _ _ _ La Lb La2 Lb2 Wa _ R G), move_mis.
  assert (E1 : Desync_on (sa' (dn a' b' (move t))) <-> Desync_on (sa (dn a b t))) by (rewrite move_dn; exact (mv_viol _ _ _ _ _ Ma _ Rd (proj1 O) (proj1 G))).
  assert (E2 : (exists c, Desync_on (sb' (ups a' b' c (move t)))) <-> exists c, Desync_on (sb (ups a b c t))) by (split; intros (c & H); exists c; rewrite move_ups in *; apply (mv_viol _ _ _ _ _ Mb _ (Ru c) (proj2 O c) (proj2 G c)); exact H).
  assert (E3 : (exists c n, Early a' b' sa' sb' (move t) c n) <-> exists c j, Early a b sa sb t c j) by (split; intros (c & H); exists c; now apply move_early).
  rewrite E1, E2, E3. reflexivity.
Qed.
End Of.
End Relay.

(** ** And back *)
(** Where an execution of the second kind is the image of one of the first,
    it goes back. *)
Section Back.
Variables (g g' : engine) (s : list (g_ev g) -> side (g_L g) (g_X g)) (s' : list (g_ev g') -> side (g_L g') (g_X g')) (Ok : list (g_ev g) -> Prop) (Ok' : list (g_ev g') -> Prop).
Variable M : Moves g g' s s' Ok.
Hypothesis Lg : Lawful g.
Variable bk : g_ev g' -> g_ev g.
Hypothesis Bf : forall t t', Ok' (t ++ t') -> Ok' t.
Hypothesis Bi : forall t, g_run g' t -> Ok' t -> g_run g (map bk t) /\ Ok (map bk t) /\ map (mv _ _ _ _ _ M) (map bk t) = t.
Hypothesis Bg : forall t, g_run g' t -> Ok' t -> g_good g' t -> g_good g (map bk t).
Hypothesis Bc : forall t x p, g_run g' t -> Ok' t -> g_came g' t x p -> g_came g (map bk t) (mb _ _ _ _ _ M x) p.
Hypothesis Bd : forall t n, g_run g' t -> Ok' t -> Is_asked (g_side g' t) n \/ Is_asked (s' t) n -> exists j, mg _ _ _ _ _ M j /\ n = mi _ _ _ _ _ M j.
Local Abbreviation fw := (mv _ _ _ _ _ M).
Local Abbreviation fx := (mx _ _ _ _ _ M).
Local Abbreviation bx := (mb _ _ _ _ _ M).
Local Abbreviation fi := (mi _ _ _ _ _ M).
Definition bi (n : nat) : nat := match mk _ _ _ _ _ M n with Some j => j | None => 0 end.
Definition bk_id (j : nat) : option nat := match mk _ _ _ _ _ M (fi j) with Some j' => if j' =? j then Some (fi j) else None | None => None end.
Definition Came_along (n : nat) : Prop := exists j, mg _ _ _ _ _ M j /\ n = fi j.
Lemma bi_of j : mg _ _ _ _ _ M j -> bi (fi j) = j.
Proof. intros Gj. unfold bi. now rewrite (mv_ki _ _ _ _ _ M _ Gj). Qed.
Theorem moves_back : Moves g' g s' s Ok'.
Proof.
  refine (Build_Moves g' g s' s Ok' bk bx fx bi bk_id Came_along (mv_xb _ _ _ _ _ M) (mv_bx _ _ _ _ _ M) _ _ _ Bf _ _ _ _ Bc _ _ _).
  - intros n (j & Gj & ->). rewrite (bi_of _ Gj). unfold bk_id. now rewrite (mv_ki _ _ _ _ _ M _ Gj), Nat.eqb_refl.
  - intros j n H. unfold bk_id in H. destruct (mk _ _ _ _ _ M (fi j)) as [j'|] eqn:E; [|discriminate H]. destruct (j' =? j) eqn:Ej; [|discriminate H]. apply Nat.eqb_eq in Ej as ->. injection H as <-. destruct (mv_ik _ _ _ _ _ M _ _ E) as [_ Gj]. split; [symmetry; exact (bi_of _ Gj)|now exists j].
  - intros t n R O A. exact (Bd t n R O A).
  - intros t R O. exact (proj1 (Bi t R O)).
  - exact Bg.
  - intros t x p R O. destruct (Bi t R O) as (R0 & O0 & E). pose proof (mv_made _ _ _ _ _ M _ (bx x) p R0 O0) as Q. rewrite E, (mv_xb _ _ _ _ _ M) in Q. symmetry. exact Q.
  - intros t n R O (j & Gj & ->). destruct (Bi t R O) as (R0 & O0 & E). pose proof (mv_asked _ _ _ _ _ M _ j R0 O0 Gj) as Q. rewrite E in Q. rewrite (bi_of _ Gj). symmetry. exact Q.
  - intros t x p n R O. destruct (Bi t R O) as (R0 & O0 & E). pose proof (fun m => mv_for _ _ _ _ _ M _ (bx x) p m R0 O0) as Q. rewrite E, (mv_xb _ _ _ _ _ M) in Q. split.
    + intros F. exists (fi n). rewrite (bi_of _ (mv_for_dom M _ _ _ _ R0 O0 F)). split; [reflexivity|]. apply Q. now exists n.
    + intros (m & -> & F). apply Q in F as (j & -> & F). now rewrite (bi_of _ (mv_for_dom M _ _ _ _ R0 O0 F)).
  - intros t x p R O. destruct (Bi t R O) as (R0 & O0 & E). pose proof (mv_none _ _ _ _ _ M _ (bx x) p R0 O0) as Q. rewrite E, (mv_xb _ _ _ _ _ M) in Q. symmetry. exact Q.
  - intros t R O Gd. destruct (Bi t R O) as (R0 & O0 & E). pose proof (mv_viol _ _ _ _ _ M _ R0 O0 (Bg t R O Gd)) as Q. rewrite E in Q. symmetry. exact Q.
Defined.
End Back.
