(** * SD-2.1, many clients at once (file TRMany)

    [TRLink.JRun] has one connection to a client.  Here are any number of
    them, and all of them share the connections upstream.  Nothing in the
    core, in [TRDesync.Desync] or in [TRRelay.Fair] asks more of the number
    of a request than whether two are the same, so many connections are one
    more kind of connection ([many]): every line and every response carries
    the client it is with, and the request [i] of client [k] is [code k i].

    - [many_lawful]: it is a kind of connection as [TRLink] asks for.  So
      what is shown there of one client holds of many, by the same
      definitions: [many_exact], [many_stays], [many_source];
    - [many_is]: a desync is one on the connection of some client, or on
      some connection upstream, or an octet made for a request of a client
      that was taken from what was made for a request sent for something
      else: another request of that client, one of another client, or none;
    - [view]: the same execution as client [k] is concerned, in which what
      was sent for others counts as the intermediary's own.  It is an
      execution of [TRLink] ([view_run]), and there is a desync among all
      of them exactly where there is one in some client's view
      ([many_views]);
    - [alone_same]: where one client is all there is, the verdict is that of
      the execution of [TRLink] that it is, and [alone_all]: every one of
      those is had so. *)
From Stdlib Require Import List Bool Arith Lia Cantor.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Who asks *)
Definition code (k i : nat) : nat := to_nat (k, i).
Definition who (n : nat) : nat * nat := of_nat n.
Arguments code : simpl never.
Arguments who : simpl never.
Lemma who_code k i : who (code k i) = (k, i). Proof. apply cancel_of_to. Qed.
Lemma code_who n : code (fst (who n)) (snd (who n)) = n. Proof. unfold code, who. rewrite <- surjective_pairing. apply cancel_to_of. Qed.
Lemma code_one k i k' i' : code k i = code k' i' -> k = k' /\ i = i'.
Proof. intros H. apply (f_equal who) in H. rewrite !who_code in H. now injection H. Qed.

(** ** The connections of all clients, as one side *)
Section Sides.
Context {L X : Type}.
Variable s : nat -> side L X.
Definition on (k : nat) (q : L * nat) : (nat * L) * nat := ((k, fst q), snd q).
Definition tag_claim (k : nat) (c : @claim nat L) : @claim nat (nat * L) := Claim (option_map (code k) (c_who c)) (k, c_line c) (c_from c) (c_to c) (c_ext c) (c_last c).
Definition tag_deed (k : nat) (d : deed L) : deed (nat * L) := match d with
  | Put l a z e => Put (k, l) a z e | Got l a z v => Got (k, l) a z v | Then_ r m x => Then_ r (on k m) x | Asked q n => Asked (on k q) (code k n)
  | Made_at m q => Made_at (on k m) (on k q) | Made_unasked m => Made_unasked (on k m) | Used p n => Used (on k p) (code k n)
  | Passed m r q => Passed (on k m) (on k r) (on k q) | Behalf q' q => Behalf (on k q') (on k q) | Own_ask q => Own_ask (on k q) end.
Inductive all_facts : @fact nat (nat * L) -> Prop :=
| AF_says k c : s_facts (s k) (Says c) -> all_facts (Says (tag_claim k c))
| AF_exits k m b : s_facts (s k) (Exits m b) -> all_facts (Exits (on k m) b).
Inductive all_deeds : deed (nat * L) -> Prop := AD k d : s_deeds (s k) d -> all_deeds (tag_deed k d).
Definition sides : side (nat * L) (nat * X) := Side _ _ all_facts all_deeds
  (fun x p n => exists i, n = code (fst x) i /\ s_takes (s (fst x)) (snd x) p i)
  (fun x p q => exists q0, q = on (fst x) q0 /\ s_for (s (fst x)) (snd x) p q0)
  (fun x p => s_none (s (fst x)) (snd x) p)
  (fun l p n => exists i, n = code (fst l) i /\ s_took (s (fst l)) (snd l) p i)
  (fun l p => s_unsent (s (fst l)) (snd l) p).
Lemma on_one k q k' q' : on k q = on k' q' -> k = k' /\ q = q'.
Proof. destruct q, q'. unfold on. cbn. intros [= -> -> ->]. auto. Qed.
Lemma tag_at k c : c_at (tag_claim k c) = on k (c_at c). Proof. reflexivity. Qed.

Lemma d_asked q n : all_deeds (Asked q n) <-> exists k q0 i, q = on k q0 /\ n = code k i /\ s_deeds (s k) (Asked q0 i).
Proof. split; [intros H; inversion H as [k d D E]; destruct d; try discriminate E; injection E as <- <-; eauto 6|intros (k & q0 & i & -> & -> & D); exact (AD k _ D)]. Qed.
Lemma d_asked_on k q n : all_deeds (Asked (on k q) n) <-> exists i, n = code k i /\ s_deeds (s k) (Asked q i).
Proof. rewrite d_asked. split; [intros (k' & q0 & i & E & -> & D); apply on_one in E as [<- <-]; eauto|intros (i & -> & D); eauto 6]. Qed.
Lemma asked_all n : Is_asked sides n <-> Is_asked (s (fst (who n))) (snd (who n)).
Proof.
  split.
  - intros (q & H). apply d_asked in H as (k & q0 & i & _ & -> & D). rewrite who_code. now exists q0.
  - intros (q & D). exists (on (fst (who n)) q). apply d_asked_on. exists (snd (who n)). split; [now rewrite code_who|exact D].
Qed.
Lemma made_all x p : Is_made sides x p <-> Is_made (s (fst x)) (snd x) p.
Proof. split; (intros [(q & H)|H]; [left|right; exact H]); [destruct H as (q0 & _ & H); eauto|exists (on (fst x) q); exists q; auto]. Qed.
Lemma loose_all : Loose_on sides <-> exists k, Loose_on (s k).
Proof. split; [intros ([k l] & p & n & (i & _ & T) & U); exists k, l, p, i; auto|intros (k & l & p & i & T & U); exists (k, l), p, (code k i); split; [now exists i|exact U]]. Qed.

Section Fine.
Hypothesis F : forall k, Fair (s k).
Lemma core_all : Core all_facts <-> forall k, Core (s_facts (s k)).
Proof.
  split.
  - intros C k. constructor.
    + intros c d A B [M1 M2]. destruct (k_line _ C _ _ (AF_says k _ A) (AF_says k _ B)) as (W & Y); [split; [cbn; now rewrite M1|exact M2]|]. split; [|exact Y].
      intros x y Ex Ey. cbn in W. rewrite Ex, Ey in W. exact (proj2 (code_one _ _ _ _ (W _ _ eq_refl eq_refl))).
    + intros m q c d x y A. destruct (f_in _ (F k) _ A).
    + intros m q r A. destruct (f_in _ (F k) _ A).
    + intros m c A. destruct (f_in _ (F k) _ A).
    + intros m b b' A B. exact (k_out _ C _ _ _ (AF_exits k _ _ A) (AF_exits k _ _ B)).
  - intros C. constructor; try (intros; match goal with H : all_facts _ |- _ => solve [inversion H] end).
    + intros c d A B [M1 M2]. inversion A as [k c0 A0 Ea|]; inversion B as [k' d0 B0 Eb|]; subst. cbn in M1. injection M1 as <- M1. destruct (k_line _ (C k) _ _ A0 B0) as (W & Y); [split; [exact M1|exact M2]|]. split; [|exact Y].
      intros x y Ex Ey. cbn in Ex, Ey. destruct (c_who c0) as [u|], (c_who d0) as [v|]; try discriminate. injection Ex as <-. injection Ey as <-. now rewrite (W _ _ eq_refl eq_refl).
    + intros m b b' A B. inversion A as [|k m0 b0 A0 Ea]; inversion B as [|k' m1 b1 B0 Eb]; subst. apply on_one in Eb as [<- <-]. exact (k_out _ (C k') _ _ _ A0 B0).
Qed.
Lemma desync_all : Desync all_deeds <-> exists k, Desync (s_deeds (s k)).
Proof.
  split.
  - assert (Inv : forall d, all_deeds d -> exists k d0, d = tag_deed k d0 /\ s_deeds (s k) d0 /\ plain d0) by (intros d H; inversion H as [k d0 D E]; exists k, d0; split; [reflexivity|]; split; [exact D|exact (f_plain _ (F k) _ D)]).
    Local Ltac open_ Inv H := let k := fresh "k" in let d := fresh "d" in let E := fresh "E" in let P := fresh "P" in let N := fresh "N" in
      apply Inv in H as (k & d & E & P & N); destruct d; try discriminate E; try (destruct N); injection E; clear E; intros; subst.
    intros [D|[D|[D|D]]].
    + destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; open_ Inv P; open_ Inv G; try match goal with E : (_, _) = (_, _) |- _ => injection E; intros; subst end;
        match goal with P : s_deeds (s ?k) _ |- _ => exists k end; left; [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; eauto.
    + destruct D as (l & a & z & e & p & q & n & n' & _ & _ & C & _). open_ Inv C.
    + destruct D as [m q n n' A _ _ _|l a z e p n _ _ A _|m r q q' q0 A|m r q q' A|m r q A]; open_ Inv A.
    + destruct D as (m & x & y & A & B & N). apply Inv in A as (k & d & E & P & _). apply Inv in B as (k' & d' & E' & P' & _). destruct d as [| |r0 m0 x0| | | | | | |]; try discriminate E. destruct d' as [| |r1 m1 x1| | | | | | |]; try discriminate E'. cbn [tag_deed] in E, E'.
      assert (Q : r0 = false /\ m = on k m0 /\ x = x0) by (inversion E; auto). assert (Q' : r1 = true /\ m = on k' m1 /\ y = x1) by (inversion E'; auto). destruct Q as (-> & -> & ->), Q' as (-> & Em & ->). apply on_one in Em as [<- <-]. exists k. right. right. right. exists m0, x0, x1. auto.
  - intros (k & D). assert (H : forall d, s_deeds (s k) d -> all_deeds (tag_deed k d)) by (intros d; apply AD). destruct D as [D|[D|[D|D]]].
    + left. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply H in P, G; [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; eauto.
    + destruct D as (l & a & z & e & p & q & n & n' & _ & _ & C & _). destruct (f_plain _ (F k) _ C).
    + destruct D as [m q n n' A _ _ _|l a z e p n _ _ A _|m r q q' q0 A|m r q q' A|m r q A]; destruct (f_plain _ (F k) _ A).
    + right. right. right. destruct D as (m & x & y & A & B & N). apply H in A, B. exists (on k m), x, y. auto.
Qed.
Lemma stray_all : Stray_on sides <-> exists k, Stray_on (s k).
Proof.
  split.
  - intros ([k x] & p & n & (i & -> & T) & H). exists k, x, p, i. split; [exact T|]. destruct H as [N|(q & j & (q0 & -> & Fq) & A & Ne)]; [now left|right]. cbn in *. apply d_asked_on in A as (j0 & -> & A). exists q0, j0. repeat split; auto; now intros ->.
  - intros (k & x & p & i & T & H). exists (k, x), p, (code k i). split; [now exists i|]. destruct H as [N|(q & j & Fq & A & Ne)]; [now left|right]. exists (on k q), (code k j). split; [now exists q|]. split; [apply d_asked_on; eauto|]. intros [_ E]%code_one. exact (Ne E).
Qed.
Theorem sides_fair : Fair sides.
Proof.
  constructor; cbn [sides s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f H. now inversion H.
  - intros d H. inversion H as [k d0 D E]. pose proof (f_plain _ (F k) _ D) as P. now destruct d0.
  - rewrite core_all, desync_all. split; [intros C (k & D); exact (proj1 (f_exact _ (F k)) (C k) D)|intros N k; apply (f_exact _ (F k)); eauto].
  - intros [k x] p q (q0 & -> & H). cbn in *. destruct (f_req _ (F k) _ _ _ H) as (j & A & One & (c & Pc & At & Su & Wh) & All). exists (code k j). split; [apply d_asked_on; eauto|]. split; [intros n (i & -> & Ai)%d_asked_on; now rewrite (One _ Ai)|]. split.
    + exists (tag_claim k c). split; [now constructor|]. rewrite tag_at, At. split; [reflexivity|]. split; [exact Su|]. cbn. now rewrite Wh.
    + intros c' n Hc Ec Wc. inversion Hc as [k' c1 P1 E1|]; subst. rewrite tag_at in Ec. apply on_one in Ec as [-> Ec]. cbn in Wc. destruct (c_who c1) as [u|] eqn:U; [|discriminate]. injection Wc as <-. now rewrite (All _ _ P1 Ec U).
  - intros [k l] p n n' (i & -> & A) (j & -> & B). cbn in *. now rewrite (f_one _ (F k) _ _ _ _ A B).
  - intros N [k x] p n n' (i & -> & A) (j & -> & B). cbn in *. destruct (f_once _ (F k) (fun Z => N (proj2 loose_all (ex_intro _ k Z))) _ _ _ _ A B) as [->|[D|S]]; [now left|right; left; apply desync_all; eauto|right; right; apply stray_all; eauto].
  - intros N [k x] p n (i & -> & A). cbn in *. destruct (f_cause _ (F k) (fun Z => N (proj2 loose_all (ex_intro _ k Z))) _ _ _ A) as [(q & H)|H]; [left; exists (on k q), q; auto|now right].
  - intros [k x] p q q' (a & -> & A) (b & -> & B). cbn in *. now rewrite (f_for _ (F k) _ _ _ _ A B).
  - intros [k x] p q (a & -> & A). exact (f_not _ (F k) _ _ _ A).
  - intros q q' j (k & a & i & -> & -> & A)%d_asked (k' & b & i' & -> & E & B)%d_asked. apply code_one in E as [<- <-]. now rewrite (f_place _ (F k) _ _ _ A B).
  - intros q i j (k & a & u & -> & -> & A)%d_asked (v & -> & B)%d_asked_on. now rewrite (f_owner _ (F k) _ _ _ A B).
  - intros q j c (k & a & i & -> & -> & A)%d_asked Hc Ec Su. inversion Hc as [k' c1 P1 E1|]; subst. rewrite tag_at in Ec. apply on_one in Ec as [-> Ec]. exact (f_last _ (F k) _ _ _ A P1 Ec Su).
Qed.
Lemma on_all : Desync_on sides <-> exists k, Desync_on (s k).
Proof.
  rewrite (side_desync _ sides_fair). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ sides_fair)). fold (Stray_on sides). cbn [sides s_deeds]. rewrite desync_all, stray_all, loose_all. split.
  - intros [[(k & D)|(k & D)]|(k & D)]; exists k; apply (side_desync _ (F k)); unfold Acts_of; rewrite (acts_desync _ _ _ _ (f_plain _ (F k))); auto.
  - intros (k & D). apply (side_desync _ (F k)) in D. unfold Acts_of in D. rewrite (acts_desync _ _ _ _ (f_plain _ (F k))) in D. destruct D as [[D|D]|D]; eauto.
Qed.
End Fine.
End Sides.
Lemma sides_grow {L X} (s s' : nat -> side L X) : (forall k, Grows (s k) (s' k)) -> Grows (sides s) (sides s').
Proof.
  intros G. constructor; cbn [sides s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f H. inversion H; subst; constructor; now apply (gr_facts _ _ (G k)).
  - intros q j (k & a & i & -> & -> & A)%d_asked. apply d_asked. exists k, a, i. repeat split. now apply (gr_asked _ _ (G k)).
  - intros [k x] p n (i & -> & A). exists i. split; [reflexivity|]. now apply (gr_takes _ _ (G k)).
  - intros [k x] p n (i & -> & A). exists i. split; [reflexivity|]. now apply (gr_for _ _ (G k)).
  - intros [k x] p. apply (gr_none _ _ (G k)).
  - intros [k x] p n (i & -> & A). exists i. split; [reflexivity|]. now apply (gr_took _ _ (G k)).
  - intros [k x] p. apply (gr_unsent _ _ (G k)).
Qed.

(** ** What happens on each *)
Definition at_c {A} (k : nat) (t : list (nat * A)) : list A := flat_map (fun e => if fst e =? k then [snd e] else []) t.
Lemma at_app {A} k (t t' : list (nat * A)) : at_c k (t ++ t') = at_c k t ++ at_c k t'. Proof. apply flat_map_app. Qed.
Lemma at_one {A} k (e : A) : at_c k [(k, e)] = [e]. Proof. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma at_other {A} k k' (e : A) : k' <> k -> at_c k [(k', e)] = []. Proof. intros N. cbn. now destruct (Nat.eqb_spec k' k). Qed.
Lemma at_map {A} k k' (w : list A) : at_c k (map (pair k') w) = if k' =? k then w else [].
Proof. induction w as [|e w IH]; [now destruct (k' =? k)|]. unfold at_c in *. cbn. rewrite IH. now destruct (k' =? k). Qed.

Section Many.
Variable a : engine.
Hypothesis La : Lawful a.
(** The events that are read off a connection are only ever added to. *)
Definition Steady : Prop := forall t e, exists w, g_conn a (t ++ [e]) = g_conn a t ++ w.
Hypothesis St : Steady.
Definition next_ (t : list (g_ev a)) (e : g_ev a) : list (g_base a) := skipn (length (g_conn a t)) (g_conn a (t ++ [e])).
Lemma next_is t e : g_conn a (t ++ [e]) = g_conn a t ++ next_ t e.
Proof. unfold next_. destruct (St t e) as (w & ->). now rewrite skipn_app, skipn_all, Nat.sub_diag. Qed.
(** In the order in which they come, over all the connections. *)
Fixpoint conns (past t : list (nat * g_ev a)) : list (nat * g_base a) := match t with [] => [] | e :: r => map (pair (fst e)) (next_ (at_c (fst e) past) (snd e)) ++ conns (past ++ [e]) r end.
Lemma conns_app past t t' : conns past (t ++ t') = conns past t ++ conns (past ++ t) t'.
Proof. revert past. induction t as [|e t IH]; intros past; cbn; [now rewrite app_nil_r|]. now rewrite IH, <- !app_assoc. Qed.
Definition many : engine := Engine (nat * g_ev a) (nat * g_L a) (nat * g_X a) (fun t => forall k, g_run a (at_c k t)) (fun t => forall k, g_good a (at_c k t))
  (fun t => sides (fun k => g_side a (at_c k t))) (fun t x p => g_came a (at_c (fst x) t) (snd x) p) (nat * g_base a) (conns []) (fun m => forall k, g_base_run a (at_c k m)).
Lemma conns_at k t : at_c k (conns [] t) = g_conn a (at_c k t).
Proof.
  induction t as [|[k' e] t IH] using rev_ind; [symmetry; exact (g_nothing _ La)|]. rewrite conns_app, !at_app, IH. cbn [conns app fst snd]. rewrite app_nil_r, at_map. destruct (Nat.eqb_spec k' k) as [->|N].
  - rewrite at_one. symmetry. apply next_is.
  - now rewrite (at_other _ _ _ N), !app_nil_r.
Qed.
Lemma conns_more k t w v : g_conn a (at_c k t ++ w) = g_conn a (at_c k t) ++ v -> conns [] (t ++ map (pair k) w) = conns [] t ++ map (pair k) v.
Proof.
  revert v. induction w as [|e w IH] using rev_ind; intros v E; [cbn; rewrite !app_nil_r in *; rewrite <- (app_nil_r (g_conn a (at_c k t))) in E at 1; apply app_inv_head in E as <-; now rewrite app_nil_r|].
  assert (H : exists v0, g_conn a (at_c k t ++ w) = g_conn a (at_c k t) ++ v0).
  { clear - St. induction w as [|x w (v0 & E)] using rev_ind; [exists []; now rewrite !app_nil_r|]. destruct (St (at_c k t ++ w) x) as (u & U). exists (v0 ++ u). now rewrite app_assoc, U, E, app_assoc. }
  destruct H as (v0 & E0). rewrite app_assoc, next_is, E0, <- app_assoc in E. apply app_inv_head in E as <-. rewrite map_app, app_assoc, conns_app, (IH _ E0). cbn [app map conns fst snd]. rewrite at_app, at_map, Nat.eqb_refl, app_nil_r, map_app, app_assoc. reflexivity.
Qed.
Lemma at_front {A} (t t' : list (nat * A)) (P : list A -> Prop) : (forall k, P (at_c k (t ++ t'))) -> forall k, P (at_c k t ++ at_c k t').
Proof. intros H k. rewrite <- at_app. apply H. Qed.
Theorem many_lawful : Lawful many.
Proof.
  assert (Gr : forall t t' : list (nat * g_ev a), g_run many (t ++ t') -> forall k, Grows (g_side a (at_c k t)) (g_side a (at_c k (t ++ t')))) by (intros t t' R k; rewrite at_app; apply (g_grows _ La), (at_front _ _ _ R)).
  constructor; cbn [many g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run].
  - intros k. exact (g_here _ La).
  - intros j H. apply asked_all in H. exact (g_none_yet _ La _ H).
  - intros x p H. apply made_all in H. exact (g_unmade_yet _ La _ _ H).
  - intros t t' R k. exact (g_front _ La _ _ (at_front _ _ _ R k)).
  - intros t t' R k. exact (g_good_front _ La _ _ (at_front _ _ _ R k)).
  - intros t R G. apply sides_fair. intros k. exact (g_fair _ La _ (R k) (G k)).
  - intros t t' R. apply sides_grow. exact (Gr _ _ R).
  - intros t j R. destruct (g_asked_dec _ La _ (snd (who j)) (R (fst (who j)))) as [H|H]; [left; now apply asked_all|right; intros X; apply H; now apply asked_all in X].
  - intros t x p R. destruct (g_made_dec _ La _ (snd x) p (R (fst x))) as [H|H]; [left; now apply made_all|right; intros X; apply H; now apply made_all in X].
  - intros t x p R G N C. apply made_all. apply (g_known _ La _ _ _ (R _) (G _)); [|exact C]. intros Z. apply N, loose_all. eauto.
  - intros t t' x p R C. rewrite at_app. exact (g_came_stays _ La _ _ _ _ (at_front _ _ _ R _) C).
  - intros t t' R G D. cbn [sides s_deeds] in *. pose proof (fun k => g_front _ La _ _ (at_front _ _ _ R k)) as R0. pose proof (fun k => g_good_front _ La _ _ (at_front _ _ _ G k)) as G0.
    apply (desync_all _ (fun k => g_fair _ La _ (R0 k) (G0 k))) in D as (k & D). apply (desync_all _ (fun k => g_fair _ La _ (R k) (G k))). exists k. rewrite at_app. exact (g_desync_stays _ La _ _ (at_front _ _ _ R k) (at_front _ _ _ G k) D).
  - intros t R k. rewrite conns_at. exact (g_based _ La _ (R k)).
  - reflexivity.
  - intros t [k e] R B. specialize (B k) as Bk. rewrite at_app, conns_at, at_one in Bk. destruct (g_follow _ La _ _ (R k) Bk) as (w & Rw & Ew). exists (map (pair k) w). split; [|exact (conns_more _ _ _ [e] Ew)].
    intros k'. rewrite at_app, at_map. destruct (Nat.eqb_spec k k') as [<-|N]; [exact Rw|rewrite app_nil_r; apply R].
Qed.

Lemma at_appm k (t t' : list (g_ev many)) : at_c k (t ++ t') = at_c k t ++ at_c k t'. Proof. exact (at_app k t t'). Qed.
Lemma at_onem k (e : g_ev a) : at_c k [((k, e) : g_ev many)] = [e]. Proof. exact (at_one k e). Qed.
Lemma at_otherm k k' (e : g_ev a) : k' <> k -> at_c k [((k', e) : g_ev many)] = []. Proof. exact (at_other k k' e). Qed.

(** ** Together with what is upstream *)
Variable b : engine.
Hypothesis Lb : Lawful b.
Local Abbreviation MRun := (JRun many b).
Local Abbreviation D := (fun t k => g_side a (at_c k (dn many b t))).
Local Abbreviation U := (fun t c => g_side b (ups many b c t)).
(** Request [j] on connection [c] was sent for request [i] of client [k]. *)
Definition Sent_for (t : list (jev many b)) (c j k i : nat) : Prop := snt_ many b t c j (ClientRequest (code k i)).
Definition Sent_own (t : list (jev many b)) (c j : nat) : Prop := snt_ many b t c j ProxyOwn.
(** An octet for request [i] of client [k], from what was made for none, or
    for a request sent for the intermediary itself or for some other
    request of some client. *)
Definition Crosswise (t : list (jev many b)) : Prop := exists k x p q i c y p', s_for (D t k) x p q /\ s_deeds (D t k) (Asked q i) /\ drew_ many b t (k, x) p c y p' /\
  (s_none (U t c) y p' \/ exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ (Sent_own t c j \/ exists k' i', Sent_for t c j k' i' /\ (k', i') <> (k, i))).
Theorem crosswise_is t : Misdrawn (g_side many (dn many b t)) (U t) (snt_ many b t) (drew_ many b t) <-> Crosswise t.
Proof.
  split.
  - intros ([k x] & p & q & n & c & y & p' & (q0 & -> & F) & A & Dr & H). cbn in F, A. apply d_asked_on in A as (i & -> & A). exists k, x, p, q0, i, c, y, p'. repeat (split; [assumption|]). destruct H as [N|(q' & j & o & F' & A' & S & Ne)]; [now left|right]. exists q', j. split; [exact F'|]. split; [exact A'|].
    destruct o as [|n]; [now left|right]. exists (fst (who n)), (snd (who n)). unfold Sent_for. rewrite code_who. split; [exact S|]. intros [= E1 E2]. apply Ne. rewrite <- (code_who n). now rewrite E1, E2.
  - intros (k & x & p & q & i & c & y & p' & F & A & Dr & H). exists (k, x), p, (on k q), (code k i), c, y, p'. split; [now exists q|]. split; [apply d_asked_on; eauto|]. split; [exact Dr|]. destruct H as [N|(q' & j & F' & A' & S)]; [now left|right].
    destruct S as [S|(k' & i' & S & Ne)]; [exists q', j, ProxyOwn|exists q', j, (ClientRequest (code k' i'))]; repeat (split; [assumption|]); [discriminate|]. intros [= [-> ->]%code_one]. now apply Ne.
Qed.
Section Of.
Variable t : list (jev many b).
Hypothesis R : MRun t.
Hypothesis G : Goods many b t.
Lemma fair_k k : Fair (D t k). Proof. exact (g_fair _ La _ (jrun_dn _ _ many_lawful t R k) (proj1 G k)). Qed.
Theorem many_exact : Core (Link_facts many b t) <-> ~ Link_desync many b t.
Proof. exact (link_exact _ _ many_lawful Lb _ R G). Qed.
Theorem many_is : Link_desync many b t <-> (exists k, Desync_on (D t k)) \/ (exists c, Desync_on (U t c)) \/ Crosswise t.
Proof. rewrite (link_is _ _ many_lawful Lb _ R G), crosswise_is. cbn [many g_side]. now rewrite (on_all _ fair_k). Qed.
(** *** What an intermediary with many clients has to show *)
Definition Sourced : Prop := forall k x p q i c y p', s_for (D t k) x p q -> s_deeds (D t k) (Asked q i) -> drew_ many b t (k, x) p c y p' ->
  exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ Sent_for t c j k i.
Theorem many_links : Sourced -> (forall k, ~ Desync_on (D t k)) -> (forall c, ~ Desync_on (U t c)) -> ~ Link_desync many b t.
Proof.
  intros S Nd Nu X. apply many_is in X as [(k & X)|[(c & X)|(k & x & p & q & i & c & y & p' & F & A & Dr & H)]]; [exact (Nd _ X)|exact (Nu _ X)|]. pose proof (fair_up _ _ Lb _ R G c) as Fc.
  destruct (S _ _ _ _ _ _ _ _ F A Dr) as (q' & j & F' & A' & S'). destruct H as [N|(q1 & j1 & F1 & A1 & H)]; [exact (f_not _ Fc _ _ _ F' N)|]. pose proof (f_for _ Fc _ _ _ _ F' F1) as <-. rewrite <- (f_owner _ Fc _ _ _ A' A1) in H.
  destruct H as [H|(k' & i' & H & Ne)]; pose proof (snt_one _ _ Lb _ _ _ _ _ R S' H) as E; [discriminate E|]. injection E as E. apply code_one in E as [-> ->]. now apply Ne.
Qed.
(** The octet that client [k] uses for its request [i] comes from octets
    each of which was made for a request sent for that one. *)
Theorem many_source k x p i : On_record many b t -> ~ Link_desync many b t -> s_takes (D t k) x p i -> exists l, Rec_of many b t (k, x) p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ Sent_for t c j k i.
Proof. intros O N T. apply (link_source _ _ many_lawful Lb _ R G (k, x) p (code k i) O N). now exists i. Qed.
End Of.
Theorem many_stays t t' : MRun (t ++ t') -> Goods many b (t ++ t') -> Link_desync many b t -> Link_desync many b (t ++ t').
Proof. exact (desync_stays _ _ many_lawful Lb t t'). Qed.

(** ** As one client is concerned *)
Definition mine (k : nat) (o : option (Origin nat)) : option (Origin nat) := match o with Some (ClientRequest n) => if fst (who n) =? k then Some (ClientRequest (snd (who n))) else Some ProxyOwn | _ => o end.
Definition view1 (k : nat) (e : jev many b) : list (jev a b) := match e with
  | JDn _ _ e ds => if fst e =? k then [JDn a b (snd e) (fun x p => ds (k, x) p)] else [] | JUp _ _ c e o => [JUp a b c e (fun j => mine k (o j))] end.
Definition view (k : nat) (t : list (jev many b)) : list (jev a b) := flat_map (view1 k) t.
Lemma view_app k t t' : view k (t ++ t') = view k t ++ view k t'. Proof. apply flat_map_app. Qed.
Lemma view_dn k t : dn a b (view k t) = at_c k (dn many b t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite view_app, !dn_app, at_appm, IH. f_equal. destruct e as [[k' e] ds|c e o]; [|reflexivity]. cbn. now destruct (k' =? k). Qed.
Lemma view_up k c t : ups a b c (view k t) = ups many b c t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite view_app, !ups_app, IH. f_equal. destruct e as [[k' e] ds|c' e o]; [|reflexivity]. cbn. now destruct (k' =? k). Qed.
Lemma mine_is k n i : mine k (Some (ClientRequest n)) = Some (ClientRequest i) <-> n = code k i.
Proof. cbn. split; [|intros ->; rewrite who_code; cbn; now rewrite Nat.eqb_refl]. destruct (Nat.eqb_spec (fst (who n)) k) as [<-|N]; [|discriminate]. intros [= <-]. symmetry. apply code_who. Qed.
Lemma mine_req k o i : mine k o = Some (ClientRequest i) -> o = Some (ClientRequest (code k i)).
Proof. destruct o as [[|n]|]; try discriminate. intros H. apply mine_is in H. now subst. Qed.
Theorem view_run k t : MRun t -> JRun a b (view k t).
Proof.
  induction 1 as [|t [k' e] ds R IH S C|t c e o R IH S C]; [constructor| |].
  - rewrite view_app. cbn [view view1 flat_map fst snd app]. destruct (Nat.eqb_spec k' k) as [->|N]; [|now rewrite app_nil_r]. apply JR_dn; [exact IH|rewrite view_dn; specialize (S k); rewrite at_appm, at_onem in S; exact S|].
    intros x p l c y p' [M N] E I. rewrite view_up. rewrite view_dn in M, N. refine (C (k, x) p l c y p' _ E I). split; [apply made_all; cbn [fst snd]; rewrite at_appm, at_onem; exact M|intros X; apply made_all in X; exact (N X)].
  - rewrite view_app. apply JR_up; [exact IH|rewrite view_up; exact S|]. intros j i M E. rewrite view_up in M. apply mine_req in E. pose proof (C _ _ M E) as A. cbn [many g_side] in A. apply asked_all in A. rewrite who_code in A. now rewrite view_dn.
Qed.
Lemma view_good k t : Goods many b t -> Goods a b (view k t).
Proof. intros [A B]. split; [rewrite view_dn; apply A|intros c; rewrite view_up; apply B]. Qed.
Lemma view_split k t t1' f t2' : view k t = t1' ++ f :: t2' -> exists t1 e t2, t = t1 ++ e :: t2 /\ t1' = view k t1 /\ view1 k e = [f].
Proof.
  revert t1'. induction t as [|e t IH]; intros t1' E; [destruct t1'; discriminate E|]. change (view k (e :: t)) with (view1 k e ++ view k t) in E.
  assert (Q : view1 k e = [] \/ exists g, view1 k e = [g]) by (destruct e as [[k' e] ds|c e o]; cbn; [destruct (k' =? k)|]; eauto). destruct Q as [Q|(g & Q)]; rewrite Q in E; cbn in E.
  - destruct (IH _ E) as (t1 & e0 & t2 & -> & -> & V). exists (e :: t1), e0, t2. split; [reflexivity|]. split; [|exact V]. change (view k (e :: t1)) with (view1 k e ++ view k t1). now rewrite Q.
  - destruct t1' as [|g' t1']; injection E as -> E; [exists [], e, t; auto|]. destruct (IH _ E) as (t1 & e0 & t2 & -> & -> & V). exists (e :: t1), e0, t2. split; [reflexivity|]. split; [|exact V]. change (view k (e :: t1)) with (view1 k e ++ view k t1). now rewrite Q.
Qed.
Lemma view_rec k t x p r : Rec_of a b (view k t) x p r <-> Rec_of many b t (k, x) p r.
Proof.
  split.
  - intros (t1' & e & ds & t2' & E & [M N] & ->). apply view_split in E as (t1 & f & t2 & -> & -> & V). destruct f as [[k' f] ds'|c f o]; [|discriminate V]. cbn in V. destruct (Nat.eqb_spec k' k) as [->|]; [|discriminate V]. injection V as <- <-.
    exists t1, (k, f), ds', t2. split; [reflexivity|]. split; [|reflexivity]. rewrite view_dn in M, N. split; [apply made_all; cbn [fst snd]; rewrite at_appm, at_onem; exact M|intros X; apply made_all in X; exact (N X)].
  - intros (t1 & [k' e] & ds & t2 & -> & [M N] & ->). apply made_all in M. cbn [fst snd] in M. assert (N' : ~ Is_made (g_side a (at_c k (dn many b t1))) x p) by (intros X; apply N, made_all; exact X). clear N. rename N' into N. rewrite at_appm in M. destruct (Nat.eq_dec k' k) as [->|Ne]; [|rewrite (at_otherm _ _ _ Ne), app_nil_r in M; destruct (N M)]. rewrite at_onem in M.
    exists (view k t1), e, (fun x p => ds (k, x) p), (view k t2). split; [rewrite view_app; change (view k (JDn many b (k, e) ds :: t2)) with (view1 k (JDn many b (k, e) ds) ++ view k t2); cbn; now rewrite Nat.eqb_refl|]. rewrite <- view_dn in M, N. split; [split; assumption|reflexivity].
Qed.
Lemma view_drew k t x p c y p' : drew_ a b (view k t) x p c y p' <-> drew_ many b t (k, x) p c y p'.
Proof. split; intros (l & H & I); exists l; (split; [now apply view_rec|exact I]). Qed.
Lemma view_sent k t c j r : Sent_as a b (view k t) c j r <-> exists r0, Sent_as many b t c j r0 /\ r = mine k r0.
Proof.
  split.
  - intros (t1' & e & o & t2' & E & M & ->). apply view_split in E as (t1 & f & t2 & -> & -> & V). destruct f as [[k' f] ds'|c' f o']; [cbn in V; destruct (k' =? k); discriminate V|]. injection V as <- <- <-. rewrite view_up in M. exists (o' j). split; [|reflexivity]. exists t1, f, o', t2. auto.
  - intros (r0 & (t1 & e & o & t2 & -> & M & ->) & ->). exists (view k t1), e, (fun j => mine k (o j)), (view k t2). split; [now rewrite view_app|]. rewrite view_up. auto.
Qed.
Lemma view_for k t c j i : snt_ a b (view k t) c j (ClientRequest i) <-> Sent_for t c j k i.
Proof. unfold snt_, Sent_for. rewrite view_sent. split; [intros (r0 & S & E); symmetry in E; apply mine_req in E as ->; exact S|intros S; exists (Some (ClientRequest (code k i))); split; [exact S|symmetry; now apply mine_is]]. Qed.
Lemma view_misdrawn t : Crosswise t <-> exists k, Misdrawn (g_side a (dn a b (view k t))) (fun c => g_side b (ups a b c (view k t))) (snt_ a b (view k t)) (drew_ a b (view k t)).
Proof.
  split.
  - intros (k & x & p & q & i & c & y & p' & F & A & Dr & H). exists k, x, p, q, i, c, y, p'. rewrite view_dn, view_up, view_drew. repeat (split; [assumption|]). destruct H as [N|(q' & j & F' & A' & S)]; [now left|right].
    assert (Q : exists r, Sent_as many b t c j (Some r) /\ r <> ClientRequest (code k i)) by (destruct S as [S|(k' & i' & S & Ne)]; [exists ProxyOwn; split; [exact S|discriminate]|exists (ClientRequest (code k' i')); split; [exact S|intros [= [-> ->]%code_one]; now apply Ne]]).
    destruct Q as (r & Sr & Nr). assert (Z : exists o, mine k (Some r) = Some o) by (destruct r as [|n]; cbn; [eauto|destruct (fst (who n) =? k); eauto]). destruct Z as (o & Eo). exists q', j, o. repeat (split; [assumption|]). split; [apply view_sent; exists (Some r); auto|]. intros ->. apply mine_req in Eo. injection Eo as ->. now apply Nr.
  - intros (k & x & p & q & i & c & y & p' & F & A & Dr & H). rewrite view_dn in F, A. rewrite view_up in H. apply view_drew in Dr. exists k, x, p, q, i, c, y, p'. repeat (split; [assumption|]). destruct H as [N|(q' & j & o & F' & A' & S & Ne)]; [now left|right]. exists q', j. repeat (split; [assumption|]).
    apply view_sent in S as (r0 & S & E). destruct r0 as [[|n]|]; [now left| |discriminate E]. right. exists (fst (who n)), (snd (who n)). unfold Sent_for. rewrite code_who. split; [exact S|]. intros [= E1 E2]. apply Ne. cbn in E. rewrite E1, Nat.eqb_refl, E2 in E. now injection E.
Qed.
Section Views.
Variable t : list (jev many b).
Hypothesis R : MRun t.
Hypothesis G : Goods many b t.
Lemma view_is k : Link_desync a b (view k t) <-> Desync_on (D t k) \/ (exists c, Desync_on (U t c)) \/ Misdrawn (g_side a (dn a b (view k t))) (fun c => g_side b (ups a b c (view k t))) (snt_ a b (view k t)) (drew_ a b (view k t)).
Proof.
  rewrite (link_is _ _ La Lb _ (view_run k _ R) (view_good k _ G)), view_dn. assert (Q : (exists c, Desync_on (g_side b (ups a b c (view k t)))) <-> exists c, Desync_on (U t c)); [|tauto].
  split; intros (c & X); exists c; [rewrite view_up in X; exact X|rewrite view_up; exact X].
Qed.
Theorem many_views : Link_desync many b t <-> exists k, Link_desync a b (view k t).
Proof.
  rewrite (many_is _ R G), view_misdrawn. split.
  - intros [(k & X)|[X|(k & X)]]; [exists k|exists 0|exists k]; apply view_is; auto.
  - intros (k & X). apply view_is in X as [X|[X|X]]; [left; eauto|auto|right; right; eauto].
Qed.
Corollary many_core : Core (Link_facts many b t) <-> forall k, Core (Link_facts a b (view k t)).
Proof.
  rewrite (many_exact _ R G), many_views. split; [intros N k; apply (link_exact _ _ La Lb _ (view_run k _ R) (view_good k _ G)); eauto|intros C (k & X); exact (proj1 (link_exact _ _ La Lb _ (view_run k _ R) (view_good k _ G)) (C k) X)].
Qed.
Theorem many_recorded : On_record many b t <-> forall k, On_record a b (view k t).
Proof.
  split.
  - intros [A B] k. split; [intros x p H; apply view_rec in H; exact (A _ _ H)|]. intros c j H. apply view_sent in H as (r & S & E). destruct r as [[|n]|]; [discriminate E|cbn in E; destruct (fst (who n) =? k); discriminate E|exact (B _ _ S)].
  - intros H. split; [intros [k x] p X; apply (proj1 (H k) x p); now apply view_rec|intros c j X; apply (proj2 (H 0) c j); apply view_sent; exists None; auto].
Qed.

(** ** One client only *)
Definition Alone (k : nat) : Prop := forall k', k' <> k -> at_c k' (dn many b t) = [].
Theorem alone_same k : Alone k -> (Link_desync many b t <-> Link_desync a b (view k t)) /\ (Core (Link_facts many b t) <-> Core (Link_facts a b (view k t))).
Proof.
  intros Al. assert (Q : Link_desync many b t <-> Link_desync a b (view k t)); [|split; [exact Q|now rewrite (many_exact _ R G), (link_exact _ _ La Lb _ (view_run k _ R) (view_good k _ G)), Q]].
  rewrite many_views. split; [|eauto]. intros (k' & X). destruct (Nat.eq_dec k' k) as [->|N]; [exact X|]. apply view_is. apply view_is in X as [X|[X|(x & p & q & i & c & y & p' & F & _)]]; [left|auto|exfalso].
  - pose proof (fair_k _ R G k') as F0. pose proof (fair_k _ R G k) as Fk. cbn beta in X, F0. rewrite (Al _ N) in X, F0. pose proof (jrun_dn _ _ many_lawful _ R k) as Rk. pose proof (proj1 G k) as Gk. cbn [many g_run g_good] in Rk, Gk.
    exact (side_stays _ _ (g_grows _ La [] _ Rk) F0 Fk (g_desync_stays _ La [] _ Rk Gk) X).
  - rewrite view_dn, (Al _ N) in F. apply (g_unmade_yet _ La x p). left. eauto.
Qed.
End Views.
(** Two that say the same at each place are one for all of this. *)
Definition same1 (e e' : jev a b) : Prop := match e, e' with
  | JDn _ _ e ds, JDn _ _ e' ds' => e = e' /\ forall x p, ds x p = ds' x p | JUp _ _ c e o, JUp _ _ c' e' o' => c = c' /\ e = e' /\ forall j, o j = o' j | _, _ => False end.
Definition Same (t t' : list (jev a b)) : Prop := Forall2 same1 t t'.
Lemma same_back t t' : Same t t' -> Same t' t.
Proof. induction 1 as [|e e' t t' H _ IH]; constructor; [|exact IH]. destruct e, e'; cbn in *; try tauto; [destruct H as [-> H]|destruct H as (-> & -> & H)]; repeat split; intros; now rewrite H. Qed.
Lemma same_ends t t' : Same t t' -> dn a b t = dn a b t' /\ forall c, ups a b c t = ups a b c t'.
Proof.
  induction 1 as [|e e' t t' H _ (A & B)]; [auto|]. change (e :: t) with ([e] ++ t). change (e' :: t') with ([e'] ++ t'). split; [rewrite !dn_app, A|intros c; rewrite !ups_app, B]; f_equal; destruct e, e'; cbn in H; try tauto; first [destruct H as (-> & -> & _)|destruct H as [-> _]]; reflexivity.
Qed.
Lemma same_rec t t' x p r : Same t t' -> Rec_of a b t x p r -> Rec_of a b t' x p r.
Proof.
  intros S (t1 & e & ds & t2 & -> & M & ->). apply Forall2_app_inv_l in S as (t1' & w & S1 & S2 & ->). inversion S2 as [|? f ? t2' H S3]; subst. destruct f as [f ds'|]; [|destruct H]. destruct H as [<- H]. exists t1', e, ds', t2'. split; [reflexivity|]. rewrite <- (proj1 (same_ends _ _ S1)). split; [exact M|apply H].
Qed.
Lemma same_sent t t' c j r : Same t t' -> Sent_as a b t c j r -> Sent_as a b t' c j r.
Proof.
  intros S (t1 & e & o & t2 & -> & M & ->). apply Forall2_app_inv_l in S as (t1' & w & S1 & S2 & ->). inversion S2 as [|? f ? t2' H S3]; subst. destruct f as [|c' f o']; [destruct H|]. destruct H as (<- & <- & H). exists t1', e, o', t2'. split; [reflexivity|]. rewrite <- (proj2 (same_ends _ _ S1)). split; [exact M|apply H].
Qed.
Lemma same_verdict t t' : JRun a b t -> Goods a b t -> JRun a b t' -> Same t t' -> Link_desync a b t -> Link_desync a b t'.
Proof.
  intros R G R' S X. destruct (same_ends _ _ S) as [Ed Eu]. assert (G' : Goods a b t') by (destruct G as [G1 G2]; split; [now rewrite <- Ed|intros c; now rewrite <- Eu]).
  apply (link_is _ _ La Lb _ R' G'). apply (link_is _ _ La Lb _ R G) in X. rewrite Ed in X. destruct X as [X|[(c & X)|(x & p & q & i & c & y & p' & F & A & (l & Dr & I) & H)]]; [auto|right; left; exists c; now rewrite <- Eu|right; right].
  exists x, p, q, i, c, y, p'. rewrite <- Eu. repeat (split; [assumption|]). split; [exists l; split; [exact (same_rec _ _ _ _ _ S Dr)|exact I]|]. destruct H as [N|(q' & j & o & F' & A' & Sn & Ne)]; [now left|right]. exists q', j, o. repeat (split; [assumption|]). split; [exact (same_sent _ _ _ _ _ S Sn)|exact Ne].
Qed.
(** *** Every execution with one client is one of these *)
Definition give (k : nat) (o : option (Origin nat)) : option (Origin nat) := match o with Some (ClientRequest i) => Some (ClientRequest (code k i)) | _ => o end.
Definition lift1 (k : nat) (e : jev a b) : jev many b := match e with JDn _ _ e ds => JDn many b (k, e) (fun x p => ds (snd x) p) | JUp _ _ c e o => JUp many b c e (fun j => give k (o j)) end.
Definition lift (k : nat) (t : list (jev a b)) : list (jev many b) := map (lift1 k) t.
Lemma lift_dn k k' t : at_c k' (dn many b (lift k t)) = if k =? k' then dn a b t else [].
Proof.
  induction t as [|e t IH]; [now destruct (k =? k')|]. unfold lift. cbn [map]. change (lift1 k e :: map (lift1 k) t) with ([lift1 k e] ++ lift k t). change (e :: t) with ([e] ++ t). rewrite !dn_app, at_appm, IH. destruct e as [e ds|c e o]; cbn; [|reflexivity]. now destruct (k =? k').
Qed.
Lemma lift_up k c t : ups many b c (lift k t) = ups a b c t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold lift. cbn [map]. change (lift1 k e :: map (lift1 k) t) with ([lift1 k e] ++ lift k t). change (e :: t) with ([e] ++ t). rewrite !ups_app, IH. now destruct e. Qed.
Lemma lift_same k t : Same (view k (lift k t)) t.
Proof.
  induction t as [|e t IH]; [constructor|]. change (view k (lift k (e :: t))) with (view1 k (lift1 k e) ++ view k (lift k t)). destruct e as [e ds|c e o]; cbn [lift1 view1 fst snd]; [rewrite Nat.eqb_refl|]; constructor; try exact IH; cbn; [auto|]. repeat split. intros j. unfold mine, give. destruct (o j) as [[|i]|]; try reflexivity. rewrite who_code. cbn. now rewrite Nat.eqb_refl.
Qed.
Theorem alone_all k t : JRun a b t -> let t' := lift k t in MRun t' /\ Alone t' k /\ at_c k (dn many b t') = dn a b t /\ (forall c, ups many b c t' = ups a b c t) /\
  (Goods a b t -> Goods many b t' /\ (Link_desync many b t' <-> Link_desync a b t) /\ (Core (Link_facts many b t') <-> Core (Link_facts a b t))).
Proof.
  intros R. cbn zeta. assert (M : MRun (lift k t)).
  { induction R as [|t e ds R IH S C|t c e o R IH S C]; [constructor| |]; unfold lift; rewrite map_app; cbn [map lift1]; fold (lift k t).
    - apply JR_dn; [exact IH| |].
      + intros k'. rewrite at_appm, lift_dn. destruct (Nat.eqb_spec k k') as [<-|N]; [rewrite at_onem; exact S|rewrite (at_otherm _ _ _ N); exact (g_here _ La)].
      + intros [k' x] p l c y p' [Ma Na] E I. rewrite lift_up. apply made_all in Ma. assert (N' : ~ Is_made (g_side a (at_c k' (dn many b (lift k t)))) x p) by (intros X; apply Na, made_all; exact X). cbn [fst snd] in Ma, E. rewrite at_appm in Ma. rewrite lift_dn in Ma, N'.
        destruct (Nat.eqb_spec k k') as [<-|N]; [rewrite at_onem in Ma; exact (C x p l c y p' (conj Ma N') E I)|rewrite (at_otherm _ _ _ N) in Ma; destruct (N' Ma)].
    - apply JR_up; [exact IH|rewrite lift_up; exact S|]. intros j n Nw E. rewrite lift_up in Nw. destruct (o j) as [[|i]|] eqn:O; try discriminate E. cbn in E. injection E as <-. apply asked_all. rewrite who_code. cbn [fst snd]. rewrite lift_dn, Nat.eqb_refl. exact (C _ _ Nw O). }
  assert (Al : Alone (lift k t) k) by (intros k' N; rewrite lift_dn; now destruct (Nat.eqb_spec k k'); [subst; destruct N|]).
  split; [exact M|]. split; [exact Al|]. split; [now rewrite lift_dn, Nat.eqb_refl|]. split; [intros c; apply lift_up|]. intros G.
  assert (G0 : g_good a []) by exact (g_good_front _ La [] _ (proj1 G)). assert (G' : Goods many b (lift k t)) by (split; [intros k'; rewrite lift_dn; destruct (k =? k'); [apply G|exact G0]|intros c; rewrite lift_up; apply G]).
  assert (Q : Link_desync many b (lift k t) <-> Link_desync a b t).
  { rewrite (proj1 (alone_same _ M G' _ Al)). pose proof (view_run k _ M) as Rv. pose proof (view_good k _ G') as Gv. split; [exact (same_verdict _ _ Rv Gv R (lift_same k t))|exact (same_verdict _ _ R G Rv (same_back _ _ (lift_same k t)))]. }
  split; [exact G'|]. split; [exact Q|]. now rewrite (many_exact _ M G'), (link_exact _ _ La Lb _ R G), Q.
Qed.
End Many.
