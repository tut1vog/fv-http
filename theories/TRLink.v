(** * SD-2.1-C (file TRLink): one interface for the versions, and an
      intermediary between any two

    [TRPass] has the executions of an intermediary with HTTP/1.1 on both
    sides.  Here it is said once for connections of any kind.

    - [engine]: a kind of connection: its events, those lists of them that
      are executions, and the [side] ([TRRelay]) that is read off each.
      What is asked of it ([Lawful]) speaks of one connection alone: it is
      [Fair]; what is read off stays when more happens; what has come to
      the client is of something that was made; and any event of the
      connection may follow, so that nothing is left out ([g_follow]);
    - [JRun]: an execution of all connections.  With an event on the
      client's connection comes, for every octet that is written by it,
      what it was taken from: octets upstream that have come ([Some l]), of
      the intermediary's own ([Some nil]), or not on record ([None]).  With
      one upstream, what each request begun by it was sent for, or that
      this is not on record.  None of it is asked to be right;
    - [link_exact] (SD21-28): the frozen core holds exactly where there is
      no desync; [link_is]: which is one on some connection, or a wrong
      taking;
    - [link_source] (SD21-26): where the takings and the sendings are on
      record and there is no desync, every octet that the client uses for a
      request is the intermediary's own, or was taken from octets of which
      each was made for a request that was sent for that very one.  That it
      was made for one is not a premise: it is shown;
    - [link_more], [desync_stays], [link_settled] (SD21-29): the facts stay,
      so does a desync, and what an octet was taken from, and a request
      sent for, is never another later;
    - [link_all]: every interleaving of the events of the connections is
      had so. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRCross TRDesync TRDesyncVia TRBreach TRUnits TRSpots TRRelay.
Import ListNotations.
Set Default Goal Selector "!".

(** ** A kind of connection *)
Record engine := Engine {
  g_ev : Type; g_L : Type; g_X : Type;
  g_run : list g_ev -> Prop;
  g_good : list g_ev -> Prop;                       (* what HTTP/3 is asked for *)
  g_side : list g_ev -> side g_L g_X;
  g_came : list g_ev -> g_X -> nat -> Prop;         (* the octet has come to the client's end *)
  g_base : Type; g_conn : list g_ev -> list g_base; g_base_run : list g_base -> Prop }.
Definition Is_asked {L X} (a : side L X) (j : nat) : Prop := exists q, s_deeds a (Asked q j).
Definition Is_made {L X} (a : side L X) (x : X) (p : nat) : Prop := (exists q, s_for a x p q) \/ s_none a x p.
Record Grows {L X} (a a' : side L X) : Prop := {
  gr_facts : forall f, s_facts a f -> s_facts a' f; gr_asked : forall q j, s_deeds a (Asked q j) -> s_deeds a' (Asked q j);
  gr_takes : forall x p n, s_takes a x p n -> s_takes a' x p n; gr_for : forall x p q, s_for a x p q -> s_for a' x p q; gr_none : forall x p, s_none a x p -> s_none a' x p;
  gr_took : forall l p n, s_took a l p n -> s_took a' l p n; gr_unsent : forall l p, s_unsent a l p -> s_unsent a' l p }.
Record Lawful (g : engine) : Prop := {
  g_here : g_run g [];
  g_none_yet : forall j, ~ Is_asked (g_side g []) j;
  g_unmade_yet : forall x p, ~ Is_made (g_side g []) x p;
  g_front : forall t t', g_run g (t ++ t') -> g_run g t;
  g_good_front : forall t t', g_good g (t ++ t') -> g_good g t;
  g_fair : forall t, g_run g t -> g_good g t -> Fair (g_side g t);
  g_grows : forall t t', g_run g (t ++ t') -> Grows (g_side g t) (g_side g (t ++ t'));
  g_asked_dec : forall t j, g_run g t -> Is_asked (g_side g t) j \/ ~ Is_asked (g_side g t) j;
  g_made_dec : forall t x p, g_run g t -> Is_made (g_side g t) x p \/ ~ Is_made (g_side g t) x p;
  g_known : forall t x p, g_run g t -> g_good g t -> ~ Loose_on (g_side g t) -> g_came g t x p -> Is_made (g_side g t) x p;
  g_came_stays : forall t t' x p, g_run g (t ++ t') -> g_came g t x p -> g_came g (t ++ t') x p;
  g_desync_stays : forall t t', g_run g (t ++ t') -> g_good g (t ++ t') -> Desync (s_deeds (g_side g t)) -> Desync (s_deeds (g_side g (t ++ t')));
  g_based : forall t, g_run g t -> g_base_run g (g_conn g t);
  g_nothing : g_conn g [] = [];
  g_follow : forall t e, g_run g t -> g_base_run g (g_conn g t ++ [e]) -> exists w, g_run g (t ++ w) /\ g_conn g (t ++ w) = g_conn g t ++ [e] }.

(** ** All of them *)
Section Link.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Local Abbreviation takings := (g_X a -> nat -> option (list (nat * (g_X b * nat)))).
Inductive jev := JDn (e : g_ev a) (ds : takings) | JUp (c : nat) (e : g_ev b) (o : nat -> option (Origin nat)).
Definition dn (t : list jev) : list (g_ev a) := flat_map (fun e => match e with JDn e _ => [e] | _ => [] end) t.
Definition ups (c : nat) (t : list jev) : list (g_ev b) := flat_map (fun e => match e with JUp c' e _ => if c' =? c then [e] else [] | _ => [] end) t.
Lemma dn_app t t' : dn (t ++ t') = dn t ++ dn t'. Proof. apply flat_map_app. Qed.
Lemma ups_app c t t' : ups c (t ++ t') = ups c t ++ ups c t'. Proof. apply flat_map_app. Qed.
Local Abbreviation D := (fun t => g_side a (dn t)).
Local Abbreviation U := (fun t c => g_side b (ups c t)).
(** Made, or asked, by the last event. *)
Definition New_made (l : list (g_ev a)) (e : g_ev a) (x : g_X a) (p : nat) : Prop := Is_made (g_side a (l ++ [e])) x p /\ ~ Is_made (g_side a l) x p.
Definition New_asked (l : list (g_ev b)) (e : g_ev b) (j : nat) : Prop := Is_asked (g_side b (l ++ [e])) j /\ ~ Is_asked (g_side b l) j.
Inductive JRun : list jev -> Prop :=
| JR_here : JRun []
| JR_dn t e ds : JRun t -> g_run a (dn t ++ [e]) -> (forall x p l c y p', New_made (dn t) e x p -> ds x p = Some l -> In (c, (y, p')) l -> g_came b (ups c t) y p') -> JRun (t ++ [JDn e ds])
| JR_up t c e o : JRun t -> g_run b (ups c t ++ [e]) -> (forall j i, New_asked (ups c t) e j -> o j = Some (ClientRequest i) -> Is_asked (g_side a (dn t)) i) -> JRun (t ++ [JUp c e o]).
(** What is on record of an octet, and of a request upstream. *)
Definition Rec_of (t : list jev) (x : g_X a) (p : nat) (r : option (list (nat * (g_X b * nat)))) : Prop := exists t1 e ds t2, t = t1 ++ JDn e ds :: t2 /\ New_made (dn t1) e x p /\ r = ds x p.
Definition Sent_as (t : list jev) (c j : nat) (r : option (Origin nat)) : Prop := exists t1 e o t2, t = t1 ++ JUp c e o :: t2 /\ New_asked (ups c t1) e j /\ r = o j.
Definition drew_ (t : list jev) (x : g_X a) (p c : nat) (y : g_X b) (p' : nat) : Prop := exists l, Rec_of t x p (Some l) /\ In (c, (y, p')) l.
Definition snt_ (t : list jev) (c j : nat) (o : Origin nat) : Prop := Sent_as t c j (Some o).
Definition Link_facts (t : list jev) := Relay_facts (D t) (U t) (snt_ t) (drew_ t).
Definition Link_desync (t : list jev) := Relay_desync (D t) (U t) (snt_ t) (drew_ t).
Definition Goods (t : list jev) : Prop := g_good a (dn t) /\ forall c, g_good b (ups c t).

Lemma jrun_dn t : JRun t -> g_run a (dn t).
Proof. induction 1 as [|t e ds R IH S _|t c e o R IH S _]; [exact (g_here _ La)| |]; rewrite dn_app; cbn; [exact S|now rewrite app_nil_r]. Qed.
Lemma jrun_up t c : JRun t -> g_run b (ups c t).
Proof. induction 1 as [|t e ds R IH S _|t c' e o R IH S _]; [exact (g_here _ Lb)| |]; rewrite ups_app; cbn; [now rewrite app_nil_r|]. destruct (Nat.eqb_spec c' c) as [->|N]; [exact S|now rewrite app_nil_r]. Qed.
Lemma jrun_front t t' : JRun (t ++ t') -> JRun t.
Proof.
  induction t' as [|e t' IH] using rev_ind; intros R; [now rewrite app_nil_r in R|]. rewrite app_assoc in R. apply IH. inversion R as [E|t0 e0 ds R0 _ _ E|t0 c e0 o R0 _ _ E]; [destruct (t ++ t'); discriminate E| |]; apply app_inj_tail in E as [-> _]; exact R0.
Qed.
Lemma goods_front t t' : Goods (t ++ t') -> Goods t.
Proof. intros [A B]. split; [rewrite dn_app in A; exact (g_good_front _ La _ _ A)|intros c; specialize (B c); rewrite ups_app in B; exact (g_good_front _ Lb _ _ B)]. Qed.
Lemma dn_grows t t' : JRun (t ++ t') -> Grows (D t) (D (t ++ t')).
Proof. intros R. pose proof (jrun_dn _ R) as Rd. cbn beta. rewrite dn_app in *. exact (g_grows _ La _ _ Rd). Qed.
Lemma up_grows t t' c : JRun (t ++ t') -> Grows (U t c) (U (t ++ t') c).
Proof. intros R. pose proof (jrun_up _ c R) as Rd. cbn beta. rewrite ups_app in *. exact (g_grows _ Lb _ _ Rd). Qed.
Lemma asked_grows {L X} (s s' : side L X) j : Grows s s' -> Is_asked s j -> Is_asked s' j.
Proof. intros G (q & H). exists q. exact (gr_asked _ _ G _ _ H). Qed.
Lemma made_grows {L X} (s s' : side L X) x p : Grows s s' -> Is_made s x p -> Is_made s' x p.
Proof. intros G [(q & H)|H]; [left; exists q; exact (gr_for _ _ G _ _ _ H)|right; exact (gr_none _ _ G _ _ H)]. Qed.

(** *** Each is on record once *)
Lemma split_two {A} (t1 : list A) e t2 t1' e' t2' : t1 ++ e :: t2 = t1' ++ e' :: t2' -> (t1 = t1' /\ e = e') \/ (exists w, t1' = t1 ++ e :: w) \/ exists w, t1 = t1' ++ e' :: w.
Proof.
  intros E. apply app_eq_app in E as (w & [[A1 B]|[A1 B]]); (destruct w as [|x w]; cbn in B; [rewrite app_nil_r in A1; injection B; auto|injection B as <- _; eauto]).
Qed.
Lemma rec_one t x p r r' : JRun t -> Rec_of t x p r -> Rec_of t x p r' -> r = r'.
Proof.
  intros R (t1 & e & ds & t2 & E & [M N] & ->) (t1' & e' & ds' & t2' & E' & [M' N'] & ->).
  assert (Go : forall t1 e ds w t2 e', t = (t1 ++ JDn e ds :: w) ++ e' :: t2 -> Is_made (g_side a (dn t1 ++ [e])) x p -> Is_made (g_side a (dn (t1 ++ JDn e ds :: w))) x p).
  { intros s1 f ds0 w s2 f' Q M0. rewrite Q in R. apply jrun_front in R. change (JDn f ds0 :: w) with ([JDn f ds0] ++ w) in *. rewrite app_assoc in *. pose proof (dn_grows _ _ R) as G. cbn beta in G. rewrite (dn_app s1) in G. exact (made_grows _ _ _ _ G M0). }
  pose proof E as Q. rewrite E' in Q. destruct (split_two _ _ _ _ _ _ Q) as [[-> [= _ ->]]|[(w & ->)|(w & ->)]]; [reflexivity|destruct (N (Go _ _ _ _ _ _ E M'))|destruct (N' (Go _ _ _ _ _ _ E' M))].
Qed.
Lemma sent_one t c j r r' : JRun t -> Sent_as t c j r -> Sent_as t c j r' -> r = r'.
Proof.
  intros R (t1 & e & o & t2 & E & [M N] & ->) (t1' & e' & o' & t2' & E' & [M' N'] & ->).
  assert (Go : forall t1 e ds w t2 e', t = (t1 ++ JUp c e ds :: w) ++ e' :: t2 -> Is_asked (g_side b (ups c t1 ++ [e])) j -> Is_asked (g_side b (ups c (t1 ++ JUp c e ds :: w))) j).
  { intros s1 f ds0 w s2 f' Q M0. rewrite Q in R. apply jrun_front in R. change (JUp c f ds0 :: w) with ([JUp c f ds0] ++ w) in *. rewrite app_assoc in *. pose proof (up_grows _ _ c R) as G. cbn beta in G. rewrite (ups_app c s1) in G. cbn [ups flat_map] in G. rewrite Nat.eqb_refl, app_nil_r in G. exact (asked_grows _ _ _ G M0). }
  pose proof E as Q. rewrite E' in Q. destruct (split_two _ _ _ _ _ _ Q) as [[-> [= _ ->]]|[(w & ->)|(w & ->)]]; [reflexivity|destruct (N (Go _ _ _ _ _ _ E M'))|destruct (N' (Go _ _ _ _ _ _ E' M))].
Qed.
(** Whatever was made, or asked, has its record, though it may say that it is not known. *)
Lemma rec_app t t' x p r : Rec_of t x p r -> Rec_of (t ++ t') x p r.
Proof. intros (t1 & e & ds & t2 & -> & H). exists t1, e, ds, (t2 ++ t'). split; [now rewrite <- app_assoc|exact H]. Qed.
Lemma sent_app t t' c j r : Sent_as t c j r -> Sent_as (t ++ t') c j r.
Proof. intros (t1 & e & o & t2 & -> & H). exists t1, e, o, (t2 ++ t'). split; [now rewrite <- app_assoc|exact H]. Qed.
Lemma rec_there t x p : JRun t -> Is_made (D t) x p -> exists r, Rec_of t x p r.
Proof.
  induction 1 as [|t e ds R IH S C|t c e o R IH S C]; intros M; [destruct (g_unmade_yet _ La _ _ M)| |]; cbn beta in *; rewrite dn_app in M; cbn in M.
  - destruct (g_made_dec _ La _ x p (jrun_dn _ R)) as [Y|N]; [destruct (IH Y) as (r & H); exists r; now apply rec_app|]. exists (ds x p), t, e, ds, []. repeat split; assumption.
  - rewrite app_nil_r in M. destruct (IH M) as (r & H). exists r. now apply rec_app.
Qed.
Lemma sent_there t c j : JRun t -> Is_asked (U t c) j -> exists r, Sent_as t c j r.
Proof.
  induction 1 as [|t e ds R IH S C|t c' e o R IH S C]; intros M; [destruct (g_none_yet _ Lb _ M)| |]; cbn beta in *; rewrite ups_app in M; cbn in M.
  - rewrite app_nil_r in M. destruct (IH M) as (r & H). exists r. now apply sent_app.
  - destruct (Nat.eqb_spec c' c) as [->|Ne]; [|rewrite app_nil_r in M; destruct (IH M) as (r & H); exists r; now apply sent_app].
    destruct (g_asked_dec _ Lb _ j (jrun_up _ c R)) as [Y|N]; [destruct (IH Y) as (r & H); exists r; now apply sent_app|]. exists (o j), t, e, o, []. repeat split; assumption.
Qed.
(** What was taken had come. *)
Lemma drew_came t x p c y p' : JRun t -> drew_ t x p c y p' -> g_came b (ups c t) y p'.
Proof.
  intros R (l & (t1 & e & ds & t2 & -> & M & E) & I). change (JDn e ds :: t2) with ([JDn e ds] ++ t2) in *. rewrite app_assoc in *. pose proof (jrun_front _ _ R) as R1.
  inversion R1 as [Q|t0 e0 ds0 R0 S C Q|t0 c0 e0 o R0 S C Q]; [destruct t1; discriminate Q| |apply app_inj_tail in Q as [_ Q]; discriminate Q]. apply app_inj_tail in Q as [-> Q]. injection Q as -> ->.
  specialize (C _ _ _ _ _ _ M (eq_sym E) I). pose proof (jrun_up _ c R) as Ru. rewrite ups_app, (ups_app c t1) in *. cbn [ups flat_map] in *. rewrite app_nil_r in *. exact (g_came_stays _ Lb _ _ _ _ Ru C).
Qed.
Lemma sent_for_asked t c q j i : JRun t -> s_deeds (U t c) (Asked q j) -> snt_ t c j (ClientRequest i) -> exists q', s_deeds (D t) (Asked q' i).
Proof.
  intros R _ (t1 & e & o & t2 & -> & M & E). change (JUp c e o :: t2) with ([JUp c e o] ++ t2) in *. rewrite app_assoc in *. pose proof (jrun_front _ _ R) as R1.
  inversion R1 as [Q|t0 e0 ds0 R0 S C Q|t0 c0 e0 o0 R0 S C Q]; [destruct t1; discriminate Q|apply app_inj_tail in Q as [_ Q]; discriminate Q|]. apply app_inj_tail in Q as [-> Q]. injection Q as -> -> ->.
  specialize (C _ _ M (eq_sym E)). refine (asked_grows _ _ _ _ C). rewrite <- app_assoc in R |- *. exact (dn_grows _ _ R).
Qed.
Lemma snt_one t c j o o' : JRun t -> snt_ t c j o -> snt_ t c j o' -> o = o'.
Proof. intros R A B. now injection (sent_one _ _ _ _ _ R A B). Qed.

(** ** The core and the desync *)
Section Of.
Variable t : list jev.
Hypothesis R : JRun t.
Hypothesis G : Goods t.
Lemma fair_dn : Fair (D t). Proof. exact (g_fair _ La _ (jrun_dn _ R) (proj1 G)). Qed.
Lemma fair_up c : Fair (U t c). Proof. exact (g_fair _ Lb _ (jrun_up _ c R) (proj2 G c)). Qed.
Theorem link_exact : Core (Link_facts t) <-> ~ Link_desync t.
Proof. exact (relay_exact _ _ _ fair_dn fair_up (fun c j o o' => snt_one t c j o o' R) (fun c q j i => sent_for_asked t c q j i R) _). Qed.
Theorem link_is : Link_desync t <-> Desync_on (D t) \/ (exists c, Desync_on (U t c)) \/ Misdrawn (D t) (U t) (snt_ t) (drew_ t).
Proof. exact (relay_is _ _ _ fair_dn fair_up (fun c q j i => sent_for_asked t c q j i R) _). Qed.
(** *** The source is there, and it is the right one *)
Definition On_record : Prop := (forall x p, ~ Rec_of t x p None) /\ forall c j, ~ Sent_as t c j None.
Theorem link_source x p n : On_record -> ~ Link_desync t -> s_takes (D t) x p n -> exists l, Rec_of t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ snt_ t c j (ClientRequest n).
Proof.
  intros [Ra Rb] N T. assert (N' := N). rewrite link_is in N'. assert (Nd : ~ Desync_on (D t)) by tauto. assert (Nu : forall c, ~ Desync_on (U t c)) by (intros c X; apply N'; eauto).
  rewrite (side_desync _ fair_dn) in Nd. assert (Md : Is_made (D t) x p) by (exact (f_cause _ fair_dn ltac:(tauto) _ _ _ T)).
  destruct (rec_there _ _ _ R Md) as ([l|] & Rl); [|destruct (Ra _ _ Rl)]. exists l. split; [exact Rl|]. intros c y p' I. assert (Dr : drew_ t x p c y p') by now exists l.
  assert (Ml : Is_made (U t c) y p') by (apply (g_known _ Lb _ _ _ (jrun_up _ c R) (proj2 G c)); [intros X; apply (Nu c), (side_desync _ (fair_up c)); now right|exact (drew_came _ _ _ _ _ _ R Dr)]).
  assert (Sh := fun c q j i => sent_for_asked t c q j i R).
  destruct Ml as [(q' & F)|Z]; [|destruct (chain_there _ _ _ fair_dn fair_up Sh _ _ _ _ _ _ _ N T Dr Z)]. destruct (f_req _ (fair_up c) _ _ _ F) as (j & A & _).
  destruct (sent_there _ _ _ R (ex_intro _ q' A)) as ([o|] & So); [|destruct (Rb _ _ So)]. exists q', j. split; [exact F|]. split; [exact A|]. now rewrite <- (chain_right _ _ _ fair_dn fair_up Sh _ _ _ _ _ _ _ _ _ _ N T Dr F A So).
Qed.
(** Where nothing is on record nothing is found wrong with it: that there
    is no desync is not that the source is right. *)
Theorem no_record_no_word : (forall x p l, Rec_of t x p (Some l) -> l = []) -> ~ Misdrawn (D t) (U t) (snt_ t) (drew_ t).
Proof. intros H (x & p & q & i & c & y & p' & _ & _ & (l & Rl & I) & _). now rewrite (H _ _ _ Rl) in I. Qed.
End Of.

(** ** What has happened stays *)
Lemma drew_more t t' x p c y p' : drew_ t x p c y p' -> drew_ (t ++ t') x p c y p'.
Proof. intros (l & H & I). exists l. split; [now apply rec_app|exact I]. Qed.
Lemma parts_more {L X} (s s' : side L X) f : Grows s s' -> Parts_of s f -> Parts_of s' f.
Proof.
  intros Gr H. inversion H as [f0 F|x p n T|x p q F|x p F]; subst; [apply P_wire; inversion F; subst; constructor; now apply (gr_facts _ _ Gr)|apply P_take; now apply (gr_takes _ _ Gr)|apply P_for; now apply (gr_for _ _ Gr)|apply P_none; now apply (gr_none _ _ Gr)].
Qed.
Theorem link_more t t' : JRun (t ++ t') -> forall f, Link_facts t f -> Link_facts (t ++ t') f.
Proof.
  intros R f H. pose proof (dn_grows _ _ R) as Gd. pose proof (fun c => up_grows _ _ c R) as Gu.
  assert (W : forall f, Whole (D t) (U t) (snt_ t) (drew_ t) f -> Whole (D (t ++ t')) (U (t ++ t')) (snt_ (t ++ t')) (drew_ (t ++ t')) f).
  { clear f H. intros f H. unfold Whole, Whole_run in *.
    assert (S : forall h f, side_ (Parts_of (D t)) (fun c => Parts_of (U t c)) h f -> side_ (Parts_of (D (t ++ t'))) (fun c => Parts_of (U (t ++ t') c)) h f).
    { intros [c|] g Hg; cbn [side_] in *; inversion Hg; subst; constructor; first [eapply parts_more; [exact (Gu c)|eassumption]|eapply parts_more; [exact Gd|eassumption]]. }
    inversion H as [h c X|h m q X|h m X|h m w X|m r X|m X]; subst f; clear H; [apply J_says|apply J_answers|apply J_stray|apply J_exits|apply J_relays|apply J_own]; try (now apply S).
    - inversion X as [m0 i c p Gv|c q i a0 Se As|]; subst.
      + apply (M_rsp _ _ _ _ i). destruct Gv as (x & p0 & q & c' & y & p' & E1 & F & A & Dr & E2). exists x, p0, q, c', y, p'. repeat split; auto; [exact (gr_for _ _ Gd _ _ _ F)|exact (gr_asked _ _ Gd _ _ A)|now apply drew_more].
      + apply (M_req _ _ _ _ _ i); [destruct Se as (q0 & j & E & A & S'); exists q0, j; repeat split; auto; [exact (gr_asked _ _ (Gu c) _ _ A)|now apply sent_app]|destruct As as (q0 & E & A); exists q0; split; [exact E|exact (gr_asked _ _ Gd _ _ A)]].
    - inversion X as [| |c q Se]; subst. apply M_own. destruct Se as (q0 & j & E & A & S'). exists q0, j. repeat split; auto; [exact (gr_asked _ _ (Gu c) _ _ A)|now apply sent_app]. }
  inversion H as [f0 X|l p n X|l p X]; subst; [apply U_old; inversion X; subst; constructor; now apply W|apply U_took|apply U_none].
  - destruct l as [[c|] [[x|x]|[x|x]]]; cbn [Took_w] in *; try tauto; destruct X as [E X]; (split; [exact E|]); [exact (gr_took _ _ (Gu c) _ _ _ X)|exact (gr_took _ _ Gd _ _ _ X)].
  - destruct l as [[c|] [[x|x]|[x|x]]]; cbn [Unsent_w] in *; try tauto; [exact (gr_unsent _ _ (Gu c) _ _ X)|exact (gr_unsent _ _ Gd _ _ X)].
Qed.
Theorem link_stays t t' : JRun (t ++ t') -> Goods (t ++ t') -> (~ Core (Link_facts t) -> ~ Core (Link_facts (t ++ t'))) /\ (Core (Link_facts (t ++ t')) -> ~ Link_desync t).
Proof.
  intros R G. pose proof (link_more _ _ R) as M. split; [intros N C; exact (N (core_less _ _ M C))|]. intros C. apply (link_exact _ (jrun_front _ _ R) (goods_front _ _ G)). exact (core_less _ _ M C).
Qed.
(** By the definition of a desync alone. *)
Lemma side_stays {L X} (s s' : side L X) : Grows s s' -> Fair s -> Fair s' -> (Desync (s_deeds s) -> Desync (s_deeds s')) -> Desync_on s -> Desync_on s'.
Proof.
  intros Gr F F' W D0. apply (side_desync _ F'). apply (side_desync _ F) in D0. unfold Acts_of in *. rewrite (acts_desync _ _ _ _ (f_plain _ F)) in D0. rewrite (acts_desync _ _ _ _ (f_plain _ F')).
  destruct D0 as [[D0|(x & p & n & T & H)]|(l & p & n & T & N)]; [left; left; exact (W D0)|left; right; exists x, p, n; split; [exact (gr_takes _ _ Gr _ _ _ T)|]|right; exists l, p, n; split; [exact (gr_took _ _ Gr _ _ _ T)|exact (gr_unsent _ _ Gr _ _ N)]].
  destruct H as [Z|(q & j & Fq & A & Ne)]; [left; exact (gr_none _ _ Gr _ _ Z)|right; exists q, j; split; [exact (gr_for _ _ Gr _ _ _ Fq)|split; [exact (gr_asked _ _ Gr _ _ A)|exact Ne]]].
Qed.
Theorem desync_stays t t' : JRun (t ++ t') -> Goods (t ++ t') -> Link_desync t -> Link_desync (t ++ t').
Proof.
  intros R G D0. pose proof (jrun_front _ _ R) as R0. pose proof (goods_front _ _ G) as G0. pose proof (dn_grows _ _ R) as Gd. pose proof (fun c => up_grows _ _ c R) as Gu.
  apply (link_is _ R G). apply (link_is _ R0 G0) in D0 as [D0|[(c & D0)|(x & p & q & i & c & y & p' & F & A & Dr & H)]].
  - left. refine (side_stays _ _ Gd (fair_dn _ R0 G0) (fair_dn _ R G) _ D0). pose proof (jrun_dn _ R) as Rd. pose proof (proj1 G) as Gg. rewrite dn_app in *. exact (g_desync_stays _ La _ _ Rd Gg).
  - right. left. exists c. refine (side_stays _ _ (Gu c) (fair_up _ R0 G0 c) (fair_up _ R G c) _ D0). pose proof (jrun_up _ c R) as Rd. pose proof (proj2 G c) as Gg. rewrite ups_app in *. exact (g_desync_stays _ Lb _ _ Rd Gg).
  - right. right. exists x, p, q, i, c, y, p'. split; [exact (gr_for _ _ Gd _ _ _ F)|]. split; [exact (gr_asked _ _ Gd _ _ A)|]. split; [now apply drew_more|].
    destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [left; exact (gr_none _ _ (Gu c) _ _ Z)|right]. exists q', j, o. split; [exact (gr_for _ _ (Gu c) _ _ _ F')|]. split; [exact (gr_asked _ _ (Gu c) _ _ A')|]. split; [now apply sent_app|exact Ne].
Qed.
Theorem link_settled t t' : JRun (t ++ t') -> (forall x p r r', Rec_of t x p r -> Rec_of (t ++ t') x p r' -> r' = r) /\ (forall c j r r', Sent_as t c j r -> Sent_as (t ++ t') c j r' -> r' = r) /\
  Grows (D t) (D (t ++ t')) /\ forall c, Grows (U t c) (U (t ++ t') c).
Proof.
  intros R. split; [intros x p r r' A B; exact (rec_one _ _ _ _ _ R B (rec_app _ t' _ _ _ A))|]. split; [intros c j r r' A B; exact (sent_one _ _ _ _ _ R B (sent_app _ t' _ _ _ A))|].
  split; [exact (dn_grows _ _ R)|intros c; exact (up_grows _ _ c R)].
Qed.

(** ** Nothing that a connection can do is left out *)
Inductive bev := BDn (e : g_base a) | BUp (c : nat) (e : g_base b).
Definition bdn (t : list bev) : list (g_base a) := flat_map (fun e => match e with BDn e => [e] | _ => [] end) t.
Definition bups (c : nat) (t : list bev) : list (g_base b) := flat_map (fun e => match e with BUp c' e => if c' =? c then [e] else [] | _ => [] end) t.
Definition silent_dn (w : list (g_ev a)) : list jev := map (fun e => JDn e (fun _ _ => None)) w.
Definition silent_up (c : nat) (w : list (g_ev b)) : list jev := map (fun e => JUp c e (fun _ => None)) w.
Lemma silent_dn_is w : dn (silent_dn w) = w /\ forall c, ups c (silent_dn w) = [].
Proof. induction w as [|e w [A B]]; [auto|]. split; [exact (f_equal (cons e) A)|exact B]. Qed.
Lemma silent_up_is c w : dn (silent_up c w) = [] /\ forall c', ups c' (silent_up c w) = if c =? c' then w else [].
Proof. induction w as [|e w [A B]]; [split; [reflexivity|intros c'; now destruct (c =? c')]|]. split; [exact A|]. intros c'. cbn. specialize (B c'). unfold ups, silent_up in B. rewrite B. now destruct (c =? c'). Qed.
Lemma silent_dn_run t w : JRun t -> g_run a (dn t ++ w) -> JRun (t ++ silent_dn w).
Proof.
  intros R. induction w as [|e w IH] using rev_ind; intros S; [cbn; now rewrite app_nil_r|]. unfold silent_dn. rewrite map_app, app_assoc. rewrite app_assoc in S. change (map _ w) with (silent_dn w). apply JR_dn; [exact (IH (g_front _ La _ _ S))|rewrite dn_app; now rewrite (proj1 (silent_dn_is w))|discriminate].
Qed.
Lemma silent_up_run t c w : JRun t -> g_run b (ups c t ++ w) -> JRun (t ++ silent_up c w).
Proof.
  intros R. induction w as [|e w IH] using rev_ind; intros S; [cbn; now rewrite app_nil_r|]. unfold silent_up. rewrite map_app, app_assoc. rewrite app_assoc in S. change (map _ w) with (silent_up c w). apply JR_up; [exact (IH (g_front _ Lb _ _ S))|rewrite ups_app; rewrite (proj2 (silent_up_is c w)), Nat.eqb_refl; exact S|discriminate].
Qed.
Theorem link_all m : (forall m1 m2, m = m1 ++ m2 -> g_base_run a (bdn m1) /\ forall c, g_base_run b (bups c m1)) -> exists t, JRun t /\ g_conn a (dn t) = bdn m /\ forall c, g_conn b (ups c t) = bups c m.
Proof.
  induction m as [|e m IH] using rev_ind; intros H; [exists []; split; [constructor|]; split; [exact (g_nothing _ La)|intros c; exact (g_nothing _ Lb)]|].
  destruct IH as (t & R & Ed & Eu); [intros m1 m2 ->; apply (H m1 (m2 ++ [e])); now rewrite app_assoc|]. destruct (H _ [] (eq_sym (app_nil_r _))) as [Hd Hu]. unfold bdn in Hd. rewrite flat_map_app in Hd. destruct e as [e|c e].
  - cbn in Hd. change (flat_map _ m) with (bdn m) in Hd. rewrite <- Ed in Hd. destruct (g_follow _ La _ _ (jrun_dn _ R) Hd) as (w & Rw & Ew). exists (t ++ silent_dn w). destruct (silent_dn_is w) as [A B].
    split; [exact (silent_dn_run _ _ R Rw)|]. rewrite dn_app, A. split; [rewrite Ew, Ed; unfold bdn; now rewrite flat_map_app|]. intros c. rewrite ups_app, B, app_nil_r, Eu. unfold bups. rewrite flat_map_app. cbn. now rewrite app_nil_r.
  - specialize (Hu c). unfold bups in Hu. rewrite flat_map_app in Hu. cbn in Hu. rewrite Nat.eqb_refl in Hu. cbn in Hu. change (flat_map _ m) with (bups c m) in Hu. rewrite <- Eu in Hu. destruct (g_follow _ Lb _ _ (jrun_up _ c R) Hu) as (w & Rw & Ew). exists (t ++ silent_up c w). destruct (silent_up_is c w) as [A B].
    split; [exact (silent_up_run _ _ _ R Rw)|]. rewrite dn_app, A, app_nil_r. split; [rewrite Ed; unfold bdn; rewrite flat_map_app; cbn; now rewrite app_nil_r|]. intros c'. rewrite ups_app, B. unfold bups. rewrite flat_map_app. cbn. destruct (Nat.eqb_spec c c') as [<-|N]; cbn; [now rewrite Ew, Eu|rewrite !app_nil_r; apply Eu].
Qed.
End Link.
