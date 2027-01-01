(** * FS-S10-D: SD 2.2, for a connection and through an intermediary
      (S10-D06, S10-D07)

    The executions are those of SD 2.1 ([TRLink.JRun]), with their records:
    what an octet was taken from, and what a request upstream was sent for.
    What is new is only what is read off a connection: [FSCandSide.side22]
    for HTTP/1.1, [FSH3Side.side3o] for HTTP/3, and for HTTP/2 what it was.
    So the two versions speak of the same execution [t].

    - [Wider]: what is asked of the new reading of a connection: a request
      or the source of a response that was there is there, and the octets
      that were made are the same ones;
    - [Early]: the intermediary took octets of the response to a request
      upstream before it had begun that request.  Over HTTP/3 the stream may
      be there already.  SD 2.1 took such a response for one to no request;
      here it has one, but one that was sent for nobody when its answer was
      passed on.  So that it is not missed, [SentF] has it on record as the
      intermediary's own.  Every other record is what it was;
    - [FL_desync], [FL_facts]; [finalg_exact]: the core holds exactly where
      there is no desync; [finalg_is]: that is one on a connection, or a
      wrong taking, or [Early]; [finalg_source], [finalg_more],
      [finalg_stays].  [unbegun_early]: a taking from the response to a
      request that is still not begun is never lost;
    - [Ahead_drawn]: an answer to the client was taken from a response that
      SD 2.1 had for none and that is for a request here; [Newly]: an
      answer which SD 2.1 had for none, and which is for a request here, was
      taken from a wrong one;
    - [finalg_split]: SD 2.1 or [Newly], exactly where SD 2.2 or a
      difference on a connection or [Ahead_drawn].  Both ways: what is
      withdrawn, and what is found besides.  [newly_old]: if an octet of
      that answer is used, then SD 2.1 has a desync too.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRCross TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRLink FSJoin.
Import ListNotations.
Set Default Goal Selector "!".

Lemma ex_dec {A} (P : A -> Prop) l : (forall x, P x \/ ~ P x) -> (exists x, In x l /\ P x) \/ ~ exists x, In x l /\ P x.
Proof.
  intros D. induction l as [|x l [(y & I & H)|N]]; [right; intros (x & [] & _)|left; exists y; split; [now right|exact H]|].
  destruct (D x) as [H|H]; [left; exists x; split; [now left|exact H]|right; intros (y & [<-|I] & Y); [exact (H Y)|apply N; eauto]].
Qed.

Record Wider (g : engine) (s : list (g_ev g) -> side (g_L g) (g_X g)) : Prop := {
  wd_asked : forall t q j, s_deeds (g_side g t) (Asked q j) -> s_deeds (s t) (Asked q j);
  wd_for : forall t x p q, s_for (g_side g t) x p q -> s_for (s t) x p q;
  wd_none : forall t x p, s_none (s t) x p -> s_none (g_side g t) x p;
  wd_takes : forall t x p n, s_takes (s t) x p n <-> s_takes (g_side g t) x p n;
  wd_made : forall t x p, g_run g t -> Is_made (s t) x p -> Is_made (g_side g t) x p;
  wd_back : forall t x p, g_run g t -> Is_made (g_side g t) x p -> Is_made (s t) x p;
  wd_few : forall t, g_run g t -> exists l, forall x p, Is_made (g_side g t) x p -> In (x, p) l }.

Section Final.
Variables (a b : engine) (sa : list (g_ev a) -> side (g_L a) (g_X a)) (sb : list (g_ev b) -> side (g_L b) (g_X b)).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Hypothesis La' : Lawful (with_side a sa).
Hypothesis Lb' : Lawful (with_side b sb).
Hypothesis Wa : Wider a sa.
Hypothesis Wb : Wider b sb.
Local Abbreviation D t := (sa (dn a b t)).
Local Abbreviation U t := (fun c => sb (ups a b c t)).
Local Abbreviation D0 t := (g_side a (dn a b t)).
Local Abbreviation U0 t := (fun c => g_side b (ups a b c t)).

(** ** Taken before the request was begun *)
Definition Early_at (l : list (g_ev a)) (e : g_ev a) (ds : g_X a -> nat -> option (list (nat * (g_X b * nat)))) (u : list (g_ev b)) (c j : nat) : Prop :=
  exists x p l0 y p' q', New_made a l e x p /\ (exists q, s_for (sa (l ++ [e])) x p q) /\ ds x p = Some l0 /\ In (c, (y, p')) l0 /\ s_for (sb u) y p' q' /\ s_deeds (sb u) (Asked q' j) /\ ~ Is_asked (g_side b u) j.
Definition Early (t : list (jev a b)) (c j : nat) : Prop := exists t1 e ds t2, t = t1 ++ JDn a b e ds :: t2 /\ Early_at (dn a b t1) e ds (ups a b c t1) c j.
(** What a request was sent for, with that. *)
Definition SentF (t : list (jev a b)) (c j : nat) (o : Origin nat) : Prop := Early t c j /\ o = ProxyOwn \/ ~ Early t c j /\ snt_ a b t c j o.
Definition FL_facts (t : list (jev a b)) := Relay_facts (D t) (U t) (SentF t) (drew_ a b t).
Definition FL_desync (t : list (jev a b)) : Prop := Relay_desync (D t) (U t) (SentF t) (drew_ a b t).
Definition FL_mis (t : list (jev a b)) : Prop := Misdrawn (D t) (U t) (SentF t) (drew_ a b t).

Lemma early_more t t' c j : Early t c j -> Early (t ++ t') c j.
Proof. intros (t1 & e & ds & t2 & -> & H). exists t1, e, ds, (t2 ++ t'). split; [now rewrite <- app_assoc|exact H]. Qed.
Lemma sent_asked t c j r : JRun a b t -> Sent_as a b t c j r -> Is_asked (U0 t c) j.
Proof.
  intros R (t1 & e & o & t2 & -> & [M _] & _). change (JUp a b c e o :: t2) with ([JUp a b c e o] ++ t2) in *. rewrite app_assoc in *. pose proof (up_grows _ _ Lb _ _ c R) as G. cbn beta in G.
  refine (asked_grows _ _ _ G _). rewrite (ups_app _ _ c t1). cbn [ups flat_map]. rewrite Nat.eqb_refl, app_nil_r. exact M.
Qed.
(** Once a request is on record as sent, it is settled. *)
Lemma early_back t t' c j r : JRun a b (t ++ t') -> Sent_as a b t c j r -> Early (t ++ t') c j -> Early t c j.
Proof.
  intros R S (t1 & e & ds & t2 & E & H). pose proof (sent_asked _ _ _ _ (jrun_front _ _ _ _ R) S) as A. apply app_eq_app in E as (w & [[-> E]|[-> E]]).
  - destruct w as [|x w]; cbn in E; [|injection E as <- _; exists t1, e, ds, w; auto]. rewrite app_nil_r in A. destruct H as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & N). destruct (N A).
  - exfalso. destruct H as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & N). apply N. rewrite E, app_assoc in R. apply jrun_front in R. exact (asked_grows _ _ _ (up_grows _ _ Lb _ _ c R) A).
Qed.
Lemma sentf_more t t' c j o : JRun a b (t ++ t') -> SentF t c j o -> SentF (t ++ t') c j o.
Proof. intros R [[E ->]|[N S]]; [left; split; [now apply early_more|reflexivity]|right]. split; [intros E; exact (N (early_back _ _ _ _ _ R S E))|now apply sent_app]. Qed.
Lemma sentf_one t c j o o' : JRun a b t -> SentF t c j o -> SentF t c j o' -> o = o'.
Proof. intros R [[E ->]|[N S]] [[E' ->]|[N' S']]; [reflexivity|destruct (N' E)|destruct (N E')|exact (snt_one _ _ Lb _ _ _ _ _ R S S')]. Qed.
Lemma wide_is_asked {g s} (K : Wider g s) t j : Is_asked (g_side g t) j -> Is_asked (s t) j.
Proof. intros (q & H). exists q. exact (wd_asked _ _ K _ _ _ H). Qed.
Lemma sentf_asked t c q j i : JRun a b t -> s_deeds (U t c) (Asked q j) -> SentF t c j (ClientRequest i) -> exists q', s_deeds (D t) (Asked q' i).
Proof.
  intros R _ [[_ [=]]|[_ S]]. destruct (sent_asked _ _ _ _ R S) as (q0 & A). exact (wide_is_asked Wa _ _ (sent_for_asked _ _ La _ _ _ _ _ R A S)).
Qed.

(** ** The core and the desync *)
Section Of.
Variable t : list (jev a b).
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
Lemma fairf_dn : Fair (D t). Proof. exact (g_fair _ La' _ (jrun_dn _ _ La _ R) (proj1 G)). Qed.
Lemma fairf_up c : Fair (U t c). Proof. exact (g_fair _ Lb' _ (jrun_up _ _ Lb _ c R) (proj2 G c)). Qed.
Theorem finalg_exact : Core (FL_facts t) <-> ~ FL_desync t.
Proof. exact (relay_exact _ _ _ fairf_dn fairf_up (fun c j o o' => sentf_one t c j o o' R) (fun c q j i => sentf_asked t c q j i R) _). Qed.
Theorem finalg_by : FL_desync t <-> Desync_on (D t) \/ (exists c, Desync_on (U t c)) \/ FL_mis t.
Proof. exact (relay_is _ _ _ fairf_dn fairf_up (fun c q j i => sentf_asked t c q j i R) _). Qed.
End Of.

(** *** [Early] can be told *)
Lemma for_asked_dec t y p j : g_run b t -> g_good b t -> (exists q, s_for (sb t) y p q /\ s_deeds (sb t) (Asked q j)) \/ ~ exists q, s_for (sb t) y p q /\ s_deeds (sb t) (Asked q j).
Proof.
  intros R G. pose proof (g_fair _ Lb' t R G) as F. cbn [with_side g_side] in F. destruct (g_made_dec _ Lb' t y p R) as [[(q & H)|Z]|N]; cbn [with_side g_side] in *.
  - destruct (f_req _ F _ _ _ H) as (i & A & U1 & _). destruct (Nat.eq_dec j i) as [->|Ne]; [left; eauto|right]. intros (q' & H' & A'). rewrite <- (f_for _ F _ _ _ _ H H') in A'. exact (Ne (U1 _ A')).
  - right. intros (q & H & _). exact (f_not _ F _ _ _ H Z).
  - right. intros (q & H & _). apply N. left. eauto.
Qed.
Lemma early_at_dec l e ds u c j : g_run a (l ++ [e]) -> g_good a (l ++ [e]) -> g_run b u -> g_good b u -> Early_at l e ds u c j \/ ~ Early_at l e ds u c j.
Proof.
  intros R G Ru Gu. destruct (wd_few _ _ Wa _ R) as (xs & Few). destruct (g_asked_dec _ Lb u j Ru) as [A|A]; [right; intros (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & N); exact (N A)|].
  set (P := fun z : g_X a * nat => New_made a l e (fst z) (snd z) /\ (exists q, s_for (sa (l ++ [e])) (fst z) (snd z) q) /\ exists l0, ds (fst z) (snd z) = Some l0 /\ exists w, In w l0 /\ fst w = c /\ exists q', s_for (sb u) (fst (snd w)) (snd (snd w)) q' /\ s_deeds (sb u) (Asked q' j)).
  assert (Dc : forall z, P z \/ ~ P z).
  { intros (x & p). unfold P. cbn [fst snd].
    destruct (g_made_dec _ La (l ++ [e]) x p R) as [M1|M1]; [|right; intros ([X _] & _); exact (M1 X)]. destruct (g_made_dec _ La l x p (g_front _ La _ _ R)) as [M0|M0]; [right; intros ([_ X] & _); exact (X M0)|].
    pose proof (g_fair _ La' _ R G) as F. cbn [with_side g_side] in F.
    destruct (wd_back _ _ Wa _ _ _ R M1) as [Fo|Z]; [|right; intros (_ & (q & X) & _); exact (f_not _ F _ _ _ X Z)].
    destruct (ds x p) as [l0|]; [|right; intros (_ & _ & l1 & X & _); discriminate X].
    destruct (ex_dec (fun w : nat * (g_X b * nat) => fst w = c /\ exists q', s_for (sb u) (fst (snd w)) (snd (snd w)) q' /\ s_deeds (sb u) (Asked q' j)) l0) as [X|X].
    - intros (c' & y & p'). cbn [fst snd]. destruct (Nat.eq_dec c' c) as [->|Nc]; [|right; intros [Q _]; exact (Nc Q)]. destruct (for_asked_dec u y p' j Ru Gu) as [Y|Y]; [left; auto|right; intros [_ Q]; exact (Y Q)].
    - left. split; [split; assumption|]. split; [exact Fo|]. exists l0. auto.
    - right. intros (_ & _ & l1 & [= <-] & Y). exact (X Y). }
  destruct (ex_dec P xs Dc) as [((x & p) & _ & N & Fo & l0 & E & (c' & y & p') & I & Ec & q' & H & A')|N]; cbn [fst snd] in *.
  - left. subst c'. exists x, p, l0, y, p', q'. auto 9.
  - right. intros (x & p & l0 & y & p' & q' & H1 & H2 & H3 & H4 & H5 & H6 & _). apply N. exists (x, p). split; [exact (Few _ _ (proj1 H1))|]. unfold P. cbn [fst snd]. split; [exact H1|]. split; [exact H2|]. exists l0. split; [exact H3|]. exists (c, (y, p')). cbn. eauto 6.
Qed.
Theorem early_dec t c j : JRun a b t -> Goods a b t -> Early t c j \/ ~ Early t c j.
Proof.
  induction 1 as [|t e ds R IH S C|t c' e o R IH S C]; intros G.
  - right. intros ([|? ?] & ? & ? & ? & E & _); discriminate E.
  - pose proof (goods_front _ _ La Lb _ _ G) as G0. destruct (IH G0) as [E|N]; [left; now apply early_more|].
    assert (Ge : g_good a (dn a b t ++ [e])) by (destruct G as [X _]; now rewrite dn_app in X).
    destruct (early_at_dec (dn a b t) e ds (ups a b c t) c j S Ge (jrun_up _ _ Lb _ c R) (proj2 G0 c)) as [X|X]; [left; exists t, e, ds, []; auto|right].
    intros (t1 & e1 & ds1 & t2 & E & H). destruct t2 as [|z t2] using rev_ind; [apply app_inj_tail in E as [-> E]; injection E as -> ->; exact (X H)|]. clear IHt2. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. apply N. exists t1, e1, ds1, t2. auto.
  - pose proof (goods_front _ _ La Lb _ _ G) as G0. destruct (IH G0) as [E|N]; [left; now apply early_more|right].
    intros (t1 & e1 & ds1 & t2 & E & H). destruct t2 as [|z t2] using rev_ind; [apply app_inj_tail in E as [_ E]; discriminate E|]. clear IHt2. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. apply N. exists t1, e1, ds1, t2. auto.
Qed.

(** ** What has happened stays *)
Lemma dnf_grows t t' : JRun a b (t ++ t') -> Grows (D t) (D (t ++ t')).
Proof. intros R. pose proof (jrun_dn _ _ La _ R) as Rd. rewrite dn_app in *. exact (g_grows _ La' _ _ Rd). Qed.
Lemma upf_grows t t' c : JRun a b (t ++ t') -> Grows (U t c) (U (t ++ t') c).
Proof. intros R. pose proof (jrun_up _ _ Lb _ c R) as Rd. cbn beta. rewrite ups_app in *. exact (g_grows _ Lb' _ _ Rd). Qed.
Theorem finalg_more t t' : JRun a b (t ++ t') -> forall f, FL_facts t f -> FL_facts (t ++ t') f.
Proof.
  intros R f H. pose proof (dnf_grows _ _ R) as Gd. pose proof (fun c => upf_grows _ _ c R) as Gu.
  assert (Wh : forall f, TRRelay.Whole (D t) (U t) (SentF t) (drew_ a b t) f -> TRRelay.Whole (D (t ++ t')) (U (t ++ t')) (SentF (t ++ t')) (drew_ a b (t ++ t')) f).
  { clear f H. intros f H. unfold TRRelay.Whole, Whole_run in *.
    assert (S : forall h f, side_ (Parts_of (D t)) (fun c => Parts_of (U t c)) h f -> side_ (Parts_of (D (t ++ t'))) (fun c => Parts_of (U (t ++ t') c)) h f).
    { intros [c|] g Hg; cbn [side_] in *; inversion Hg; subst; constructor; first [eapply parts_more; [exact (Gu c)|eassumption]|eapply parts_more; [exact Gd|eassumption]]. }
    inversion H as [h c X|h m q X|h m X|h m w X|m r X|m X]; subst f; clear H; [apply J_says|apply J_answers|apply J_stray|apply J_exits|apply J_relays|apply J_own]; try (now apply S).
    - inversion X as [m0 i c p Gv|c q i a0 Se As|]; subst.
      + apply (M_rsp _ _ _ _ i). destruct Gv as (x & p0 & q & c' & y & p' & E1 & F & A & Dr & E2). exists x, p0, q, c', y, p'. repeat split; auto; [exact (gr_for _ _ Gd _ _ _ F)|exact (gr_asked _ _ Gd _ _ A)|now apply drew_more].
      + apply (M_req _ _ _ _ _ i); [destruct Se as (q0 & j & E & A & S'); exists q0, j; repeat split; auto; [exact (gr_asked _ _ (Gu c) _ _ A)|now apply sentf_more]|destruct As as (q0 & E & A); exists q0; split; [exact E|exact (gr_asked _ _ Gd _ _ A)]].
    - inversion X as [| |c q Se]; subst. apply M_own. destruct Se as (q0 & j & E & A & S'). exists q0, j. repeat split; auto; [exact (gr_asked _ _ (Gu c) _ _ A)|now apply sentf_more]. }
  inversion H as [f0 X|l p n X|l p X]; subst; [apply U_old; inversion X; subst; constructor; now apply Wh|apply U_took|apply U_none].
  - destruct l as [[c|] [[x|x]|[x|x]]]; cbn [Took_w] in *; try tauto; destruct X as [E X]; (split; [exact E|]); [exact (gr_took _ _ (Gu c) _ _ _ X)|exact (gr_took _ _ Gd _ _ _ X)].
  - destruct l as [[c|] [[x|x]|[x|x]]]; cbn [Unsent_w] in *; try tauto; [exact (gr_unsent _ _ (Gu c) _ _ X)|exact (gr_unsent _ _ Gd _ _ X)].
Qed.
Lemma mis_more t t' : JRun a b (t ++ t') -> FL_mis t -> FL_mis (t ++ t').
Proof.
  intros R (x & p & q & i & c & y & p' & F & A & Dr & H). pose proof (dnf_grows _ _ R) as Gd. pose proof (fun c => upf_grows _ _ c R) as Gu.
  exists x, p, q, i, c, y, p'. split; [exact (gr_for _ _ Gd _ _ _ F)|]. split; [exact (gr_asked _ _ Gd _ _ A)|]. split; [now apply drew_more|].
  destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [left; exact (gr_none _ _ (Gu c) _ _ Z)|right]. exists q', j, o. split; [exact (gr_for _ _ (Gu c) _ _ _ F')|]. split; [exact (gr_asked _ _ (Gu c) _ _ A')|]. split; [now apply sentf_more|exact Ne].
Qed.
Theorem finalg_stays t t' : JRun a b (t ++ t') -> Goods a b (t ++ t') -> FL_desync t -> FL_desync (t ++ t').
Proof.
  intros R G D1. pose proof (jrun_front _ _ _ _ R) as R0. pose proof (goods_front _ _ La Lb _ _ G) as G0. pose proof (dnf_grows _ _ R) as Gd. pose proof (fun c => upf_grows _ _ c R) as Gu.
  apply (finalg_by _ R G). apply (finalg_by _ R0 G0) in D1 as [D1|[(c & D1)|D1]]; [left|right; left; exists c|right; right; exact (mis_more _ _ R D1)].
  - refine (side_stays _ _ Gd (fairf_dn _ R0 G0) (fairf_dn _ R G) _ D1). pose proof (jrun_dn _ _ La _ R) as Rd. pose proof (proj1 G) as Gg. rewrite dn_app in *. exact (g_desync_stays _ La' _ _ Rd Gg).
  - refine (side_stays _ _ (Gu c) (fairf_up _ R0 G0 c) (fairf_up _ R G c) _ D1). pose proof (jrun_up _ _ Lb _ c R) as Rd. pose proof (proj2 G c) as Gg. cbn beta. rewrite ups_app in *. exact (g_desync_stays _ Lb' _ _ Rd Gg).
Qed.

(** ** [Early] is a wrong taking *)
Lemma new_rec t1 e ds t2 x p l0 : New_made a (dn a b t1) e x p -> ds x p = Some l0 -> Rec_of a b (t1 ++ JDn a b e ds :: t2) x p (Some l0).
Proof. intros M E. exists t1, e, ds, t2. auto. Qed.
Theorem early_mis t c j : JRun a b t -> Goods a b t -> Early t c j -> FL_mis t.
Proof.
  intros R G E0. assert (E1 := E0). destruct E1 as (t1 & e & ds & t2 & E & x & p & l0 & y & p' & q' & M & (q & F) & El & I & F' & A' & _).
  assert (Ed : t = (t1 ++ [JDn a b e ds]) ++ t2) by (rewrite <- app_assoc; exact E). assert (Q : dn a b (t1 ++ [JDn a b e ds]) = dn a b t1 ++ [e]) by (rewrite dn_app; reflexivity).
  rewrite Ed in R. pose proof (dnf_grows _ _ R) as Gd. rewrite Q in Gd. rewrite <- Ed in R, Gd. assert (R' := R). rewrite E in R'. pose proof (upf_grows _ _ c R') as Gu. cbn beta in Gu. rewrite <- E in Gu.
  pose proof (gr_for _ _ Gd _ _ _ F) as Ft. destruct (f_req _ (fairf_dn _ R G) _ _ _ Ft) as (i & A & _). exists x, p, q, i, c, y, p'. split; [exact Ft|]. split; [exact A|].
  split; [exists l0; split; [rewrite E; now apply new_rec|exact I]|]. right. exists q', j, ProxyOwn. split; [exact (gr_for _ _ Gu _ _ _ F')|]. split; [exact (gr_asked _ _ Gu _ _ A')|]. split; [left; auto|discriminate].
Qed.
(** The same, by the records as they are. *)
Definition FL_mis0 (t : list (jev a b)) : Prop := Misdrawn (D t) (U t) (snt_ a b t) (drew_ a b t).
Theorem finalg_mis t : JRun a b t -> Goods a b t -> (FL_mis t <-> FL_mis0 t \/ exists c j, Early t c j).
Proof.
  intros R G. split.
  - intros (x & p & q & i & c & y & p' & F & A & Dr & H). destruct H as [Z|(q' & j & o & F' & A' & [[E _]|[_ S]] & Ne)]; [left|right; eauto|left]; exists x, p, q, i, c, y, p'; repeat (split; [assumption|]); [now left|right; exists q', j, o; auto].
  - intros [(x & p & q & i & c & y & p' & F & A & Dr & H)|(c & j & E)]; [|exact (early_mis _ _ _ R G E)]. destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [exists x, p, q, i, c, y, p'; auto 6|].
    destruct (early_dec t c j R G) as [E|N]; [exact (early_mis _ _ _ R G E)|]. exists x, p, q, i, c, y, p'. repeat (split; [assumption|]). right. exists q', j, o. repeat (split; [assumption|]). split; [right; auto|exact Ne].
Qed.
Theorem finalg_is t : JRun a b t -> Goods a b t -> (FL_desync t <-> Desync_on (D t) \/ (exists c, Desync_on (U t c)) \/ FL_mis0 t \/ exists c j, Early t c j).
Proof. intros R G. rewrite (finalg_by _ R G), (finalg_mis _ R G). reflexivity. Qed.

(** ** The source is there, and it is the right one *)
Lemma drawn_when t x p l0 c y p' : Rec_of a b t x p (Some l0) -> In (c, (y, p')) l0 -> JRun a b t -> exists t1 e ds t2, t = t1 ++ JDn a b e ds :: t2 /\ New_made a (dn a b t1) e x p /\ ds x p = Some l0 /\ g_came b (ups a b c t1) y p'.
Proof.
  intros (t1 & e & ds & t2 & -> & M & E) I R. exists t1, e, ds, t2. split; [reflexivity|]. split; [exact M|]. split; [now symmetry|].
  change (JDn a b e ds :: t2) with ([JDn a b e ds] ++ t2) in R. rewrite app_assoc in R. apply jrun_front in R. inversion R as [Q|t0 e0 ds0 R0 S C Q|t0 c0 e0 o R0 S C Q]; [destruct t1; discriminate Q| |apply app_inj_tail in Q as [_ Q]; discriminate Q]. apply app_inj_tail in Q as [-> Q]. injection Q as -> ->.
  exact (C _ _ _ _ _ _ M (eq_sym E) I).
Qed.
(** What was taken from a response to a request which is still not begun
    is [Early]: that is not lost. *)
Theorem unbegun_early t x p c y p' q' j : JRun a b t -> Goods a b t -> drew_ a b t x p c y p' -> (exists q, s_for (D t) x p q) -> ~ Loose_on (U t c) -> s_for (U t c) y p' q' -> s_deeds (U t c) (Asked q' j) -> ~ Is_asked (U0 t c) j -> Early t c j.
Proof.
  intros R G (l0 & Rl & I) (q & Ft) Nl F A Y. pose proof (fairf_dn _ R G) as Fd. pose proof (fairf_up _ R G) as Fu.
  destruct (drawn_when _ _ _ _ _ _ _ Rl I R) as (t1 & e & ds & t2 & E & M & El & C1). exists t1, e, ds, t2. split; [exact E|].
  assert (R' := R). rewrite E in R'. pose proof (upf_grows _ _ c R') as Gu. pose proof (up_grows _ _ Lb _ _ c R') as Gu0. cbn beta in Gu, Gu0. rewrite <- E in Gu, Gu0. pose proof (jrun_up _ _ Lb _ c (jrun_front _ _ _ _ R')) as R1. assert (G' := G). rewrite E in G'. pose proof (proj2 (goods_front _ _ La Lb _ _ G') c) as G1.
  assert (Ed : t = (t1 ++ [JDn a b e ds]) ++ t2) by (rewrite <- app_assoc; exact E). assert (Q : dn a b (t1 ++ [JDn a b e ds]) = dn a b t1 ++ [e]) by (rewrite dn_app; reflexivity).
  assert (R2 := R). rewrite Ed in R2. pose proof (dnf_grows _ _ R2) as Gd. rewrite Q, <- Ed in Gd. pose proof (jrun_dn _ _ La _ (jrun_front _ _ _ _ R2)) as Rd. rewrite Q in Rd.
  assert (M1 : Is_made (sb (ups a b c t1)) y p').
  { apply (g_known _ Lb' _ _ _ R1 G1); [|exact C1]. intros (l1 & p1 & n1 & B1 & B2). apply Nl. exists l1, p1, n1. split; [exact (gr_took _ _ Gu _ _ _ B1)|exact (gr_unsent _ _ Gu _ _ B2)]. }
  destruct M1 as [(q1 & F1)|Z1]; [|destruct (f_not _ (Fu c) _ _ _ F (gr_none _ _ Gu _ _ Z1))]. destruct (f_req _ (g_fair _ Lb' _ R1 G1) _ _ _ F1) as (j1 & A1 & _). pose proof (gr_for _ _ Gu _ _ _ F1) as F2. rewrite <- (f_for _ (Fu c) _ _ _ _ F F2) in *.
  rewrite (f_owner _ (Fu c) _ _ _ A (gr_asked _ _ Gu _ _ A1)) in *. exists x, p, l0, y, p', q'. split; [exact M|]. split.
  - destruct (wd_back _ _ Wa _ _ _ Rd (proj1 M)) as [X|X]; [exact X|destruct (f_not _ Fd _ _ _ Ft (gr_none _ _ Gd _ _ X))].
  - split; [exact El|]. split; [exact I|]. split; [exact F1|]. split; [exact A1|]. intros X. exact (Y (asked_grows _ _ _ Gu0 X)).
Qed.
Theorem finalg_source t x p n : JRun a b t -> Goods a b t -> On_record a b t -> ~ FL_desync t -> s_takes (D t) x p n -> exists l, Rec_of a b t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ Is_asked (U0 t c) j /\ snt_ a b t c j (ClientRequest n).
Proof.
  intros R G [Ra Rb] N T. assert (N' := N). rewrite (finalg_is _ R G) in N'. assert (Nd : ~ Desync_on (D t)) by tauto. assert (Nu : forall c, ~ Desync_on (U t c)) by (intros c X; apply N'; eauto).
  rewrite (side_desync _ (fairf_dn _ R G)) in Nd. assert (Md : Is_made (D t) x p) by (exact (f_cause _ (fairf_dn _ R G) ltac:(tauto) _ _ _ T)). assert (Md0 := wd_made _ _ Wa _ _ _ (jrun_dn _ _ La _ R) Md).
  destruct (rec_there _ _ La _ _ _ R Md0) as ([l0|] & Rl); [|destruct (Ra _ _ Rl)]. exists l0. split; [exact Rl|]. intros c y p' I. assert (Dr : drew_ a b t x p c y p') by now exists l0.
  assert (Sh := fun c q j i => sentf_asked t c q j i R). pose proof (fairf_dn _ R G) as Fd. pose proof (fairf_up _ R G) as Fu.
  pose proof (drew_came _ _ Lb _ _ _ _ _ _ R Dr) as Ct.
  assert (Ml : Is_made (U t c) y p') by (apply (g_known _ Lb' _ _ _ (jrun_up _ _ Lb _ c R) (proj2 G c)); [intros X; apply (Nu c), (side_desync _ (Fu c)); now right|exact Ct]).
  destruct Ml as [(q' & F)|Z]; [|destruct (chain_there _ _ _ Fd Fu Sh _ _ _ _ _ _ _ N T Dr Z)]. destruct (f_req _ (Fu c) _ _ _ F) as (j & A & _). exists q', j. split; [exact F|]. split; [exact A|].
  assert (As : Is_asked (U0 t c) j).
  { destruct (g_asked_dec _ Lb _ j (jrun_up _ _ Lb _ c R)) as [Y|Y]; [exact Y|exfalso]. apply N'. right. right. right. exists c, j.
    assert (Ft : exists q, s_for (D t) x p q) by (destruct Md as [X|X]; [exact X|destruct Nd; left; unfold Acts_of; apply (acts_desync _ _ _ _ (f_plain _ Fd)); right; exists x, p, n; auto]).
    refine (unbegun_early t x p c y p' q' j R G Dr Ft _ F A Y). intros X. apply (Nu c), (side_desync _ (Fu c)). now right. }
  split; [exact As|]. destruct (sent_there _ _ Lb _ _ _ R As) as ([o|] & So); [|destruct (Rb _ _ So)].
  assert (Sf : SentF t c j o) by (right; split; [intros E; apply N'; right; right; right; eauto|exact So]). now rewrite <- (chain_right _ _ _ Fd Fu Sh _ _ _ _ _ _ _ _ _ _ N T Dr F A Sf).
Qed.

(** ** Against SD 2.1, of the same execution *)
Variables (Ea : list (g_ev a) -> Prop) (Eb : list (g_ev b) -> Prop).
Hypothesis Sa : forall t, g_run a t -> g_good a t -> (Desync_on (g_side a t) <-> Desync_on (sa t) \/ Ea t).
Hypothesis Sb : forall t, g_run b t -> g_good b t -> (Desync_on (g_side b t) <-> Desync_on (sb t) \/ Eb t).
Definition Ahead_drawn (t : list (jev a b)) : Prop := exists x p q i c y p' q', s_for (D0 t) x p q /\ s_deeds (D0 t) (Asked q i) /\ drew_ a b t x p c y p' /\ s_none (U0 t c) y p' /\ s_for (U t c) y p' q'.
Definition Newly (t : list (jev a b)) : Prop := exists x p q i c y p', s_none (D0 t) x p /\ s_for (D t) x p q /\ s_deeds (D t) (Asked q i) /\ drew_ a b t x p c y p' /\
  (s_none (U t c) y p' \/ exists q' j o, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ SentF t c j o /\ o <> ClientRequest i).
Lemma newly_found t : JRun a b t -> Goods a b t -> Newly t -> FL_desync t.
Proof. intros R G (x & p & q & i & c & y & p' & _ & F & A & Dr & H). apply (finalg_by _ R G). right. right. exists x, p, q, i, c, y, p'. auto. Qed.
Section Against.
Variable t : list (jev a b).
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
Local Abbreviation Fd := (fairf_dn t R G).
Local Abbreviation Fu := (fairf_up t R G).
Local Abbreviation Fd0 := (fair_dn _ _ La t R G).
Local Abbreviation Fu0 := (fair_up _ _ Lb t R G).
(** What was for the client's request by SD 2.1 is for the same one. *)
Lemma back_dn x p q q0 i : s_for (D t) x p q -> s_deeds (D t) (Asked q i) -> s_for (D0 t) x p q0 -> q0 = q /\ s_deeds (D0 t) (Asked q i).
Proof.
  intros F A F0. pose proof (f_for _ Fd _ _ _ _ F (wd_for _ _ Wa _ _ _ _ F0)) as <-. split; [reflexivity|]. destruct (f_req _ Fd0 _ _ _ F0) as (i0 & A0 & _). now rewrite (f_owner _ Fd _ _ _ A (wd_asked _ _ Wa _ _ _ A0)).
Qed.
(** A response for a request which was not begun was for none. *)
Lemma early_none t1 t2 c j y p' q' : t = t1 ++ t2 -> s_for (sb (ups a b c t1)) y p' q' -> s_deeds (sb (ups a b c t1)) (Asked q' j) -> ~ Is_asked (g_side b (ups a b c t1)) j -> s_none (U0 t c) y p'.
Proof.
  intros E F A N. assert (R1 := R). assert (G1 := G). rewrite E in R1, G1. pose proof (up_grows _ _ Lb _ _ c R1) as Gu0. cbn beta in Gu0. rewrite <- E in Gu0. apply (gr_none _ _ Gu0).
  pose proof (jrun_up _ _ Lb _ c (jrun_front _ _ _ _ R1)) as Ru. pose proof (proj2 (goods_front _ _ La Lb _ _ G1) c) as Gg. pose proof (g_fair _ Lb' _ Ru Gg) as F1. cbn [with_side g_side] in F1.
  destruct (wd_made _ _ Wb _ y p' Ru (or_introl (ex_intro _ q' F))) as [(q0 & F0)|Z]; [exfalso|exact Z]. rewrite <- (f_for _ F1 _ _ _ _ F (wd_for _ _ Wb _ _ _ _ F0)) in F0.
  destruct (f_req _ (g_fair _ Lb _ Ru Gg) _ _ _ F0) as (j0 & A0 & _). apply N. exists q'. now rewrite (f_owner _ F1 _ _ _ A (wd_asked _ _ Wb _ _ _ A0)).
Qed.
Theorem finalg_split : Link_desync a b t \/ Newly t <-> FL_desync t \/ Ea (dn a b t) \/ (exists c, Eb (ups a b c t)) \/ Ahead_drawn t.
Proof.
  pose proof (jrun_dn _ _ La _ R) as Rd. pose proof (fun c => jrun_up _ _ Lb _ c R) as Ru. split.
  - intros [L|L]; [|left; exact (newly_found _ R G L)]. apply (link_is _ _ La Lb _ R G) in L as [L|[(c & L)|(x & p & q & i & c & y & p' & F & A & Dr & H)]].
    + apply (Sa _ Rd (proj1 G)) in L as [L|L]; [left; apply (finalg_by _ R G); now left|auto].
    + apply (Sb _ (Ru c) (proj2 G c)) in L as [L|L]; [left; apply (finalg_by _ R G); right; left; eauto|eauto].
    + destruct H as [Z|(q' & j & o & F' & A' & S & Ne)].
      * destruct (wd_back _ _ Wb _ _ _ (Ru c) (or_intror Z)) as [(q' & F')|Z']; [right; right; right; exists x, p, q, i, c, y, p', q'; auto|left].
        apply (finalg_is _ R G). right. right. left. exists x, p, q, i, c, y, p'. split; [exact (wd_for _ _ Wa _ _ _ _ F)|]. split; [exact (wd_asked _ _ Wa _ _ _ A)|]. auto.
      * left. apply (finalg_is _ R G). right. right. left. exists x, p, q, i, c, y, p'. split; [exact (wd_for _ _ Wa _ _ _ _ F)|]. split; [exact (wd_asked _ _ Wa _ _ _ A)|]. split; [exact Dr|]. right. exists q', j, o.
        split; [exact (wd_for _ _ Wb _ _ _ _ F')|]. split; [exact (wd_asked _ _ Wb _ _ _ A')|auto].
  - intros [L|[L|[(c & L)|(x & p & q & i & c & y & p' & q' & F & A & Dr & Z & _)]]].
    + apply (finalg_by _ R G) in L as [L|[(c & L)|M]]; [left; apply (link_is _ _ La Lb _ R G); left; apply (Sa _ Rd (proj1 G)); now left|left; apply (link_is _ _ La Lb _ R G); right; left; exists c; apply (Sb _ (Ru c) (proj2 G c)); now left|].
      assert (K : forall x p q i c y p', s_for (D t) x p q -> s_deeds (D t) (Asked q i) -> drew_ a b t x p c y p' -> (s_none (U t c) y p' \/ exists q' j o, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ SentF t c j o /\ o <> ClientRequest i) ->
        (s_none (U0 t c) y p' \/ exists q' j o, s_for (U0 t c) y p' q' /\ s_deeds (U0 t c) (Asked q' j) /\ snt_ a b t c j o /\ o <> ClientRequest i) -> Link_desync a b t \/ Newly t).
      { intros x p q i c y p' F A Dr H H0. destruct (wd_made _ _ Wa _ _ _ Rd (or_introl (ex_intro _ q F))) as [(q0 & F0)|Z0]; [left|right; exists x, p, q, i, c, y, p'; auto 6].
        destruct (back_dn _ _ _ _ _ F A F0) as [-> A0]. apply (link_is _ _ La Lb _ R G). right. right. exists x, p, q, i, c, y, p'. auto. }
      assert (Ke : forall c j, Early t c j -> Link_desync a b t \/ Newly t).
      { intros c j E0. assert (E1 := E0). destruct E1 as (t1 & e & ds & t2 & E & x & p & l0 & y & p' & q' & M1 & (q & F) & El & I & F' & A' & N).
        assert (Ed : t = (t1 ++ [JDn a b e ds]) ++ t2) by (rewrite <- app_assoc; exact E). assert (Q : dn a b (t1 ++ [JDn a b e ds]) = dn a b t1 ++ [e]) by (rewrite dn_app; reflexivity).
        assert (R1 := R). rewrite Ed in R1. pose proof (dnf_grows _ _ R1) as Gd. rewrite Q, <- Ed in Gd. assert (R2 := R). rewrite E in R2. pose proof (upf_grows _ _ c R2) as Gu. cbn beta in Gu. rewrite <- E in Gu.
        pose proof (gr_for _ _ Gd _ _ _ F) as Ft. destruct (f_req _ Fd _ _ _ Ft) as (i & A & _).
        apply (K x p q i c y p' Ft A); [exists l0; split; [rewrite E; now apply new_rec|exact I]| |left; exact (early_none _ _ _ _ _ _ _ E F' A' N)].
        right. exists q', j, ProxyOwn. split; [exact (gr_for _ _ Gu _ _ _ F')|]. split; [exact (gr_asked _ _ Gu _ _ A')|]. split; [left; auto|discriminate]. }
      apply (finalg_mis _ R G) in M as [(x & p & q & i & c & y & p' & F & A & Dr & H)|(c & j & E0)].
      * destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [apply (K _ _ _ _ _ _ _ F A Dr); left; [exact Z|exact (wd_none _ _ Wb _ _ _ Z)]|].
        destruct (early_dec t c j R G) as [E|N].
        -- exact (Ke _ _ E).
        -- apply (K _ _ _ _ _ _ _ F A Dr); [right; exists q', j, o; repeat (split; [assumption|]); split; [right; auto|exact Ne]|].
           destruct (wd_made _ _ Wb _ _ _ (Ru c) (or_introl (ex_intro _ q' F'))) as [(q0 & F0)|Z]; [right|now left]. rewrite <- (f_for _ (Fu c) _ _ _ _ F' (wd_for _ _ Wb _ _ _ _ F0)) in F0. destruct (f_req _ (Fu0 c) _ _ _ F0) as (j0 & A0 & _).
           rewrite <- (f_owner _ (Fu c) _ _ _ A' (wd_asked _ _ Wb _ _ _ A0)) in A0. exists q', j, o. auto.
      * exact (Ke _ _ E0).
    + left. apply (link_is _ _ La Lb _ R G). left. apply (Sa _ Rd (proj1 G)). now right.
    + left. apply (link_is _ _ La Lb _ R G). right. left. exists c. apply (Sb _ (Ru c) (proj2 G c)). now right.
    + left. apply (link_is _ _ La Lb _ R G). right. right. exists x, p, q, i, c, y, p'. auto 6.
Qed.
End Against.
End Final.
