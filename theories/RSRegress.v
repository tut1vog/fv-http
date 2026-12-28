(** * RS-VI: what a candidate has to do with REF, whatever it is (RS59)

    [Shape] and [Ready] say of a history of an execution of REF, and of the
    fact that comes next, what is so, by membership alone: no store, no
    look-up and no verdict of a candidate is in them.  [always_ready]: they
    hold at each place of every history.

    - [regression]: a verdict that starts true and stays true along such
      steps accepts every history of every execution reached.
    - [Refuses]: what a candidate has to say no to.  It is not of REF, whose
      proxy never does it, and it is what [RSBit.yes_as_good] lacks:
      [yes_does_not_pass].
    - [early_passes]: [TREarly.EOK] passes both, from the interface alone.

    What this does not test.  [Passes V] is no proof that [V] is enough
    for safety: [Shape] has one request on a connection and the number 0 for
    each response, and [Refuses] is about one kind of mistake within that.
    An origin server that reads past the end of a request is not tried;
    none does in REF ([RSRight.answered_within]).  And the interface is for
    the facts as they are now: if a candidate gives [Answered] one more
    argument, say how much had been read, then [told], [Shape] and [Ready]
    have to be extended before anything here speaks of it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFClientConn HFServerConn RefClosed RefRelay.
From FvHttp Require RefUser RTSys.
From FvHttp Require Import RSRelay RSFacts RSCommit RSApart.
From FvHttp Require Import TRMach TREarly RSEarly.
Import ListNotations.
Set Default Goal Selector "!".

Record Shape (a : list fact) : Prop := {
  sh_sent : forall i c s e i' s' e', In (Sent i c s e) a -> In (Sent i' c s' e') a -> i = i' /\ s = s' /\ e = e';
  sh_began : forall c j s, In (Began c j s) a -> j = 0 /\ s = 0;
  sh_consumed : forall c j b, In (Consumed c j b) a -> j = 0 /\ exists i, In (Sent i c 0 b) a;
  sh_answered : forall c j s e j' s' e', In (Answered c j s e) a -> In (Answered c j' s' e') a -> j = 0 /\ s = 0 /\ j' = 0 /\ s' = 0 /\ e = e';
  sh_read : forall c n s e, In (Read_ c n s e) a -> n = 0 /\ s = 0 /\ In (Answered c 0 0 e) a;
  sh_settled : forall i x x', In x a -> In x' a -> settling i x -> settling i x' -> x = x' }.
Definition unsettled (a : list fact) i := forall x, In x a -> ~ settling i x.
Inductive Ready (a : list fact) : fact -> Prop :=
| Y_sent i c b : 0 < b -> (forall i' s e, ~ In (Sent i' c s e) a) -> Ready a (Sent i c 0 b)
| Y_began i c b : In (Sent i c 0 b) a -> (forall j s, ~ In (Began c j s) a) -> Ready a (Began c 0 0)
| Y_consumed i c b : In (Sent i c 0 b) a -> In (Began c 0 0) a -> (forall j b', ~ In (Consumed c j b') a) -> Ready a (Consumed c 0 b)
| Y_answered c e : 0 < e -> In (Began c 0 0) a -> (forall j s e', ~ In (Answered c j s e') a) -> Ready a (Answered c 0 0 e)
| Y_read c e : In (Answered c 0 0 e) a -> (forall n s e', ~ In (Read_ c n s e') a) -> Ready a (Read_ c 0 0 e)
| Y_use i c e : In (Read_ c 0 0 e) a -> unsettled a i -> Ready a (Use i c 0)
| Y_swap i c e : In (Read_ c 0 0 e) a -> unsettled a i -> Ready a (Swap i c 0)
| Y_own i : unsettled a i -> Ready a (Own i)
| Y_place_use i c e b : In (Use i c 0) a -> In (Read_ c 0 0 e) a -> In (Answered c 0 0 e) a -> In (Began c 0 0) a -> In (Sent i c 0 b) a -> Ready a (Place i)
| Y_place_made i : (exists c, In (Swap i c 0) a) \/ In (Own i) a -> Ready a (Place i)
| Y_halt : Ready a Halt.

Section Next.
Variables (u0 : RefUser.user) (y : system) (svs : list (sconn * list sconn)) (w : world).
Hypothesis (Fresh : RefUser.u_conn u0 = cfresh) (Cl : Closed u0 y) (St : RSRelay.stands y svs w).
Theorem always_ready a x b : Early y w (a ++ x :: b) -> Shape a /\ Ready a x.
Proof.
  intros O. pose proof (ea_true _ _ _ O) as Tr. assert (Hx : told y w x) by (apply Tr, in_elt). assert (Ha : forall z, In z a -> told y w z) by (intros z I; apply Tr, in_or_app; now left).
  assert (Nx : halts x = false -> ~ In x a) by exact (ea_once _ _ _ O a x b eq_refl). assert (Bx : forall z, told y w z -> before z x -> In z a) by (intros z; exact (ea_after _ _ _ O a x b z eq_refl)).
  assert (Up : forall z t, In z a -> told y w t -> before t z -> In t a) by (intros z t; exact (early_cause _ _ _ _ _ z t O)).
  assert (Sf : forall i c s e i' s' e', told y w (Sent i c s e) -> told y w (Sent i' c s' e') -> i = i' /\ s = s' /\ e = e').
  { intros i c s e i' s' e' H H'. destruct (sent_told _ _ _ _ _ _ H) as (k & q & N & _ & -> & ->), (sent_told _ _ _ _ _ _ H') as (k' & q' & N' & _ & -> & ->). rewrite N in N'. injection N' as <- <-. auto. }
  assert (Af : forall c j s e j' s' e', told y w (Answered c j s e) -> told y w (Answered c j' s' e') -> j = 0 /\ s = 0 /\ j' = 0 /\ s' = 0 /\ e = e').
  { intros c j s e j' s' e' H H'. destruct (said_told _ _ _ St _ _ _ _ H) as (-> & -> & _ & h & d & D & ->), (said_told _ _ _ St _ _ _ _ H') as (-> & -> & _ & h' & d' & D' & ->). rewrite D in D'. injection D' as <- <-. auto. }
  assert (Un : forall i, settling i x -> unsettled a i).
  { intros i Se z I Sz. apply Nx; [destruct x; try contradiction; reflexivity|]. now rewrite (settling_one _ _ _ St i _ _ Hx (Ha _ I) Se Sz). }
  split.
  - constructor.
    + intros i c s e i' s' e' I I'. exact (Sf _ _ _ _ _ _ _ (Ha _ I) (Ha _ I')).
    + intros c j s I. destruct (began_told _ _ _ St _ _ _ (Ha _ I)) as (-> & -> & _). auto.
    + intros c j b0 I. destruct (consumed_told _ _ _ St _ _ _ (Ha _ I)) as (-> & Bg & i & k & q & N & Q & ->). split; [reflexivity|]. exists i. pose proof (F_sent y w _ _ _ _ N Q) as S. exact (Up _ _ (Up _ _ I Bg (B_consumed _ _ _ _)) S (B_began _ _ _ _ _)).
    + intros c j s e j' s' e' I I'. exact (Af _ _ _ _ _ _ _ (Ha _ I) (Ha _ I')).
    + intros c n s e I. destruct (read_told _ _ _ _ Fresh Cl St _ _ _ _ (Ha _ I)) as (-> & -> & An & _). do 2 (split; [reflexivity|]). exact (Up _ _ I An (B_read _ _ _ _ _)).
    + intros i z z' I I' Se Se'. exact (settling_one _ _ _ St i _ _ (Ha _ I) (Ha _ I') Se Se').
  - destruct x as [i c s e|c j s|c j e|c j s e|c n s e|i c n|i c n|i|i|]; [| | | | | | | | |constructor].
    + destruct (sent_told _ _ _ _ _ _ Hx) as (k & q & N & Q & -> & ->). constructor; [exact (sent_some _ _ _ St _ _ _ _ N Q)|]. intros i' s e I. destruct (Sf _ _ _ _ _ _ _ Hx (Ha _ I)) as (<- & <- & <-). exact (Nx eq_refl I).
    + destruct (began_told _ _ _ St _ _ _ Hx) as (-> & -> & i & k & q & _ & _ & S). econstructor; [exact (Bx _ S (B_began _ _ _ _ _))|]. intros j s I. destruct (began_told _ _ _ St _ _ _ (Ha _ I)) as (-> & -> & _). exact (Nx eq_refl I).
    + destruct (consumed_told _ _ _ St _ _ _ Hx) as (-> & Bg & i & k & q & N & Q & ->). pose proof (Bx _ Bg (B_consumed _ _ _ _)) as Ib. econstructor; [exact (Up _ _ Ib (F_sent y w _ _ _ _ N Q) (B_began _ _ _ _ _))|exact Ib|].
      intros j b' I. destruct (consumed_told _ _ _ St _ _ _ (Ha _ I)) as (-> & _ & i' & k' & q' & N' & _ & ->). rewrite N in N'. injection N' as <- <-. exact (Nx eq_refl I).
    + assert (Le : 0 < e) by (inversion Hx; subst; match goal with T : text_of ?h ?d <> [] |- _ => destruct (text_of h d); [now destruct T|cbn; lia] end).
      destruct (said_told _ _ _ St _ _ _ _ Hx) as (-> & -> & Bg & _). constructor; [exact Le|exact (Bx _ Bg (B_answered _ _ _ _ _))|]. intros j s e' I. destruct (Af _ _ _ _ _ _ _ Hx (Ha _ I)) as (_ & _ & -> & -> & <-). exact (Nx eq_refl I).
    + destruct (read_told _ _ _ _ Fresh Cl St _ _ _ _ Hx) as (-> & -> & An & _). constructor; [exact (Bx _ An (B_read _ _ _ _ _))|]. intros n s e' I. destruct (read_told _ _ _ _ Fresh Cl St _ _ _ _ (Ha _ I)) as (-> & -> & An' & _).
      destruct (Af _ _ _ _ _ _ _ An An') as (_ & _ & _ & _ & <-). exact (Nx eq_refl I).
    + inversion Hx; subst. destruct (conn_read _ _ _ St _ _ (or_introl ltac:(eassumption))) as (k & e & _ & R). exact (Y_use _ _ _ _ (Bx _ R (B_use _ _ _ _ _)) (Un i eq_refl)).
    + inversion Hx; subst. destruct (conn_read _ _ _ St _ _ (or_intror ltac:(eassumption))) as (k & e & _ & R). exact (Y_swap _ _ _ _ (Bx _ R (B_swap _ _ _ _ _)) (Un i eq_refl)).
    + exact (Y_own _ _ (Un i eq_refl)).
    + destruct (place_settled _ _ _ Hx) as (z & Hz & Sz & Cz). pose proof (Bx _ Hz Cz) as Iz. destruct z; try contradiction; cbn in Sz; subst; [|inversion Hz; subst; apply Y_place_made; eauto|apply Y_place_made; auto].
      inversion Hz; subst. destruct (conn_read _ _ _ St _ _ (or_introl ltac:(eassumption))) as (k & e & N & R). pose proof (Up _ _ Iz R (B_use _ _ _ _ _)) as Ir. destruct (read_told _ _ _ _ Fresh Cl St _ _ _ _ R) as (_ & _ & An & _).
      pose proof (Up _ _ Ir An (B_read _ _ _ _ _)) as Is. destruct (said_told _ _ _ St _ _ _ _ An) as (_ & _ & Bg & _). pose proof (Up _ _ Is Bg (B_answered _ _ _ _ _)) as Ib. destruct (began_told _ _ _ St _ _ _ Bg) as (_ & _ & i' & k' & q & N' & Q & Se).
      pose proof (Up _ _ Ib Se (B_began _ _ _ _ _)) as If. rewrite N in N'. injection N' as <- <-. eapply Y_place_use; eassumption.
Qed.
End Next.

(** ** The interface *)
Definition Accepts (V : list fact -> Prop) := forall e, Real e -> forall p, Early (r_sys e) (r_world e) p -> V p.
Theorem regression (V : list fact -> Prop) : V [] -> (forall a x, Shape a -> Ready a x -> V a -> V (a ++ [x])) -> Accepts V.
Proof.
  intros V0 Vs e ((u0 & U & C) & S & _) p. induction p as [|x a IH] using rev_ind; intros O; [exact V0|].
  destruct (always_ready _ _ _ _ U C S a x [] O) as [Sh Rd]. apply (Vs _ _ Sh Rd), IH. destruct O as [T On Af]. constructor.
  - intros z I. apply T, in_or_app. now left.
  - intros a1 z b ->. apply (On a1 z (b ++ [x])). now rewrite <- app_assoc.
  - intros a1 z b t ->. apply (Af a1 z (b ++ [x])). now rewrite <- app_assoc.
Qed.
(** The response of another exchange's connection put on stream [i]. *)
Definition Refuses (V : list fact -> Prop) := forall p i c k s b, Shape p -> In (Use i c 0) p -> In (Sent k c s b) p -> k <> i -> ~ V (p ++ [Place i]).
Definition Passes V := Accepts V /\ Refuses V.
(** Such histories there are, and the last step alone is wrong. *)
Definition crossed := [Sent 1 0 0 5; Began 0 0 0; Answered 0 0 0 4; Read_ 0 0 0 4; Use 0 0 0].
Lemma crossed_shape : Shape crossed /\ In (Use 0 0 0) crossed /\ In (Sent 1 0 0 5) crossed /\ EOK crossed.
Proof.
  split; [|split; [cbn; tauto|split; [cbn; tauto|unfold EOK; vm_compute; discriminate]]].
  assert (E : forall x, In x crossed -> x = Sent 1 0 0 5 \/ x = Began 0 0 0 \/ x = Answered 0 0 0 4 \/ x = Read_ 0 0 0 4 \/ x = Use 0 0 0) by (intros x I; cbn in I; intuition congruence).
  constructor; intros; repeat match goal with I : In _ crossed |- _ => apply E in I end; try (intuition congruence).
  - intuition (try congruence). match goal with H : Read_ _ _ _ _ = _ |- _ => injection H as -> -> -> -> end. cbn. tauto.
  - repeat match goal with H : _ \/ _ |- _ => destruct H end; subst; cbn [settling] in *; try contradiction; reflexivity.
Qed.
Theorem yes_does_not_pass : Accepts (fun _ => True) /\ ~ Refuses (fun _ => True).
Proof. split; [now intros e _ p _|]. intros H. destruct crossed_shape as (S & U & Se & _). exact (H _ _ _ _ _ _ S U Se ltac:(discriminate) I). Qed.

(** ** The candidate with early answers *)
Lemma eok_snoc p x : EOK (p ++ [x]) <-> EOK p /\ allowed_ (gather p) x = true.
Proof.
  split; [apply eok_last|]. intros [K A]. unfold EOK in *. rewrite goes_app. destruct (goes no_facts p) as [f|] eqn:G; [|congruence]. pose proof (goes_gathers _ _ _ G) as ->. unfold gather in A. cbn [goes]. rewrite A. discriminate.
Qed.
Lemma eok_steps a x : Shape a -> Ready a x -> EOK a -> EOK (a ++ [x]).
Proof.
  intros [Ss Sb Sc Sa Sr Se] R K. apply eok_snoc. split; [exact K|].
  assert (GetS : forall i c b, In (Sent i c 0 b) a -> by_span (c, 0) (f_sent (gather a)) = Some (b, i)).
  { intros i c b I. apply get_span; [now apply in_sent|]. intros [b' i'] I'. apply in_sent in I'. destruct (Ss _ _ _ _ _ _ _ I I') as (<- & _ & <-). reflexivity. }
  assert (GetB : forall c, In (Began c 0 0) a -> by_span (c, 0) (f_began (gather a)) = Some 0).
  { intros c I. apply get_span; [now apply in_began|]. intros s I'. apply in_began in I'. now destruct (Sb _ _ _ I'). }
  assert (GetA : forall c e, In (Answered c 0 0 e) a -> by_msg (c, (0, e)) (f_said (gather a)) = Some 0).
  { intros c e I. apply get_msg; [now apply in_said|]. intros j I'. apply in_said in I'. now destruct (Sa _ _ _ _ _ _ _ I' I') as (-> & _). }
  assert (GetR : forall c e, In (Read_ c 0 0 e) a -> by_span (c, 0) (f_read (gather a)) = Some (0, e)).
  { intros c e I. apply get_span; [now apply in_read|]. intros [s' e'] I'. apply in_read in I'. destruct (Sr _ _ _ _ I) as (_ & _ & A), (Sr _ _ _ _ I') as (_ & -> & A'). destruct (Sa _ _ _ _ _ _ _ A A') as (_ & _ & _ & _ & <-). reflexivity. }
  assert (Free : forall i, unsettled a i -> is_in (by_nat i (f_ans (gather a))) = false).
  { intros i U. apply by_nat_not. intros [c n|] I; [apply in_used in I; exact (U _ I eq_refl)|]. apply in_mine in I as [I|(c & n & I)]; exact (U _ I eq_refl). }
  destruct R as [i c b L N|i c b Is N|i c b Is Ib N|c e L Ib N|c e Is N|i c e Ir U|i c e Ir U|i U|i c e b Iu Ir Is Ib If|i M|]; cbn [allowed_ fits].
  - apply andb_true_iff. split; [now apply Nat.ltb_lt|]. apply forallb_forall. intros [[c' s'] [e' i']] I. unfold on. cbn [fst snd]. destruct (Nat.eqb_spec c' c) as [->|]; [|reflexivity]. apply in_sent in I. destruct (N _ _ _ I).
  - rewrite (GetS _ _ _ Is), is_some. rewrite by_span_not by (intros s I; apply in_began in I; exact (N _ _ I)). cbn [negb andb].
    apply forallb_forall. intros [[c' j'] s'] I. unfold on. cbn [fst snd]. destruct (Nat.eqb_spec c' c) as [->|]; [|reflexivity]. apply in_began in I. destruct (N _ _ I).
  - rewrite by_span_not by (intros b' I; apply in_done in I; exact (N _ _ I)). cbn [negb andb]. rewrite (GetB _ Ib), (GetS _ _ _ Is). apply Nat.eqb_refl.
  - rewrite (GetB _ Ib), is_some. rewrite none_there; [cbn [negb andb]|intros [[c' [s' e']] j'] I X; cbn [fst snd] in X; apply andb_true_iff in X as [X _]; apply Nat.eqb_eq in X; subst c'; apply in_said in I; exact (N _ _ _ I)].
    now rewrite no_msg by (intros j I; apply in_said in I; exact (N _ _ _ I)).
  - rewrite (GetA _ _ Is), is_some. rewrite none_there; [cbn [negb andb]|intros [[c' n'] [s' e']] I X; unfold on in X; cbn [fst snd] in X; apply andb_true_iff in X as [X _]; apply Nat.eqb_eq in X; subst c'; apply in_read in I; exact (N _ _ _ I)].
    now rewrite by_span_not by (intros [s' e'] I; apply in_read in I; exact (N _ _ _ I)).
  - now rewrite (GetR _ _ Ir), is_some, (Free _ U).
  - now rewrite (GetR _ _ Ir), is_some, (Free _ U).
  - now rewrite (Free _ U).
  - unfold right_place. replace (by_nat i (f_ans (gather a))) with (Some (Of c 0)).
    + unfold owner. rewrite (GetR _ _ Ir). cbv beta iota. match goal with |- context [by_msg ?m ?l] => replace (by_msg m l) with (Some 0) by (symmetry; exact (GetA _ _ Is)) end. cbv beta iota. rewrite (GetB _ Ib), (GetS _ _ _ If). cbn. apply Nat.eqb_refl.
    + destruct (by_nat_some _ _ _ (proj2 (in_used i c 0 a) Iu)) as (v & E). rewrite E. f_equal. apply look_nat in E. destruct v as [c' n|].
      * apply in_used in E. pose proof (Se i _ _ Iu E eq_refl eq_refl) as X. now injection X as <- <-.
      * apply in_mine in E as [E|(c' & n & E)]; pose proof (Se i _ _ Iu E eq_refl eq_refl) as X; discriminate X.
  - unfold right_place. assert (J : In (i, Mine_) (f_ans (gather a))) by (apply mine_in; destruct M as [(c & M)|M]; [right; eauto|now left]). destruct (by_nat_some _ _ _ J) as (v & E). rewrite E. destruct v as [c' n|]; [exfalso|reflexivity].
    apply look_nat, in_used in E. destruct M as [(c & M)|M]; pose proof (Se i _ _ M E eq_refl eq_refl) as X; discriminate X.
  - reflexivity.
Qed.
Theorem early_passes : Passes EOK.
Proof.
  split; [apply regression; [unfold EOK; discriminate|exact eok_steps]|]. intros p i c k s b [Ss Sb _ _ _ Se] Iu If Ne K. apply eok_snoc in K as [_ K]. cbn [allowed_] in K. unfold right_place in K.
  destruct (by_nat i (f_ans (gather p))) as [v|] eqn:E; [|discriminate K]. apply look_nat in E. destruct v as [c' n|].
  - apply in_used in E. pose proof (Se i _ _ Iu E eq_refl eq_refl) as X. injection X as <- <-. unfold owner in K. destruct (by_span (c, 0) (f_read _)) as [m|]; [|discriminate K]. destruct (by_msg (c, m) _) as [j|]; [|discriminate K].
    destruct (by_span (c, j) _) as [s'|]; [|discriminate K]. destruct (by_span (c, s') (f_sent _)) as [[b' k']|] eqn:Q; [|discriminate K]. cbn in K. apply Nat.eqb_eq in K. subst k'. apply look_span, in_sent in Q. destruct (Ss _ _ _ _ _ _ _ If Q) as [X _]. exact (Ne X).
  - apply in_mine in E as [E|(c' & n & E)]; pose proof (Se i _ _ Iu E eq_refl eq_refl) as X; discriminate X.
Qed.
