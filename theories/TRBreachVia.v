(** * SD-2.0-X (SD2-F52, F53): what is wrong, through an intermediary

    [TRDesyncVia] has the core against desync over a whole execution, one
    side always by a double negation.  Here one of the breaches of the core
    ([TRBreach.Breach]) gives a desync, and the other way round; no
    excluded middle.

    - [breach_whole], [whole_breach]: so it is, whichever versions are
      spoken, if it is so on each connection.
    - [Told]: a response is given for a request if it was made for one on
      its own connection.  [TRDesyncVia] has it given for the request on its
      stream even where nothing of that had been read when it began, and
      also made for none; [TRDesyncPair.Given_labelled] put such executions
      aside.  With [Told] no execution is put aside.  What is left out is
      seen if it is used: it is made for none ([Made_unasked]).
    - [told_less], [told_same]: that asks less, and the same where
      [Given_labelled] holds. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRCross TRDesync TRDesyncVia TRBreach.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Of one connection among others *)
Section Re.
Context {E L L' : Type}.
Variable f : L -> L'.
Hypothesis Inj : forall a b, f a = f b -> a = b.
Lemma same_at_ m m' : re_at f m = re_at f m' -> m = m'.
Proof. destruct m, m'. unfold re_at. cbn. intros [= A ->]. now rewrite (Inj _ _ A). Qed.
Lemma differ_re (c d : @claim E L) : Differ (re_claim f c) (re_claim f d) <-> Differ c d.
Proof. split; intros [x y X Y N|N|N|W T|W B|W T|W B]; cbn in *; [eapply Df_who|apply Df_from|apply Df_last|apply Df_past|apply Df_broken|apply Df_past_|apply Df_broken_|eapply Df_who|apply Df_from|apply Df_last|apply Df_past|apply Df_broken|apply Df_past_|apply Df_broken_]; cbn; eauto. Qed.
Theorem breach_re (P : @fact E L -> Prop) : Breach (Re f P) <-> Breach P.
Proof.
  split.
  - intros [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A R S|m q r q' A R A' O|m q r q' q0 A R A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N].
    + apply re_says_ in A as (c0 & -> & A). apply re_says_ in B as (d0 & -> & B). destruct M as [M1 M2]. apply (Br_line _ _ _ A B); [split; [exact (Inj _ _ M1)|exact M2]|now apply differ_re].
    + apply re_says_ in B as (c0 & -> & B). apply re_says_ in D as (d0 & -> & D). apply re_answers_ in A as (m0 & q0 & Em & Eq & A). apply (same_at_ (c_at c0)) in Em. apply (same_at_ (c_at d0)) in Eq. subst. exact (Br_answer _ c0 d0 _ _ A B D Sc Sd X Y N).
    + apply re_answers_ in A as (m0 & q0 & -> & -> & A). apply re_relays_ in R as (m1 & r1 & Em & -> & R). apply re_stray_ in S as (r2 & Er & S). apply same_at_ in Em, Er. subst. exact (Br_rooted _ _ _ _ A R S).
    + apply re_answers_ in A as (m0 & q0 & -> & -> & A). apply re_relays_ in R as (m1 & r1 & Em & -> & R). apply re_answers_ in A' as (r2 & q2 & Er & -> & A'). apply re_own_ in O as (q3 & Eq & O). apply same_at_ in Em, Er, Eq. subst. exact (Br_own _ _ _ _ _ A R A' O).
    + apply re_answers_ in A as (m0 & q1 & -> & -> & A). apply re_relays_ in R as (m1 & r1 & Em & -> & R). apply re_answers_ in A' as (r2 & q2 & Er & -> & A'). apply re_relays_ in R' as (q3 & q4 & Eq & -> & R'). apply same_at_ in Em, Er, Eq. subst. refine (Br_cross _ _ _ _ _ _ A R A' R' _). intros ->. now apply N.
    + apply re_says_ in A as (c0 & -> & A). apply re_stray_ in S as (m0 & Em & S). apply (same_at_ (c_at c0)) in Em. subst. exact (Br_stray _ c0 _ S A Sc X).
    + apply re_says_ in A as (c0 & -> & A). apply re_says_ in B as (d0 & -> & B). exact (Br_life _ c0 d0 _ A B X Y (Inj _ _ Li) Sc Sd La F).
    + apply re_exits_ in A as (m0 & -> & A). apply re_exits_ in B as (m1 & Em & B). apply same_at_ in Em. subst. exact (Br_out _ _ _ _ A B N).
  - intros [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A R S|m q r q' A R A' O|m q r q' q0 A R A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N].
    + apply (Br_line _ _ _ (R_says f _ _ A) (R_says f _ _ B)); [destruct M as [M1 M2]; split; [cbn; now rewrite M1|exact M2]|now apply differ_re].
    + exact (Br_answer _ (re_claim f c) (re_claim f d) _ _ (R_answers f _ _ _ A) (R_says f _ _ B) (R_says f _ _ D) Sc Sd X Y N).
    + exact (Br_rooted _ _ _ _ (R_answers f _ _ _ A) (R_relays f _ _ _ R) (R_stray f _ _ S)).
    + exact (Br_own _ _ _ _ _ (R_answers f _ _ _ A) (R_relays f _ _ _ R) (R_answers f _ _ _ A') (R_own f _ _ O)).
    + refine (Br_cross _ _ _ _ _ _ (R_answers f _ _ _ A) (R_relays f _ _ _ R) (R_answers f _ _ _ A') (R_relays f _ _ _ R') _). intros Q. apply N. exact (same_at_ _ _ Q).
    + exact (Br_stray _ (re_claim f c) _ (R_stray f _ _ S) (R_says f _ _ A) Sc X).
    + exact (Br_life _ (re_claim f c) (re_claim f d) x (R_says f _ _ A) (R_says f _ _ B) X Y ltac:(cbn; congruence) Sc Sd La F).
    + exact (Br_out _ _ _ _ (R_exits f _ _ _ A) (R_exits f _ _ _ B) N).
Qed.
End Re.
Section Join.
Context {H E L : Type}.
Variable P : H -> @fact E L -> Prop.
Variable R : @fact (H * E) (H * L) -> Prop.
Hypothesis Pl : forall h m r, ~ P h (Relays m r).
Local Abbreviation J := (Joined P R).
Lemma who_on (h : H) (c : @claim E L) x : c_who (on_hop h c) = Some x -> exists y, c_who c = Some y /\ x = (h, y).
Proof. unfold on_hop. cbn. destruct (c_who c) as [y|]; [|discriminate]. intros [= <-]. eauto. Qed.
Lemma on_who (h : H) (c : @claim E L) y : c_who c = Some y -> c_who (on_hop h c) = Some (h, y).
Proof. unfold on_hop. cbn. now intros ->. Qed.
Lemma differ_on (h : H) (c d : @claim E L) : Differ (on_hop h c) (on_hop h d) <-> Differ c d.
Proof.
  split.
  - intros [x y X Y N|N|N|W T|W B|W T|W B]; [apply who_on in X as (x' & X & ->); apply who_on in Y as (y' & Y & ->); refine (Df_who _ _ _ _ X Y _); congruence|apply Df_from|apply Df_last|apply Df_past|apply Df_broken|apply Df_past_|apply Df_broken_]; assumption.
  - intros [x y X Y N|N|N|W T|W B|W T|W B]; [refine (Df_who _ _ _ _ (on_who h _ _ X) (on_who h _ _ Y) _); congruence|apply Df_from|apply Df_last|apply Df_past|apply Df_broken|apply Df_past_|apply Df_broken_]; assumption.
Qed.
(** What is wrong is so on one, or in what is handed on. *)
Theorem breach_join : Breach J -> (exists h, Breach (P h)) \/
  exists m q r, J (Answers m q) /\ J (Relays m r) /\ (J (Stray r) \/ exists q', J (Answers r q') /\ (J (Own q') \/ exists q0, J (Relays q' q0) /\ q0 <> q)).
Proof.
  intros [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A Re S|m q r q' A Re A' O|m q r q' q0 A Re A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N].
  - left. apply join_says in A as (h & c0 & A & ->). apply join_says in B as (h' & d0 & B & ->). destruct M as [M1 M2]. cbn in M1. injection M1 as <- M1. exists h. apply (Br_line _ _ _ A B); [split; [exact M1|exact M2]|now apply differ_on in D].
  - left. apply join_says in B as (h & c0 & B & ->). apply join_says in D as (h' & d0 & D & ->). apply join_answers in A as (h2 & m0 & q0 & A & Em & Eq). apply (spot_same h _ (c_at c0)) in Em as [<- <-]. apply (spot_same h' _ (c_at d0)) in Eq as [<- <-].
    apply who_on in X as (x' & X & ->). apply who_on in Y as (y' & Y & ->). exists h'. refine (Br_answer _ c0 d0 _ _ A B D Sc Sd X Y _). congruence.
  - right. exists m, q, r. auto.
  - right. exists m, q, r. split; [exact A|]. split; [exact Re|]. right. exists q'. auto.
  - right. exists m, q, r. split; [exact A|]. split; [exact Re|]. right. exists q'. split; [exact A'|]. right. eauto.
  - left. apply join_says in A as (h & c0 & A & ->). apply join_stray in S as (h' & m0 & S & Em). apply (spot_same h _ (c_at c0)) in Em as [<- <-]. apply who_on in X as (x' & X & ->). exists h. exact (Br_stray _ c0 _ S A Sc X).
  - left. apply join_says in A as (h & c0 & A & ->). apply join_says in B as (h' & d0 & B & ->). cbn in Li. injection Li as <- Li. apply who_on in X as (x' & X & ->). apply who_on in Y as (y' & Y & [= <-]). exists h. exact (Br_life _ c0 d0 _ A B X Y Li Sc Sd La F).
  - left. apply join_exits in A as (h & m0 & A & ->). apply join_exits in B as (h' & m1 & B & Em). apply spot_same in Em as [<- <-]. exists h. exact (Br_out _ _ _ _ A B N).
Qed.
Theorem breach_one h : Breach (P h) -> Breach J.
Proof.
  intros [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A Re S|m q r q' A Re A' O|m q r q' q0 A Re A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N]; try (destruct (Pl _ _ _ Re)).
  - apply (Br_line _ _ _ (J_says _ _ h _ A) (J_says _ _ h _ B)); [destruct M as [M1 M2]; split; [cbn; now rewrite M1|exact M2]|now apply differ_on].
  - refine (Br_answer _ (on_hop h c) (on_hop h d) _ _ (J_answers _ _ h _ _ A) (J_says _ _ h _ B) (J_says _ _ h _ D) Sc Sd (on_who h _ _ X) (on_who h _ _ Y) _). congruence.
  - exact (Br_stray _ (on_hop h c) _ (J_stray _ _ h _ S) (J_says _ _ h _ A) Sc (on_who h _ _ X)).
  - exact (Br_life _ (on_hop h c) (on_hop h d) _ (J_says _ _ h _ A) (J_says _ _ h _ B) (on_who h _ _ X) (on_who h _ _ Y) ltac:(cbn; congruence) Sc Sd La F).
  - exact (Br_out _ _ _ _ (J_exits _ _ h _ _ A) (J_exits _ _ h _ _ B) N).
Qed.
End Join.

(** ** Through an intermediary *)
Section Via.
Context {Ld Lu : Type}.
Variable Dn : @fact nat Ld -> Prop.
Variable Up : nat -> @fact nat Lu -> Prop.
Variable Asked_ : nat -> @spot Ld -> Prop.
Variable Sent : nat -> @spot Lu -> Origin nat -> Prop.
Variable Given : @spot Ld -> nat -> option (nat * @spot Lu) -> Prop.
Hypothesis Ds : Down_side Dn Asked_ Sent Given.
Hypothesis Us : Up_side Up Sent.
Variable Ed : deed Ld -> Prop.
Variable Eu : nat -> deed Lu -> Prop.
Hypothesis Id : forall d, Ed d -> inner d.
Hypothesis Iu : forall c d, Eu c d -> inner d.
Hypothesis Ma : forall c p q, Up c (Answers p q) <-> Eu c (Made_at p q).
Hypothesis Mn : forall c p, Up c (Stray p) <-> Eu c (Made_unasked p).
(** Without asking first that the client's connection is in order. *)
Hypothesis Fo : forall m i src q, Given m i src -> Dn (Answers m q) -> Asked_ i q.

Definition Told m i src : Prop := Given m i src /\ exists q, Dn (Answers m q).
Local Abbreviation up_l c := (fun l : Lu => (Some c, inr l) : option nat * (Ld + Lu)).
Local Abbreviation dn_l := (fun l : Ld => (None, inl l) : option nat * (Ld + Lu)).
Local Abbreviation All_ := (Whole_run Dn Up Asked_ Sent Given).
Local Abbreviation Deeds_ := (Deeds Asked_ Sent Told Ed Eu).
Lemma dn_rename (P : @fact nat Ld -> Prop) : Breach (side_ P Up None) <-> Breach P. Proof. exact (breach_re inl (l_inj (Lu := Lu)) P). Qed.
Lemma up_rename c : Breach (side_ Dn Up (Some c)) <-> Breach (Up c). Proof. exact (breach_re inr (r_inj (Ld := Ld)) (Up c)). Qed.

Theorem breach_whole : (Breach Dn -> Desync Ed) -> (forall c, Breach (Up c) -> Desync (Eu c)) -> Breach All_ -> Desync Deeds_.
Proof.
  intros Bd Bu B. apply breach_join in B as [([c|] & B)|(m & q & r & A & Re & W)].
  - apply up_rename in B. exact (map_real _ _ _ _ _ (Eu c) (up_l c) (Iu c) (V_up _ _ _ _ _ c) (Bu c B)).
  - apply dn_rename in B. exact (map_real _ _ _ _ _ Ed dn_l Id (V_down _ _ _ _ _) (Bd B)).
  - change (All_ (Answers m q)) in A. change (All_ (Relays m r)) in Re. apply run_relays in Re as [(m0 & i & c & p & G & -> & ->)|(c & q0 & i & a & S & _ & -> & _)].
    2: { exfalso. apply run_answers in A as [(? & ? & _ & X & _)|(c1 & p1 & q1 & A & Ep & _)]; [discriminate X|]. apply up_same in Ep as [<- <-]. exact (up_way _ _ Us _ _ _ _ S A). }
    apply run_answers in A as [(m1 & q1 & A & Em & ->)|(? & ? & ? & _ & X & _)]; [|discriminate X]. apply dn_same in Em as <-.
    pose proof (Fo _ _ _ _ G A) as As. pose proof (V_passed Asked_ Sent Told Ed Eu _ _ _ _ _ (conj G (ex_intro _ _ A)) As) as P. right. right. left.
    destruct W as [S|(q' & A' & W)].
    + change (All_ (Stray (up_at c p))) in S. apply run_stray in S. exact (DA_passed_none _ _ _ _ P (V_up _ _ _ _ _ c _ (proj1 (Mn _ _) S))).
    + change (All_ (Answers (up_at c p) q')) in A'. apply run_answers in A' as [(? & ? & _ & X & _)|(c1 & p1 & q2 & A' & Ep & ->)]; [discriminate X|]. apply up_same in Ep as [<- <-]. pose proof (V_up Asked_ Sent Told Ed Eu c _ (proj1 (Ma _ _ _) A')) as M. cbn in M.
      destruct W as [O|(q0 & Rq & N)].
      * change (All_ (Own (up_at c q2))) in O. apply run_own in O as (c1 & q3 & S & E). apply up_same in E as [<- <-]. exact (DA_own _ _ _ _ _ P M (V_own _ _ _ _ _ _ _ S)).
      * change (All_ (Relays (up_at c q2) q0)) in Rq. apply run_relays in Rq as [(? & ? & ? & ? & _ & X & _)|(c1 & q3 & j & a & S & Aj & E & ->)]; [discriminate X|]. apply up_same in E as [<- <-]. exact (DA_passed _ _ _ _ _ _ P M (V_behalf _ _ _ _ _ _ _ _ _ S Aj) N).
Qed.
Theorem whole_breach : (Desync Ed -> Breach Dn) -> (forall c, Desync (Eu c) -> Breach (Up c)) -> Desync Deeds_ -> Breach All_.
Proof.
  intros Bd Bu D. pose proof (sides_plain _ _ _ _ _ Ds Us) as Pl. destruct (split_ _ _ _ _ _ D) as [H|[(c & H)|(m & r & q & q' & P & H)]].
  - refine (breach_one _ _ Pl None _). now apply dn_rename, Bd.
  - refine (breach_one _ _ Pl (Some c) _). now apply up_rename, Bu.
  - destruct (passed_inv _ _ _ _ _ Id Iu _ _ _ P) as (m0 & i & c & p & a & (G & qd & An) & A & -> & -> & ->). pose proof (dn_place _ _ _ _ Ds _ _ _ A (Fo _ _ _ _ G An)) as <-.
    pose proof (ans_dn Dn Up Asked_ Sent Given _ _ An) as An'. pose proof (J_relays (side_ Dn Up) (Made3 Asked_ Sent Given) _ _ (M_rsp _ _ _ _ _ _ _ G)) as Re.
    destruct H as [(q0 & M & B & N)|[(M & O)|M]].
    + destruct (made_up _ _ _ _ _ _ _ _ M) as (q1 & -> & M1). destruct (behalf_inv _ _ _ _ _ Id Iu _ _ B) as (c' & q2 & j & a' & S & A' & E & ->). apply up_same in E as [<- <-].
      exact (Br_cross _ _ _ _ _ _ An' Re (ans_up _ _ _ _ _ _ _ _ (proj2 (Ma _ _ _) M1)) (J_relays _ _ _ _ (M_req _ _ _ _ _ _ _ S A')) N).
    + destruct (made_up _ _ _ _ _ _ _ _ M) as (q1 & -> & M1). destruct (own_inv _ _ _ _ _ Id Iu _ O) as (c' & q2 & S & E). apply up_same in E as [<- <-].
      exact (Br_own _ _ _ _ _ An' Re (ans_up _ _ _ _ _ _ _ _ (proj2 (Ma _ _ _) M1)) (J_own _ _ _ (M_own _ _ _ _ _ S))).
    + exact (Br_rooted _ _ _ _ An' Re (stray_up _ _ _ _ _ _ _ (proj2 (Mn _ _) (none_up _ _ _ _ _ _ _ M)))).
Qed.
(** ** Against the deeds of before *)
Theorem told_less : Desync Deeds_ -> Desync (Deeds Asked_ Sent Given Ed Eu).
Proof. apply desync_more. intros d [d0 H|c d0 H|m i c p a [G _] A|c q i a S A|c q S]; [exact (V_down _ _ _ _ _ _ H)|exact (V_up _ _ _ _ _ _ _ H)|exact (V_passed _ _ _ _ _ _ _ _ _ _ G A)|exact (V_behalf _ _ _ _ _ _ _ _ _ S A)|exact (V_own _ _ _ _ _ _ _ S)]. Qed.
Theorem told_same : (forall m i s a, Given m i s -> Asked_ i a -> exists q, Dn (Answers m q)) -> (Desync Deeds_ <-> Desync (Deeds Asked_ Sent Given Ed Eu)).
Proof.
  intros La. split; [exact told_less|]. apply desync_more. intros d [d0 H|c d0 H|m i c p a G A|c q i a S A|c q S]; [exact (V_down _ _ _ _ _ _ H)|exact (V_up _ _ _ _ _ _ _ H)|exact (V_passed _ _ _ _ _ _ _ _ _ _ (conj G (La _ _ _ _ G A)) A)|exact (V_behalf _ _ _ _ _ _ _ _ _ S A)|exact (V_own _ _ _ _ _ _ _ S)].
Qed.
End Via.
