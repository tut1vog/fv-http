(** * SD-2.0-X-A: the five clauses, each needed in one and the same domain

    That each clause of the core is needed was shown by an execution for
    each, but these were of different kinds: one connection or a whole,
    other rules, another configuration of the server, the source of a
    response by its place or by its making.  Here it is all one.

    - [Exec]: the domain.  An intermediary with one connection to a client,
      HTTP/1.1, by HF's own rules, and any number to a server, HTTP/1.1,
      with one configuration ([cx], [origin_idle]), one set of rules
      ([gone]: HF's, but that a server may give any one final response) and
      any order of the responses.  What the intermediary makes of what is
      open;
    - the facts are [facts_all] and the deeds [deeds_all], which here are
      those of [told_all] ([told_same]): the source by the making, and the
      ends that the servers are bound to;
    - [proxy_in]: every execution of HF's of an intermediary between such
      two, with the configurations here ([cl2], [px]; [cx], [origin2]) and
      no others, is in the domain, with the same octets, the same source of each
      message and the same events on the client's connection;
    - [one_in], [ordered_in]: an execution of one connection is in it too,
      behind an intermediary that asks for itself, if it is by rules that
      allow no more than [gone];
    - [domain_exact], [told_exact]: in all of the domain the five clauses hold exactly
      where there is no desync;
    - [each_needed]: for each of the five there is an execution of the
      domain that breaks it and no other, and is by the deeds a desync.

    So of the five none follows from the other four, on the very
    executions of which [domain_exact] speaks. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXBack HFXBackH1 QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRCommon TRHop TRStand TROrigin TRActual TRNumber TRCheck TRCross TRTalk TRBack TRBackKinds TROnePlace TRDesync TRPledge TRDesyncVia TRHistPart TRKindEx HFSwitchEx QARecv TRGate TRDesyncPair TRBreachVia TRBreachPair TRBreachCore TRShape HXWrite HXReply HXPledge HXOrder HXOrderEx TRCrossOnly TRHistOrder TRHistRsp TRNeed TRMade TRMadeVia TRLife TRRelock TRHistMade TRFiveVia.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** The five *)
Inductive clause := Line | Answer | Cross | Stray_ | Out_.
Definition holds {E L : Type} (k : clause) (P : @fact E L -> Prop) : Prop := match k with Line => P_line P | Answer => P_answer P | Cross => P_cross P | Stray_ => P_stray P | Out_ => P_out P end.
Definition Only {E L : Type} (k : clause) (P : @fact E L -> Prop) : Prop := ~ holds k P /\ forall j, j <> k -> holds j P.
Lemma holds_all {E L : Type} (P : @fact E L -> Prop) : (forall k, holds k P) <-> Core P.
Proof. rewrite less_is. split; [intros H; exact (conj (H Line) (conj (H Answer) (conj (H Cross) (conj (H Stray_) (H Out_)))))|intros (A & B & C & D & F) []; assumption]. Qed.
Lemma holds_same {E L : Type} k (P Q : @fact E L -> Prop) : (forall f, P f <-> Q f) -> holds k P -> holds k Q.
Proof.
  intros H. destruct k; cbn [holds]; intros K.
  - intros c d U V. apply K; now apply H.
  - intros m q c d x y U V W. apply (K m q c d x y); now apply H.
  - intros m q r U V. destruct (K m q r) as [B1 B2]; [now apply H|now apply H|]. split; [now rewrite <- H|]. intros q' W. destruct (B2 q') as [B3 B4]; [now apply H|]. split; [now rewrite <- H|]. intros q0 X. apply B4. now apply H.
  - intros m c U V. apply K; now apply H.
  - intros m b b' U V. apply (K m); now apply H.
Qed.
Lemma only_as {E L : Type} k (P Q : @fact E L -> Prop) : (forall f, P f <-> Q f) -> Only k P -> Only k Q.
Proof. intros H [N O]. split; [intros K; apply N; exact (holds_same k Q P (fun f => iff_sym (H f)) K)|intros j J; exact (holds_same j P Q H (O j J))]. Qed.
(** Where there are no facts all of them hold. *)
Lemma holds_none {E L : Type} (P : @fact E L -> Prop) : (forall f, ~ P f) -> forall k, holds k P.
Proof. intros N []; cbn [holds]; repeat intro; match goal with H : P _ |- _ => destruct (N _ H) end. Qed.
(** The whole has what each connection has, for the four that are of one
    connection. *)
Section Joining.
Context {E Ld Lu Rq : Type}.
Variables (Dn : @fact E Ld -> Prop) (Up : nat -> @fact E Lu -> Prop) (Asked : Rq -> @spot Ld -> Prop) (Sent : nat -> @spot Lu -> Origin Rq -> Prop) (Given : @spot Ld -> Rq -> option (nat * @spot Lu) -> Prop).
Lemma holds_re {L L' : Type} (f : L -> L') (P : @fact E L -> Prop) k : (forall a b, f a = f b -> a = b) -> k <> Cross -> holds k P -> holds k (Re f P).
Proof.
  intros Inj N K. destruct k; cbn [holds] in *; try congruence.
  - intros c d A B [M1 M2]. apply re_says_ in A as (c0 & -> & A), B as (d0 & -> & B). destruct (K _ _ A B) as (X & Y); [split; [exact (Inj _ _ M1)|exact M2]|]. exact (conj X Y).
  - intros m q c d x y A B D Ec Ed Sc Sd Wc Wd. apply re_answers_ in A as (m0 & q0 & -> & -> & A). apply re_says_ in B as (c0 & -> & B), D as (d0 & -> & D). exact (K _ _ _ _ _ _ A B D (re_same f Inj (c_at c0) m0 Ec) (re_same f Inj (c_at d0) q0 Ed) Sc Sd Wc Wd).
  - intros m c A B Ec Sc. apply re_stray_ in A as (m0 & -> & A). apply re_says_ in B as (c0 & -> & B). exact (K _ _ A B (re_same f Inj (c_at c0) m0 Ec) Sc).
  - intros m b b' A B. apply re_exits_ in A as (m0 & -> & A), B as (m1 & Em & B). apply (re_same f Inj) in Em as ->. exact (K _ _ _ A B).
Qed.
Lemma holds_joined {H L : Type} (P : H -> @fact E L -> Prop) R k : k <> Cross -> (forall h, holds k (P h)) -> holds k (Joined P R).
Proof.
  intros N K. destruct k; cbn [holds] in *; try congruence.
  - intros c d Jc Jd M. apply join_says in Jc as (h & c0 & Pc & ->). apply join_says in Jd as (h' & d0 & Pd & ->). destruct M as [M1 M2]. cbn in M1. injection M1 as <- M1. apply agree_on. apply (K h _ _ Pc Pd). split; [exact M1|exact M2].
  - intros m q c d x y Ja Jc Jd Ec Ed Sc Sd Wc Wd. apply join_answers in Ja as (h & m0 & q0 & Pa & -> & ->). apply join_says in Jc as (h1 & c0 & Pc & ->). apply join_says in Jd as (h2 & d0 & Pd & ->). rewrite at_on in Ec, Ed. apply spot_same in Ec as [-> Ec]. apply spot_same in Ed as [-> Ed].
    apply TRCommon.who_on in Wc as (x0 & -> & Wc). apply TRCommon.who_on in Wd as (y0 & -> & Wd). f_equal. exact (K h _ _ _ _ _ _ Pa Pc Pd Ec Ed Sc Sd Wc Wd).
  - intros m c Ja Jc Ec Sc. apply join_stray in Ja as (h & m0 & Pa & ->). apply join_says in Jc as (h1 & c0 & Pc & ->). rewrite at_on in Ec. apply spot_same in Ec as [-> Ec]. cbn. now rewrite (K h _ _ Pa Pc Ec Sc).
  - intros m b b' J1 J2. apply join_exits in J1 as (h & m0 & P1 & ->). apply join_exits in J2 as (h' & m1 & P2 & E'). apply spot_same in E' as [<- <-]. exact (K h _ _ _ P1 P2).
Qed.
Lemma holds_whole k : k <> Cross -> holds k Dn -> (forall c, holds k (Up c)) -> holds k (Whole_run Dn Up Asked Sent Given).
Proof. intros N A B. apply holds_joined; [exact N|]. intros [c|]; apply holds_re; [now intros a b [= ->]|exact N|exact (B c)|now intros a b [= ->]|exact N|exact A]. Qed.
(** Nothing given to the client, and nothing sent for it. *)
Lemma cross_free : (forall m i c p, ~ Given m i (Some (c, p))) -> (forall c q i, ~ Sent c q (ClientRequest i)) -> P_cross (Whole_run Dn Up Asked Sent Given).
Proof. intros G S m q r _ J. apply join_relays in J. inversion J as [m0 i c p Gi|c q0 i a Se|]; subst; [destruct (G _ _ _ _ Gi)|destruct (S _ _ _ Se)]. Qed.
End Joining.

(** ** What rules allow, on another configuration *)
Definition skips (e : xev) : bool := match e with XcSkip _ _ _ _ _ _ => true | _ => false end.
Record Fits (sk : bool) (g g' : rules) (c c' : ccfg) : Prop := {
  ft_write : WWithin (R_write g) (R_write g');
  ft_read : QARead.Within (R_read g) (R_read g');
  ft_recv : forall e q x r z ck, kr_read (R_recv g) e q x r z ck -> kr_read (R_recv g') e q x r z ck;
  ft_skip : sk = true -> forall e q x st z, kr_skip (R_recv g) e q x st z -> kr_skip (R_recv g') e q x st z;
  ft_reply : SWithin (R_reply g) (R_reply g');
  ft_last : LWithin (R_last g) (R_last g');
  ft_keep : c_persist c = c_persist c';
  ft_lv : c_lv c = c_lv c' }.
Section Moving.
Variables (sk : bool) (g g' : rules) (c c' : ccfg) (d d' : scfg).
Hypothesis F : Fits sk g g' c c'.
Lemma gstep_fits b e b' : (skips e = true -> sk = true) -> GStep g c d b e b' -> GStep g' c' d' b e b'.
Proof.
  destruct F as [W (T1 & T2 & T3) Kr Ks (S1 & S2 & S3) (L1 & L2 & L3) Kp Kl]. intros Sk. unfold GStep. destruct (ruled e) eqn:Ru.
  - intros (G & X). split; [|exact X]. destruct e; try discriminate Ru; cbn [Gives] in *.
    + destruct G as (A & B & C & q & os & ck & D1 & D2 & D3 & D4). split; [exact A|]. split; [exact B|]. split; [exact C|]. exists q, os, ck. auto.
    + destruct G as (A & B & C & q & os & D1 & D2 & D3 & D4). split; [exact A|]. split; [exact B|]. split; [exact C|]. exists q, os. specialize (Ks (Sk eq_refl)). auto.
    + destruct G as (A & B & a & D1 & D2). eauto 7.
    + destruct G as (A & B & a & D1 & D2). eauto 7.
    + destruct G as (A & B & a & D1 & D2). eauto 7.
  - destruct e; try discriminate Ru; cbn [HXWrite.WStep]; unfold RStep, RAsks, Asks, SAsks, KAsks, Starts; cbn [server_ev asks KOccurs SOccurs Reads]; rewrite <- ?Kp, <- ?Kl; try (intros X; exact X).
    + intros ((A & B & C & D & X) & Y). split; [|exact Y]. repeat (split; [first [assumption|exact (W _ _ D)]|]). exact X.
    + intros (((O & N & D) & X) & Y). split; [|exact Y]. split; [|exact X]. split; [exact O|]. split; [exact N|]. now apply T1.
    + intros (((O & D) & X) & Y). split; [|exact Y]. split; [|exact X]. split; [exact O|]. now apply T2.
    + intros (((O & N & D) & X) & Y). split; [|exact Y]. split; [|exact X]. split; [exact O|]. split; [exact N|]. now apply T3.
Qed.
Lemma hstep_fits hd b e b' : (forall x, In x (strip [e]) -> skips x = true -> sk = true) -> HStep hd g c d b e b' -> HStep hd g' c' d' b e b'.
Proof.
  intros Sk. destruct e as [e|x cl f|i h a]; cbn [HStep]; [| |auto].
  - intros (E & S). split; [exact E|]. exact (gstep_fits _ _ _ (Sk e (or_introl eq_refl)) S).
  - intros (S & q & M & X). split; [exact (gstep_fits _ (XsEarly x cl) _ (Sk _ (or_introl eq_refl)) S)|]. exists q. split; [exact M|]. exact (proj2 (proj2 (ft_last _ _ _ _ _ F)) _ _ _ X).
Qed.
Lemma ostep_fits hd o x e x' : (forall y, In y (wire [e]) -> skips y = true -> sk = true) -> OStep hd g o c d x e x' -> OStep hd g' o c' d' x e x'.
Proof.
  intros Sk S. destruct S as [e b' A S|a i gs b' T N S|j a ps J|j a i gs cl s M T P Pl W Lt N C B].
  - apply OS_ev; [exact A|]. apply hstep_fits; [|exact S]. unfold wire, plain in Sk. cbn [flat_map ev_plain] in Sk. rewrite app_nil_r in Sk. exact Sk.
  - apply OS_switch; [exact T|exact N|]. apply hstep_fits; [|exact S]. intros y [<-|[]] X. discriminate X.
  - now apply OS_make.
  - eapply OS_give; eauto. exact (proj1 (ft_reply _ _ _ _ _ F) _ _ _ _ C).
Qed.
Theorem orun_fits hd o t x : (existsb skips (wire t) = true -> sk = true) -> ORun hd g o c d t x -> ORun hd g' o c' d' t x.
Proof.
  intros Sk R. induction R as [|t x e x' _ IH S]; [constructor|]. assert (H : forall y, In y (wire (t ++ [e])) -> skips y = true -> sk = true) by (intros y I Y; apply Sk, existsb_exists; eauto).
  econstructor; [apply IH; intros X; apply Sk; rewrite wire_app, existsb_app, X; reflexivity|]. apply ostep_fits; [|exact S]. intros y I. apply H. rewrite wire_app. apply in_or_app. now right.
Qed.
End Moving.
(** In turn, no request is answered twice. *)
Lemma turn_once hd g c d t x : ORun hd g in_order c d t x -> ORun hd g each_once c d t x.
Proof.
  induction 1 as [|t x e x' R IH S]; [constructor|]. econstructor; [exact IH|]. pose proof (proj2 (order_within _ _ _ _ _ _ R)) as Q.
  assert (O : forall j, in_order (o_given x) j -> each_once (o_given x) j) by (intros j -> I; rewrite Q in I at 2; apply in_seq in I; lia).
  destruct S; [apply OS_ev|apply OS_switch|apply OS_make|eapply OS_give]; eauto.
Qed.
(** Written in turn it is one of these executions. *)
Definition no_early_ (t : list xev) : bool := forallb (fun e => negb (is_early e)) t.
Lemma held_run hd g c d t b : no_early_ t = true -> GRun g c d t b -> HRun hd g c d (map HX t) b.
Proof.
  intros N R. induction R as [|t b e b' _ IH S]; [constructor|]. unfold no_early_ in N. rewrite forallb_app in N. apply andb_true_iff in N as [N1 N2]. cbn in N2. rewrite andb_true_r in N2. apply negb_true_iff in N2.
  rewrite map_app. exact (HR_step hd g c d (map HX t) b (HX e) b' (IH N1) (conj N2 S)).
Qed.
Lemma strip_held t : strip (map HX t) = t.
Proof. induction t as [|e t IH]; [reflexivity|]. cbn. now rewrite <- IH at 2. Qed.
Definition by_turn (t : list xev) : list oev := sourced (map HX t).
Lemma turn_wire t : wire (by_turn t) = t.
Proof. unfold wire, by_turn. rewrite plain_sourced. apply strip_held. Qed.

(** The configuration of the server that waits only so long: what the other
    two take in, it does. *)
Definition Like (d : scfg) : Prop := k_proxy d = k_proxy origin_idle /\ k_persist d = k_persist origin_idle /\ k_lim d = k_lim origin_idle /\ k_lv d = k_lv origin_idle.
Lemma idle_reads d : Like d -> QARead.Within (std d) (std origin_idle).
Proof.
  destruct d as [a b c l k]. intros (A & _ & B & C). cbn in A, B, C. subst. split; [|split; auto]. intros v e m due z (X & Y). split; [exact X|].
  assert (M : forall st u, MayRefuse (mkScfg false b no_limits Should k) (v_end v) (v_in v) st u -> MayRefuse origin_idle (v_end v) (v_in v) st u) by (intros st u (M1 & M2 & _ & M3); exact (conj M1 (conj M2 (conj (fun _ => I) M3)))).
  cbn in Y. inversion Y; subst; [now apply E_took|apply E_goes|apply E_waits|apply E_stops|apply E_adrift|apply E_idle]; auto. exact I.
Qed.
Lemma idle_says c c' d : Like d -> c_persist c = c_persist c' -> c_lv c = c_lv c' -> SWithin (sstd d) (sstd origin_idle) /\ SWithin (passes d) (passes origin_idle).
Proof. destruct d as [a b e l k]. intros (A & B & C & D) _ _. cbn in A, B, C, D. subst. split; (split; [intros v a ps cl H|split; [intros v a ps H|intros v q p cl H]]); exact H. Qed.

(** ** The domain *)
Definition gone : rules := mkRules strictly (std origin_idle) (kstd cx) (passes origin_idle) lstd.
Lemma tells_one : Telling (R_read gone).
Proof. exact (telling_std origin_idle). Qed.
Lemma rser_some r : rser r <> [].
Proof. unfold rser. intros E. apply (f_equal (@List.length _)) in E. rewrite !length_app in E. cbn in E. lia. Qed.
Lemma plain_passes c d : Plain_ (mkRules strictly (std d) (kstd c) (passes d) lstd).
Proof.
  destruct (plain_std c d) as [A B C D F]. constructor; [exact A|exact B| |exact D|exact F].
  intros v a ps cl [H|(r & -> & _)]; [exact (C _ _ _ _ H)|]. constructor; [exact (rser_some r)|constructor].
Qed.
Lemma plain_one : Plain_ gone.
Proof. exact (plain_passes cx origin_idle). Qed.
Lemma fits_client sk g d : R_write g = strictly -> R_read g = std d -> R_recv g = kstd cl2 -> R_reply g = passes d \/ R_reply g = sstd d -> R_last g = lstd -> Like d -> sk = false -> Fits sk g gone cl2 cx.
Proof.
  intros A B C D E K ->. destruct (idle_says cl2 cx d K eq_refl eq_refl) as [S1 S2]. constructor; try reflexivity; rewrite ?A, ?B, ?C, ?E; cbn [R_write R_read R_recv R_reply R_last gone].
  - exact (fun q u H => H).
  - exact (idle_reads d K).
  - intros e q x r z ck H. cbn in *. inversion H; subst. now apply CS_read.
  - discriminate.
  - destruct D as [->| ->]; [exact S2|]. destruct S1 as (T1 & T2 & T3). split; [intros v a ps cl H; left; exact (T1 _ _ _ _ H)|]. split; [exact T2|exact T3].
  - repeat split; auto.
Qed.
Definition front_ : side_down := down_one (std px) cl2 px (solid_std px) (moves_std px) (stops_std px).
Definition behind : side_up := up_made hstd gone each_once cx origin_idle tells_one plain_one.
Local Abbreviation Fr := (dw_F front_).
Local Abbreviation Bk := (uw_B behind).
Local Abbreviation event := (bev Fr Bk).
Definition Exec (t : list event) : Prop := exists (G : plan Fr Bk) s, BRun G (dw_0 front_) t s.
Local Abbreviation facts := (facts_all front_ behind).
Local Abbreviation deeds := (deeds_all front_ behind).
Theorem domain_core t : Exec t -> (Core (facts t) <-> ~ Desync (deeds t)).
Proof. intros (G & s & R). exact (made_exact _ _ _ _ _ _ _ front_ G t s R I (one_labelled _ _ _ _ _ _ _ G t s R)). Qed.
Theorem domain_exact t : Exec t -> ((forall k, holds k (facts t)) <-> ~ Desync (deeds t)).
Proof. intros X. rewrite holds_all. exact (domain_core t X). Qed.

(** ** One connection *)
Definition placed (t : list oev) : list event := (@BOpen Fr Bk) :: map (put_up hstd gone each_once cx origin_idle Fr) t.
Lemma placed_up c t : ups_b c (placed t) = if c =? 0 then t else [].
Proof.
  unfold placed, ups_b. cbn [flat_map bev_up app]. induction t as [|e t IH]; [now destruct c|]. cbn [map flat_map]. rewrite IH. unfold put_up. destruct (hd_error (begun (wire [e]))); cbn [bev_up]; destruct c; reflexivity.
Qed.
Lemma placed_down t : downs_b (placed t) = [] /\ gives_b (placed t) = [] /\ holds_b (placed t) = [].
Proof.
  unfold placed, downs_b, gives_b, holds_b. cbn [flat_map bev_down app]. induction t as [|e t (A & B & C)]; [auto|]. cbn [map flat_map]. rewrite A, B, C. unfold put_up. destruct (hd_error (begun (wire [e]))); auto.
Qed.
Ltac nils := repeat match goal with
  | H : [] = _ ++ _ |- _ => symmetry in H; apply app_eq_nil in H as [-> ->]
  | H : _ ++ _ = [] |- _ => apply app_eq_nil in H as [-> ->]
  | H : False |- _ => destruct H
  | H : nth_error [] ?i = Some _ |- _ => destruct i; discriminate H end.
Lemma wire_nil f : ~ Wire [] f.
Proof. intros W. inversion W; clear W; subst; cbn in *; nils; cbn in *; nils. Qed.
Lemma sourced_nil g c d f : ~ Sourced_ g c d [] f.
Proof.
  intros H. apply (formal_facts g c d [] eq_refl) in H. destruct H as [f E W|x j k (? & ? & [] & _) N|x (? & ? & [] & _)|x cl f t1 t2 E N]; [exact (wire_nil _ W)|destruct t1; discriminate E].
Qed.
Lemma facts1_nil r cc sc f : ~ Wire_ r cc sc [] f.
Proof. intros [H|(a & n & B & _)]; [exact (wire_nil _ H)|exact (none_bound r cc sc [] a n eq_refl B)]. Qed.
Theorem ordered_in k t x : ORun hstd gone each_once cx origin_idle t x -> k <> Cross -> Only k (Sourced_ gone cx origin_idle t) -> Desync (deeds_o gone cx origin_idle t) ->
  Exec (placed t) /\ Desync (deeds (placed t)) /\ Only k (facts (placed t)).
Proof.
  intros R K [N O] D. destruct (alone_run hstd gone each_once cx origin_idle Fr (dw_0 front_) _ _ R) as (Rb & U0). destruct (placed_down t) as (Dn0 & Gv & Hv).
  assert (X : Exec (placed t)) by (eexists _, _; exact Rb). split; [exact X|].
  assert (Dd : Desync (deeds (placed t))).
  { refine (map_real _ _ _ _ _ (deeds_o gone cx origin_idle t) (fun l => (Some 0, inr l)) _ _ D); [exact (inner_any gone cx origin_idle t)|]. intros e H. apply (TRDesyncVia.V_up _ _ _ _ (fun c => uw_E behind (ups_b c (placed t))) 0 e). rewrite placed_up. exact H. }
  split; [exact Dd|].
  assert (Oj : forall j, j <> k -> holds j (facts (placed t))).
  { intros j J. destruct j; try (apply holds_whole; [discriminate|apply holds_none; rewrite Dn0; apply facts1_nil|]; intros c; rewrite placed_up; destruct c; [exact (O _ J)|exact (holds_none _ (sourced_nil _ _ _) _)]).
    apply cross_free.
    - intros m i c p (x0 & src & I & _). rewrite Gv in I. destruct I.
    - intros c q i (x0 & _ & _ & _ & E). unfold origin_b in E. rewrite Hv in E. destruct (sn_src x0) as [[|n]|]; discriminate E. }
  split; [|exact Oj]. intros Kk. apply (proj1 (domain_exact _ X)); [|exact Dd]. intros j. destruct (match j, k with Line, Line | Answer, Answer | Cross, Cross | Stray_, Stray_ | Out_, Out_ => left eq_refl | _, _ => right I end : {j = k} + {True}) as [->|_]; [exact Kk|].
  destruct j, k; first [exact Kk|apply Oj; discriminate].
Qed.
Theorem one_in k g c d t b : k <> Cross -> Fits false g gone c cx -> Telling (R_read g) -> Plain_ g -> no_early_ t = true -> existsb skips t = false -> never_in t = true ->
  GRun g c d t b -> Only k (Wire t) -> Desync (deeds1 t) -> Exec (placed (by_turn t)) /\ Desync (deeds (placed (by_turn t))) /\ Only k (facts (placed (by_turn t))).
Proof.
  intros K F Te Pl Ne Ns Nv R O D. destruct (std_order hstd g c d _ _ (held_run hstd _ _ _ _ _ Ne R)) as (x & Ro & _). fold (by_turn t) in Ro.
  assert (Rg : ORun hstd gone each_once cx origin_idle (by_turn t) x).
  { apply turn_once. apply (orun_fits false g gone c cx d origin_idle F); [rewrite turn_wire, Ns; discriminate|exact Ro]. }
  apply (ordered_in k _ x Rg K).
  - apply (only_as k (Wire t)); [|exact O]. intros f. rewrite <- (formal_facts gone cx origin_idle (by_turn t)); [|now rewrite turn_wire]. rewrite (in_order_same _ g _ _ Te Pl _ _ f Ro), turn_wire. reflexivity.
  - apply (desync_same (deeds1 t)); [|exact D]. intros f. rewrite <- (formal_deeds gone cx origin_idle (by_turn t)); [|now rewrite turn_wire]. rewrite (in_order_deeds _ g _ _ Te Pl _ _ f Ro), turn_wire. reflexivity.
Qed.

(** ** An intermediary of HF's *)
Local Abbreviation F1 := (h1_front cl2 px).
Local Abbreviation B1 := (h1_back cx origin2).
Local Abbreviation run_in := (ORun hstd gone in_order cx origin_idle).
Definition over_t (h : taken Bk) : taken B1 := @HFXBack.Taken B1 (tk_conn h) (tk_rs h).
Definition over_s (x : sent Bk) : sent B1 := @mkSent B1 (sn_conn x) (sn_ask x) (sn_src x).
Definition carry (G : plan F1 B1) : plan Fr Bk := mkPlan Fr Bk (pl_send G) (pl_ask G) (fun h => pl_pass G (over_t h)) (fun h => pl_instead G (over_t h)) (pl_own G).
Record Same_ (t : list (bev F1 B1)) (t' : list event) : Prop := {
  sm_down : downs_b t' = downs_b t;
  sm_up : forall c, wire (ups_b c t') = ups_b c t;
  sm_hold : holds_b t' = holds_b t;
  sm_pick : map over_t (picks_b t') = picks_b t;
  sm_send : map over_s (sends_b t') = sends_b t;
  sm_give : gives_b t' = gives_b t }.
Lemma fits_hf : Fits true (ghf cx origin2) gone cx cx.
Proof.
  constructor; try reflexivity; cbn; auto; [exact (fun q u H => H)| |split; [intros v a ps cl H; now left|split; auto]|repeat split; auto].
  apply idle_reads. repeat split.
Qed.
Lemma once_step l x e x' : run_in l x -> OStep hstd gone in_order cx origin_idle x e x' -> OStep hstd gone each_once cx origin_idle x e x'.
Proof.
  intros R S. pose proof (proj2 (order_within _ _ _ _ _ _ R)) as Q.
  assert (O : forall j, in_order (o_given x) j -> each_once (o_given x) j) by (intros j -> I; rewrite Q in I at 2; apply in_seq in I; lia).
  destruct S; [apply OS_ev|apply OS_switch|apply OS_make|eapply OS_give]; eauto.
Qed.
Lemma one_order l x e b' : run_in l x -> GStep gone cx origin_idle (o_two x) e b' -> exists x', o_two x' = b' /\
  ((exists e1, OStep hstd gone in_order cx origin_idle x e1 x' /\ wire [e1] = [e]) \/
   exists e1 e2 x1, OStep hstd gone in_order cx origin_idle x e1 x1 /\ OStep hstd gone in_order cx origin_idle x1 e2 x' /\ wire [e1] = [] /\ wire [e2] = [e] /\ ev_begun e = []).
Proof.
  intros R S. pose proof (proj2 (plain_run _ _ _ _ _ _ _ R)) as L. destruct (is_early e) eqn:Er.
  { destruct e; try discriminate Er. pose proof S as ((_ & _ & q & M & _) & _). exists (mkOst b' (o_made x) (o_given x)). split; [reflexivity|]. left. exists (OEv (HEarly g cl (negb (interim (rsp_status (ri_rsp g)))))). split; [|reflexivity]. apply OS_ev; [reflexivity|]. split; [exact S|exists q; split; [exact M|reflexivity]]. }
  destruct (is_answer (HX e)) eqn:A.
  - destruct e; try discriminate A.
    2: { pose proof S as (((_ & E1 & _) & _ & a & N & _) & _). subst i. set (n := s_done (snd (o_two x))) in *. exists (mkOst b' (o_made x) (o_given x ++ [n])). split; [reflexivity|]. left. exists (OSwitch a n gs). split; [|reflexivity]. apply (OS_switch hstd gone in_order cx origin_idle x a n gs b'); [unfold in_order; symmetry; exact L|exact N|exact (conj Er S)]. }
    destruct S as ((Pl & W & a & N & C) & B & ->). cbn [server_ev] in B. pose proof (proj1 (proj2 Pl)) as Ei. subst i.
    set (x1 := mkOst (o_two x) (o_made x ++ [(s_done (snd (o_two x)), a, pairs gs)]) (o_given x)).
    set (n := s_done (snd (o_two x))) in *. exists (mkOst (xapply (XsAnswer n gs cl) (o_two x)) (o_made x1) (o_given x1 ++ [n])). split; [reflexivity|]. right. exists (OMake n a (pairs gs)), (OGive n a n gs cl), x1.
    split; [now apply OS_make|]. split; [|split; [reflexivity|split; reflexivity]].
    apply (OS_give hstd gone in_order cx origin_idle x1 n a n gs cl); try assumption; [apply in_or_app; right; now left|unfold in_order; symmetry; exact L|now left|apply nth_error_Some; change (nth_error (s_log (snd (o_two x))) n <> None); congruence].
  - exists (mkOst b' (o_made x) (o_given x)). split; [reflexivity|]. left. exists (OEv (HX e)). split; [|reflexivity]. apply OS_ev; [exact A|exact (conj Er S)].
Qed.
Lemma ups_more c (t : list event) e : ups_b c (t ++ [e]) = ups_b c t ++ bev_up Fr Bk c e.
Proof. unfold ups_b. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma f2_mid {A B} (P : A -> B -> Prop) l b m r : Forall2 P (l ++ b :: m) r -> exists l' b' m', r = l' ++ b' :: m' /\ len l' = len l /\ Forall2 P l l' /\ P b b' /\ Forall2 P m m'.
Proof. intros H. apply Forall2_app_inv_l in H as (l' & r' & H1 & H2 & ->). inversion H2; subst. exists l', y, l'0. split; [reflexivity|]. split; [symmetry; exact (Forall2_length H1)|auto]. Qed.
Lemma f2_nth {A B} (P : A -> B -> Prop) l r : Forall2 P l r -> forall i a, nth_error l i = Some a -> exists b, nth_error r i = Some b /\ P a b.
Proof. induction 1 as [|a b l r H _ IH]; intros [|i] c N; try discriminate N; [injection N as <-; exists b; auto|exact (IH _ _ N)]. Qed.
Local Abbreviation Inv G t s t' s' := (BRun (carry G) (dw_0 front_) t' s' /\ Same_ t t' /\ r_dn s' = r_dn s /\ Forall2 (fun b x => b = o_two x) (r_up s) (r_up s') /\ forall c x, nth_error (r_up s') c = Some x -> run_in (ups_b c t') x).
Theorem proxy_in (G : plan F1 B1) t s : BRun G jfresh t s -> exists t' s', Inv G t s t' s'.
Proof.
  induction 1 as [|t s e s' R (t' & u & R' & [Sd Su Sh Sp Ss Sg] & Ed & Fu & Ou) S].
  { exists [], (@mkBst Fr Bk (dw_0 front_) []). split; [constructor|]. split; [constructor; reflexivity|]. split; [reflexivity|]. split; [constructor|]. intros [|c] x N; discriminate N. }
  assert (Dk : QARead.Kept (r_dn s)) by (exact (QARead.run_kept _ _ _ _ _ (frun_h1 _ _ _ _ (down_part _ _ _ _ _ _ R)))).
  assert (Uk : forall c b, nth_error (r_up s) c = Some b -> QARead.Kept b) by (intros c b N; exact (QARead.run_kept _ _ _ _ _ (conn_std _ _ _ _ (proj1 (up_part _ _ _ _ _ _ R) _ _ N)))).
  destruct u as [d' us]. cbn [r_dn r_up] in *.
  (* the two ways to go on upstream *)
  assert (Go : forall d l b e0 b' m a src, s = @mkBst F1 B1 d (l ++ b :: m) -> XStep cx origin2 b e0 b' -> hd_error (ev_begun e0) = a -> match a with Some x => @SentFor F1 B1 G t src x | None => src = None end ->
    let ev := match a with Some x => @BSend F1 B1 (len l) e0 x src | None => @BUp F1 B1 (len l) e0 end in exists t2 s2, Inv G (t ++ [ev]) (@mkBst F1 B1 d (l ++ b' :: m)) t2 s2).
  { intros d l b e0 b' m a src -> X Ea Sf ev. cbn [r_dn r_up] in *. subst d'. apply f2_mid in Fu as (l' & x & m' & -> & Ll0 & F1' & -> & F2'). assert (Ll : len l' = len l) by exact Ll0. clear Ll0.
    assert (Nx : nth_error (l' ++ x :: m') (len l) = Some x) by (rewrite <- Ll, nth_error_app2, Nat.sub_diag; [reflexivity|lia]). pose proof (Ou _ _ Nx) as Rx.
    assert (Kb : QARead.Kept (o_two x)) by (apply (Uk (len l)); rewrite nth_error_app2, Nat.sub_diag; [reflexivity|lia]).
    pose proof (gstep_fits true _ gone cx cx origin2 origin_idle fits_hf _ _ _ (fun _ => eq_refl) (ghf_step _ _ _ _ _ X Kb)) as Gx.
    destruct (one_order _ _ _ _ Rx Gx) as (x' & <- & H).
    assert (Sf' : match a with Some y => @SentFor Fr Bk (carry G) t' src y | None => src = None end) by (destruct a as [y|]; [|exact Sf]; destruct src as [k|]; [|exact Sf]; destruct Sf as (i & v & N & P); exists i, v; split; [now rewrite Sh|exact P]).
    assert (Oth : forall z c0 y, run_in z x' -> nth_error (l' ++ x' :: m') c0 = Some y -> (c0 = len l /\ y = x') \/ c0 <> len l /\ nth_error (l' ++ x :: m') c0 = Some y).
    { intros _ c0 y _ N. destruct (Nat.lt_total c0 (len l')) as [Q|[Q|Q]]; [right|left|right].
      - rewrite nth_error_app1 in N by exact Q. rewrite nth_error_app1 by exact Q. split; [lia|exact N].
      - subst c0. rewrite nth_error_app2, Nat.sub_diag in N by lia. injection N as <-. auto.
      - rewrite nth_error_app2 in N by lia. rewrite nth_error_app2 by lia. destruct (c0 - len l') as [|j] eqn:J; [lia|]. split; [lia|exact N]. }
    assert (Fin : Forall2 (fun b x => b = o_two x) (l ++ o_two x' :: m) (l' ++ x' :: m')) by (apply Forall2_app; [exact F1'|constructor; [reflexivity|exact F2']]).
    destruct H as [(e1 & S1 & W1)|(e1 & e2 & x1 & S1 & S2 & W1 & W2 & Bg)].
    - set (ev' := match a with Some y => @BSend Fr Bk (len l) e1 y src | None => @BUp Fr Bk (len l) e1 end). exists (t' ++ [ev']), (@mkBst Fr Bk d (l' ++ x' :: m')).
      assert (As : b_asks Bk (ups_b (len l') t') e1 = a) by (cbn [b_asks Bk behind up_made uw_B back_any]; rewrite W1; unfold begun; cbn [flat_map]; now rewrite app_nil_r).
      assert (Bu : forall c, bev_up Fr Bk c ev' = if len l =? c then [e1] else []) by (unfold ev'; destruct a; reflexivity).
      assert (Bu0 : forall c, bev_up F1 B1 c ev = if len l =? c then [e0] else []) by (unfold ev; destruct a; reflexivity).
      split; [refine (BR_step _ _ _ _ _ _ _ _ R' _); unfold ev'; rewrite <- Ll; destruct a as [y|]; [exact (BS_send Fr Bk (carry G) t' d l' x e1 x' m' y src (once_step _ _ _ _ Rx S1) As Sf')|exact (BS_up Fr Bk (carry G) t' d l' x e1 x' m' (once_step _ _ _ _ Rx S1) As)]|].
      split; [|split; [reflexivity|split; [exact Fin|]]].
      + constructor.
        * unfold downs_b in *. rewrite !flat_map_app, Sd. unfold ev', ev. destruct a; reflexivity.
        * intros c. rewrite ups_more, wire_app, Su, Bu. unfold ups_b. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, Bu0. destruct (len l =? c); [now rewrite W1|reflexivity].
        * unfold holds_b in *. rewrite !flat_map_app, Sh. unfold ev', ev. destruct a; reflexivity.
        * unfold picks_b in *. rewrite !flat_map_app, map_app, Sp. unfold ev', ev. destruct a; reflexivity.
        * unfold sends_b in *. rewrite !flat_map_app, map_app, Ss. unfold ev', ev. destruct a; reflexivity.
        * unfold gives_b in *. rewrite !flat_map_app, Sg. unfold ev', ev. destruct a; reflexivity.
      + intros c y N. rewrite ups_more, Bu. assert (Rn : run_in (ups_b (len l) t' ++ [e1]) x') by exact (OR_step _ _ _ _ _ _ _ _ _ Rx S1). destruct (Oth _ _ _ Rn N) as [[-> ->]|[Q M]]; [rewrite Nat.eqb_refl; exact Rn|].
        destruct (Nat.eqb_spec (len l) c); [congruence|]. rewrite app_nil_r. exact (Ou _ _ M).
    - assert (a = None) as -> by (rewrite <- Ea, Bg; reflexivity). subst src.
      exists ((t' ++ [@BUp Fr Bk (len l) e1]) ++ [@BUp Fr Bk (len l) e2]), (@mkBst Fr Bk d (l' ++ x' :: m')).
      assert (R1 : run_in (ups_b (len l) t' ++ [e1]) x1) by exact (OR_step _ _ _ _ _ _ _ _ _ Rx S1).
      assert (Rn : run_in ((ups_b (len l) t' ++ [e1]) ++ [e2]) x') by exact (OR_step _ _ _ _ _ _ _ _ _ R1 S2).
      assert (A1 : forall z, b_asks Bk z e1 = None) by (intros z; cbn [b_asks Bk behind up_made uw_B back_any]; now rewrite W1).
      assert (A2 : forall z, b_asks Bk z e2 = None) by (intros z; cbn [b_asks Bk behind up_made uw_B back_any]; rewrite W2; unfold begun; cbn [flat_map]; now rewrite Bg).
      split.
      { refine (BR_step _ _ _ _ _ (@mkBst Fr Bk d (l' ++ x1 :: m')) _ _ (BR_step _ _ _ _ _ _ _ _ R' _) _); rewrite <- Ll; [exact (BS_up Fr Bk (carry G) _ d l' x e1 x1 m' (once_step _ _ _ _ Rx S1) (A1 _))|exact (BS_up Fr Bk (carry G) _ d l' x1 e2 x' m' (once_step _ _ _ _ R1 S2) (A2 _))]. }
      split; [|split; [reflexivity|split; [exact Fin|]]].
      + constructor.
        * unfold downs_b in *. rewrite !flat_map_app, Sd; unfold ev; cbn [flat_map map bev_down app]; rewrite ?app_nil_r; reflexivity.
        * intros c. rewrite !ups_more, !wire_app, Su. unfold ups_b. rewrite flat_map_app. cbn [flat_map bev_up ev]. rewrite app_nil_r, <- app_assoc. f_equal. destruct (len l =? c); [|reflexivity]. apply (f_equal (app _)). change (wire [e1] ++ wire [e2] = [e0]). now rewrite W1, W2.
        * unfold holds_b in *. rewrite !flat_map_app, Sh; unfold ev; cbn [flat_map map bev_down app]; rewrite ?app_nil_r; reflexivity.
        * unfold picks_b in *. rewrite !flat_map_app, !map_app, Sp; unfold ev; cbn [flat_map map bev_down app]; rewrite ?app_nil_r; reflexivity.
        * unfold sends_b in *. rewrite !flat_map_app, !map_app, Ss; unfold ev; cbn [flat_map map bev_down app]; rewrite ?app_nil_r; reflexivity.
        * unfold gives_b in *. rewrite !flat_map_app, Sg; unfold ev; cbn [flat_map map bev_down app]; rewrite ?app_nil_r; reflexivity.
      + intros c y N. rewrite !ups_more. cbn [bev_up]. destruct (Oth _ _ _ Rn N) as [[-> ->]|[Q M]]; [rewrite Nat.eqb_refl; exact Rn|].
        destruct (Nat.eqb_spec (len l) c); [congruence|]. rewrite !app_nil_r. exact (Ou _ _ M). }
  destruct S as [d ups e d1 X P|d ups e d1 srcs X P Q|d ups|d l b e b' m X A|d l b e b' m a src X A Sf|d ups i v X|d ups h X]; cbn [r_dn r_up] in *.
  - subst d'. exists (t' ++ [@BDown Fr Bk e]), (@mkBst Fr Bk d1 us). split; [exact (BR_step _ _ _ _ _ _ _ _ R' (BS_down Fr Bk (carry G) t' d us e d1 (proj2 (step_std _ _ _ _ _ Dk) X) P))|]. split; [|split; [reflexivity|split; [exact Fu|]]].
    + constructor; intros; unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *; rewrite ?flat_map_app, ?map_app; cbn [flat_map map bev_down bev_up app]; rewrite ?app_nil_r; first [congruence|now auto|apply (f_equal2 (@app _)); [assumption|reflexivity]|idtac].
    + intros c x N. rewrite ups_more. cbn [bev_up]. rewrite app_nil_r. exact (Ou _ _ N).
  - subst d'. exists (t' ++ [@BGive Fr Bk e srcs]), (@mkBst Fr Bk d1 us). split.
    { refine (BR_step _ _ _ _ _ _ _ _ R' (BS_give Fr Bk (carry G) t' d us e d1 srcs (proj2 (step_std _ _ _ _ _ Dk) X) P _)). revert Q. apply Forall2_impl. intros x [|k|k] Y; cbn [GivenFrom] in *; try exact Y.
      all: destruct Y as (h & N & Y); rewrite <- Sp, nth_error_map in N; destruct (nth_error (picks_b t') k) as [h'|]; [|discriminate N]; injection N as <-; exists h'; split; [reflexivity|exact Y]. }
    split; [|split; [reflexivity|split; [exact Fu|]]].
    + constructor; intros; unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *; rewrite ?flat_map_app, ?map_app; cbn [flat_map map bev_down bev_up app]; rewrite ?app_nil_r; first [congruence|now auto|apply (f_equal2 (@app _)); [assumption|reflexivity]|idtac].
    + intros c x N. rewrite ups_more. cbn [bev_up]. rewrite app_nil_r. exact (Ou _ _ N).
  - subst d'. exists (t' ++ [@BOpen Fr Bk]), (@mkBst Fr Bk d (us ++ [ofresh])). split; [exact (BR_step _ _ _ _ _ _ _ _ R' (BS_open Fr Bk (carry G) t' d us))|]. split; [|split; [reflexivity|split; [apply Forall2_app; [exact Fu|constructor; [reflexivity|constructor]]|]]].
    + constructor; intros; unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *; rewrite ?flat_map_app, ?map_app; cbn [flat_map map bev_down bev_up app]; rewrite ?app_nil_r; first [congruence|now auto|apply (f_equal2 (@app _)); [assumption|reflexivity]|idtac].
    + intros c x N. rewrite ups_more. cbn [bev_up]. rewrite app_nil_r. cbn [r_up] in N. destruct (Nat.lt_ge_cases c (len us)) as [Q|Q]; [rewrite nth_error_app1 in N by exact Q; exact (Ou _ _ N)|].
      rewrite nth_error_app2 in N by exact Q. rewrite (proj2 (up_part _ _ _ _ _ _ R') c Q). destruct (c - len us) as [|[|j]]; try discriminate N. injection N as <-. constructor.
  - exact (Go d l b e b' m None None eq_refl X A eq_refl).
  - exact (Go d l b e b' m (Some a) src eq_refl X A Sf).
  - subst d'. exists (t' ++ [@BHold Fr Bk i v]), (@mkBst Fr Bk d us). split; [exact (BR_step _ _ _ _ _ _ _ _ R' (BS_hold Fr Bk (carry G) t' d us i v X))|]. split; [|split; [reflexivity|split; [exact Fu|]]].
    + constructor; intros; unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *; rewrite ?flat_map_app, ?map_app; cbn [flat_map map bev_down bev_up app]; rewrite ?app_nil_r; first [congruence|now auto|apply (f_equal2 (@app _)); [assumption|reflexivity]|idtac].
    + intros c x N. rewrite ups_more. cbn [bev_up]. rewrite app_nil_r. exact (Ou _ _ N).
  - subst d'. destruct X as (b & N & Y). destruct (f2_nth _ _ _ Fu _ _ N) as (x & Nx & ->). set (h' := @HFXBack.Taken Bk (tk_conn h) (tk_rs h)).
    exists (t' ++ [@BPick Fr Bk h']), (@mkBst Fr Bk d us). split.
    { refine (BR_step _ _ _ _ _ _ _ _ R' (BS_pick Fr Bk (carry G) t' d us h' _)). exists x. split; [exact Nx|]. change (shows1 (wire (ups_b (tk_conn h) t')) (o_two x) (tk_rs h)). rewrite Su. exact Y. }
    split; [|split; [reflexivity|split; [exact Fu|]]].
    + constructor; intros; unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *; rewrite ?flat_map_app, ?map_app; cbn [flat_map map bev_down bev_up app]; rewrite ?app_nil_r; first [congruence|now auto|apply (f_equal2 (@app _)); [assumption|reflexivity]|idtac]. rewrite Sp. destruct h. reflexivity.
    + intros c y N'. rewrite ups_more. cbn [bev_up]. rewrite app_nil_r. exact (Ou _ _ N').
Qed.

(** *** The same is said of both *)
Lemma whole_more {E Ld Lu Rq : Type} (Dn Dn' : @fact E Ld -> Prop) (Up Up' : nat -> @fact E Lu -> Prop) (A A' : Rq -> @spot Ld -> Prop) (S S' : nat -> @spot Lu -> Origin Rq -> Prop) (G G' : @spot Ld -> Rq -> option (nat * @spot Lu) -> Prop) :
  (forall f, Dn f -> Dn' f) -> (forall c f, Up c f -> Up' c f) -> (forall i a, A i a -> A' i a) -> (forall c q o, S c q o -> S' c q o) -> (forall m i x, G m i x -> G' m i x) -> forall f, Whole_run Dn Up A S G f -> Whole_run Dn' Up' A' S' G' f.
Proof.
  intros Hd Hu Ha Hs Hg f J. assert (Hr : forall h f0, side_ Dn Up h f0 -> side_ Dn' Up' h f0) by (intros [c|] f0 X; destruct X; constructor; auto).
  destruct J as [h c P|h m q P|h m P|h m b P|m r P|m P]; try (constructor; now apply Hr); inversion P; subst; [apply J_relays; eapply M_rsp; eauto|apply J_relays; eapply M_req; eauto|apply J_own; apply M_own; eauto].
Qed.
Section Said.
Variables (t : list (bev F1 B1)) (t' : list event).
Hypothesis Sm : Same_ t t'.
Hypothesis Nv : forall c, never_in (ups_b c t) = true.
Hypothesis Ou : forall c, exists x, run_in (ups_b c t') x.
Lemma up_said c f : Facts1 cx origin2 (ups_b c t) f <-> Sourced_ gone cx origin_idle (ups_b c t') f.
Proof.
  destruct (Ou c) as (x & R). rewrite <- (formal_facts gone cx origin_idle (ups_b c t')) by (rewrite (sm_up _ _ Sm); exact (Nv c)). rewrite (in_order_same _ _ _ _ tells_one plain_one _ _ f R), (sm_up _ _ Sm).
  split; [|now left]. intros [H|(a & n & B & _)]; [exact H|destruct (none_bound _ _ _ _ _ _ (Nv c) B)].
Qed.
Lemma up_done c e : deeds_ (std origin2) cx origin2 (ups_b c t) e -> deeds_o gone cx origin_idle (ups_b c t') e.
Proof.
  destruct (Ou c) as (x & R). rewrite <- (formal_deeds gone cx origin_idle (ups_b c t')) by (rewrite (sm_up _ _ Sm); exact (Nv c)). rewrite (in_order_deeds _ _ _ _ tells_one plain_one _ _ e R), (sm_up _ _ Sm).
  intros [H|(a & n & B & _)]; [exact H|destruct (none_bound _ _ _ _ _ _ (Nv c) B)].
Qed.
Lemma origin_said src : origin_b Fr Bk t' src = origin_b F1 B1 t src.
Proof. unfold origin_b. now rewrite (sm_hold _ _ Sm). Qed.
Lemma sent_said c q o : SentB F1 B1 req_at1 t c q o <-> SentB Fr Bk req_at1 t' c q o.
Proof.
  split; intros (x & I & Cx & Q & O).
  - rewrite <- (sm_send _ _ Sm) in I. apply in_map_iff in I as (y & <- & I). exists y. split; [exact I|]. split; [exact Cx|]. split; [exact Q|]. rewrite origin_said. exact O.
  - exists (over_s x). split; [rewrite <- (sm_send _ _ Sm); now apply in_map|]. split; [exact Cx|]. split; [exact Q|]. rewrite <- origin_said. exact O.
Qed.
Lemma given_said m i w : GivenB F1 B1 Stood1_ rsp_at1 t m i w <-> GivenB Fr Bk Stood1_ rsp_at1 t' m i w.
Proof.
  assert (H : forall src, option_map (fun h : taken B1 => (tk_conn h, rsp_at1 (b_from B1 (tk_rs h)))) (hand_b F1 B1 t src) = option_map (fun h : taken Bk => (tk_conn h, rsp_at1 (b_from Bk (tk_rs h)))) (hand_b Fr Bk t' src)).
  { intros [|k|k]; try reflexivity. cbn [hand_b]. rewrite <- (sm_pick _ _ Sm), nth_error_map. destruct (nth_error (picks_b t') k); reflexivity. }
  split; intros (x & src & I & St & Ei & Ew); exists x, src; (split; [first [rewrite (sm_give _ _ Sm)|rewrite <- (sm_give _ _ Sm)]; exact I|]); (split; [first [rewrite (sm_down _ _ Sm)|rewrite <- (sm_down _ _ Sm)]; exact St|]); (split; [exact Ei|]); rewrite Ew; [exact (H src)|exact (eq_sym (H src))].
Qed.
Theorem all_said f : AllB F1 B1 (Facts1 cl2 px) Stood1_ (Asked1_ cl2 px) (Facts1 cx origin2) req_at1 rsp_at1 t f <-> facts t' f.
Proof.
  split; apply whole_more; intros; first [now apply up_said|now apply sent_said|now apply given_said|idtac].
  - change (Facts1 cl2 px (downs_b t') f0). now rewrite (sm_down _ _ Sm).
  - change (Asked1_ cl2 px (downs_b t') i a). now rewrite (sm_down _ _ Sm).
  - rewrite <- (sm_down _ _ Sm). assumption.
  - rewrite <- (sm_down _ _ Sm). assumption.
Qed.
Theorem all_done e : deeds1_ cl2 px cx origin2 t e -> deeds t' e.
Proof.
  assert (As : forall i a, Asked1_ cl2 px (downs_b t) i a -> dw_Asked front_ (downs_b t') i a) by (intros i a H; change (Asked1_ cl2 px (downs_b t') i a); now rewrite (sm_down _ _ Sm)).
  intros [d H|c d H|m i c p a Gi H|c q i a Se H|c q Se].
  - apply TRDesyncVia.V_down. change (deeds_ (std px) cl2 px (downs_b t') d). now rewrite (sm_down _ _ Sm).
  - apply (TRDesyncVia.V_up _ _ _ _ (fun c => uw_E behind (ups_b c t'))). now apply up_done.
  - eapply TRDesyncVia.V_passed; [apply given_said; exact Gi|exact (As _ _ H)].
  - eapply TRDesyncVia.V_behalf; [apply sent_said; exact Se|exact (As _ _ H)].
  - apply TRDesyncVia.V_own. now apply sent_said.
Qed.
End Said.

(** ** Each of the five *)
Definition Needed (k : clause) : Prop := exists t, Exec t /\ Desync (deeds t) /\ Only k (facts t).
Theorem needs_cross : Needed Cross.
Proof.
  destruct crossed_only as ((s & R) & D & (L & A & S & O) & N). set (t := map (ev1 cx origin2 F1) (tale 1)) in *.
  destruct (proxy_in _ _ _ R) as (t' & s' & R' & Sm & _ & _ & Ou). exists t'.
  assert (Nv : forall c, never_in (ups_b c t) = true) by (intros [|[|c]]; vm_compute; reflexivity).
  assert (Ox : forall c, exists x, run_in (ups_b c t') x).
  { intros c. destruct (nth_error (r_up s') c) as [x|] eqn:E; [exists x; exact (Ou _ _ E)|]. apply nth_error_None in E. rewrite (proj2 (up_part _ _ _ _ _ _ R') c E). eexists. constructor. }
  split; [eexists _, _; exact R'|]. split; [refine (desync_more _ _ (all_done t t' Sm Nv Ox) _); right; right; left; exact D|].
  apply (only_as Cross _ _ (all_said t t' Sm Nv Ox)). split; [exact crossed_which|]. intros [] J; first [assumption|congruence].
Qed.
Lemma like_all : Like origin2 /\ Like origin_up /\ Like origin_idle.
Proof. repeat split. Qed.
Theorem needs_line : Needed Line.
Proof.
  destruct zero_run as (b & R). exists (placed (by_turn zero_)). refine (one_in Line _ _ _ _ _ _ _ _ _ _ _ _ R _ (unframed_d _ zero_is)).
  - discriminate.
  - apply (fits_client false _ origin2); try reflexivity; [now left|exact (proj1 like_all)].
  - exact (telling_std origin2).
  - exact (plain_passes cl2 origin2).
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct only_line_rsp as ((N & A & B & C & D) & _). split; [exact N|]. intros [] J; first [assumption|congruence].
Qed.
Theorem needs_stray : Needed Stray_.
Proof.
  destruct stray_run as (b & R). apply reply_hf in R. exists (placed (by_turn stray_)). refine (one_in Stray_ _ _ _ _ _ _ _ _ _ _ _ _ R _ stray_desync).
  - discriminate.
  - apply (fits_client false _ origin_idle); try reflexivity; [now right|exact (proj2 (proj2 like_all))].
  - exact (telling_std origin_idle).
  - exact (plain_std cl2 origin_idle).
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct stray_only as (N & A & B & C & D). split; [exact N|]. intros [] J; first [assumption|congruence].
Qed.
Theorem needs_out : Needed Out_.
Proof.
  destruct out_run as (b & R). exists (placed (by_turn out_)). refine (one_in Out_ _ _ _ _ _ _ _ _ _ _ _ _ R _ out_desync).
  - discriminate.
  - apply (fits_client false _ origin_up); try reflexivity; [now left|exact (proj1 (proj2 like_all))].
  - exact (telling_std origin_up).
  - exact (plain_passes cl2 origin_up).
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct out_only as (N & A & B & C & D). split; [exact N|]. intros [] J; first [assumption|congruence].
Qed.
Theorem needs_answer : Needed Answer.
Proof.
  destruct (made_alone gone cx origin_idle) as (((x & R) & D & (N & A & B & C & O)) & _). exists (placed crossed_half). refine (ordered_in Answer _ x _ _ _ D).
  - refine (orun_fits false g0 gone cl2 cx origin2 origin_idle _ _ _ _ _ _ R); [apply (fits_client false _ origin2); try reflexivity; [now right|exact (proj1 like_all)]|]. vm_compute. discriminate.
  - discriminate.
  - split; [exact N|]. intros [] J; first [assumption|congruence].
Qed.
(** *** Together
    What the intermediary hands on is written down as in the settled
    extraction ([TRBreachPair.told_all]): made for a request only if it is
    a response to one.  Before a client of HTTP/1.1 it always is, so this
    is no other set of deeds. *)
Local Abbreviation told := (told_all front_ behind).
Lemma told_same t : Exec t -> forall e, deeds t e <-> told t e.
Proof.
  intros (G & s & R) e. pose proof (one_labelled _ _ _ _ _ _ _ G t s R) as La. split; intros [d H|c d H|m i c p a Gi H|c q i a Se H|c q Se].
  - exact (TRDesyncVia.V_down _ _ _ _ _ _ H).
  - exact (TRDesyncVia.V_up _ _ _ _ _ _ _ H).
  - exact (TRDesyncVia.V_passed _ _ _ _ _ _ _ _ _ _ (conj Gi (La _ _ _ _ Gi H)) H).
  - exact (TRDesyncVia.V_behalf _ _ _ _ _ _ _ _ _ Se H).
  - exact (TRDesyncVia.V_own _ _ _ _ _ _ _ Se).
  - exact (TRDesyncVia.V_down _ _ _ _ _ _ H).
  - exact (TRDesyncVia.V_up _ _ _ _ _ _ _ H).
  - exact (TRDesyncVia.V_passed _ _ _ _ _ _ _ _ _ _ (proj1 Gi) H).
  - exact (TRDesyncVia.V_behalf _ _ _ _ _ _ _ _ _ Se H).
  - exact (TRDesyncVia.V_own _ _ _ _ _ _ _ Se).
Qed.
Theorem told_exact t : Exec t -> ((forall k, holds k (facts t)) <-> ~ Desync (told t)).
Proof. intros X. rewrite (domain_exact t X), (desync_same _ _ (told_same t X)). reflexivity. Qed.
Theorem each_needed : forall k, exists t, Exec t /\ Desync (told_all front_ behind t) /\ ~ holds k (facts_all front_ behind t) /\ forall j, j <> k -> holds j (facts_all front_ behind t).
Proof.
  assert (H : forall k, Needed k) by (intros []; [exact needs_line|exact needs_answer|exact needs_cross|exact needs_stray|exact needs_out]).
  intros k. destruct (H k) as (t & X & D & O). exists t. split; [exact X|]. split; [exact (proj1 (desync_same _ _ (told_same t X)) D)|exact O].
Qed.
(** Without one of them there is a desync that is not seen. *)
Corollary none_spared k : ~ forall t, Exec t -> (forall j, j <> k -> holds j (facts_all front_ behind t)) -> ~ Desync (told_all front_ behind t).
Proof. intros H. destruct (each_needed k) as (t & X & D & _ & O). exact (H t X O D). Qed.
