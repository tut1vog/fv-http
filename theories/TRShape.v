(** * SD-2.0-X, SD2-F51: whom a response was made for is a fact by itself

    [TRHop.Wire] has it from the place of the response: the i-th answer
    is about the i-th entry of the log.  Where a server may answer in any
    order this is wrong, and a desync goes unseen
    ([TRHistOrder.place_blind]).  Here the source is left open: [For g q]
    and [None_ g] are two relations, whatever they come from, and nothing
    is asked of them.

    - [Shape t]: what the events of a connection must have of the order of
      octets.  Each clause is about one end by itself, but for the server
      not having taken in, nor the client, what was never written.  None
      says that the two agree on a border, or on whom a response is for;
    - [From]: the facts of [TRHop.Wire] with this source; [deeds_from]:
      the deeds of [TRDesync.deeds1] with the same;
    - [shape_exact]: the core holds of the one exactly if there is no
      desync in the other;
    - [run_shape]: every execution of [QARead.Run] has the shape;
      [by_place], [by_place_deeds]: with the source by place they are
      [Wire] and [deeds1], so [TRDesync.core_is_no_desync] is a case. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRDesync.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** What is asked of the events *)
Record Shape (t : list xev) : Prop := {
  h_ask : forall i y, nth_error (begun t) i = Some y -> 0 < len (qi_text y);
  h_one : forall p i j, Of_req t p i -> Of_req t p j -> i = j;
  h_got : forall t1 t2 a n f, t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> (exists i, Of_req t a i) /\ (f = true -> 0 < n);
  h_text : forall g, In g (gens t) -> ri_text g <> [];
  h_tile : Tiles 0 (map IRsp (gens t));
  h_all : wrote_ t <= len (texts (map IRsp (gens t)));
  h_file : forall i a z f s, In (i, a, z, f, s) (files_ t) -> a <= z <= wrote_ t;
  h_turn : forall x y, In x (files_ t) -> In y (files_ t) -> x = y \/ (let '(i, a, z, f, _) := x in let '(i', a', z', f', _) := y in (z <= a' /\ i <= i' /\ (f = true -> i < i')) \/ (z' <= a /\ i' <= i /\ (f' = true -> i' < i)));
  h_shut : forall t1 t2, t = t1 ++ t2 -> In XsShut t1 -> wrote_ t = wrote_ t1 }.

(** ** The facts and the deeds, with a source from elsewhere *)
Definition by_source {E L} (f : @fact E L) : bool := match f with Answers _ _ | Stray _ => true | _ => false end.
Definition by_maker {L} (d : deed L) : bool := match d with Made_at _ _ | Made_unasked _ => true | _ => false end.
Section Source.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev).
Inductive From : @fact nat bool -> Prop :=
| R_wire f : by_source f = false -> Wire t f -> From f
| R_for g q : In g (gens t) -> For g q -> From (Answers (false, ri_at g) (true, q))
| R_none g : In g (gens t) -> None_ g -> From (Stray (false, ri_at g)).
Inductive deeds_from : deed bool -> Prop :=
| Q_deed d : by_maker d = false -> deeds1 t d -> deeds_from d
| Q_made g q : In g (gens t) -> For g q -> deeds_from (Made_at (false, ri_at g) (true, q))
| Q_none g : In g (gens t) -> None_ g -> deeds_from (Made_unasked (false, ri_at g)).
Lemma from_says c : From (Says c) <-> Wire t (Says c).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma from_exits m b : From (Exits m b) <-> Wire t (Exits m b).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma from_relays m r : ~ From (Relays m r).
Proof. intros H. inversion H as [f _ W| |]; subst. inversion W. Qed.
Lemma dput l a z e : deeds_from (Put l a z e) <-> deeds1 t (Put l a z e).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma dgot l a z v : deeds_from (Got l a z v) <-> deeds1 t (Got l a z v).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma dused p n : deeds_from (Used p n) <-> deeds1 t (Used p n).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma dasked p n : deeds_from (Asked p n) <-> deeds1 t (Asked p n).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma dthen b m x : deeds_from (Then_ b m x) <-> deeds1 t (Then_ b m x).
Proof. split; [intros H; now inversion H|now constructor]. Qed.

Hypothesis S : Shape t.
(** ** What the shape gives *)
Lemma sh_some g : In g (gens t) -> ri_at g < stop g.
Proof. intros I. pose proof (h_text _ S _ I) as N. unfold stop. destruct (ri_text g); [now destruct N|cbn; lia]. Qed.
Lemma sh_same g g' p : In g (gens t) -> In g' (gens t) -> ri_at g <= p < stop g -> ri_at g' <= p < stop g' -> g = g'.
Proof. intros I I' L L'. enough (E : IRsp g = IRsp g') by now injection E. exact (tile_one _ _ _ _ p (h_tile _ S) (in_map IRsp _ _ I) (in_map IRsp _ _ I') L L'). Qed.
Lemma sh_at p : p < wrote_ t -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g <= p < stop g.
Proof.
  intros L. pose proof (h_all _ S) as A. destruct (tile_at _ _ p (h_tile _ S)) as (m & I & O & _); [lia|]. apply in_map_iff in I as (g & <- & I). rewrite <- gives_gens in I. apply in_map_iff in I as ([[g' l] s] & <- & I). exists g', l, s. split; [exact I|exact O].
Qed.
Lemma sh_give x y : In x (gives_ t) -> In y (gives_ t) -> ri_at (fst (fst x)) = ri_at (fst (fst y)) -> x = y.
Proof. pose proof (h_tile _ S) as T. rewrite <- gives_gens in T. apply (tiles_once (fun x => fst (fst x)) _ _ T). intros [[g l] s] I. exact (h_text _ S _ (gives_in _ _ _ _ I)). Qed.
Lemma sh_begun i j y y' p : nth_error (begun t) i = Some y -> nth_error (begun t) j = Some y' -> qi_at y <= p < qi_at y + len (qi_text y) -> qi_at y' <= p < qi_at y' + len (qi_text y') -> i = j /\ y = y'.
Proof. intros Y Y' L L'. assert (i = j) as <- by (apply (h_one _ S p); [exists y|exists y']; auto). split; [reflexivity|congruence]. Qed.
Lemma sh_commits t1 t2 u1 u2 g z e z' e' : In g (gens t) -> t = t1 ++ t2 -> t = u1 ++ u2 -> Commits t1 g z e -> Commits u1 g z' e' -> e = Whole -> z' <= z /\ e' <> Broken.
Proof.
  intros Ig E1 E2 C D ->. destruct (commit_low _ _ _ _ (sh_some _ Ig) D) as [Lz Ne]. split; [|exact Ne]. pose proof (wrote_more u1 u2) as Mo. rewrite <- E2 in Mo. inversion C as [|? ? |m k M F Le|m r0 M By Lt Sh]; subst z; try discriminate; [lia|].
  pose proof (h_shut _ S _ _ E1 Sh) as W. destruct D as [?|(m' & k' & Fr) Lw|? ? _ _ ?|? ? _ _ ? _]; try lia.
  destruct (Nat.le_gt_cases (Datatypes.S (wrote_ u1)) (Nat.min (stop g) (wrote_ t1))) as [Q|Q]; [exact Q|exfalso]. rewrite <- (firstn_skipn (wrote_ t1 - ri_at g) (ri_text g)) in Fr. destruct (close_whole _ _ _ _ _ _ _ By Fr) as [_ Z]. apply (f_equal (@List.length _)) in Z. rewrite length_skipn in Z. unfold stop in *. cbn in Z. lia.
Qed.
Lemma sh_end g l s i a z f s' : TRHop.Ends_ t -> In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> z <= stop g.
Proof.
  intros En I J M. destruct (En _ _ _ _ _ _ _ _ I J M) as (Ea & _). destruct (Nat.le_gt_cases z (stop g)) as [Q|Q]; [exact Q|exfalso].
  destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (sh_at (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg). destruct (En _ _ _ _ _ _ _ _ I' J ltac:(lia)) as (Ea' & _).
  assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ _ I' I); cbn; congruence). injection X as -> _ _. lia.
Qed.
Lemma sh_file g l s i a z f s' : TRHop.Ends_ t -> In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> forall t1 t2 z0 e, t = t1 ++ t2 -> Commits t1 g z0 e -> Nat.max (ri_at g) a < Nat.min z0 z -> ri_at g = a /\ l = f /\ z0 <= z /\ (e = Whole -> z <= z0).
Proof.
  intros En I J t1 t2 z0 e E C M. destruct (commit_low _ _ _ _ (sh_some _ (gives_in _ _ _ _ I)) C) as [Lz _]. destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (Ea & El & Fr & Lo). pose proof (wrote_more t1 t2) as Mo. rewrite <- E in Mo. split; [exact Ea|]. split; [exact El|].
  destruct C as [Lt|F Lt|m k Mt F Le|m r0 Mt By Lt Sh]; [split; [lia|discriminate]|specialize (Fr F); split; [lia|discriminate]|specialize (Fr (ex_intro _ m (ex_intro _ k F))); split; lia|].
  pose proof (h_shut _ S _ _ E Sh) as W. split; [lia|intros _]. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. pose proof (sh_end _ _ _ _ _ _ _ _ En I J ltac:(lia)). lia.
Qed.

(** ** Without a desync the core holds *)
Section There.
Hypothesis No : ~ Desync deeds_from.
Lemma quiet : ~ D_message deeds_from. Proof. intros D. apply No. now left. Qed.
Lemma cut_right t1 t2 a n f : t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y)).
Proof.
  intros E I. destruct (h_got _ S _ _ _ _ _ E I) as ((i & y & Y & Lq) & _). exists i, y. split; [exact Y|].
  pose proof (proj2 (dput _ _ _ _) (H_ask t _ _ Y)) as P. pose proof (proj2 (dgot _ _ _ _) (H_take t _ _ _ _ _ E I)) as G.
  assert (Ea : qi_at y = a) by (destruct (Nat.eq_dec (qi_at y) a) as [X|X]; [exact X|exfalso; apply quiet; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]). subst a. split; [reflexivity|].
  split; [destruct (Nat.le_gt_cases n (len (qi_text y))) as [X|X]; [exact X|exfalso; apply quiet; refine (DM_long _ _ _ _ _ _ P G _); lia]|]. intros ->.
  destruct (Nat.lt_trichotomy n (len (qi_text y))) as [X|[X|X]]; [exfalso; apply quiet; refine (DM_short _ _ _ _ _ _ P G _); lia|exact X|exfalso; apply quiet; refine (DM_long _ _ _ _ _ _ P G _); lia].
Qed.
Lemma put_out g l s : In (g, l, s) (gives_ t) -> deeds_from (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_).
Proof. intros I. apply dput. exact (H_reply_out t _ _ _ I). Qed.
Lemma ends_there : TRHop.Ends_ t.
Proof.
  intros g l s i a z f s' I J M. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. pose proof (put_out _ _ _ I) as P. pose proof (proj2 (dgot _ _ _ _) (H_read t _ _ _ _ _ J ltac:(lia))) as G.
  assert (Ea : ri_at g = a). { destruct (Nat.lt_trichotomy (ri_at g) a) as [X|[X|X]]; [exfalso; apply quiet; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia|exact X|exfalso; apply quiet; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia]. }
  subst a. split; [reflexivity|]. split; [|split].
  - destruct (Bool.bool_dec l f) as [X|X]; [exact X|exfalso]. apply No. right. right. right. exists (false, ri_at g), (fate_of l s), (fate_of f s'). split; [apply dthen; exact (H_then_s t _ _ _ I)|]. split; [apply dthen; exact (H_then_c t _ _ _ _ _ J ltac:(lia))|]. destruct l, f, s, s'; try discriminate; now destruct X.
  - intros F. pose proof (proj2 (dput _ _ _ _) (H_reply t _ _ _ I F)) as Pf. destruct (Nat.lt_trichotomy (stop g) z) as [X|[X|X]]; [exfalso; apply quiet; refine (DM_long _ _ _ _ _ _ Pf G _); lia|exact X|exfalso; apply quiet; exact (DM_short _ _ _ _ _ _ Pf G X)].
  - destruct (Nat.le_gt_cases (Nat.min (stop g) (wrote_ t)) z) as [X|X]; [exact X|exfalso]. apply quiet. exact (DM_short _ _ _ _ _ _ P G X).
Qed.
(** What the server is said to come upon is a request, from its start. *)
Lemma up_there c : Wire t (Says c) -> c_line c = true -> Of_begun t c.
Proof.
  intros W L. inversion W as [i y N|t1 t2 a n f E I|? ? g l s ? ? ? I ?|i a z f s I| | | |]; subst c; try discriminate L.
  - exists i, y. cbn. repeat split; auto; [intros x [= <-]; reflexivity|discriminate].
  - destruct (cut_right _ _ _ _ _ E I) as (i & y & Y & At & Le & Al). pose proof (h_ask _ S _ _ Y) as Ps. exists i, y. split; [exact Y|]. cbn [c_from c_to c_last c_who c_ext]. unfold over_. subst a. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [discriminate|].
    split; [|destruct f; discriminate]. destruct f; [|discriminate]. intros _. rewrite (Al eq_refl). lia.
Qed.
Lemma up_agree c d : Of_begun t c -> Of_begun t d -> Meet c d -> Agree c d.
Proof.
  intros (i & y & Y & C1 & C2 & C3 & C4 & C5 & C6) (j & y' & Y' & D1 & D2 & D3 & D4 & D5 & D6) (_ & M).
  destruct (sh_begun _ _ _ _ (Nat.max (c_from c) (c_from d)) Y Y' ltac:(lia) ltac:(lia)) as [<- <-]. split; [intros x z Hx Hz; rewrite (C4 _ Hx), (D4 _ Hz); reflexivity|]. split; [congruence|]. split; [congruence|]. split; intros W; [rewrite (C5 W)|rewrite (D5 W)]; auto.
Qed.
Theorem shape_core : Core From.
Proof.
  pose proof ends_there as En. constructor.
  - assert (GF : forall t1 t2 g l s z0 e i a z f s', t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Commits t1 g z0 e -> In (i, a, z, f, s') (files_ t) -> Meet (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Agree (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f)).
    { intros t1 t2 g l s z0 e i a z f s' E I C J (_ & M). cbn in M. assert (I0 : In (g, l, s) (gives_ t)) by (rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). destruct (sh_file _ _ _ _ _ _ _ _ En I0 J _ _ _ _ E C M) as (E1 & E2 & E3 & E4). pose proof (proj2 (commit_low _ _ _ _ (sh_some _ (gives_in _ _ _ _ I0)) C)) as Ne.
      split; [discriminate|]. split; [exact E1|]. split; [exact E2|]. split; intros W; cbn in *; (split; [auto|auto; discriminate]). }
    intros c d Pc%from_says Pd%from_says M. destruct (c_line c) eqn:L.
    + apply up_agree; [exact (up_there _ Pc L)| |exact M]. apply (up_there _ Pd). destruct M as [E _]. congruence.
    + inversion Pc as [| |t1 t2 g l s z0 e Et I Cm|i a z f s I| | | |]; subst c; try discriminate L; inversion Pd as [| |u1 u2 g' l' s' z1 e' Eu I' Cm'|i' a' z' f' s' I'| | | |]; subst d; try (destruct M as [E _]; discriminate E).
      * assert (J : In (g, l, s) (gives_ t)) by (rewrite Et; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). assert (J' : In (g', l', s') (gives_ t)) by (rewrite Eu; unfold gives_; rewrite flat_map_app; apply in_or_app; now left).
        destruct M as [_ M]. cbn in M. pose proof (commit_low _ _ _ _ (sh_some _ (gives_in _ _ _ _ J)) Cm) as [Lc _]. pose proof (commit_low _ _ _ _ (sh_some _ (gives_in _ _ _ _ J')) Cm') as [Lc' _].
        assert (g = g') as <- by (apply (sh_same _ _ (Nat.max (ri_at g) (ri_at g')) (gives_in _ _ _ _ J) (gives_in _ _ _ _ J')); lia). assert (E : (g, l, s) = (g, l', s')) by (exact (sh_give _ _ J J' eq_refl)). injection E as <- <-. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        split; intros W; cbn in *; [exact (sh_commits _ _ _ _ _ _ _ _ _ (gives_in _ _ _ _ J) Et Eu Cm Cm' W)|exact (sh_commits _ _ _ _ _ _ _ _ _ (gives_in _ _ _ _ J) Eu Et Cm' Cm W)].
      * exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Et I Cm I' M).
      * apply agree_sym. exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Eu I' Cm' I (meet_sym _ _ M)).
      * destruct M as [_ M]. cbn in M. destruct (h_turn _ S _ _ I I') as [E|E]; [injection E as <- <- <- <- <-|destruct (h_file _ S _ _ _ _ _ I), (h_file _ S _ _ _ _ _ I'); lia]. split; [cbn; congruence|]. repeat split; cbn; auto; discriminate.
  - intros m q c d x y A Pc%from_says Pd%from_says Ec Ed Sc Sd Wc Wd. inversion A as [f B _ E|g q0 Ig Fg [Em Eqq]|]; [subst f; discriminate B|]. rewrite <- Em in Ec. rewrite <- Eqq in Ed. destruct (Nat.eq_dec x y) as [Q|Q]; [exact Q|exfalso].
    inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s I'| | | |]; subst c; unfold c_at, Some_unit in *; cbn [c_line c_from c_to c_who] in *; try discriminate Ec; try discriminate Wc. injection Ec as Ea. injection Wc as ->.
    inversion Pd as [i y' Y| | | | | | |]; subst d; cbn [c_line c_from c_to c_who] in *; try discriminate Ed; try discriminate Wd. injection Ed as Eq. injection Wd as ->.
    apply No. right. right. left. refine (DA_other _ _ _ _ _ (Q_made _ _ Ig Fg) _ _ (fun X => Q (eq_sym X))); [rewrite <- Eq; apply dasked; exact (H_asked t _ _ Y)|]. apply dused. exact (H_used t _ _ _ _ _ (ri_at g) I' ltac:(lia)).
  - intros m q r0 _ Re. destruct (from_relays _ _ Re).
  - intros m c St Pc%from_says Ec Sc. inversion St as [f B _ E| |g Ig Fg Em]; [subst f; discriminate B|]. rewrite <- Em in Ec. inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s I'| | | |]; subst c; unfold c_at, Some_unit in *; cbn [c_line c_from c_to c_who] in *; try discriminate Ec; [reflexivity|]. injection Ec as ->. exfalso.
    destruct (h_file _ S _ _ _ _ _ I') as [_ Lw]. rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[g0 l0] s0] & Eg & I). cbn in Eg. subst g0. pose proof (sh_some _ (gives_in _ _ _ _ I)) as Lg.
    apply No. right. right. left. refine (DA_none _ _ _ _ _ (ri_at g) _ (put_out _ _ _ I) _ (Q_none _ (gives_in _ _ _ _ I) Fg) _); [lia|]. apply dused. exact (H_used t _ _ _ _ _ (ri_at g) I' ltac:(lia)).
  - intros c d x Pc%from_says Pd%from_says Wc Wd L Sc Sd La. unfold Some_unit in *. inversion Pc as [i y Y| | |i a z f s I| | | |]; subst c; try discriminate Wc; inversion Pd as [i' y' Y'| | |i' a' z' f' s' I'| | | |]; subst d; try discriminate Wd; try discriminate L; cbn in *; injection Wc as ->; injection Wd as ->.
    + rewrite Y in Y'. injection Y' as <-. lia.
    + subst f. destruct (h_turn _ S _ _ I I') as [E|[(E1 & E2 & E3)|(E1 & E2 & E3)]]; [injection E as <- <- <- <-; lia|specialize (E3 eq_refl); lia|]. destruct (h_file _ S _ _ _ _ _ I'). lia.
  - assert (Ou : forall g s i z s', In (g, true, s) (gives_ t) -> In (i, ri_at g, z, true, s') (files_ t) -> ri_at g < z -> s = s').
    { intros g s i z s' I J Lz. destruct (Bool.bool_dec s s') as [X|X]; [exact X|exfalso]. apply No. right. right. right. exists (false, ri_at g), (fate_of true s), (fate_of true s'). split; [apply dthen; exact (H_then_s t _ _ _ I)|]. split; [apply dthen; exact (H_then_c t _ _ _ _ _ J Lz)|]. destruct s, s'; try discriminate; now destruct X. }
    intros m s s' P1%from_exits P2%from_exits. destruct (wire_exits _ _ _ P1) as [(g & I & ->)|(i & a & z & I & L & ->)]; destruct (wire_exits _ _ _ P2) as [(g' & I' & E')|(i' & a' & z' & I' & L' & E')]; injection E' as E'.
    + assert (X : (g, true, s) = (g', true, s')) by (apply (sh_give _ _ I I'); exact E'). now injection X.
    + subst a'. exact (Ou _ _ _ _ _ I I' L').
    + subst a. symmetry. exact (Ou _ _ _ _ _ I' I L).
    + subst a'. destruct (h_turn _ S _ _ I I') as [X|X]; [now injection X|]. destruct (h_file _ S _ _ _ _ _ I), (h_file _ S _ _ _ _ _ I'). lia.
Qed.
End There.

(** ** And where it holds there is none *)
Section Back.
Hypothesis C : Core From.
Lemma line_up a z e a' n v : deeds1 t (Put true a z e) -> (exists t1 t2, t = t1 ++ t2 /\ In (a', n, v) (bk_got (book_of t1))) -> Nat.max a a' < Nat.min z (a' + over_ n) -> a = a' /\ a' + over_ n <= z /\ (v = true -> z <= a' + over_ n) /\ e = Over.
Proof.
  intros P (t1 & t2 & E & I) M. inversion P as [i y N| | | | | | | | | | |]; subst.
  destruct (k_line _ C _ _ (proj2 (from_says _) (W_req _ _ _ N)) (proj2 (from_says _) (W_got _ _ _ _ _ _ E I)) (conj eq_refl M)) as (_ & Fr & _ & W1 & W2). cbn [c_from c_to c_ext] in *. split; [exact Fr|]. split; [exact (proj1 (W1 eq_refl))|]. split; [|reflexivity]. intros ->. exact (proj1 (W2 eq_refl)).
Qed.
Lemma ends_back : TRHop.Ends_ t.
Proof.
  intros g l s i a z f s' I J M. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw].
  assert (Gi : forall z0 e, Commits t g z0 e -> Nat.max (ri_at g) a < Nat.min z0 z -> Agree (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f)).
  { intros z0 e Cm Mt. apply (k_line _ C _ _ (proj2 (from_says _) (W_give _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I Cm)) (proj2 (from_says _) (W_file _ _ _ _ _ _ J))). split; [reflexivity|exact Mt]. }
  destruct (Gi _ _ (C_sent t g ltac:(lia)) ltac:(lia)) as (_ & Fr & La & _ & W2). cbn in *. destruct (W2 eq_refl) as [W3 _]. cbn in W3. split; [exact Fr|]. split; [exact La|]. split; [|exact W3]. intros F. destruct (Nat.le_gt_cases (stop g) (wrote_ t)) as [Q|Q].
  - destruct (Nat.le_gt_cases z (stop g)) as [Z|Z]; [lia|exfalso]. destruct (sh_at (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg).
    destruct (k_line _ C _ _ (proj2 (from_says _) (W_give _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I' (C_sent t g' ltac:(lia)))) (proj2 (from_says _) (W_file _ _ _ _ _ _ J))) as (_ & Fr' & _); [split; [reflexivity|cbn; lia]|]. cbn in Fr'.
    assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ _ I' I); cbn; congruence). injection X as -> _ _. lia.
  - destruct (Gi _ _ (C_more t g F ltac:(lia)) ltac:(lia)) as (_ & _ & _ & _ & W5). destruct (W5 eq_refl). cbn in *. lia.
Qed.
(** Whoever used a unit of a response read that response from its start. *)
Lemma used_from g l s p n : In (g, l, s) (gives_ t) -> ri_at g <= p < stop g -> deeds1 t (Used (false, p) n) -> exists z f s', In (n, ri_at g, z, f, s') (files_ t) /\ ri_at g < z.
Proof.
  intros I Lp U. inversion U as [| | | | | | | | | |i0 a z f s' p0 J Lz|]; subst. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (ends_back _ _ _ _ _ _ _ _ I J ltac:(lia)) as (<- & _). exists z, f, s'. split; [exact J|lia].
Qed.
Lemma used_right g l s p n q n' : In (g, l, s) (gives_ t) -> ri_at g <= p < stop g -> deeds1 t (Used (false, p) n) -> For g q -> deeds1 t (Asked (true, q) n') -> n' = n.
Proof.
  intros I Lp U F A. destruct (used_from _ _ _ _ _ I Lp U) as (z & f & s' & J & Lz). inversion A as [|i y Y| | | | | | | | | |]; subst. pose proof (h_ask _ S _ _ Y) as Ps. symmetry.
  refine (k_answer _ C _ _ _ _ _ _ (R_for _ _ (gives_in _ _ _ _ I) F) (proj2 (from_says _) (W_file _ _ _ _ _ _ J)) (proj2 (from_says _) (W_req _ _ _ Y)) eq_refl eq_refl _ _ eq_refl eq_refl); unfold Some_unit; cbn; lia.
Qed.
Lemma put_there a z e : deeds1 t (Put false a z e) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ z <= stop g /\ e <> Cut /\ (z = Nat.min (stop g) (wrote_ t) \/ Framed g /\ z = stop g) /\ (e = Over -> z = stop g \/ z = wrote_ t).
Proof. intros H. inversion H as [| | |g l s I F|g l s I|g l s I F Sh| | | | | |]; subst; exists g, l, s; (split; [exact I|]); (split; [reflexivity|]); (split; [lia|]); (split; [discriminate|]); (split; [auto|]); try discriminate; intros _; lia. Qed.
Lemma put_at a z e g : deeds1 t (Put false a z e) -> In g (gens t) -> a = ri_at g -> exists l s, In (g, l, s) (gives_ t) /\ z <= stop g.
Proof.
  intros P Ig ->. destruct (put_there _ _ _ P) as (g' & l & s & I & Ea & Le & _). assert (g' = g) as ->; [|eauto]. pose proof (sh_some _ (gives_in _ _ _ _ I)). pose proof (sh_some _ Ig). apply (sh_same _ _ (ri_at g) (gives_in _ _ _ _ I) Ig); lia.
Qed.
Lemma used_down p n : deeds1 t (Used p n) -> fst p = false.
Proof. intros U. inversion U. reflexivity. Qed.
Theorem shape_out : ~ Desync deeds_from.
Proof.
  pose proof ends_back as En.
  assert (Gt : forall a z v, deeds1 t (Got true a z v) -> exists n, z = a + n /\ (exists t1 t2, t = t1 ++ t2 /\ In (a, n, v) (bk_got (book_of t1))) /\ (v = true -> 0 < n)).
  { intros a z v G. inversion G as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst a z v. exists n. split; [reflexivity|]. split; [eauto|exact (proj2 (h_got _ S _ _ _ _ _ E I))]. }
  assert (Pt : forall a z e, deeds1 t (Put true a z e) -> a < z) by (intros a z e P; inversion P as [i y N| | | | | | | | | | |]; subst; pose proof (h_ask _ S _ _ N); lia).
  assert (Gf : forall a z v, deeds1 t (Got false a z v) -> a < z /\ exists i f s, In (i, a, z, f, s) (files_ t)) by (intros a z v G; inversion G; subst; eauto 6).
  assert (Rs : forall a z e a' z' v, deeds1 t (Put false a z e) -> deeds1 t (Got false a' z' v) -> Nat.max a a' < Nat.min z z' -> a = a' /\ z <= z' /\ (e = Over -> z' <= z) /\ e <> Cut).
  { intros a z e a' z' v P G M. destruct (put_there _ _ _ P) as (g & l & s & I & <- & Le & Ne & Z & Ov). destruct (Gf _ _ _ G) as (_ & i & f & s' & J). destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (A1 & _ & A3 & A4). split; [exact A1|].
    split; [destruct Z as [->|(F & ->)]; [exact A4|specialize (A3 F); lia]|]. split; [|exact Ne]. intros Eo. destruct (Ov Eo) as [->| ->]; [exact (sh_end _ _ _ _ _ _ _ _ En I J ltac:(lia))|exact Lw]. }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P%dput G%dgot M|l a z e a' z' v P%dput G%dgot M1 M2|l a z e z' P%dput G%dgot M|l a z z' v P%dput G%dgot M|l a z z' P%dput G%dgot M]; destruct l.
    + destruct (Gt _ _ _ G) as (n & -> & X & _). destruct (line_up _ _ _ _ _ _ P X ltac:(unfold over_; lia)). lia.
    + destruct (Gf _ _ _ G). destruct (Rs _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Gt _ _ _ G) as (n & -> & X & _). destruct (line_up _ _ _ _ _ _ P X ltac:(unfold over_; lia)). lia.
    + destruct (Rs _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Gt _ _ _ G) as (n & -> & X & Q). specialize (Q eq_refl). pose proof (Pt _ _ _ P). destruct (line_up _ _ _ _ _ _ P X ltac:(unfold over_; lia)) as (_ & _ & K & _). specialize (K eq_refl). unfold over_ in K. lia.
    + destruct (Gf _ _ _ G). destruct (Rs _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Gt _ _ _ G) as (n & -> & X & _). destruct (line_up _ _ _ _ _ _ P X ltac:(unfold over_; lia)) as (_ & K & _). unfold over_ in K. lia.
    + destruct (Rs _ _ _ _ _ _ P G ltac:(lia)) as (_ & _ & Q & _). specialize (Q eq_refl). lia.
    + inversion P.
    + destruct (put_there _ _ _ P) as (_ & _ & _ & _ & _ & _ & Q & _). now apply Q.
  - destruct D as (l & a & z & e & p & q & n & n' & P%dput & Lp & Md & Ak%dasked & U%dused & Ne). inversion Md as [d B _|g q0 Ig Fg|]; subst; [discriminate B|]. destruct (put_at _ _ _ _ P Ig eq_refl) as (l & s & I & Le).
    exact (Ne (used_right _ _ _ p _ _ _ I ltac:(lia) U Fg Ak)).
  - destruct D as [m q n n' Md Ak%dasked U%dused Ne|l a z e p n P%dput Lp Mu U%dused|m r0 q q' q0 P|m r0 q q' P|m r0 q P]; try (inversion P as [d B X| |]; subst; inversion X; fail).
    + inversion Md as [d B _|g q0 Ig Fg|]; subst; [discriminate B|]. pose proof (sh_some _ Ig). pose proof Ig as Ig'. rewrite <- gives_gens in Ig'. apply in_map_iff in Ig' as ([[g0 l] s] & Eg & I). cbn in Eg. subst g0. exact (Ne (used_right _ _ _ (ri_at g) _ _ _ I ltac:(lia) U Fg Ak)).
    + inversion Mu as [d B _| |g Ig Fg]; subst; [discriminate B|]. destruct (put_at _ _ _ _ P Ig eq_refl) as (l & s & I & Le). destruct (used_from _ _ _ p _ I ltac:(lia) U) as (z' & f & s' & J & Lz).
      pose proof (k_stray _ C _ _ (R_none _ Ig Fg) (proj2 (from_says _) (W_file _ _ _ _ _ _ J)) eq_refl Lz) as X. discriminate X.
  - destruct D as (m & x & y & A%dthen & A'%dthen & Ne). inversion A as [| | | | | |g l s I| | | | |]; subst. inversion A' as [| | | | | | | | | | |i a z f s' J Lz]; subst. pose proof (sh_some _ (gives_in _ _ _ _ I)) as Lg.
    destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (_ & -> & _). destruct f; [|now apply Ne]. apply Ne. rewrite (k_out _ C _ _ _ (proj2 (from_exits _ _) (W_out_s _ _ _ I)) (proj2 (from_exits _ _) (W_out_c _ _ _ _ _ J Lz))). reflexivity.
Qed.
End Back.
Theorem shape_exact : Core From <-> ~ Desync deeds_from.
Proof. split; [exact shape_out|exact shape_core]. Qed.
End Source.

(** ** With ends that the reader is bound to
    [Pr a n]: the server is bound to take [n] octets from [a] for whole
    ([TRPledge]).  All that is asked is that the place is within a request
    that was begun, and the number not 0. *)
Section Bound.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev) (Pr : nat -> nat -> Prop).
Hypothesis S : Shape t.
Hypothesis Ov : forall a n, Pr a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Local Abbreviation F0 := (From For None_ t).
Local Abbreviation D0 := (deeds_from For None_ t).
Definition bind_ (a n : nat) : @claim nat bool := Claim None true a (a + n) Whole true.
Definition From_ (f : @fact nat bool) : Prop := F0 f \/ exists a n, Pr a n /\ f = Says (bind_ a n).
Definition deeds_bound (d : deed bool) : Prop := D0 d \/ exists a n, Pr a n /\ d = Got true a (a + n) true.
Lemma bound_core : Core F0 -> (forall a n, Pr a n -> Of_begun t (bind_ a n)) -> Core From_.
Proof.
  intros C Pl. assert (No : ~ Desync D0) by exact (proj1 (shape_exact _ _ _ S) C). constructor.
  - intros c d Pc Pd M. destruct (c_line c) eqn:L.
    + assert (L' : c_line d = true) by (destruct M; congruence). apply (up_agree _ S); [| |exact M]; [destruct Pc as [Pc|(a & n & B & [= ->])]|destruct Pd as [Pd|(a & n & B & [= ->])]]; first [exact (Pl _ _ B)|apply (up_there _ _ _ S No); [now apply from_says in Pc|exact L]|apply (up_there _ _ _ S No); [now apply from_says in Pd|exact L']].
    + destruct Pc as [Pc|(a & n & B & [= ->])]; [|discriminate L]. destruct Pd as [Pd|(a & n & B & [= ->])]; [|destruct M as [M _]; cbn in M; congruence]. exact (k_line _ C _ _ Pc Pd M).
  - intros m q c d x y [Pa|(? & ? & _ & Pa)] [Pc|(? & ? & _ & [= ->])] [Pd|(? & ? & _ & [= ->])] Ec Ed Sc Sd Wc Wd; try discriminate. exact (k_answer _ C _ _ _ _ _ _ Pa Pc Pd Ec Ed Sc Sd Wc Wd).
  - intros m q r0 [Pa|(? & ? & _ & Pa)] [Pb|(? & ? & _ & Pb)]; try discriminate. destruct (from_relays _ _ _ _ _ Pb).
  - intros m c [Pa|(? & ? & _ & Pa)] [Pc|(? & ? & _ & [= ->])] Ec Sc; try discriminate; [exact (k_stray _ C _ _ Pa Pc Ec Sc)|reflexivity].
  - intros c d x [Pc|(? & ? & _ & [= ->])] [Pd|(? & ? & _ & [= ->])] Wc Wd El Sc Sd La; try discriminate. exact (k_life _ C _ _ _ Pc Pd Wc Wd El Sc Sd La).
  - intros m x y [Pa|(? & ? & _ & Pa)] [Pb|(? & ? & _ & Pb)]; try discriminate. exact (k_out _ C _ _ _ Pa Pb).
Qed.
Lemma deeds_only d : deeds_bound d -> (forall a z, d <> Got true a z true) -> D0 d.
Proof. intros [H|(a & n & _ & ->)] N; [exact H|destruct (N _ _ eq_refl)]. Qed.
Theorem bound_exact : Core From_ <-> ~ Desync deeds_bound.
Proof.
  split.
  - intros C D. assert (C1 : Core F0) by (refine (core_less _ _ _ C); intros f H; now left). pose proof (proj1 (shape_exact _ _ _ S) C1) as N1.
    assert (K : forall a z e a' n, D0 (Put true a z e) -> Pr a' n -> (a < a' < z \/ a' < a < a' + n /\ a < z \/ a = a' /\ a < z) -> a = a' /\ z = a' + n /\ e = Over).
    { intros a z e a' n P%dput B M. inversion P as [i y Y| | | | | | | | | | |]; subst. destruct (Ov _ _ B) as (Pn & _).
      destruct (k_line _ C (Claim_ (Some i) true (qi_at y) (qi_at y + len (qi_text y)) Whole true) (bind_ a' n)) as (_ & E1 & _ & W1 & W2).
      - left. apply from_says. exact (W_req _ _ _ Y).
      - right. exists a', n. auto.
      - split; [reflexivity|cbn; lia].
      - cbn in E1. destruct (W1 eq_refl) as [Z1 _]. destruct (W2 eq_refl) as [Z2 _]. cbn in Z1, Z2. split; [exact E1|]. split; [lia|reflexivity]. }
    destruct D as [D|[D|[D|D]]].
    + destruct D as [l a z e a' z' v P [G|(x & n & B & [= -> -> -> ->])] M|l a z e a' z' v P [G|(x & n & B & [= -> -> -> ->])] M1 M2|l a z e z' P [G|(x & n & B & [= -> -> ->])] M|l a z z' v P [G|(x & n & B & [= -> -> -> ->])] M|l a z z' P [G|(x & n & B & [= -> -> ->])] M];
        apply deeds_only in P; try discriminate; try (apply N1; left; first [exact (DM_inside _ _ _ _ _ _ _ _ P G M)|exact (DM_across _ _ _ _ _ _ _ _ P G M1 M2)|exact (DM_short _ _ _ _ _ _ P G M)|exact (DM_long _ _ _ _ _ _ P G M)|exact (DM_cut _ _ _ _ _ P G M)]);
        destruct (Ov _ _ B) as (Pn & _); destruct (K _ _ _ _ _ P B ltac:(lia)) as (E1 & E2 & E3); try discriminate E3; lia.
    + apply N1. right. left. destruct D as (l & a & z & e & p & q & n & n' & A & Lp & M & Q & U & Ne). exists l, a, z, e, p, q, n, n'. repeat split; try apply deeds_only; try assumption; try discriminate; lia.
    + apply N1. right. right. left. destruct D; repeat match goal with H : deeds_bound _ |- _ => apply deeds_only in H; [|discriminate] end; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; eauto.
    + apply N1. right. right. right. destruct D as (m & x & y & A & B & Ne). exists m, x, y. repeat split; try apply deeds_only; try assumption; discriminate.
  - intros N. assert (N1 : ~ Desync D0) by (intros D; apply N; refine (desync_more _ _ _ D); intros d H; now left). apply (bound_core (proj2 (shape_exact _ _ _ S) N1)).
    intros a n B. destruct (Ov _ _ B) as (Pn & i & y & Y & L). assert (G : deeds_bound (Got true a (a + n) true)) by (right; eauto). assert (P : deeds_bound (Put true (qi_at y) (qi_at y + len (qi_text y)) Over)) by (left; apply dput; exact (H_ask _ _ _ Y)).
    assert (E1 : qi_at y = a) by (destruct (Nat.eq_dec (qi_at y) a) as [X|X]; [exact X|exfalso; apply N; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]). subst a.
    assert (E2 : n = len (qi_text y)). { destruct (Nat.lt_trichotomy n (len (qi_text y))) as [X|[X|X]]; [exfalso; apply N; left; refine (DM_short _ _ _ _ _ _ P G _); lia|exact X|exfalso; apply N; left; refine (DM_long _ _ _ _ _ _ P G _); lia]. }
    exists i, y. subst n. cbn. repeat split; auto; discriminate.
Qed.
End Bound.

(** ** The executions of before *)
Theorem run_shape r cc sc t b : Solid r -> QARead.Run r cc sc t b -> Shape t.
Proof.
  intros So R. destruct (filed _ _ _ _ _ R) as (_ & Fk & Fo). destruct (gens_lie _ _ _ So _ _ R) as [T Lg]. constructor.
  - intros i y Y. apply (proj2 (begun_place _ _ _ _ _ R) _ _ Y).
  - intros p i j. exact (of_one _ _ _ _ _ p i j R).
  - intros t1 t2 a n f E I. pose proof R as R0. rewrite E in R0. destruct (whole_front _ _ _ _ _ _ R0) as (b1 & R1). split; [|intros ->; exact (got_some _ _ _ So _ _ _ _ R1 I)].
    pose proof (sd_got _ _ (sound _ _ _ (so_head _ So) _ _ R1) _ _ _ I) as Q. unfold in_reach in Q. cbn [fst snd] in Q. destruct (req_over _ _ _ So _ _ a R1 ltac:(lia)) as (i & y & Y & Lq). exists i, y. split; [|exact Lq]. rewrite E, begun_app, nth_error_app1 by (apply nth_error_Some; congruence). exact Y.
  - intros g I. exact (gens_text _ _ _ _ _ _ R I).
  - exact T.
  - rewrite Lg. pose proof (sd_len _ _ (sound _ _ _ (so_head _ So) _ _ R)) as L. rewrite L. unfold wrote_. rewrite <- (state_outs _ _ _ ToClient _ _ R). cbn [s_side]. lia.
  - intros i a z f s I. split; [apply (Fk _ _ _ _ _ I)|exact (file_out _ _ _ _ _ _ _ _ _ _ R I)].
  - exact Fo.
  - intros t1 t2 -> I. exact (shut_still _ _ _ _ _ _ R I).
Qed.
(** The source by the place of the response. *)
Definition place_for (t : list xev) (g : rinst) (a : nat) : Prop := exists n, nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)).
Definition place_none (t : list xev) (g : rinst) : Prop := nth_error (bk_back (book_of t)) (ri_at g) = Some None.
Lemma given t g : In g (gens t) -> exists l s, In (g, l, s) (gives_ t).
Proof. intros I. rewrite <- gives_gens in I. apply in_map_iff in I as ([[g0 l] s] & <- & I). eauto. Qed.
Theorem by_place t f : From (place_for t) (place_none t) t f <-> Wire t f.
Proof.
  split.
  - intros [f0 _ W|g q I (n & N)|g I N]; [exact W| |]; destruct (given _ _ I) as (l & s & J); [exact (W_for _ _ _ _ _ _ J N)|exact (W_none _ _ _ _ J N)].
  - intros W. destruct (by_source f) eqn:B; [|now constructor]. destruct W as [| | | |g l s a n I N|g l s I N| |]; try discriminate B; [exact (R_for _ _ _ _ _ (gives_in _ _ _ _ I) (ex_intro _ n N))|exact (R_none _ _ _ _ (gives_in _ _ _ _ I) N)].
Qed.
Theorem by_place_deeds t d : deeds_from (place_for t) (place_none t) t d <-> deeds1 t d.
Proof.
  split.
  - intros [d0 _ W|g q I (n & N)|g I N]; [exact W| |]; destruct (given _ _ I) as (l & s & J); [exact (H_made _ _ _ _ _ _ J N)|exact (H_unasked _ _ _ _ J N)].
  - intros W. destruct (by_maker d) eqn:B; [|now constructor]. destruct W as [| | | | | | |g l s a n I N|g l s I N| | |]; try discriminate B; [exact (Q_made _ _ _ _ _ (gives_in _ _ _ _ I) (ex_intro _ n N))|exact (Q_none _ _ _ _ (gives_in _ _ _ _ I) N)].
Qed.
