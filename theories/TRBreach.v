(** * SD-2.0-X, SD2-F52: what a violation of the core is, and which desync
      it is

    [TRDesync], [TRPledge] and [TRMade] show that the core holds exactly
    where there is no desync.  Of an execution where the core does not hold
    that says only that there cannot be none.  Here the desync is given.

    - [Breach P]: facts of [P] that contradict each other, one kind for each
      condition of the core, and no negation of a statement on all facts;
    - [breach_out]: with a breach the core does not hold.  [breach_free]:
      the core holds exactly if there is no breach, for any facts whatever;
      so [not_not]: if it does not hold, there cannot be no breach;
    - [listed_core]: if the facts are those of a finite list, then the core
      holds or there is a breach;
    - [breach_desync], [desync_breach]: on an HTTP/1.1 connection, with a
      source of any kind and with the pledges, from each breach a desync is
      made, and from each desync a breach.  No excluded middle, and nothing
      is supposed decidable;
    - [real_], [real_listed]: so where the facts are listed, a violation of
      the core is a desync that can be named. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRPledge TRShape HXWrite HXReply HXPledge HXOrder TRHistOrder TRMade.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** Facts against each other *)
Section Facts.
Context {E L : Type}.
Variable P : @fact E L -> Prop.
(** Two claims on the same octets that cannot both be right. *)
Inductive Differ (c d : @claim E L) : Prop :=
| Df_who x y : c_who c = Some x -> c_who d = Some y -> x <> y -> Differ c d
| Df_from : c_from c <> c_from d -> Differ c d
| Df_last : c_last c <> c_last d -> Differ c d
| Df_past : c_ext c = Whole -> c_to c < c_to d -> Differ c d         (* one is whole, and the other goes on *)
| Df_broken : c_ext c = Whole -> c_ext d = Broken -> Differ c d
| Df_past_ : c_ext d = Whole -> c_to d < c_to c -> Differ c d
| Df_broken_ : c_ext d = Whole -> c_ext c = Broken -> Differ c d.
Inductive Breach : Prop :=
| Br_line c d : P (Says c) -> P (Says d) -> Meet c d -> Differ c d -> Breach
| Br_answer c d x y : P (Answers (c_at c) (c_at d)) -> P (Says c) -> P (Says d) -> Some_unit c -> Some_unit d -> c_who c = Some x -> c_who d = Some y -> x <> y -> Breach
| Br_rooted m q r : P (Answers m q) -> P (Relays m r) -> P (Stray r) -> Breach
| Br_own m q r q' : P (Answers m q) -> P (Relays m r) -> P (Answers r q') -> P (Own q') -> Breach
| Br_cross m q r q' q0 : P (Answers m q) -> P (Relays m r) -> P (Answers r q') -> P (Relays q' q0) -> q0 <> q -> Breach
| Br_stray c x : P (Stray (c_at c)) -> P (Says c) -> Some_unit c -> c_who c = Some x -> Breach
| Br_life c d x : P (Says c) -> P (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> Some_unit c -> Some_unit d -> c_last c = true -> c_from c < c_from d -> Breach
| Br_out m b b' : P (Exits m b) -> P (Exits m b') -> b <> b' -> Breach.
Lemma differ_not c d : Differ c d -> ~ Agree c d.
Proof.
  intros [x y X Y N|N|N|W T|W B|W T|W B] (A1 & A2 & A3 & A4 & A5).
  - exact (N (A1 _ _ X Y)).
  - exact (N A2).
  - exact (N A3).
  - destruct (A4 W). lia.
  - destruct (A4 W) as [_ Q]. exact (Q B).
  - destruct (A5 W). lia.
  - destruct (A5 W) as [_ Q]. exact (Q B).
Qed.
Theorem breach_out : Breach -> ~ Core P.
Proof.
  intros [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A R S|m q r q' A R A' O|m q r q' q0 A R A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N] C.
  - exact (differ_not _ _ D (k_line _ C _ _ A B M)).
  - exact (N (k_answer _ C _ _ _ _ _ _ A B D eq_refl eq_refl Sc Sd X Y)).
  - exact (proj1 (k_cross _ C _ _ _ A R) S).
  - exact (proj1 (proj2 (k_cross _ C _ _ _ A R) _ A') O).
  - exact (N (proj2 (proj2 (k_cross _ C _ _ _ A R) _ A') _ R')).
  - pose proof (k_stray _ C _ _ S A eq_refl Sc). congruence.
  - pose proof (k_life _ C _ _ _ A B X Y Li Sc Sd La). lia.
  - exact (N (k_out _ C _ _ _ A B)).
Qed.
Hypothesis De : forall x y : E, {x = y} + {x <> y}.
Hypothesis Dl : forall x y : L, {x = y} + {x <> y}.
Definition ext_dec (x y : ext) : {x = y} + {x <> y}. Proof. decide equality. Defined.
Lemma agree_or c d : Agree c d \/ Differ c d.
Proof.
  assert (Wh : (forall x y, c_who c = Some x -> c_who d = Some y -> x = y) \/ Differ c d).
  { destruct (c_who c) as [x|] eqn:X; [|left; discriminate]. destruct (c_who d) as [y|] eqn:Y; [|left; discriminate]. destruct (De x y) as [->|N]; [left; congruence|right; exact (Df_who _ _ _ _ X Y N)]. }
  destruct Wh as [Wh|D]; [|now right]. destruct (Nat.eq_dec (c_from c) (c_from d)) as [Fr|Fr]; [|right; now apply Df_from]. destruct (Bool.bool_dec (c_last c) (c_last d)) as [La|La]; [|right; now apply Df_last].
  assert (W1 : Within c d \/ Differ c d).
  { unfold Within. destruct (ext_dec (c_ext c) Whole) as [W|W]; [|left; intros X; now destruct W]. destruct (Nat.le_gt_cases (c_to d) (c_to c)) as [T|T]; [|right; now apply Df_past]. destruct (ext_dec (c_ext d) Broken) as [B|B]; [right; now apply Df_broken|left; auto]. }
  assert (W2 : Within d c \/ Differ c d).
  { unfold Within. destruct (ext_dec (c_ext d) Whole) as [W|W]; [|left; intros X; now destruct W]. destruct (Nat.le_gt_cases (c_to c) (c_to d)) as [T|T]; [|right; now apply Df_past_]. destruct (ext_dec (c_ext c) Broken) as [B|B]; [right; now apply Df_broken_|left; auto]. }
  destruct W1 as [W1|D]; [|now right]. destruct W2 as [W2|D]; [|now right]. left. unfold Agree. auto.
Qed.
Definition spot_dec (x y : @spot L) : {x = y} + {x <> y}. Proof. decide equality. apply Nat.eq_dec. Defined.
Theorem breach_free : Core P <-> ~ Breach.
Proof.
  split; [intros C B; exact (breach_out B C)|]. intros N. constructor.
  - intros c d A B M. destruct (agree_or c d) as [X|X]; [exact X|destruct (N (Br_line _ _ A B M X))].
  - intros m q c d x y A B D <- <- Sc Sd X Y. destruct (De x y) as [Q|Q]; [exact Q|destruct (N (Br_answer _ _ _ _ A B D Sc Sd X Y Q))].
  - intros m q r A R. split; [intros S; exact (N (Br_rooted _ _ _ A R S))|]. intros q' A'. split; [intros O; exact (N (Br_own _ _ _ _ A R A' O))|].
    intros q0 R'. destruct (spot_dec q0 q) as [Q|Q]; [exact Q|destruct (N (Br_cross _ _ _ _ _ A R A' R' Q))].
  - intros m c S A <- Sc. destruct (c_who c) as [x|] eqn:X; [destruct (N (Br_stray _ _ S A Sc X))|reflexivity].
  - intros c d x A B X Y Li Sc Sd La. destruct (Nat.le_gt_cases (c_from d) (c_from c)) as [Q|Q]; [exact Q|destruct (N (Br_life _ _ _ A B X Y Li Sc Sd La Q))].
  - intros m b b' A B. destruct (Bool.bool_dec b b') as [Q|Q]; [exact Q|destruct (N (Br_out _ _ _ A B Q))].
Qed.
Corollary not_not : ~ Core P -> ~ ~ Breach.
Proof. intros C N. apply C. now apply breach_free. Qed.
(** Facts of a finite list: then one of the two is so. *)
Lemma all_or {A : Type} (l : list A) (Q : A -> Prop) (R : Prop) : (forall x, In x l -> Q x \/ R) -> (forall x, In x l -> Q x) \/ R.
Proof.
  induction l as [|x l IH]; intros H; [left; intros ? []|]. destruct (H x (or_introl eq_refl)) as [Qx|r]; [|now right]. destruct IH as [Ql|r]; [intros y I; exact (H y (or_intror I))| |now right]. left. intros y [<-|I]; auto.
Qed.
Lemma lt_or m n : m < n \/ ~ m < n. Proof. lia. Qed.
Theorem listed_core (l : list (@fact E L)) : (forall f, P f <-> In f l) -> Core P \/ Breach.
Proof.
  intros Li. assert (In_ : forall f, In f l -> P f) by (intros f; apply Li). assert (Of_ : forall f, P f -> In f l) by (intros f; apply Li).
  destruct (all_or l (fun f => forall g, In g l -> match f, g with Says c, Says d => Meet c d -> Agree c d | _, _ => True end) Breach) as [K1|B]; [| |now right].
  { intros f F. apply all_or. intros g G. destruct f as [c| | | | |]; try (left; exact I). destruct g as [d| | | | |]; try (left; exact I). destruct (Dl (c_line c) (c_line d)) as [El|El]; [|left; intros [X _]; now destruct El].
    destruct (lt_or (Nat.max (c_from c) (c_from d)) (Nat.min (c_to c) (c_to d))) as [Lt|Lt]; [|left; intros [_ X]; now destruct Lt]. destruct (agree_or c d) as [A|D]; [now left|right; exact (Br_line _ _ (In_ _ F) (In_ _ G) (conj El Lt) D)]. }
  destruct (all_or l (fun f => forall g, In g l -> forall h, In h l -> match f, g, h with Answers m q, Says c, Says d => c_at c = m -> c_at d = q -> Some_unit c -> Some_unit d -> forall x y, c_who c = Some x -> c_who d = Some y -> x = y | _, _, _ => True end) Breach) as [K2|B]; [| |now right].
  { intros f F. apply all_or. intros g G. apply all_or. intros h H. destruct f as [|m q| | | |]; try (left; exact I). destruct g as [c| | | | |]; try (left; exact I). destruct h as [d| | | | |]; try (left; exact I).
    destruct (spot_dec (c_at c) m) as [<-|N]; [|left; intros X; now destruct N]. destruct (spot_dec (c_at d) q) as [<-|N]; [|left; intros _ X; now destruct N]. destruct (lt_or (c_from c) (c_to c)) as [Sc|N]; [|left; intros _ _ X; now destruct N]. destruct (lt_or (c_from d) (c_to d)) as [Sd|N]; [|left; intros _ _ _ X; now destruct N].
    destruct (c_who c) as [x|] eqn:X; [|left; intros; discriminate]. destruct (c_who d) as [y|] eqn:Y; [|left; intros; discriminate]. destruct (De x y) as [<-|N]; [left; intros; congruence|right; exact (Br_answer _ _ _ _ (In_ _ F) (In_ _ G) (In_ _ H) Sc Sd X Y N)]. }
  destruct (all_or l (fun f => forall g, In g l -> forall h, In h l -> match f, g, h with Answers m q, Relays m' r, Stray r' => m' = m -> r' = r -> False | _, _, _ => True end) Breach) as [K3|B]; [| |now right].
  { intros f F. apply all_or. intros g G. apply all_or. intros h H. destruct f as [|m q| | | |]; try (left; exact I). destruct g as [| |m' r| | |]; try (left; exact I). destruct h as [| | | |r'|]; try (left; exact I).
    destruct (spot_dec m' m) as [->|N]; [|now left]. destruct (spot_dec r' r) as [->|N]; [|left; intros _; exact N]. right. exact (Br_rooted _ _ _ (In_ _ F) (In_ _ G) (In_ _ H)). }
  destruct (all_or l (fun f => forall g, In g l -> forall h, In h l -> forall k, In k l -> match f, g, h, k with
    | Answers m q, Relays m' r, Answers r' q', Own o => m' = m -> r' = r -> o = q' -> False
    | Answers m q, Relays m' r, Answers r' q', Relays o q0 => m' = m -> r' = r -> o = q' -> q0 = q | _, _, _, _ => True end) Breach) as [K4|B]; [| |now right].
  { intros f F. apply all_or. intros g G. apply all_or. intros h H. apply all_or. intros k K. destruct f as [|m q| | | |]; try (left; exact I). destruct g as [| |m' r| | |]; try (left; exact I). destruct h as [|r' q'| | | |]; try (left; exact I).
    destruct (spot_dec m' m) as [->|N]; [|destruct k; now left]. destruct (spot_dec r' r) as [->|N]; [|destruct k; (left; first [exact I|intros _ X; now destruct N])]. destruct k as [| |o q0|o| |]; try (left; exact I); (destruct (spot_dec o q') as [->|N]; [|left; intros _ _ X; now destruct N]).
    - destruct (spot_dec q0 q) as [->|N]; [now left|right; exact (Br_cross _ _ _ _ _ (In_ _ F) (In_ _ G) (In_ _ H) (In_ _ K) N)].
    - right. exact (Br_own _ _ _ _ (In_ _ F) (In_ _ G) (In_ _ H) (In_ _ K)). }
  destruct (all_or l (fun f => forall g, In g l -> match f, g with Stray m, Says c => c_at c = m -> Some_unit c -> c_who c = None | _, _ => True end) Breach) as [K5|B]; [| |now right].
  { intros f F. apply all_or. intros g G. destruct f as [| | | |m|]; try (left; exact I). destruct g as [c| | | | |]; try (left; exact I). destruct (spot_dec (c_at c) m) as [<-|N]; [|left; intros X; now destruct N]. destruct (lt_or (c_from c) (c_to c)) as [Sc|N]; [|left; intros _ X; now destruct N].
    destruct (c_who c) as [x|] eqn:X; [right; exact (Br_stray _ _ (In_ _ F) (In_ _ G) Sc X)|now left]. }
  destruct (all_or l (fun f => forall g, In g l -> match f, g with Says c, Says d => forall x, c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> Some_unit c -> Some_unit d -> c_last c = true -> c_from d <= c_from c | _, _ => True end) Breach) as [K6|B]; [| |now right].
  { intros f F. apply all_or. intros g G. destruct f as [c| | | | |]; try (left; exact I). destruct g as [d| | | | |]; try (left; exact I). destruct (c_who c) as [x|] eqn:X; [|left; discriminate]. destruct (c_who d) as [y|] eqn:Y; [|left; discriminate]. destruct (De x y) as [<-|N]; [|left; intros; congruence].
    destruct (Dl (c_line c) (c_line d)) as [El|N]; [|left; intros ? _ _ Q; now destruct N]. destruct (lt_or (c_from c) (c_to c)) as [Sc|N]; [|left; intros ? _ _ _ Q; now destruct N]. destruct (lt_or (c_from d) (c_to d)) as [Sd|N]; [|left; intros ? _ _ _ _ Q; now destruct N].
    destruct (c_last c) eqn:La; [|left; discriminate]. destruct (lt_or (c_from c) (c_from d)) as [Q|Q]; [right; exact (Br_life _ _ _ (In_ _ F) (In_ _ G) X Y El Sc Sd La Q)|left; intros; lia]. }
  destruct (all_or l (fun f => forall g, In g l -> match f, g with Exits m b, Exits m' b' => m' = m -> b = b' | _, _ => True end) Breach) as [K7|B]; [| |now right].
  { intros f F. apply all_or. intros g G. destruct f as [| | | | |m b]; try (left; exact I). destruct g as [| | | | |m' b']; try (left; exact I). destruct (spot_dec m' m) as [->|N]; [|now left]. destruct (Bool.bool_dec b b') as [->|N]; [now left|right; exact (Br_out _ _ _ (In_ _ F) (In_ _ G) N)]. }
  left. constructor.
  - intros c d A B. exact (K1 _ (Of_ _ A) _ (Of_ _ B)).
  - intros m q c d x y A B D Ec Ed Sc Sd. exact (K2 _ (Of_ _ A) _ (Of_ _ B) _ (Of_ _ D) Ec Ed Sc Sd x y).
  - intros m q r A R. split; [intros X; exact (K3 _ (Of_ _ A) _ (Of_ _ R) _ (Of_ _ X) eq_refl eq_refl)|]. intros q' A'. split; [intros O; exact (K4 _ (Of_ _ A) _ (Of_ _ R) _ (Of_ _ A') _ (Of_ _ O) eq_refl eq_refl eq_refl)|intros q0 R'; exact (K4 _ (Of_ _ A) _ (Of_ _ R) _ (Of_ _ A') _ (Of_ _ R') eq_refl eq_refl eq_refl)].
  - intros m c A B. exact (K5 _ (Of_ _ A) _ (Of_ _ B)).
  - intros c d x A B X. exact (K6 _ (Of_ _ A) _ (Of_ _ B) x X).
  - intros m b b' A B. exact (K7 _ (Of_ _ A) _ (Of_ _ B) eq_refl).
Qed.
End Facts.
Arguments Breach {E L}. Arguments Differ {E L}.

(** ** On an HTTP/1.1 connection *)
Section Conn.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev) (Pr : nat -> nat -> Prop).
Hypothesis S : Shape t.
Hypothesis Ov : forall a n, Pr a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Local Abbreviation Facts := (From_ For None_ t Pr).
Local Abbreviation Deeds := (deeds_bound For None_ t Pr).
Local Abbreviation some_ := (sh_some For None_ t S).
Lemma wire_in d : deeds1 t d -> by_maker d = false -> Deeds d.
Proof. intros H B. left. now constructor. Qed.
Lemma fact_in f : Wire t f -> by_source f = false -> Facts f.
Proof. intros H B. left. now constructor. Qed.
Lemma facts_say c : Facts (Says c) -> Wire t (Says c) \/ exists a n, Pr a n /\ c = bind_ a n.
Proof. intros [H%from_says|(a & n & B & [= ->])]; eauto. Qed.

(** *** From a breach to a desync *)
(** What the server took, or is bound to take, is a request from its start
    and no more than that, or here is the desync. *)
Lemma cut_or a n f : Deeds (Got true a (a + n) f) -> (f = true -> 0 < n) -> (exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y)) ->
  (exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y))) \/ Desync Deeds.
Proof.
  intros G Pn (i & y & Y & L). pose proof (wire_in _ (H_ask t _ _ Y) eq_refl) as P.
  destruct (Nat.eq_dec (qi_at y) a) as [<-|X]; [|right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia].
  destruct (Nat.le_gt_cases n (len (qi_text y))) as [Q|Q]; [|right; left; refine (DM_long _ _ _ _ _ _ P G _); lia].
  destruct f; [|left; exists i, y; repeat split; auto; discriminate]. destruct (Nat.eq_dec n (len (qi_text y))) as [Q'|Q']; [left; exists i, y; auto|right; left; refine (DM_short _ _ _ _ _ _ P G _); lia].
Qed.
Lemma up_or c : Facts (Says c) -> c_line c = true -> Of_begun t c \/ Desync Deeds.
Proof.
  intros [W|(a & n & B & ->)]%facts_say Li.
  - inversion W as [i y N|t1 t2 a n f E I|? ? g l s ? ? ? I ?|i a z f s I| | | |]; subst c; try discriminate Li.
    + left. exists i, y. cbn. repeat split; auto; [intros x [= <-]; reflexivity|discriminate].
    + destruct (h_got _ S _ _ _ _ _ E I) as (Q & Pn). destruct (cut_or a n f (wire_in _ (H_take t _ _ _ _ _ E I) eq_refl) Pn) as [(i & y & Y & At & Le & Al)|D]; [destruct Q as (i & y & Y & L); eauto| |now right].
      left. pose proof (h_ask _ S _ _ Y) as Ps. exists i, y. split; [exact Y|]. cbn [c_from c_to c_last c_who c_ext]. unfold over_. subst a. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [discriminate|].
      split; [|destruct f; discriminate]. destruct f; [|discriminate]. intros _. rewrite (Al eq_refl). lia.
  - destruct (Ov _ _ B) as (Pn & Q). destruct (cut_or a n true ltac:(right; eauto) (fun _ => Pn) Q) as [(i & y & Y & At & Le & Al)|D]; [|now right].
    left. exists i, y. cbn. specialize (Al eq_refl). repeat split; auto; try discriminate; lia.
Qed.
(** One response, and one place where the client had one. *)
Lemma end_or g l s i a z f s' : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z ->
  (ri_at g = a /\ l = f /\ Nat.min (stop g) (wrote_ t) <= z) \/ Desync Deeds.
Proof.
  intros I J M. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. pose proof (wire_in _ (H_reply_out t _ _ _ I) eq_refl) as P. pose proof (wire_in _ (H_read t _ _ _ _ _ J ltac:(lia)) eq_refl) as G.
  destruct (Nat.lt_trichotomy (ri_at g) a) as [X|[X|X]]; [right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia| |right; left; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia]. subst a.
  destruct (Bool.bool_dec l f) as [<-|X].
  2: { right. right. right. right. exists (false, ri_at g), (fate_of l s), (fate_of f s'). split; [exact (wire_in _ (H_then_s t _ _ _ I) eq_refl)|]. split; [exact (wire_in _ (H_then_c t _ _ _ _ _ J ltac:(lia)) eq_refl)|]. destruct l, f, s, s'; try discriminate; now destruct X. }
  destruct (Nat.le_gt_cases (Nat.min (stop g) (wrote_ t)) z) as [Lo|X]; [auto|right; left; exact (DM_short _ _ _ _ _ _ P G X)].
Qed.
Lemma framed_or g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z -> Framed g -> stop g = z \/ Desync Deeds.
Proof.
  intros I J M F. pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg. pose proof (wire_in _ (H_read t _ _ _ _ _ J M) eq_refl) as G. pose proof (wire_in _ (H_reply t _ _ _ I F) eq_refl) as P.
  destruct (Nat.lt_trichotomy (stop g) z) as [X|[X|X]]; [right; left; refine (DM_long _ _ _ _ _ _ P G _); lia|now left|right; left; exact (DM_short _ _ _ _ _ _ P G X)].
Qed.
Lemma stop_or g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z -> z <= stop g \/ Desync Deeds.
Proof.
  intros I J M. destruct (Nat.le_gt_cases z (stop g)) as [Q|Q]; [now left|]. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (sh_at For _ S (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg). pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg.
  destruct (end_or _ _ _ _ _ _ _ _ I' J ltac:(lia)) as [(Ea & _)|D]; [exfalso|now right]. assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection X as -> _ _. lia.
Qed.
(** A claim on a response, against what the client had. *)
Lemma file_or g l s i a z f s' t1 t2 z0 e : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> t = t1 ++ t2 -> Commits t1 g z0 e -> Nat.max (ri_at g) a < Nat.min z0 z ->
  (ri_at g = a /\ l = f /\ z0 <= z /\ (e = Whole -> z <= z0) /\ e <> Broken) \/ Desync Deeds.
Proof.
  intros I J E C M. destruct (commit_low _ _ _ _ (some_ _ (gives_in _ _ _ _ I)) C) as [Lz Ne]. destruct (end_or _ _ _ _ _ _ _ _ I J ltac:(lia)) as [(<- & <- & Lo)|D]; [|now right]. pose proof (wrote_more t1 t2) as Mo. rewrite <- E in Mo. assert (Lt0 : ri_at g < z) by lia.
  destruct C as [Lt|F Lt|m k Mt F Le|m r Mt By Lt Sh].
  - left. repeat split; auto; [lia|discriminate].
  - destruct (framed_or _ _ _ _ _ _ _ I J Lt0 F) as [Fr|D]; [|now right]. left. repeat split; auto; [lia|discriminate].
  - destruct (framed_or _ _ _ _ _ _ _ I J Lt0 (ex_intro _ m (ex_intro _ k F))) as [Fr|D]; [|now right]. left. repeat split; auto; lia.
  - pose proof (h_shut _ S _ _ E Sh) as W. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (stop_or _ _ _ _ _ _ _ I J Lt0) as [Q|D]; [|now right]. left. repeat split; auto; lia.
Qed.
Lemma differ_sym {E L} (c d : @claim E L) : Differ c d -> Differ d c.
Proof. intros [x y X Y N|N|N|W T|W B|W T|W B]; [exact (Df_who _ _ _ _ Y X (fun Q => N (eq_sym Q)))|apply Df_from; auto|apply Df_last; auto|now apply Df_past_|now apply Df_broken_|now apply Df_past|now apply Df_broken]. Qed.
Theorem breach_desync : Breach Facts -> Desync Deeds.
Proof.
  assert (Give : forall t1 t2 g l s, t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> In (g, l, s) (gives_ t)) by (intros t1 t2 g l s E I; rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left).
  assert (GF : forall t1 t2 g l s z0 e i a z f s', t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Commits t1 g z0 e -> In (i, a, z, f, s') (files_ t) -> Meet (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Differ (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Desync Deeds).
  { intros t1 t2 g l s z0 e i a z f s' E I C J (_ & M) D. cbn in M. destruct (file_or _ _ _ _ _ _ _ _ _ _ _ _ (Give _ _ _ _ _ E I) J E C M) as [(E1 & E2 & E3 & E4 & E5)|X]; [exfalso|exact X].
    apply (differ_not _ _ D). split; [discriminate|]. split; [exact E1|]. split; [exact E2|]. split; intros W; cbn in *; (split; [auto|auto; discriminate]). }
  assert (NoRe : forall m r, ~ Facts (Relays m r)) by (intros m r [H|(? & ? & _ & H)]; [exact (from_relays _ _ _ _ _ H)|discriminate H]).
  intros [c d A B M D|c d x y A Pc Pd Sc Sd X Y N|m q r A R _|m q r q' A R _ _|m q r q' q0 A R _ _ _|c x St Pc Sc X|c d x Pc Pd X Y Li Sc Sd La Fr|m b b' A B N]; try (destruct (NoRe _ _ R)).
  - destruct (c_line c) eqn:Li.
    + assert (Li' : c_line d = true) by (destruct M; congruence). destruct (up_or _ A Li) as [Oc|Q]; [|exact Q]. destruct (up_or _ B Li') as [Od|Q]; [|exact Q]. destruct (differ_not _ _ D (up_agree _ S _ _ Oc Od M)).
    + assert (Li' : c_line d = false) by (destruct M; congruence). apply facts_say in A as [A|(a & n & _ & ->)]; [|discriminate Li]. apply facts_say in B as [B|(a & n & _ & ->)]; [|discriminate Li'].
      inversion A as [| |t1 t2 g l s z0 e Et I Cm|i a z f s I| | | |]; subst c; try discriminate Li; inversion B as [| |u1 u2 g' l' s' z1 e' Eu I' Cm'|i' a' z' f' s' I'| | | |]; subst d; try discriminate Li'.
      * exfalso. pose proof (Give _ _ _ _ _ Et I) as J. pose proof (Give _ _ _ _ _ Eu I') as J'. destruct M as [_ M]. cbn in M. pose proof (commit_low _ _ _ _ (some_ _ (gives_in _ _ _ _ J)) Cm) as [Lc _]. pose proof (commit_low _ _ _ _ (some_ _ (gives_in _ _ _ _ J')) Cm') as [Lc' _].
        assert (g = g') as <- by (apply (sh_same _ S _ _ (Nat.max (ri_at g) (ri_at g')) (gives_in _ _ _ _ J) (gives_in _ _ _ _ J')); lia). assert (E : (g, l, s) = (g, l', s')) by (exact (sh_give _ S _ _ J J' eq_refl)). injection E as <- <-. apply (differ_not _ _ D). split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        split; intros W; cbn in *; [exact (sh_commits For None_ _ S _ _ _ _ _ _ _ _ _ (gives_in _ _ _ _ J) Et Eu Cm Cm' W)|exact (sh_commits For None_ _ S _ _ _ _ _ _ _ _ _ (gives_in _ _ _ _ J) Eu Et Cm' Cm W)].
      * exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Et I Cm I' M D).
      * exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Eu I' Cm' I (meet_sym _ _ M) (differ_sym _ _ D)).
      * exfalso. destruct M as [_ M]. cbn in M. destruct (h_turn _ S _ _ I I') as [E|E]; [injection E as <- <- <- <- <-|destruct (h_file _ S _ _ _ _ _ I), (h_file _ S _ _ _ _ _ I'); lia]. apply (differ_not _ _ D). split; [cbn; congruence|]. repeat split; cbn; auto; discriminate.
  - destruct A as [A|(? & ? & _ & A)]; [|discriminate A]. inversion A as [f B _ E|g q0 Ig Fg [Em1 Em2 Eq1 Eq2]|]; [subst f; discriminate B|]. apply facts_say in Pc as [Pc|(? & ? & _ & ->)]; [|discriminate X]. apply facts_say in Pd as [Pd|(? & ? & _ & ->)]; [|discriminate Y].
    inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s I'| | | |]; subst c; unfold Some_unit in *; cbn [c_line c_from c_to c_who] in *; try discriminate Em1; try discriminate X. injection X as ->.
    inversion Pd as [i y' Y'| | | | | | |]; subst d; cbn [c_line c_from c_to c_who] in *; try discriminate Eq1; try discriminate Y. injection Y as ->.
    right. right. left. subst a' q0. refine (DA_other _ _ _ _ _ (or_introl (Q_made _ _ _ _ _ Ig Fg)) (wire_in _ (H_asked t _ _ Y') eq_refl) (wire_in _ (H_used t _ _ _ _ _ (ri_at g) I' ltac:(lia)) eq_refl) (fun X => N (eq_sym X))).
  - destruct St as [St|(? & ? & _ & St)]; [|discriminate St]. inversion St as [f B _ E| |g Ig Fg [Em1 Em2]]; [subst f; discriminate B|]. apply facts_say in Pc as [Pc|(? & ? & _ & ->)]; [|discriminate X].
    inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s I'| | | |]; subst c; unfold Some_unit in *; cbn [c_line c_from c_to c_who] in *; try discriminate Em1; try discriminate X. subst a'.
    destruct (h_file _ S _ _ _ _ _ I') as [_ Lw]. pose proof Ig as Ig'. rewrite <- gives_gens in Ig'. apply in_map_iff in Ig' as ([[g0 l0] s0] & Eg & I). cbn in Eg. subst g0. pose proof (some_ _ Ig) as Lg.
    right. right. left. refine (DA_none _ _ _ _ _ (ri_at g) i (wire_in _ (H_reply_out t _ _ _ I) eq_refl) _ (or_introl (Q_none _ _ _ _ Ig Fg)) (wire_in _ (H_used t _ _ _ _ _ (ri_at g) I' ltac:(lia)) eq_refl)). lia.
  - exfalso. apply facts_say in Pc as [Pc|(? & ? & _ & ->)]; [|discriminate X]. apply facts_say in Pd as [Pd|(? & ? & _ & ->)]; [|discriminate Y]. unfold Some_unit in *. inversion Pc as [i y0 Y0| | |i a z f s I| | | |]; subst c; try discriminate X; inversion Pd as [i' y' Y'| | |i' a' z' f' s' I'| | | |]; subst d; try discriminate Y; try discriminate Li; cbn in *; injection X as ->; injection Y as ->.
    + rewrite Y0 in Y'. injection Y' as <-. lia.
    + subst f. destruct (h_turn _ S _ _ I I') as [E|[(E1 & E2 & E3)|(E1 & E2 & E3)]]; [injection E as <- <- <- <-; lia|specialize (E3 eq_refl); lia|]. destruct (h_file _ S _ _ _ _ _ I'). lia.
  - assert (Ou : forall g s i z s', In (g, true, s) (gives_ t) -> In (i, ri_at g, z, true, s') (files_ t) -> ri_at g < z -> s <> s' -> Desync Deeds).
    { intros g s i z s' I J Lz X. right. right. right. exists (false, ri_at g), (fate_of true s), (fate_of true s'). split; [exact (wire_in _ (H_then_s t _ _ _ I) eq_refl)|]. split; [exact (wire_in _ (H_then_c t _ _ _ _ _ J Lz) eq_refl)|]. destruct s, s'; try discriminate; now destruct X. }
    destruct A as [A%from_exits|(? & ? & _ & A)]; [|discriminate A]. destruct B as [B%from_exits|(? & ? & _ & B)]; [|discriminate B].
    destruct (wire_exits _ _ _ A) as [(g & I & ->)|(i & a & z & I & L & ->)]; destruct (wire_exits _ _ _ B) as [(g' & I' & E')|(i' & a' & z' & I' & L' & E')]; injection E' as E'.
    + exfalso. assert (X : (g, true, b) = (g', true, b')) by (apply (sh_give _ S _ _ I I'); exact E'). apply N. now injection X.
    + subst a'. exact (Ou _ _ _ _ _ I I' L' N).
    + subst a. exact (Ou _ _ _ _ _ I' I L (fun Q => N (eq_sym Q))).
    + exfalso. subst a'. destruct (h_turn _ S _ _ I I') as [X|X]; [apply N; now injection X|]. destruct (h_file _ S _ _ _ _ _ I), (h_file _ S _ _ _ _ _ I'). lia.
Qed.

(** *** From a desync to a breach *)
Lemma got_up a z v : Deeds (Got true a z v) -> exists c, Facts (Says c) /\ c_line c = true /\ c_from c = a /\ c_to c = a + Nat.max 1 (z - a) /\ (v = true -> a < z /\ c_ext c = Whole).
Proof.
  intros [H%dgot|(a' & n & B & [= -> -> ->])].
  - inversion H as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst a z v. eexists. split; [exact (fact_in _ (W_got _ _ _ _ _ _ E I) eq_refl)|]. cbn. unfold over_. replace (a0 + n - a0) with n by lia. do 3 (split; [reflexivity|]). pose proof (proj2 (h_got _ S _ _ _ _ _ E I)) as Q. intros ->. specialize (Q eq_refl). split; [lia|reflexivity].
  - destruct (Ov _ _ B) as (Pn & _). exists (bind_ a' n). split; [right; eauto|]. unfold bind_. cbn [c_line c_from c_to c_ext]. do 2 (split; [reflexivity|]). split; [lia|]. intros _. split; [lia|reflexivity].
Qed.
Lemma put_up_ a z e : Deeds (Put true a z e) -> exists i, Facts (Says (Claim_ (Some i) true a z Whole true)) /\ a < z /\ e = Over.
Proof.
  intros H. apply deeds_only in H; [|discriminate]. apply dput in H. inversion H as [i y N| | | | | | | | | | |]; subst. exists i. pose proof (h_ask _ S _ _ N). split; [exact (fact_in _ (W_req _ _ _ N) eq_refl)|]. split; [lia|reflexivity].
Qed.
Lemma got_down a z v : Deeds (Got false a z v) -> a < z /\ exists i f s, In (i, a, z, f, s) (files_ t).
Proof. intros H. apply deeds_only in H; [|discriminate]. apply dgot in H. inversion H; subst; eauto 6. Qed.
Lemma say_file i a z f s : In (i, a, z, f, s) (files_ t) -> Facts (Says (Claim_ (Some i) false a z Whole f)).
Proof. intros I. exact (fact_in _ (W_file _ _ _ _ _ _ I) eq_refl). Qed.
Lemma say_give g l s z e : In (g, l, s) (gives_ t) -> Commits t g z e -> Facts (Says (Claim_ None false (ri_at g) z e l)).
Proof. intros I C. exact (fact_in _ (W_give _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I C) eq_refl). Qed.
Lemma clash_from g l s i a z f s' : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g <> a -> Breach Facts.
Proof.
  intros I J M N. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. refine (Br_line _ _ _ (say_give _ _ _ _ _ I (C_sent t g ltac:(lia))) (say_file _ _ _ _ _ J) _ (Df_from _ _ _)); [split; [reflexivity|cbn [c_from c_to]; lia]|exact N].
Qed.
Lemma clash_less g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z -> z < Nat.min (stop g) (wrote_ t) \/ Framed g /\ z < stop g -> Breach Facts.
Proof.
  intros I J L W. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (Nat.lt_ge_cases z (Nat.min (stop g) (wrote_ t))) as [Q|Q].
  - refine (Br_line _ _ _ (say_give _ _ _ _ _ I (C_sent t g ltac:(lia))) (say_file _ _ _ _ _ J) _ _); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past_; [reflexivity|cbn [c_from c_to]; lia]].
  - destruct W as [W|(F & W)]; [lia|]. refine (Br_line _ _ _ (say_give _ _ _ _ _ I (C_more t g F ltac:(lia))) (say_file _ _ _ _ _ J) _ _); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past_; [reflexivity|cbn [c_from c_to]; lia]].
Qed.
Lemma clash_next g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> stop g < z -> Breach Facts.
Proof.
  intros I J L. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg. destruct (sh_at For _ S (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg).
  refine (clash_from _ _ _ _ _ _ _ _ I' J ltac:(lia) _). intros Ea. assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection X as -> _ _. lia.
Qed.
Lemma put_down a z e : Deeds (Put false a z e) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ z <= stop g /\ e <> Cut /\ (z = Nat.min (stop g) (wrote_ t) \/ Framed g /\ z = stop g) /\ (e = Over -> z = stop g \/ z = wrote_ t).
Proof.
  intros H. apply deeds_only in H; [|discriminate]. apply dput in H.
  inversion H as [| | |g l s I F|g l s I|g l s I F Sh| | | | | |]; subst; exists g, l, s; (split; [exact I|]); (split; [reflexivity|]); (split; [lia|]); (split; [discriminate|]); (split; [auto|]); try discriminate; intros _; lia.
Qed.
Lemma made_down m q : Deeds (Made_at m q) -> exists g q0, In g (gens t) /\ For g q0 /\ m = (false, ri_at g) /\ q = (true, q0).
Proof. intros H. apply deeds_only in H; [|discriminate]. inversion H as [d B _|g q0 Ig Fg|]; subst; [discriminate B|eauto 6]. Qed.
Lemma none_down m : Deeds (Made_unasked m) -> exists g, In g (gens t) /\ None_ g /\ m = (false, ri_at g).
Proof. intros H. apply deeds_only in H; [|discriminate]. inversion H as [d B _| |g Ig Fg]; subst; [discriminate B|eauto]. Qed.
Lemma used_down_ p n : Deeds (Used p n) -> exists a z f s, In (n, a, z, f, s) (files_ t) /\ fst p = false /\ a <= snd p < z.
Proof. intros H. apply deeds_only in H; [|discriminate]. apply dused in H. inversion H; subst; eauto 8. Qed.
Lemma asked_up q n : Deeds (Asked q n) -> exists y, nth_error (begun t) n = Some y /\ q = (true, qi_at y).
Proof. intros H. apply deeds_only in H; [|discriminate]. apply dasked in H. inversion H; subst; eauto. Qed.
Lemma then_out b m x : Deeds (Then_ b m x) -> if b then exists i a z f s, In (i, a, z, f, s) (files_ t) /\ a < z /\ m = (false, a) /\ x = fate_of f s else exists g l s, In (g, l, s) (gives_ t) /\ m = (false, ri_at g) /\ x = fate_of l s.
Proof. intros H. apply deeds_only in H; [|discriminate]. apply dthen in H. inversion H; subst; eauto 10. Qed.
Lemma gens_give g : In g (gens t) -> exists l s, In (g, l, s) (gives_ t).
Proof. intros I. rewrite <- gives_gens in I. apply in_map_iff in I as ([[g0 l] s] & <- & I). eauto. Qed.
(** Who uses an octet of a response that was made for another. *)
Lemma other_use g q0 p n n' : In g (gens t) -> For g q0 -> ri_at g <= p < stop g -> Deeds (Asked (true, q0) n) -> Deeds (Used (false, p) n') -> n <> n' -> Breach Facts.
Proof.
  intros Ig Fg Lp A U N. destruct (gens_give _ Ig) as (l & s & I). apply asked_up in A as (y & Y & [= ->]). apply used_down_ in U as (a & z & f & s' & J & _ & Lz). cbn in Lz. destruct (Nat.eq_dec (ri_at g) a) as [<-|X]; [|refine (clash_from _ _ _ _ _ _ _ _ I J _ X); lia]. pose proof (h_ask _ S _ _ Y) as Ly.
  refine (Br_answer _ (Claim_ (Some n') false (ri_at g) z Whole f) (Claim_ (Some n) true (qi_at y) (qi_at y + len (qi_text y)) Whole true) n' n (or_introl (R_for _ _ _ _ _ Ig Fg)) (say_file _ _ _ _ _ J) (fact_in _ (W_req _ _ _ Y) eq_refl) _ _ eq_refl eq_refl (fun X => N (eq_sym X))); unfold Some_unit; cbn [c_from c_to]; lia.
Qed.
Theorem desync_breach : Desync Deeds -> Breach Facts.
Proof.
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct l.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & _). refine (Br_line _ _ _ P G _ (Df_from _ _ _)); [split; [now rewrite Li|cbn [c_from c_to]; lia]|cbn [c_from c_to]; lia].
    + apply put_down in P as (g & l & s & I & <- & Le & _). apply got_down in G as (Lg & i & f & s' & J). refine (clash_from _ _ _ _ _ _ _ _ I J _ _); lia.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & _). refine (Br_line _ _ _ P G _ (Df_from _ _ _)); [split; [now rewrite Li|cbn [c_from c_to]; lia]|cbn [c_from c_to]; lia].
    + apply put_down in P as (g & l & s & I & <- & Le & _). apply got_down in G as (Lg & i & f & s' & J). refine (clash_from _ _ _ _ _ _ _ _ I J _ _); lia.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & W). destruct (W eq_refl) as [L W']. refine (Br_line _ _ _ P G _ (Df_past_ _ _ W' _)); [split; [now rewrite Li|cbn [c_from c_to]; lia]|cbn [c_from c_to]; lia].
    + apply put_down in P as (g & l & s & I & <- & Le & _ & Z & _). apply got_down in G as (Lg & i & f & s' & J). refine (clash_less _ _ _ _ _ _ _ I J Lg _). destruct Z as [Z|(F & Z)]; [left; lia|right; split; [exact F|lia]].
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & _). refine (Br_line _ _ _ P G _ _); [split; [now rewrite Li|cbn [c_from c_to]; lia]|apply Df_past; [reflexivity|cbn [c_from c_to]; lia]].
    + apply put_down in P as (g & l & s & I & <- & Le & _ & _ & Q). apply got_down in G as (Lg & i & f & s' & J). destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. refine (clash_next _ _ _ _ _ _ _ I J _). destruct (Q eq_refl); lia.
    + apply put_up_ in P as (i & _ & _ & Q). discriminate Q.
    + apply put_down in P as (g & l & s & _ & _ & _ & Q & _). now destruct Q.
  - destruct D as (l & a & z & e & p & q & n & n' & P & Lp & Md & Ak & U & Ne). apply made_down in Md as (g & q0 & Ig & Fg & [= -> ->] & ->). apply put_down in P as (g' & l' & s & I & Ea & Le & _).
    assert (g' = g) as ->. { pose proof (some_ _ (gives_in _ _ _ _ I)). pose proof (some_ _ Ig). apply (sh_same _ S _ _ (ri_at g) (gives_in _ _ _ _ I) Ig); lia. }
    refine (other_use _ _ p _ _ Ig Fg _ Ak U Ne). lia.
  - assert (NoP : forall m r q, ~ Deeds (Passed m r q)). { intros m r q H. apply deeds_only in H; [|discriminate]. inversion H as [d B X| |]; subst. inversion X. }
    destruct D as [m q n n' Md Ak U Ne|l a z e p n P Lp Mu U|m r0 q q' q0 P|m r0 q q' P|m r0 q P]; try (destruct (NoP _ _ _ P)).
    + apply made_down in Md as (g & q0 & Ig & Fg & -> & ->). pose proof (some_ _ Ig). refine (other_use _ _ (ri_at g) _ _ Ig Fg _ Ak U Ne). lia.
    + apply none_down in Mu as (g & Ig & Fg & [= -> ->]). apply put_down in P as (g' & l' & s & I & Ea & Le & _).
      assert (g' = g) as ->. { pose proof (some_ _ (gives_in _ _ _ _ I)). pose proof (some_ _ Ig). apply (sh_same _ S _ _ (ri_at g) (gives_in _ _ _ _ I) Ig); lia. }
      apply used_down_ in U as (a & z' & f & s' & J & _ & Lz). cbn in Lz. destruct (Nat.eq_dec (ri_at g) a) as [<-|X]; [|refine (clash_from _ _ _ _ _ _ _ _ I J _ X); lia].
      refine (Br_stray _ (Claim_ (Some n) false (ri_at g) z' Whole f) n (or_introl (R_none _ _ _ _ Ig Fg)) (say_file _ _ _ _ _ J) _ eq_refl). unfold Some_unit. cbn. lia.
  - destruct D as (m & x & y & A & A' & Ne). apply then_out in A as (g & l & s & I & -> & ->). apply then_out in A' as (i & a & z & f & s' & J & Lz & [= <-] & ->). pose proof (some_ _ (gives_in _ _ _ _ I)) as Lg. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw].
    destruct (Bool.bool_dec l f) as [<-|X].
    + destruct l; [|now destruct Ne]. refine (Br_out _ (false, ri_at g) s s' (fact_in _ (W_out_s _ _ _ I) eq_refl) (fact_in _ (W_out_c _ _ _ _ _ J Lz) eq_refl) _). intros ->. now apply Ne.
    + refine (Br_line _ _ _ (say_give _ _ _ _ _ I (C_sent t g ltac:(lia))) (say_file _ _ _ _ _ J) _ _); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_last; exact X].
Qed.
Theorem breach_exact : Breach Facts <-> Desync Deeds.
Proof. split; [exact breach_desync|exact desync_breach]. Qed.
End Conn.

(** ** In the executions *)
Lemma breach_more {E L} (P P' : @fact E L -> Prop) : (forall f, P f -> P' f) -> Breach P -> Breach P'.
Proof.
  intros H [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A R S|m q r q' A R A' O|m q r q' q0 A R A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N].
  - exact (Br_line _ _ _ (H _ A) (H _ B) M D).
  - exact (Br_answer _ _ _ _ _ (H _ A) (H _ B) (H _ D) Sc Sd X Y N).
  - exact (Br_rooted _ _ _ _ (H _ A) (H _ R) (H _ S)).
  - exact (Br_own _ _ _ _ _ (H _ A) (H _ R) (H _ A') (H _ O)).
  - exact (Br_cross _ _ _ _ _ _ (H _ A) (H _ R) (H _ A') (H _ R') N).
  - exact (Br_stray _ _ _ (H _ S) (H _ A) Sc X).
  - exact (Br_life _ _ _ _ (H _ A) (H _ B) X Y Li Sc Sd La F).
  - exact (Br_out _ _ _ _ (H _ A) (H _ B) N).
Qed.
(** The rule for reading may be any; the responses are in the usual order. *)
Theorem wire_breach r cc sc t b : Solid r -> QARead.Run r cc sc t b -> (Breach (Wire_ r cc sc t) <-> Desync (deeds_ r cc sc t)).
Proof.
  intros So R. pose proof (run_shape _ _ _ _ _ So R) as Sh. rewrite <- (desync_same (deeds_bound (place_for t) (place_none t) t (Bound_in r cc sc t)) (deeds_ r cc sc t)).
  - rewrite <- (breach_exact _ _ _ (Bound_in r cc sc t) Sh); [|intros a n B; exact (bound_over _ _ _ So _ _ _ _ R B)]. split; apply breach_more; intros f [H|H]; [left; now apply by_place|now right|left; now apply by_place|now right].
  - intros d. unfold deeds_bound, deeds_. now rewrite by_place_deeds.
Qed.
(** The source by the making, and any order of the responses. *)
Theorem formal_breach hd g o c d t x : Plain_ g -> ORun hd g o c d t x -> (Breach (Sourced_ g c d t) <-> Desync (deeds_o g c d t)).
Proof.
  intros Pl R. pose proof (order_shape _ _ _ _ _ Pl _ _ R) as Sh. pose (Pr := Bound_g (loosen g) c d (wire t)).
  rewrite <- (desync_same (deeds_bound (src_for t) (src_none t) (wire t) Pr) (deeds_o g c d t)).
  - rewrite <- (breach_exact _ _ _ Pr Sh); [|intros a n B; exact (pledged_over (loosen g) _ _ _ _ _ _ (pn_read _ Pl) Sh (order_wire _ _ _ _ _ _ _ R) B)].
    split; apply breach_more; intros f [H|H]; [left; now apply (sourced_from _ _ _ _ _ _ _ _ R)|now right|left; now apply (sourced_from _ _ _ _ _ _ _ _ R)|now right].
  - intros e. unfold deeds_bound, deeds_o, deeds_with. now rewrite (made_from _ _ _ _ _ _ _ _ R).
Qed.

(** ** What it takes to go from "the core does not hold" to a desync *)
(** The facts of an execution are finite in number if two things are: what
    a response is said to reach to, for each of them at each moment, and the
    ends that the server is bound to.  The first asks whether octets are a
    response by the grammar, the second is of all that may come later under
    the rule for reading.  Neither is proved decidable here. *)
Section Listed.
Lemma union {A B : Type} (l : list A) (R : A -> B -> Prop) : (forall x, In x l -> exists m, forall y, R x y <-> In y m) -> exists m, forall y, (exists x, In x l /\ R x y) <-> In y m.
Proof.
  induction l as [|x l IH]; intros H; [exists []; intros y; split; [intros (? & [] & _)|intros []]|]. destruct (H x (or_introl eq_refl)) as (m & Hm). destruct IH as (m' & Hm'); [intros z I; exact (H z (or_intror I))|].
  exists (m ++ m'). intros y. rewrite in_app_iff, <- Hm, <- Hm'. split; [intros (z & [<-|I] & Rz); eauto|intros [Rx|(z & I & Rz)]; [exists x|exists z]; split; auto; [now left|now right]].
Qed.
Definition Finite {A : Type} (P : A -> Prop) : Prop := exists m, forall x, P x <-> In x m.
Lemma finite_or {A} (P Q : A -> Prop) : Finite P -> Finite Q -> Finite (fun x => P x \/ Q x).
Proof. intros (m & M) (n & N). exists (m ++ n). intros x. now rewrite in_app_iff, M, N. Qed.
Lemma finite_map {A B} (l : list A) (f : A -> B) : Finite (fun y => exists x, In x l /\ y = f x).
Proof. exists (map f l). intros y. rewrite in_map_iff. split; intros (x & A1 & A2); [subst|]; eauto. Qed.
Lemma finite_same {A} (P Q : A -> Prop) : (forall x, P x <-> Q x) -> Finite P -> Finite Q.
Proof. intros H (m & M). exists m. intros x. now rewrite <- H. Qed.
Lemma splits {A} (t t1 t2 : list A) : t = t1 ++ t2 <-> exists n, In n (seq 0 (S (len t))) /\ t1 = firstn n t /\ t2 = skipn n t.
Proof.
  split.
  - intros ->. exists (len t1). split; [apply in_seq; rewrite length_app; lia|]. rewrite firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all. cbn. now rewrite app_nil_r.
  - intros (n & _ & -> & ->). now rewrite firstn_skipn.
Qed.
Lemma numbered {A} (l : list A) i y : In (i, y) (combine (seq 0 (len l)) l) <-> nth_error l i = Some y.
Proof.
  enough (H : forall k, In (i, y) (combine (seq k (len l)) l) <-> k <= i /\ nth_error l (i - k) = Some y) by (rewrite H, Nat.sub_0_r; split; [intros [_ N]; exact N|intros N; split; [lia|exact N]]).
  induction l as [|x l IH]; intros k; [cbn; split; [intros []|intros [_ N]; destruct (i - k); discriminate N]|]. cbn [len seq combine In]. rewrite IH. split.
  - intros [[= -> ->]|[L N]]; [rewrite Nat.sub_diag; auto|]. split; [lia|]. replace (i - k) with (S (i - S k)) by lia. exact N.
  - intros [L N]. destruct (i - k) as [|m] eqn:E; [left; injection N as ->; f_equal; lia|right]. split; [lia|]. replace (i - S k) with m by lia. exact N.
Qed.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev) (Pr : nat -> nat -> Prop).
Hypothesis Fc : forall t1 t2 g l s, t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Finite (fun x : nat * ext => Commits t1 g (fst x) (snd x)).
Hypothesis Fp : Finite (fun x : nat * nat => Pr (fst x) (snd x)).
Hypothesis Fs : Finite (fun f => by_source f = true /\ From For None_ t f).
Theorem listed_conn : Finite (From_ For None_ t Pr).
Proof.
  assert (F1 : Finite (fun f => exists iy, In iy (combine (seq 0 (len (begun t))) (begun t)) /\ f = Says (Claim_ (Some (fst iy)) true (qi_at (snd iy)) (qi_at (snd iy) + len (qi_text (snd iy))) Whole true))) by apply finite_map.
  assert (F2 : Finite (fun f => exists n, In n (seq 0 (S (len t))) /\ exists x, In x (bk_got (book_of (firstn n t))) /\ f = Says (Claim_ None true (fst (fst x)) (fst (fst x) + over_ (snd (fst x))) (if snd x then Whole else Part) true))) by (apply union; intros n _; apply finite_map).
  assert (F3 : Finite (fun f => exists n, In n (seq 0 (S (len t))) /\ exists x, In x (gives_ (firstn n t)) /\ exists z, Commits (firstn n t) (fst (fst x)) (fst z) (snd z) /\ f = Says (Claim_ None false (ri_at (fst (fst x))) (fst z) (snd z) (snd (fst x))))).
  { apply union. intros n _. apply union. intros [[g l] s] I. destruct (Fc (firstn n t) (skipn n t) g l s (eq_sym (firstn_skipn n t)) I) as (m & M). cbn [fst snd]. eapply finite_same; [|exact (finite_map m (fun z => Says (Claim_ None false (ri_at g) (fst z) (snd z) l)))]. intros f. split; intros (z & A & B); exists z; (split; [apply M; exact A|exact B]). }
  assert (F4 : Finite (fun f => exists x, In x (files_ t) /\ f = let '(i, a, z, f0, _) := x in Says (Claim_ (Some i) false a z Whole f0))) by apply finite_map.
  assert (F5 : Finite (fun f => exists x, In x (filter (fun x => snd (fst x)) (gives_ t)) /\ f = @Exits nat bool (false, ri_at (fst (fst x))) (snd x))) by apply finite_map.
  assert (F6 : Finite (fun f => exists x, In x (filter (fun x : nat * nat * nat * bool * bool => let '(_, a, z, f0, _) := x in f0 && (a <? z)) (files_ t)) /\ f = let '(_, a, _, _, s) := x in @Exits nat bool (false, a) s)) by apply finite_map.
  assert (F7 : Finite (fun f => exists a n, Pr a n /\ f = Says (bind_ a n))).
  { destruct Fp as (m & M). eapply finite_same; [|exact (finite_map m (fun x => Says (bind_ (fst x) (snd x))))]. intros f. split; [intros ((a, n) & I & ->); exists a, n; split; [exact (proj2 (M (a, n)) I)|reflexivity]|intros (a & n & B & ->); exists (a, n); split; [apply M; exact B|reflexivity]]. }
  eapply finite_same; [|exact (finite_or _ _ F1 (finite_or _ _ F2 (finite_or _ _ F3 (finite_or _ _ F4 (finite_or _ _ F5 (finite_or _ _ F6 (finite_or _ _ F7 Fs)))))))]. intros f. split.
  - intros [H|[H|[H|[H|[H|[H|[H|(_ & H)]]]]]]].
    + destruct H as ((i & y) & I & ->). left. constructor; [reflexivity|]. cbn [fst snd]. constructor. now apply numbered.
    + destruct H as (n & _ & ((a & k) & f0) & I & ->). left. constructor; [reflexivity|]. exact (W_got _ _ _ _ _ _ (eq_sym (firstn_skipn n t)) I).
    + destruct H as (n & _ & ((g & l) & s) & I & (z & e) & C & ->). left. constructor; [reflexivity|]. exact (W_give _ _ _ _ _ _ _ _ (eq_sym (firstn_skipn n t)) I C).
    + destruct H as (((((i & a) & z) & f0) & s) & I & ->). left. constructor; [reflexivity|]. exact (W_file _ _ _ _ _ _ I).
    + destruct H as (((g & l) & s) & I & ->). left. constructor; [reflexivity|]. apply filter_In in I as [I Q]. cbn in Q. subst l. exact (W_out_s _ _ _ I).
    + destruct H as (((((i & a) & z) & f0) & s) & I & ->). left. constructor; [reflexivity|]. apply filter_In in I as [I Q]. apply andb_true_iff in Q as [-> Q]. apply Nat.ltb_lt in Q. exact (W_out_c _ _ _ _ _ I Q).
    + right. exact H.
    + left. exact H.
  - intros [H|B]; [|do 6 right; now left]. inversion H as [f0 Bs W| |]; subst; [|do 7 right; split; [reflexivity|exact H]..].
    inversion W as [i y N|t1 t2 a n f0 E I|t1 t2 g l s z e E I C|i a z f0 s I| | |g s I|i a z s I L]; subst f; try discriminate Bs.
    + left. exists (i, y). split; [now apply numbered|reflexivity].
    + right. left. apply splits in E as (k & K & -> & _). exists k. split; [exact K|]. exists (a, n, f0). auto.
    + do 2 right. left. apply splits in E as (k & K & -> & _). exists k. split; [exact K|]. exists (g, l, s). split; [exact I|]. exists (z, e). auto.
    + do 3 right. left. exists (i, a, z, f0, s). auto.
    + do 4 right. left. exists (g, true, s). split; [apply filter_In; auto|reflexivity].
    + do 5 right. left. exists (i, a, z, true, s). split; [apply filter_In; split; [exact I|now apply Nat.ltb_lt]|reflexivity].
Qed.
End Listed.
Lemma line_dec (x y : bool) : {x = y} + {x <> y}. Proof. decide equality. Defined.
(** Where they are finite in number, a violation of the core is a desync that
    can be named, and nothing is left between the two. *)
Theorem real_listed For None_ t Pr : Shape t -> (forall a n, Pr a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y)) ->
  Finite (From_ For None_ t Pr) -> Core (From_ For None_ t Pr) \/ Desync (deeds_bound For None_ t Pr).
Proof. intros Sh Ov (l & Li). destruct (listed_core _ Nat.eq_dec line_dec l Li) as [C|B]; [now left|right; exact (breach_desync _ _ _ _ Sh Ov B)]. Qed.
(** The sources are always finite in number. *)
Definition made_list (t : list oev) : list (@fact nat bool) :=
  flat_map (fun z : rinst * (nat * bool) => let '(x, (j, b)) := z in if b then match nth_error (takes (wire t)) j with Some k => [Answers (false, ri_at x) (true, tk_from k)] | None => [] end else [Stray (false, ri_at x)]) (flat_map ev_made t) ++
  flat_map (fun n => match nth_error t n with Some (OEv (HEarly x _ _)) => match nth_error (takes (wire t)) (ri_group x) with None => [Answers (false, ri_at x) (true, bk_pos (book_of (wire (firstn n t))))] | Some _ => [] end | _ => [] end) (seq 0 (len t)).
Lemma sources_listed t f : by_source f = true /\ Sourced t f <-> In f (made_list t).
Proof.
  unfold made_list. rewrite in_app_iff, !in_flat_map. split.
  - intros [Bs H]. destruct H as [f0 E W|x j k M N|x M|x cl f0 t1 t2 E N]; [exfalso; destruct f0; first [discriminate E|discriminate Bs]|left..|right].
    + destruct M as (j' & b & I & E). destruct b; [|discriminate E]. injection E as <-. exists (x, (j, true)). split; [exact I|]. cbn. rewrite N. now left.
    + destruct M as (j' & b & I & E). destruct b; [discriminate E|]. exists (x, (j', false)). split; [exact I|now left].
    + exists (len t1). split; [apply in_seq; rewrite E, length_app; cbn; lia|]. rewrite E at 1. rewrite nth_error_app2, Nat.sub_diag by lia. cbn [nth_error]. rewrite N. left. rewrite E, firstn_app, Nat.sub_diag, firstn_all. cbn. now rewrite app_nil_r.
  - intros [((x, (j, b)) & I & H)|(n & _ & H)].
    + destruct b; [|destruct H as [<-|[]]; split; [reflexivity|]; apply S_none; exists j, false; auto]. destruct (nth_error (takes (wire t)) j) as [k|] eqn:N; [|destruct H]. destruct H as [<-|[]]. split; [reflexivity|]. refine (S_for _ _ j _ _ N). exists j, true. auto.
    + destruct (nth_error t n) as [e|] eqn:N; [|destruct H]. destruct e as [[|x cl f0|]| | |]; try destruct H. destruct (nth_error (takes (wire t)) (ri_group x)) eqn:N'; [destruct H|]. destruct H as [<-|[]]. split; [reflexivity|].
      apply nth_error_split in N as (t1 & t2 & E & L). refine (S_early _ _ cl f0 t1 t2 E N') ||
      (replace (firstn n t) with t1 by (rewrite E, <- L, firstn_app, Nat.sub_diag, firstn_all; cbn; now rewrite app_nil_r); exact (S_early _ _ cl f0 t1 t2 E N')).
Qed.
Theorem formal_real hd g o c d t x : Plain_ g -> ORun hd g o c d t x ->
  (forall t1 t2 h l s, wire t = t1 ++ t2 -> In (h, l, s) (gives_ t1) -> Finite (fun z : nat * ext => Commits t1 h (fst z) (snd z))) ->
  Finite (fun z : nat * nat => Bound_g (loosen g) c d (wire t) (fst z) (snd z)) -> Core (Sourced_ g c d t) \/ Desync (deeds_o g c d t).
Proof.
  intros Pl R Fc Fp. assert (Fs : Finite (fun f => by_source f = true /\ Sourced t f)) by (exists (made_list t); intros f; apply sources_listed).
  assert (Fa : Finite (Sourced_ g c d t)).
  { eapply finite_same; [|refine (listed_conn (src_for t) (src_none t) (wire t) _ Fc Fp (finite_same _ _ _ Fs))]; intros f; [unfold From_, Sourced_, with_bound|]; now rewrite (sourced_from _ _ _ _ _ _ _ _ R). }
  destruct Fa as (l & Li). destruct (listed_core _ Nat.eq_dec line_dec l Li) as [C|B]; [now left|right; now apply (formal_breach _ _ _ _ _ _ _ Pl R)].
Qed.
