(** * INV52-INV57 (file INVOblig): obligation lifecycles, termination and outstanding obligations

    INV-VI.  On top of [INVCore], [INVEvent] and [INVChain]; only [Stdlib]
    is used otherwise, and nothing mentions HTTP.

    INV52 [lst]: the five states of an obligation -- not yet produced
    ([LUnborn]), produced and waiting ([LWait]), partially fulfilled
    ([LPart]), completed ([LDone]), explicitly terminated without being
    completed ([LTerm]); [ladv]: the order in which a state may move
    (one path to [LDone], a side exit to [LTerm] from [LWait] and
    [LPart]); [lclass]: the state from four observations (produced,
    completed, ended, started).  On a history: [ostat] from the
    obligations produced, the answers ([relb], [finb] marks a final
    answer) and the termination events ([endb]).
    INV53 [ostat_spec]: each state in terms of [INVEvent]'s [Matched],
    [Terminated] and [Open]; [oblig_partition]: a produced obligation is
    in exactly one of completed, terminated (not completed), partial,
    open.  [term_not_done]: terminated does not mean completed.
    INV54 [lclass_adv]: the state advances when the four observations do
    (completed and started are monotone; an obligation that has ended
    without completing stays so); [ostat_ext]: along history extension,
    provided no final answer comes after a termination ([NoLate]);
    [ostat_revived]: without that, a terminated obligation becomes
    completed; [ladv_terminal]: completed and terminated are terminal;
    [ladv_no_return]: nothing returns to waiting.
    INV55 [pm_done_unique], [pm_answer_born]: partial matching
    ([INVEvent.PartialMatch]) with one final answer per obligation
    ([INVChain.TermUnique]) and explicit termination; [outstanding],
    [settled_iff].
    INV56 [chain_term], [chain_done]: a two-stage chain; termination and
    completion of the downstream obligation propagate to the upstream one
    when it has a single downstream obligation; [chain_term_many]: with
    two, it does not propagate termination.
    INV57 [Safety] (closed under prefixes): [final_amo_safety] (at most
    one final answer), [nolate_safety] and [nolate_mono] (no return from
    completed or terminated); [settled_not_safety]: "every obligation is
    settled" is not; [settle_extend]: every finite history extends to a
    settled one, so no finite prefix refutes eventual settlement (a
    liveness property, represented here by its finite prefixes only);
    [next_decides]: the same prefix extends to completed and to
    terminated. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVEvent INVChain.
Import ListNotations.

(** ** INV52: states and order *)
Inductive lst := LUnborn | LWait | LPart | LDone | LTerm.

Definition ladv (s s' : lst) : Prop :=
  s = s' \/
  match s, s' with
  | LUnborn, _ => True
  | LWait, (LPart | LDone | LTerm) => True
  | LPart, (LDone | LTerm) => True
  | _, _ => False
  end.

Lemma ladv_refl s : ladv s s.
Proof. left. reflexivity. Qed.

Lemma ladv_trans s s' s'' : ladv s s' -> ladv s' s'' -> ladv s s''.
Proof.
  intros [<-|A] [<-|A']; [left; reflexivity|right; exact A'|right; exact A|right].
  destruct s, s', s''; cbn in *; tauto.
Qed.

Definition lterminal (s : lst) : Prop := s = LDone \/ s = LTerm.

Theorem ladv_terminal s s' : lterminal s -> ladv s s' -> s' = s.
Proof. intros [->| ->] [E|A]; try (symmetry; exact E); destruct s'; cbn in A; tauto. Qed.

Theorem ladv_no_return s s' : ladv s s' -> s' = LWait -> s = LWait \/ s = LUnborn.
Proof. intros [E|A] ->; [left; exact E|]. destruct s; cbn in A; tauto. Qed.

Theorem term_done_apart : ~ ladv LTerm LDone /\ ~ ladv LDone LTerm.
Proof. split; intros [E|A]; first [discriminate E|exact A]. Qed.

Definition lclass (born done ended started : bool) : lst :=
  if negb born then LUnborn else if done then LDone else if ended then LTerm else if started then LPart else LWait.

(** ** INV54: the state advances with its observations *)
Theorem lclass_adv b d e s b' d' e' s' :
  (b = true -> b' = true) -> (b = true -> d = true -> d' = true) -> (b = true -> s = true -> s' = true) ->
  (b = true -> d = false -> e = true -> d' = false /\ e' = true) ->
  ladv (lclass b d e s) (lclass b' d' e' s').
Proof.
  intros H1 H2 H3 H4. unfold lclass.
  destruct b; [|right; destruct b', d', e', s'; exact I].
  rewrite (H1 eq_refl). cbn [negb].
  destruct d; [rewrite (H2 eq_refl eq_refl); left; reflexivity|].
  destruct e; [destruct (H4 eq_refl eq_refl eq_refl) as (-> & ->); left; reflexivity|].
  destruct s; [rewrite (H3 eq_refl eq_refl); destruct d', e'; first [left; reflexivity|right; exact I]|].
  destruct d', e', s'; first [left; reflexivity|right; exact I].
Qed.

Lemma existsb_app' {T} (f : T -> bool) l m : existsb f l = true -> existsb f (l ++ m) = true.
Proof. intros E. rewrite existsb_app, E. reflexivity. Qed.

(** ** INV52-INV55: obligations on a history *)
Section Oblig.
  Variables (X Y T : Type) (eqx : X -> X -> bool) (relb : X -> Y -> bool) (finb : Y -> bool) (endb : X -> T -> bool).
  Hypothesis Heq : forall a b, eqx a b = true <-> a = b.

  Definition bornb (xs : list X) (x : X) : bool := existsb (eqx x) xs.
  Definition doneb (ys : list Y) (x : X) : bool := existsb (fun y => relb x y && finb y) ys.
  Definition startb (ys : list Y) (x : X) : bool := existsb (relb x) ys.
  Definition endedb (ts : list T) (x : X) : bool := existsb (endb x) ts.
  Definition ostat (xs : list X) (ys : list Y) (ts : list T) (x : X) : lst :=
    lclass (bornb xs x) (doneb ys x) (endedb ts x) (startb ys x).

  Local Abbreviation rel := (fun x y => relb x y = true).
  Local Abbreviation ends := (fun x t => endb x t = true).
  Definition ODone (ys : list Y) (x : X) : Prop := exists y, In y ys /\ relb x y = true /\ finb y = true.

  Lemma bornb_spec xs x : bornb xs x = true <-> In x xs.
  Proof.
    unfold bornb. rewrite existsb_exists. split; [intros (x' & I & E); apply Heq in E; subst x'; exact I|].
    intros I. exists x. split; [exact I|apply Heq; reflexivity].
  Qed.

  Lemma doneb_spec ys x : doneb ys x = true <-> ODone ys x.
  Proof.
    unfold doneb, ODone. rewrite existsb_exists. split; intros (y & I & E); exists y; [apply andb_true_iff in E; tauto|destruct E as (R & F); rewrite R, F; auto].
  Qed.

  Lemma startb_spec ys x : startb ys x = true <-> Matched X Y rel ys x.
  Proof. unfold startb, Matched. rewrite existsb_exists. reflexivity. Qed.

  Lemma endedb_spec ts x : endedb ts x = true <-> Terminated X T ends ts x.
  Proof. unfold endedb, Terminated. rewrite existsb_exists. reflexivity. Qed.

  Lemma not_true (b : bool) (P : Prop) : (b = true <-> P) -> (b = false <-> ~ P).
  Proof.
    intros H. split; [intros -> p; apply H in p; discriminate p|].
    intros N. destruct b; [exfalso; apply N, H; reflexivity|reflexivity].
  Qed.

  (** INV53 *)
  Theorem ostat_spec xs ys ts x :
    (ostat xs ys ts x = LUnborn <-> ~ In x xs) /\
    (ostat xs ys ts x = LDone <-> In x xs /\ ODone ys x) /\
    (ostat xs ys ts x = LTerm <-> In x xs /\ ~ ODone ys x /\ Terminated X T ends ts x) /\
    (ostat xs ys ts x = LPart <-> In x xs /\ ~ ODone ys x /\ ~ Terminated X T ends ts x /\ Matched X Y rel ys x) /\
    (ostat xs ys ts x = LWait <-> In x xs /\ Open X Y rel T ends ys ts x).
  Proof.
    assert (DM : ODone ys x -> Matched X Y rel ys x) by (intros (y & I & R & _); exists y; auto).
    unfold ostat, lclass, Open.
    destruct (bornb xs x) eqn:B; [apply (bornb_spec xs x) in B|apply (not_true _ _ (bornb_spec xs x)) in B];
    (destruct (doneb ys x) eqn:D; [apply (doneb_spec ys x) in D|apply (not_true _ _ (doneb_spec ys x)) in D]);
    (destruct (endedb ts x) eqn:E; [apply (endedb_spec ts x) in E|apply (not_true _ _ (endedb_spec ts x)) in E]);
    (destruct (startb ys x) eqn:S0; [apply (startb_spec ys x) in S0|apply (not_true _ _ (startb_spec ys x)) in S0]);
    cbn [negb]; intuition (first [discriminate | auto]).
  Qed.

  Theorem term_not_done xs ys ts x : ostat xs ys ts x = LTerm -> ~ ODone ys x.
  Proof. intros E. apply (proj1 (proj2 (proj2 (ostat_spec xs ys ts x)))) in E. tauto. Qed.

  (** The four classes of a produced obligation, exactly one at a time. *)
  Theorem oblig_partition xs ys ts x : In x xs ->
    let D := ODone ys x in let Tm := Terminated X T ends ts x in let M := Matched X Y rel ys x in
    (D \/ (~ D /\ Tm) \/ (~ D /\ ~ Tm /\ M) \/ Open X Y rel T ends ys ts x) /\
    ~ (D /\ Open X Y rel T ends ys ts x) /\ ~ ((~ D /\ Tm) /\ Open X Y rel T ends ys ts x) /\
    ~ ((~ D /\ ~ Tm /\ M) /\ Open X Y rel T ends ys ts x).
  Proof.
    intros I D Tm M. destruct (ostat_spec xs ys ts x) as (S1 & S2 & S3 & S4 & S5). unfold Open in *.
    assert (DM : D -> M) by (intros (y & Iy & R & _); exists y; auto).
    split; [|unfold Open; tauto].
    destruct (ostat xs ys ts x) eqn:E.
    - exfalso. exact (proj1 S1 eq_refl I).
    - right; right; right. exact (proj2 (proj1 S5 eq_refl)).
    - right; right; left. destruct (proj1 S4 eq_refl) as (_ & H). exact H.
    - left. exact (proj2 (proj1 S2 eq_refl)).
    - right; left. destruct (proj1 S3 eq_refl) as (_ & H). exact H.
  Qed.

  (** The decidable form of [INVEvent.obligation_cases]. *)
  Theorem obligation_cases_dec ys ts x :
    Matched X Y rel ys x \/ Terminated X T ends ts x \/ Open X Y rel T ends ys ts x.
  Proof.
    apply obligation_cases.
    - destruct (startb ys x) eqn:E; [left; apply startb_spec; exact E|right; apply (not_true _ _ (startb_spec ys x)); exact E].
    - destruct (endedb ts x) eqn:E; [left; apply endedb_spec; exact E|right; apply (not_true _ _ (endedb_spec ts x)); exact E].
  Qed.

  (** ** INV54 *)
  Definition NoLate (ys : list Y) (ts : list T) (ys' : list Y) (x : X) : Prop :=
    Terminated X T ends ts x -> ~ ODone ys x -> ~ ODone ys' x.

  Theorem ostat_ext xs ys ts xs' ys' ts' x : NoLate ys ts ys' x ->
    ladv (ostat xs ys ts x) (ostat (xs ++ xs') (ys ++ ys') (ts ++ ts') x).
  Proof.
    intros Nl. unfold ostat. apply lclass_adv.
    - intros E. exact (existsb_app' _ _ _ E).
    - intros _ E. exact (existsb_app' _ _ _ E).
    - intros _ E. exact (existsb_app' _ _ _ E).
    - intros _ Dn En. split; [|exact (existsb_app' _ _ _ En)].
      apply (not_true _ _ (doneb_spec (ys ++ ys') x)). intros (y & I & R & F). apply in_app_or in I as [I|I].
      + apply (not_true _ _ (doneb_spec ys x)) in Dn. exact (Dn (ex_intro _ y (conj I (conj R F)))).
      + apply (not_true _ _ (doneb_spec ys x)) in Dn. apply endedb_spec in En. exact (Nl En Dn (ex_intro _ y (conj I (conj R F)))).
  Qed.

  Theorem done_ext xs ys ts xs' ys' ts' x : ostat xs ys ts x = LDone -> ostat (xs ++ xs') (ys ++ ys') (ts ++ ts') x = LDone.
  Proof.
    unfold ostat, lclass. destruct (bornb xs x) eqn:B, (doneb ys x) eqn:D; cbn [negb]; intros E;
      try discriminate E; try (destruct (endedb ts x), (startb ys x); discriminate E).
    assert (B' : bornb (xs ++ xs') x = true) by exact (existsb_app' _ _ _ B).
    assert (D' : doneb (ys ++ ys') x = true) by exact (existsb_app' _ _ _ D). rewrite B', D'. reflexivity.
  Qed.

  (** ** INV55 *)
  Definition outstanding (xs : list X) (ys : list Y) (ts : list T) : list X :=
    filter (fun x => match ostat xs ys ts x with LWait | LPart => true | _ => false end) xs.

  Theorem settled_iff xs ys ts : outstanding xs ys ts = [] <-> forall x, In x xs -> lterminal (ostat xs ys ts x).
  Proof.
    unfold outstanding. split.
    - intros E x I. destruct (ostat xs ys ts x) eqn:S0; try (left; reflexivity); try (right; reflexivity).
      + exfalso. apply (proj1 (proj1 (ostat_spec xs ys ts x))) in S0. exact (S0 I).
      + exfalso. assert (H : In x (filter (fun x => match ostat xs ys ts x with LWait | LPart => true | _ => false end) xs))
          by (apply filter_In; rewrite S0; auto). rewrite E in H. exact H.
      + exfalso. assert (H : In x (filter (fun x => match ostat xs ys ts x with LWait | LPart => true | _ => false end) xs))
          by (apply filter_In; rewrite S0; auto). rewrite E in H. exact H.
    - intros H. destruct (filter _ xs) as [|x l] eqn:E; [reflexivity|]. exfalso.
      assert (Ix : In x (x :: l)) by (left; reflexivity). rewrite <- E in Ix. apply filter_In in Ix as (Ix & Fx).
      destruct (H x Ix) as [S0|S0]; rewrite S0 in Fx; discriminate Fx.
  Qed.

  (** Every answer of a partial match is for a produced obligation, and
      a completed obligation has exactly one final answer. *)
  Theorem pm_answer_born xs ys y : PartialMatch X Y rel xs ys -> In y ys -> exists x, ostat xs ys [] x <> LUnborn /\ relb x y = true.
  Proof.
    intros (Ao & _) I. destruct (proj1 (Forall_forall _ _) Ao y I) as (x & Ix & R & _). exists x. split; [|exact R].
    intros E. exact (proj1 (proj1 (ostat_spec xs ys [] x)) E Ix).
  Qed.

  Theorem pm_done_unique xs ys ts x : TermUnique X Y rel finb ys -> ostat xs ys ts x = LDone ->
    exists i y, nth_error ys i = Some y /\ relb x y = true /\ finb y = true /\
      forall j y', nth_error ys j = Some y' -> relb x y' = true -> finb y' = true -> j = i.
  Proof.
    intros U E. apply (proj1 (proj1 (proj2 (ostat_spec xs ys ts x)))) in E as (_ & y & I & R & F).
    apply In_nth_error in I as (i & Ei). exists i, y. split; [exact Ei|split; [exact R|split; [exact F|]]].
    intros j y' Ej R' F'. exact (U j i x y' y Ej Ei (conj R' F') (conj R F)).
  Qed.
End Oblig.

(** A terminated obligation is completed by a late final answer. *)
Theorem ostat_revived :
  ostat nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb [0] [] [0] 0 = LTerm /\
  ostat nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb ([0] ++ []) ([] ++ [0]) ([0] ++ []) 0 = LDone.
Proof. split; reflexivity. Qed.


(** ** INV56: termination through a two-stage chain *)
Section ChainOb.
  Variables (X B C T : Type) (eqx : X -> X -> bool) (eqb_ : B -> B -> bool).
  Variables (r1b : X -> B -> bool) (r2b : B -> C -> bool) (finc : C -> bool) (endx : X -> T -> bool) (endB : B -> T -> bool).
  Hypotheses (Hx : forall a b, eqx a b = true <-> a = b) (Hb : forall a b, eqb_ a b = true <-> a = b).

  (** The upstream obligation is answered through a downstream one, and
      ends when it ends itself or when a downstream one it went to ends. *)
  Definition compb (bs : list B) (x : X) (c : C) : bool := existsb (fun b => r1b x b && r2b b c) bs.
  Definition cendb (bs : list B) (x : X) (t : T) : bool := endx x t || existsb (fun b => r1b x b && endB b t) bs.
  Definition cstat (xs : list X) (bs : list B) (cs : list C) (ts : list T) (x : X) : lst :=
    ostat X C T eqx (compb bs) finc (cendb bs) xs cs ts x.
  Definition dstat (bs : list B) (cs : list C) (ts : list T) (b : B) : lst := ostat B C T eqb_ r2b finc endB bs cs ts b.

  Theorem chain_done xs bs cs ts x b : In x xs -> In b bs -> r1b x b = true -> dstat bs cs ts b = LDone -> cstat xs bs cs ts x = LDone.
  Proof.
    intros Ix Ib R E. apply (proj1 (proj1 (proj2 (ostat_spec B C T eqb_ r2b finc endB Hb bs cs ts b)))) in E as (_ & c & Ic & R2 & F).
    apply (proj2 (proj1 (proj2 (ostat_spec X C T eqx (compb bs) finc (cendb bs) Hx xs cs ts x)))). split; [exact Ix|].
    exists c. split; [exact Ic|split; [|exact F]]. apply existsb_exists. exists b. rewrite R, R2. auto.
  Qed.

  Theorem chain_term xs bs cs ts x b : In x xs -> In b bs -> r1b x b = true -> (forall b', In b' bs -> r1b x b' = true -> b' = b) ->
    dstat bs cs ts b = LTerm -> cstat xs bs cs ts x = LTerm.
  Proof.
    intros Ix Ib R U E. apply (proj1 (proj1 (proj2 (proj2 (ostat_spec B C T eqb_ r2b finc endB Hb bs cs ts b))))) in E as (_ & Nd & t & It & Et).
    apply (proj2 (proj1 (proj2 (proj2 (ostat_spec X C T eqx (compb bs) finc (cendb bs) Hx xs cs ts x))))).
    split; [exact Ix|split].
    - intros (c & Ic & Rc & F). apply existsb_exists in Rc as (b' & Ib' & Rc). apply andb_true_iff in Rc as (R1 & R2).
      rewrite (U b' Ib' R1) in R2. exact (Nd (ex_intro _ c (conj Ic (conj R2 F)))).
    - exists t. split; [exact It|]. unfold cendb. apply orb_true_iff. right. apply existsb_exists. exists b. rewrite R, Et. auto.
  Qed.
End ChainOb.

(** One upstream obligation sent to two downstream ones: the first is
    terminated, the second completed; upstream it is completed. *)
Theorem chain_term_many :
  dstat nat nat nat Nat.eqb (fun b c => Nat.eqb c b) (fun _ => true) Nat.eqb [1; 2] [2] [1] 1 = LTerm /\
  cstat nat nat nat nat Nat.eqb (fun _ _ => true) (fun b c => Nat.eqb c b) (fun _ => true) (fun _ _ => false) Nat.eqb
    [0] [1; 2] [2] [1] 0 = LDone.
Proof. split; reflexivity. Qed.

(** ** INV57: finite prefixes *)
Section Prefix.
  Variables (X Y T : Type) (eqx : X -> X -> bool) (relb : X -> Y -> bool) (finb : Y -> bool) (endb : X -> T -> bool).
  Hypothesis Heq : forall a b, eqx a b = true <-> a = b.

  Definition hys (h : list (Y + T)) : list Y := flat_map (fun e => match e with inl y => [y] | inr _ => [] end) h.
  Definition hts (h : list (Y + T)) : list T := flat_map (fun e => match e with inl _ => [] | inr t => [t] end) h.
  Definition hstat (xs : list X) (h : list (Y + T)) (x : X) : lst := ostat X Y T eqx relb finb endb xs (hys h) (hts h) x.

  Lemma hys_app h h' : hys (h ++ h') = hys h ++ hys h'.
  Proof. unfold hys. apply flat_map_app. Qed.
  Lemma hts_app h h' : hts (h ++ h') = hts h ++ hts h'.
  Proof. unfold hts. apply flat_map_app. Qed.

  Definition Safety (Ph : list (Y + T) -> Prop) : Prop := forall h h', Ph (h ++ h') -> Ph h.

  Lemma nth_lt' {Z} (l : list Z) i z : nth_error l i = Some z -> i < length l.
  Proof. intros E. apply nth_error_Some. rewrite E. discriminate. Qed.

  Lemma amo_prefix {Z} (rel : Z -> Y -> Prop) ys ys' : AtMostOnce Z Y rel (ys ++ ys') -> AtMostOnce Z Y rel ys.
  Proof.
    intros A i j x y y' Ei Ej R1 R2. apply (A i j x y y'); [|  |exact R1|exact R2].
    - rewrite nth_error_app1; [exact Ei|exact (nth_lt' _ _ _ Ei)].
    - rewrite nth_error_app1; [exact Ej|exact (nth_lt' _ _ _ Ej)].
  Qed.

  Theorem final_amo_safety : Safety (fun h => TermUnique X Y (fun x y => relb x y = true) finb (hys h)).
  Proof. intros h h' U. rewrite hys_app in U. exact (amo_prefix _ _ _ U). Qed.

  (** No final answer after a termination. *)
  Definition NoLateH (h : list (Y + T)) : Prop :=
    forall h1 h2 x, h = h1 ++ h2 -> NoLate X Y T relb finb endb (hys h1) (hts h1) (hys h2) x.

  Theorem nolate_safety : Safety NoLateH.
  Proof.
    intros h h' N h1 h2 x E Tm Nd D. apply (N h1 (h2 ++ h') x); [rewrite E, app_assoc; reflexivity|exact Tm|exact Nd|].
    destruct D as (y & I & R & F). exists y. split; [rewrite hys_app; apply in_or_app; left; exact I|auto].
  Qed.

  Theorem nolate_mono xs h h1 h2 x : NoLateH h -> h = h1 ++ h2 -> ladv (hstat xs h1 x) (hstat xs h x).
  Proof.
    intros N E. unfold hstat. rewrite E, hys_app, hts_app. rewrite <- (app_nil_r xs) at 2.
    exact (ostat_ext X Y T eqx relb finb endb xs _ _ [] _ _ x (N h1 h2 x E)).
  Qed.

  Definition Settled (xs : list X) (h : list (Y + T)) : Prop := forall x, In x xs -> lterminal (hstat xs h x).

  Theorem settle_extend (tk : X -> T) : (forall x, endb x (tk x) = true) ->
    forall xs h, exists h', Settled xs (h ++ h').
  Proof.
    intros Ht xs h. exists (map (fun x => inr (tk x)) xs). intros x I. unfold hstat, ostat, lclass.
    assert (B : bornb X eqx xs x = true) by (apply (bornb_spec X eqx Heq); exact I). rewrite B. cbn [negb].
    destruct (doneb _ _ _ _ _ x); [left; reflexivity|].
    assert (E : endedb X T endb (hts (h ++ map (fun x0 => inr (tk x0)) xs)) x = true).
    { unfold endedb. apply existsb_exists. exists (tk x). split; [|exact (Ht x)].
      rewrite hts_app. apply in_or_app. right. unfold hts. apply in_flat_map. exists (inr (tk x)). split; [|left; reflexivity].
      apply in_map_iff. exists x. auto. }
    rewrite E. right. reflexivity.
  Qed.
End Prefix.

(** "Every obligation is settled" is not closed under prefixes. *)
Theorem settled_not_safety :
  Settled nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb [0] ([] ++ [inl 0]) /\
  ~ Settled nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb [0] [].
Proof.
  split; [intros x [<-|[]]; left; reflexivity|].
  intros H. destruct (H 0 (or_introl eq_refl)) as [E|E]; discriminate E.
Qed.

(** A waiting obligation: the next event decides between completed and
    terminated, so no finite prefix decides eventual completion. *)
Theorem next_decides :
  hstat nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb [0] [] 0 = LWait /\
  hstat nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb [0] ([] ++ [inl 0]) 0 = LDone /\
  hstat nat nat nat Nat.eqb Nat.eqb (fun _ => true) Nat.eqb [0] ([] ++ [inr 0]) 0 = LTerm.
Proof. repeat split. Qed.

(** ** INV59 helper: a step-wise lifecycle advance holds along runs *)
Section Runs.
  Variables (S E : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (st : S -> lst).

  Theorem ladv_star : (forall s e s', Reach S E Init Step s -> Step s e s' -> ladv (st s) (st s')) ->
    forall s s', Reach S E Init Step s -> Star S E Step s s' -> ladv (st s) (st s').
  Proof.
    intros H s s' R St. induction St as [s|s e s1 s2 St1 _ IH]; [apply ladv_refl|].
    exact (ladv_trans _ _ _ (H s e s1 R St1) (IH (RNext S E Init Step s e s1 R St1))).
  Qed.

  Corollary terminal_star : (forall s e s', Reach S E Init Step s -> Step s e s' -> ladv (st s) (st s')) ->
    forall s s', Reach S E Init Step s -> Star S E Step s s' -> lterminal (st s) -> st s' = st s.
  Proof. intros H s s' R St T0. exact (ladv_terminal _ _ T0 (ladv_star H s s' R St)). Qed.
End Runs.
