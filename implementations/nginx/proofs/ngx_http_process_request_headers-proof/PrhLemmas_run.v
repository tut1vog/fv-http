(** * Facts about the parser's run used by [PrhLemmas.v]

    - [run_hrel]: the run from a state whose [hsh] differs modulo 2^64 gives
      the same result up to [hsh] modulo 2^64;
    - [run_lcr]: [lowcase_header] keeps bytes;
    - [run_noign], [run_again_start]: a client's run ([up = false]) never
      enters [sw_ignore_line], and ends in [sw_start] only without a byte;
    - [good_app], [good_shift]: [good] after bytes are appended, and after
      the line is moved to the start of a new buffer;
    - [run_inval]: the offsets on NGX_HTTP_PARSE_INVALID_HEADER. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Verif_header.
From NginxFV Require Import PrhModel.
Local Open Scope Z_scope.

(** ** The hash modulo 2^64 *)

Definition M64 : Z := 2 ^ 64.

Definition hrel (m m' : pm) : Prop :=
  st m = st m' /\ idx m = idx m' /\ lc m = lc m' /\ inv m = inv m' /\
  hns m = hns m' /\ hne m = hne m' /\ hvs m = hvs m' /\ hve m = hve m' /\
  hsh m mod M64 = hsh m' mod M64.

Definition rrel (r r' : res) : Prop :=
  match r, r' with
  | RCont m, RCont m' | RDone m, RDone m' | RHDone m, RHDone m' | RInval m, RInval m' =>
      hrel m m'
  | _, _ => False
  end.

Definition orel (o o' : out) : Prop :=
  match o, o' with
  | OAgain m, OAgain m' | OInval m, OInval m' => hrel m m'
  | ODone k m, ODone k' m' | OHDone k m, OHDone k' m' => k = k' /\ hrel m m'
  | _, _ => False
  end.

Lemma hstep_cong a b c : a mod M64 = b mod M64 -> hstep a c mod M64 = hstep b c mod M64.
Proof.
  intro H. unfold hstep. rewrite Zplus_mod, (Zplus_mod (b * 31)).
  rewrite Zmult_mod, (Zmult_mod b). rewrite H. reflexivity.
Qed.

Lemma step_hrel au up s k c m m' :
  hrel m m' -> rrel (step au up s k c m) (step au up s k c m').
Proof.
  destruct m as [q h i l v a1 a2 a3 a4], m' as [q' h' i' l' v' b1 b2 b3 b4].
  intros (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9); simpl in *; subst.
  destruct q'; unfold step, http_line; simpl; bdestr; simpl;
  unfold hrel; simpl; repeat split; auto using hstep_cong.
Qed.

Lemma run_hrel au up s :
  forall l k m m', hrel m m' -> orel (run au up s k l m) (run au up s k l m').
Proof.
  induction l as [|c l IH]; intros k m m' H; simpl; auto.
  pose proof (step_hrel au up s k c m m' H) as R.
  destruct (step au up s k c m), (step au up s k c m'); simpl in R; try contradiction;
  simpl; auto.
Qed.

Definition hmod (m : pm) : pm :=
  PM (st m) (hsh m mod M64) (idx m) (lc m) (inv m) (hns m) (hne m) (hvs m) (hve m).

Lemma hrel_hmod m : hrel m (hmod m).
Proof.
  unfold hrel, hmod; simpl. repeat split; auto. rewrite Zmod_mod. reflexivity.
Qed.

Lemma repr_mod64 a b : a mod M64 = b mod M64 -> Int64.repr a = Int64.repr b.
Proof.
  intro H. apply Int64.eqm_samerepr. red.
  change Int64.modulus with M64.
  apply Zbits.eqmod_trans with (a mod M64); [apply Zbits.eqmod_mod; reflexivity|].
  rewrite H. apply Zbits.eqmod_sym, Zbits.eqmod_mod. reflexivity.
Qed.

(** ** lowcase_header keeps bytes *)

Definition byterange (z : Z) : Prop := 0 <= z <= 255.

Lemma Forall_upd (l : list Z) i x :
  Forall byterange l -> byterange x -> Forall byterange (upd l i x).
Proof.
  intros H Hx. unfold upd. apply Forall_app. split.
  - generalize (Z.to_nat i). clear Hx. induction H as [|y l Hy H IH]; intros [|n]; simpl; auto.
  - constructor; auto. generalize (Z.to_nat (i + 1)). clear Hx.
    induction H as [|y l Hy H IH]; intros [|n]; simpl; auto.
Qed.

Lemma lowc_br c : byterange c -> byterange (lowc c).
Proof. apply Verif_header.lowc_range. Qed.

Lemma step_lcr au up s k c m :
  byterange c -> Forall byterange (lc m) ->
  match step au up s k c m with
  | RCont m' | RDone m' | RHDone m' | RInval m' => Forall byterange (lc m')
  end.
Proof.
  intros Hc Hl. destruct m as [q h i l v a1 a2 a3 a4]; simpl in Hl.
  destruct q; unfold step; simpl; bdestr; simpl; zfacts; auto;
  apply Forall_upd; auto; try apply lowc_br; auto; unfold byterange; lia.
Qed.

Lemma run_lcr au up s :
  forall l k m, Forall byterange l -> Forall byterange (lc m) ->
  Forall byterange (lc (out_m (run au up s k l m))).
Proof.
  induction l as [|c l IH]; intros k m Hl Hm; simpl; auto.
  inversion Hl; subst.
  pose proof (step_lcr au up s k c m H1 Hm) as R.
  destruct (step au up s k c m); simpl; auto.
Qed.

Lemma bytes_br (bs : list byte) : Forall byterange (bytes bs).
Proof.
  unfold bytes. apply Forall_map, Forall_forall. intros b _.
  cbv beta. pose proof (Byte.unsigned_range_2 b). unfold byterange. change Byte.max_unsigned with 255 in *. red. simpl. lia.
Qed.

Lemma Forall_skipn' {A} (P : A -> Prop) n l : Forall P l -> Forall P (skipn n l).
Proof. revert l. induction n; intros [|x l] H; simpl; auto. inversion H; auto. Qed.

(** ** A client's run *)

Lemma step_noign au s k c m m' :
  st m <> SIgnore -> step au false s k c m = RCont m' -> st m' <> SStart /\ st m' <> SIgnore.
Proof.
  intros Hn H. destruct m as [q h i l v a1 a2 a3 a4]; simpl in Hn.
  destruct q; try congruence; unfold step in H; simpl in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b eqn:? end;
  try (match goal with E : (_ && false && _)%bool = true |- _ =>
         rewrite andb_false_r in E; discriminate end);
  inversion H; subst; simpl; split; try discriminate; try congruence.
Qed.

Lemma run_noign au s :
  forall l k m m1, st m <> SIgnore -> run au false s k l m = OAgain m1 ->
  st m1 <> SIgnore /\ (st m1 = SStart -> l = [] /\ m1 = m).
Proof.
  induction l as [|c l IH]; intros k m m1 Hn H; simpl in H.
  - injection H as <-. split; auto.
  - destruct (step au false s k c m) as [p|p|p|p] eqn:Es; try discriminate.
    destruct (step_noign au s k c m p Hn Es) as [N1 N2].
    destruct (IH (k + 1) p m1 N2 H) as [A B]. split; auto.
    intro E. destruct (B E) as [-> ->]. contradiction.
Qed.

(** ** good, with bytes appended or the line moved *)

Lemma nf_app au s t a b m :
  0 <= a <= b -> b <= Zlength s ->
  namefacts au (s ++ t) a b m <-> namefacts au s a b m.
Proof.
  intros. unfold namefacts, keys, valid. rewrite sublist_app1 by lia. tauto.
Qed.

Lemma good_app au s t lo k m :
  0 <= lo -> k <= Zlength s -> good au s lo k m -> good au (s ++ t) lo k m.
Proof.
  intros Hlo Hk [Hl G]. split; auto.
  destruct (st m); auto.
  - destruct G as (a & E & H & N). exists a. split; auto. split; auto.
    apply nf_app; auto; lia.
  - destruct G as (a & b & E1 & E2 & H & H' & Z & N). exists a, b.
    repeat split; auto; try lia;
    first [rewrite app_Znth1 by lia; auto | apply nf_app; auto; lia].
  - destruct G as (a & b & c & E1 & E2 & E3 & H & H' & Z & N). exists a, b, c.
    repeat split; auto; try lia;
    first [rewrite app_Znth1 by lia; auto | apply nf_app; auto; lia].
  - destruct G as (a & b & c & d & E1 & E2 & E3 & E4 & H & H' & H'' & Z & N). exists a, b, c, d.
    repeat split; auto; try lia;
    first [rewrite app_Znth1 by lia; auto | apply nf_app; auto; lia].
  - destruct G as (a & b & c & d & E1 & E2 & E3 & E4 & H & H' & H'' & Z & N). exists a, b, c, d.
    repeat split; auto; try lia;
    first [rewrite app_Znth1 by lia; auto | apply nf_app; auto; lia].
  - destruct G as (a & E1 & E2 & H & H' & Z). exists a. repeat split; auto; try lia.
    all: rewrite app_Znth1 by lia; auto.
Qed.

Lemma nf_ext au s a b m m' :
  hsh m = hsh m' -> idx m = idx m' -> lc m = lc m' -> inv m = inv m' ->
  namefacts au s a b m -> namefacts au s a b m'.
Proof. unfold namefacts. intros -> -> -> ->. auto. Qed.

Lemma nf_shift au s a b p m m' :
  0 <= a <= b -> b <= p -> p <= Zlength s ->
  hsh m = hsh m' -> idx m = idx m' -> lc m = lc m' -> inv m = inv m' ->
  namefacts au s a b m -> namefacts au (sublist a p s) 0 (b - a) m'.
Proof.
  intros. eapply nf_ext; eauto. unfold namefacts, keys, valid in *.
  replace (sublist 0 (b - a) (sublist a p s)) with (sublist a b s)
    by (rewrite sublist_sublist by lia; f_equal; lia). auto.
Qed.

Lemma good_shift au s p m :
  good au s 0 p m -> p <= Zlength s -> st m <> SStart -> st m <> SIgnore ->
  let a := match hns m with Some a => a | None => 0 end in
  good au (sublist a p s) 0 (p - a) (shift a (trim m)).
Proof.
  intros [Hl G] Hp N1 N2 a. destruct m as [q h i l v a1 a2 a3 a4].
  simpl in *. unfold a; clear a.
  Ltac fin_shift := repeat split; try (f_equal; lia); try lia;
    first [ rewrite Znth_sublist by lia; rewrite ?Z.sub_add, ?Z.add_0_l; assumption
          | eapply nf_shift; eauto; lia ].
  destruct q; try congruence; unfold trim, shift; simpl; split; auto.
  - destruct G as (a & E & H & N). subst a1. simpl. exists 0. fin_shift.
  - destruct G as (a & b & E1 & E2 & H & H' & Z & N). subst a1 a2. simpl.
    exists 0, (b - a). fin_shift.
  - destruct G as (a & b & c & E1 & E2 & E3 & H & H' & Z & N). subst a1 a2 a3. simpl.
    exists 0, (b - a), (c - a). fin_shift.
  - destruct G as (a & b & c & d & E1 & E2 & E3 & E4 & H & H' & H'' & Z & N). subst a1 a2 a3 a4.
    simpl. exists 0, (b - a), (c - a), (d - a). fin_shift.
  - destruct G as (a & b & c & d & E1 & E2 & E3 & E4 & H & H' & H'' & Z & N). subst a1 a2 a3 a4.
    simpl. exists 0, (b - a), (c - a), (d - a). fin_shift.
  - destruct G as (a & E1 & E2 & H & H' & Z). subst a1 a4. simpl.
    exists 0. fin_shift.
Qed.

(** ** NGX_HTTP_PARSE_INVALID_HEADER *)

Lemma step_inval au up s lo k m m1 :
  good au s lo k m -> 0 <= lo <= k -> k < Zlength s ->
  step au up s k (Znth k s) m = RInval m1 ->
  exists a d, hns m1 = Some a /\ hve m1 = Some d /\ lo <= a <= d /\ d <= k.
Proof.
  intros [Hl G] Hlo Hk H. destruct m as [q h i l v a1 a2 a3 a4]; simpl in G.
  destruct q; unfold step in H; simpl in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b eqn:? end;
  inversion H; subst; clear H; simpl.
  all: try (exists k, k; repeat split; lia).
  all: first
    [ destruct G as (a & E & Ha & _); subst; exists a, k; repeat split; lia
    | destruct G as (a & b & E1 & E2 & Ha & Hb & _); subst; exists a, k; repeat split; lia
    | destruct G as (a & b & c & E1 & E2 & E3 & Ha & Hb & _); subst; exists a, k; repeat split; lia
    | destruct G as (a & b & c & d & E1 & E2 & E3 & E4 & Ha & Hb & Hd & _); subst;
      first [exists a, k; repeat split; lia | exists a, d; repeat split; lia]
    | destruct G as (a & E1 & E2 & Ha & Hb & _); subst; exists a, a; repeat split; lia ].
Qed.

Lemma run_inval au up s lo :
  forall l k m m1, 0 <= k <= Zlength s -> 0 <= lo <= k -> skipn (Z.to_nat k) s = l ->
  good au s lo k m -> run au up s k l m = OInval m1 ->
  exists a d, hns m1 = Some a /\ hve m1 = Some d /\ lo <= a <= d /\ d < Zlength s.
Proof.
  induction l as [|c l IH]; intros k m m1 Hk Hlo Hs G H; simpl in H; [discriminate|].
  destruct (skipn_cons_Znth s k c l ltac:(lia) Hs) as (Hlt & Hc & Hs').
  pose proof (step_good au up s lo k m G ltac:(lia) ltac:(lia)) as O. rewrite Hc in O.
  destruct (step au up s k c m) as [m'|m'|m'|m'] eqn:Es; try discriminate.
  - apply (IH (k + 1) m'); auto; lia.
  - injection H as <-. rewrite <- Hc in Es.
    destruct (step_inval au up s lo k m m' G ltac:(lia) Hlt Es) as (a & d & ?).
    exists a, d. intuition lia.
Qed.

(** ** The C fields and the model's offsets *)

Lemma bytes_repr (l : list Z) : Forall byterange l -> bytes (map Byte.repr l) = l.
Proof.
  intro H. unfold bytes. rewrite map_map. induction H as [|x l Hx H IH]; simpl; auto.
  rewrite IH, Byte.unsigned_repr; auto.
Qed.

Lemma ptr_eq base o0 o' v :
  ptr_at base o0 v -> Verif_header.opt_ptr base o' v = opt_ptr' base (eff o' o0) v.
Proof. destruct o', o0; simpl; auto. Qed.

Lemma int_eq o0 o' v :
  match o0 with Some z => v = Vint (Int.repr z) | None => True end ->
  Verif_header.opt_int o' v = opt_int' (eff o' o0) v.
Proof. destruct o', o0; simpl; auto. Qed.

Lemma is_up_null : Verif_header.is_up nullval = false.
Proof. unfold Verif_header.is_up. destruct (eq_dec nullval nullval); congruence. Qed.
