(** * IV1046, IV1048 (file DeltaPendTab): two tables with a request under way
      are enough

    [DeltaTable.table_laid] has the clauses of [Laid] from two conditions on
    the tables of a run: each is in order, and a later one goes on from an
    earlier.  Here each table has beside it, for each connection, at most one
    request under way: how many octets its sender has made of it, and whether
    it gave it up ([way]).  It stands behind the requests that have their
    ends, and some octet of it was sent.

    - [Sound_w], [On_w]: the two conditions.  In [On_w] a request under way
      either stays, with no fewer octets, or has got its end; one that was
      given up stays so, and no octet of it is made any more.
    - [asked_up]: what is said of a request at one moment holds of it at a
      later one, with no fewer octets.
    - [table_laid_g]: they give [DeltaPend.Laid_g].

    With [trim] the octets of the request under way are left out of a table,
    and what remains is one of DeltaTable; so its proof is used, not
    repeated.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition way : Type := conn -> option (nat * bool).       (* octets made; given up *)
Definition base (t : tab) (c : conn) : nat := length (concat (a_us t c)).
Definition trim (t : tab) : tab := Tab (a_us t) (fun c => firstn (base t c) (a_z t c)) (fun c => firstn (base t c) (a_c t c)) (a_n t) (r_l t) (r_z t) (r_c t) (r_n t) (r_shut t) (r_go t) (r_fr t) (t_fw t) (t_src t).
Record Sound_w (t : tab) (w : way) : Prop := mkSoundW {
  sw_t : Sound_t (trim t);
  sw_c : forall c, length (a_c t c) <= length (a_z t c);
  sw_z : forall c, match w c with None => length (a_z t c) <= base t c | Some (m, _) => base t c < length (a_z t c) <= base t c + m end }.
Record On_w (t : tab) (w : way) (t' : tab) (w' : way) : Prop := mkOnW {
  ow_t : On (trim t) (trim t');
  ow_z : forall c, length (a_z t c) <= length (a_z t' c);
  ow_w : forall c m u, w c = Some (m, u) -> length (a_us t' c) = length (a_us t c) /\ (exists m' u', w' c = Some (m', u') /\ m <= m' /\ (u = true -> u' = true /\ m' = m)) \/
    u = false /\ exists x, nth_error (a_us t' c) (length (a_us t c)) = Some x /\ m <= length x }.

Theorem on_w_refl t w : On_w t w t w.
Proof. constructor; [apply on_refl|intros c; apply le_n|]. intros c m u E. left. split; [reflexivity|]. exists m, u. auto. Qed.
Theorem on_w_trans t w t' w' t'' w'' : On_w t w t' w' -> On_w t' w' t'' w'' -> On_w t w t'' w''.
Proof.
  intros [A1 A2 A3] [B1 B2 B3]. constructor; [exact (on_trans _ _ _ A1 B1)|intros c; exact (Nat.le_trans _ _ _ (A2 c) (B2 c))|].
  intros c m u E. destruct (A3 c m u E) as [(L & m1 & u1 & E1 & Lm & U)|(U & x & Ex & Lx)].
  - destruct (B3 c m1 u1 E1) as [(L' & m2 & u2 & E2 & Lm' & U')|(U' & x & Ex & Lx)].
    + left. split; [congruence|]. exists m2, u2. split; [exact E2|]. split; [lia|]. intros Q. destruct (U Q) as (Q1 & ->). destruct (U' Q1) as (Q2 & ->). auto.
    + right. split; [destruct u; [destruct (U eq_refl); congruence|reflexivity]|]. exists x. rewrite <- L. split; [exact Ex|lia].
  - right. split; [exact U|]. destruct (front_nth _ _ _ _ (on_us _ _ B1 c) Ex) as (y & Ey & Ly). exists y. split; [exact Ey|]. unfold bytes in *. lia.
Qed.

Section LAID.
Variables (T : nat -> tab) (W : nat -> way) (M : nat) (Dec : nat -> cause -> Prop).
Hypotheses (So : forall k, k <= M -> Sound_w (T k) (W k)) (Gr : forall k k', k <= k' -> k' <= M -> On_w (T k) (W k) (T k') (W k')).
Hypothesis De : forall p c, Dec p c -> ca_made c <= M /\ nth_error (t_src (T (ca_made c))) p = Some (Some (ca_src c)).
Local Abbreviation T1 := (fun k => trim (T k)).
Local Abbreviation F := (TabFact T Dec).
Local Abbreviation F1 := (TabFact T1 Dec).
Definition TabFact_g (k : nat) (g : gfact) : Prop := k <= M /\
  match g with Fixed f => F k f | Under p => W k (pn_c p) = Some (pn_len p, pn_up p) /\ pn_no p = length (a_us (T k) (pn_c p)) /\ pn_at p = base (T k) (pn_c p) end.
Local Abbreviation G := TabFact_g.
Lemma so1 k : k <= M -> Sound_t (T1 k). Proof. intros Lk. exact (sw_t _ _ (So k Lk)). Qed.
Lemma gr1 k k' : k <= k' -> k' <= M -> On (T1 k) (T1 k'). Proof. intros A B. exact (ow_t _ _ _ _ (Gr k k' A B)). Qed.
Lemma laid1 : Laid (fun k f => k <= M /\ F1 k f) M.
Proof. apply table_laid; [exact so1|exact gr1|exact De]. Qed.

(** *** What the smaller table says is what the table says *)
Lemma trim_put k c i a n : k <= M -> F k (FPut c i a n) <-> F1 k (FPut c i a n).
Proof.
  intros Lk. split; intros H; apply tput in H as (u & Eu & -> & -> & Lo); cbn [trim a_us a_z] in *; apply tput; cbn [trim a_us a_z]; exists u; (split; [exact Eu|]); (split; [reflexivity|]); (split; [reflexivity|]); rewrite length_firstn in *; [|lia].
  pose proof (so_us _ (so1 k Lk) c u (nth_error_In _ _ Eu)) as N. pose proof (at_us_S _ _ _ Eu) as Q. pose proof (at_le (a_us (T k) c) (S i)) as Q'. unfold DeltaDuo.at_ in Q'. unfold base, at_us in *. lia.
Qed.
Definition Aside (f : ifact) : Prop := match f with FPut _ _ _ _ | FSent _ ToServer _ | FCame _ ToServer _ => False | _ => Logic.True end.
Lemma trim_f k f : Aside f -> F k f <-> F1 k f.
Proof.
  intros A. split; intros H; destruct H as [c f V|g Gg|p c D Lc|i j N|f Ef]; try (econstructor 2; eassumption); try (apply TF_from; assumption); try (apply TF_fwd; exact N); try (apply (TF_framed _ _ _ f); exact Ef); apply (TF_view _ _ _ c); destruct V; cbn [Aside] in A; try contradiction;
    first [apply VF_took; assumption|apply VF_gave; assumption|apply VF_read; assumption|apply VF_shut; assumption|apply VF_saw; assumption|apply VF_http; assumption|exact (VF_rsp c (view_t c (T k)))|exact (VF_got c (view_t c (T k)))|exact (VF_rsp c (view_t c (trim (T k))))|exact (VF_got c (view_t c (trim (T k))))].
Qed.
Lemma aside k f : Aside f -> old G k f <-> k <= M /\ F1 k f.
Proof. intros A. unfold old, TabFact_g. rewrite (trim_f k f A). reflexivity. Qed.
Lemma fixed_put k c i a n : old G k (FPut c i a n) <-> k <= M /\ F1 k (FPut c i a n).
Proof. unfold old, TabFact_g. split; intros (Lk & H); (split; [exact Lk|]); apply (trim_put k c i a n Lk); exact H. Qed.
Lemma sent_g k c z : old G k (FSent c ToServer z) <-> k <= M /\ z = a_z (T k) c.
Proof. unfold old, TabFact_g. rewrite tsent. reflexivity. Qed.

Lemma same_base us us' : length us' = length us -> at_us us' (length us) = at_us us (length us) -> length (concat us) = length (concat us').
Proof. intros E Q. rewrite !us_all. exact (eq_trans (eq_sym Q) (f_equal (at_us us') (eq_sym E))). Qed.

(** ** A request at two moments (IV1046) *)
Theorem asked_up k k' c i a m b : k <= k' -> k' <= M -> Ask_ G k c i a m b -> exists m' b', Ask_ G k' c i a m' b' /\ m <= m' /\ (b = true -> b' = true /\ m' = m).
Proof.
  intros L L' [O|u (Lk & U)].
  - apply fixed_put in O as (Lk & O). exists m, true. split; [|auto]. apply K_all, fixed_put. split; [exact L'|].
    apply tput in O as (x & Ex & -> & -> & Lo). pose proof (gr1 k k' L L') as Q. destruct (front_nth _ _ _ _ (on_us _ _ Q c) Ex) as (y & Ey & Ly). apply tput. exists y. split; [exact Ey|].
    rewrite (front_at _ _ i (on_us _ _ Q c)) by (apply Nat.lt_le_incl; exact (nth_lt _ _ _ Ex)). split; [reflexivity|]. split; [congruence|]. exact (Nat.lt_le_trans _ _ _ Lo (on_az _ _ Q c)).
  - cbn [pn_c pn_no pn_at pn_len pn_up] in U. destruct U as (Ew & -> & ->). pose proof (Gr k k' L L') as Q. pose proof (ow_t _ _ _ _ Q) as Qt. pose proof (sw_z _ _ (So k Lk) c) as Z. rewrite Ew in Z. pose proof (ow_z _ _ _ _ Q c) as Zz.
    destruct (ow_w _ _ _ _ Q c m u Ew) as [(Eu & m' & u' & Ew' & Lm & _)|(_ & x & Ex & Lx)].
    + exists m', false. split; [|split; [exact Lm|discriminate]]. apply (K_part _ _ _ _ _ _ u'). split; [exact L'|]. cbn. split; [exact Ew'|]. split; [symmetry; exact Eu|]. exact (same_base _ _ Eu (front_at _ _ _ (on_us _ _ Qt c) (le_n _))).
    + exists (length x), true. split; [|split; [exact Lx|discriminate]]. apply K_all. split; [exact L'|]. apply tput. exists x. split; [exact Ex|]. pose proof (eq_trans (front_at _ _ _ (on_us _ _ Qt c) (le_n _)) (eq_sym (us_all _))) as Qa. cbn [trim a_us] in Qa. split; [exact (eq_sym Qa)|]. split; [reflexivity|]. lia.
Qed.
Lemma part_last k c i a m i' a' m' b : Ask_ G k c i a m false -> Ask_ G k c i' a' m' b -> 0 < m' /\ ((i = i' /\ a = a' /\ b = false /\ m = m') \/ (i' < i /\ a' + m' <= a /\ b = true)).
Proof.
  intros A B. inversion A as [|u (Lk & U)]; subst. cbn [pn_c pn_no pn_at pn_len pn_up] in U. destruct U as (Ew & -> & ->). inversion B as [O|u' (_ & U')]; subst.
  - apply fixed_put in O as (_ & O). apply tput in O as (x & Ex & -> & -> & _). cbn [trim a_us] in *. split; [exact (so_us _ (so1 k Lk) c x (nth_error_In _ _ Ex))|]. right. split; [exact (nth_lt _ _ _ Ex)|]. split; [|reflexivity]. rewrite <- (at_us_S _ _ _ Ex). exact (at_le _ _).
  - cbn [pn_c pn_no pn_at pn_len pn_up] in U'. destruct U' as (Ew' & -> & ->). rewrite Ew in Ew'. injection Ew' as <- <-. pose proof (sw_z _ _ (So k Lk) c) as Z. rewrite Ew in Z. split; [lia|]. left. auto.
Qed.
Lemma ask_two k c i a m b i' a' m' b' : Ask_ G k c i a m b -> Ask_ G k c i' a' m' b' -> 0 < m /\ (i = i' /\ a = a' /\ b = b' /\ m = m' \/ Order i a m i' a' m').
Proof.
  intros A B. destruct b.
  - destruct b'.
    + inversion A as [O|]; subst. inversion B as [O'|]; subst. apply fixed_put in O, O'. destruct (ld_ask _ _ laid1 _ _ _ _ _ _ _ _ _ O O') as (N & [(E1 & E2 & E3)|X]); auto 8.
    + destruct (part_last _ _ _ _ _ _ _ _ _ B A) as (N & [(_ & _ & Q & _)|(X & Y & _)]); [discriminate Q|]. split; [exact N|]. right. left. auto.
  - destruct (part_last _ _ _ _ _ _ _ _ _ A A) as (N & _). split; [exact N|]. destruct (part_last _ _ _ _ _ _ _ _ _ A B) as (_ & [(X & Y & Q & Z)|(X & Y & _)]); [left; auto|right; right; auto].
Qed.
(** From the moment it is given up: the same request, the same octets, at each
    later moment; what is sent may still grow, up to them. *)
Theorem up_rests k k' c m : k <= k' -> k' <= M -> W k c = Some (m, true) -> W k' c = Some (m, true) /\ length (a_us (T k') c) = length (a_us (T k) c) /\ base (T k') c = base (T k) c /\ length (a_z (T k) c) <= length (a_z (T k') c) <= base (T k) c + m.
Proof.
  intros L L' E. pose proof (Gr k k' L L') as Q. destruct (ow_w _ _ _ _ Q c m true E) as [(Eu & m' & u' & E' & _ & X)|(X & _)]; [|discriminate X]. destruct (X eq_refl) as (-> & ->).
  split; [exact E'|]. split; [exact Eu|]. pose proof (same_base _ _ Eu (front_at _ _ _ (on_us _ _ (ow_t _ _ _ _ Q) c) (le_n _))) as B. split; [symmetry; exact B|]. split; [exact (ow_z _ _ _ _ Q c)|].
  pose proof (sw_z _ _ (So k' L') c) as Z. rewrite E' in Z. unfold base in *. rewrite B. exact (proj2 Z).
Qed.
Lemma ask_le k c i a m b : Ask_ G k c i a m b -> k <= M. Proof. intros [O|u U]; [exact (proj1 O)|exact (proj1 U)]. Qed.

Theorem table_laid_g : Laid_g G M.
Proof.
  pose proof laid1 as L. constructor.
  - intros k k' c i a m b i' a' m' b' A B. destruct (asked_up _ M _ _ _ _ _ (ask_le _ _ _ _ _ _ A) (le_n _) A) as (n & x & A1 & Lm & Ex), (asked_up _ M _ _ _ _ _ (ask_le _ _ _ _ _ _ B) (le_n _) B) as (n' & x' & B1 & Lm' & Ex').
    split; [exact (proj1 (ask_two _ _ _ _ _ _ _ _ _ _ A A))|]. destruct (ask_two _ _ _ _ _ _ _ _ _ _ A1 B1) as (_ & [(-> & -> & <- & <-)|O]); [left|right; unfold Order in *; lia]. repeat split. unfold Grows. destruct b, b'; auto; try (destruct (Ex eq_refl) as (_ & <-)); try (destruct (Ex' eq_refl) as (_ & <-)); auto.
  - intros k c a m b [O|u (_ & U)]; [apply fixed_put in O; exact (ld_first _ _ L _ _ _ _ O)|]. cbn in U. destruct U as (_ & E & ->). unfold base. destruct (a_us (T k) c); [reflexivity|discriminate E].
  - intros k c i j a m b [O|u (Lk & U)] Lj.
    + apply fixed_put in O. destruct (ld_low _ _ L _ _ _ _ _ _ O Lj) as (a' & n' & X). exists a', n'. apply fixed_put. exact X.
    + cbn in U. destruct U as (Ew & -> & ->). destruct (nth_some _ _ Lj) as (x & Ex). exists (at_us (a_us (T k) c) j), (length x). apply fixed_put. split; [exact Lk|]. apply (trim_put k c _ _ _ Lk). apply tput. exists x. do 3 (split; [auto|]).
      pose proof (sw_z _ _ (So k Lk) c) as Z. rewrite Ew in Z. pose proof (at_le (a_us (T k) c) j) as Q. unfold DeltaDuo.at_ in Q. unfold base, at_us in *. lia.
  - intros k k' c i a e a' m b Tk A. apply aside in Tk; [|exact I]. destruct (asked_up _ M _ _ _ _ _ (ask_le _ _ _ _ _ _ A) (le_n _) A) as (n & x & A1 & _). destruct A1 as [O|u (_ & U)]; [apply fixed_put in O; exact (ld_next _ _ L _ _ _ _ _ _ _ _ Tk O)|].
    cbn in U. destruct U as (_ & Ei & ->). destruct (ld_took _ _ L _ _ _ _ _ Tk) as (La & P & _). assert (P1 : old G k (FPut c i a (e - a))) by (apply fixed_put; exact P). destruct (asked_up _ M _ _ _ _ _ (proj1 P) (le_n _) (K_all _ _ _ _ _ _ P1)) as (n1 & x1 & A2 & _ & Q). destruct (Q eq_refl) as (-> & ->).
    inversion A2 as [O|]; subst. apply fixed_put in O as (_ & O). apply tput in O as (y & Ey & Ea & Ln & _). cbn [trim a_us] in *. pose proof (at_us_S _ _ _ Ey) as S1. pose proof (eq_trans (us_all (a_us (T M) c)) (f_equal (at_us (a_us (T M) c)) (eq_sym Ei))) as Qb. unfold base. unfold bytes in *. lia.
  - intros k c i a e H. apply aside in H; [|exact I]. pose proof (proj1 H) as Lk. destruct (ld_took _ _ L _ _ _ _ _ H) as (La & P & z & (_ & Z) & Lz). split; [exact La|]. split; [apply fixed_put; exact P|]. exists (a_z (T k) c). split; [apply sent_g; auto|]. apply tsent in Z. subst z. cbn [trim a_z] in Lz. rewrite length_firstn in Lz. lia.
  - intros k c i a m b [O|u (Lk & U)].
    + destruct O as (Lk & O). apply tput in O as (x & _ & _ & _ & Lo). exists (a_z (T k) c). split; [apply sent_g; auto|exact Lo].
    + cbn in U. destruct U as (Ew & _ & ->). pose proof (sw_z _ _ (So k Lk) c) as Z. rewrite Ew in Z. exists (a_z (T k) c). split; [apply sent_g; auto|lia].
  - intros k c z (Lk & H). assert (E : z = a_c (T k) c) by (inversion H as [c0 f V| | | |]; subst; inversion V; reflexivity). subst z. exists (a_z (T k) c). split; [apply sent_g; auto|]. split; [exact (sw_c _ _ (So k Lk) c)|]. intros x Lx. destruct (Nat.lt_ge_cases x (base (T k) c)) as [Q|Q].
    + destruct (at_find _ _ Q) as (i & u & Eu & R). exists i, (at_us (a_us (T k) c) i), (length u), true. split; [|exact R]. apply K_all. split; [exact Lk|]. apply tput. exists u. repeat split; auto. lia.
    + pose proof (sw_z _ _ (So k Lk) c) as Z. destruct (W k c) as [(m, u)|] eqn:Ew; [|lia]. exists (length (a_us (T k) c)), (base (T k) c), m, false. split; [|lia]. apply (K_part _ _ _ _ _ _ u). split; [exact Lk|]. cbn. auto.
  - intros k c i a m u z (Lk & U) Z. cbn in U. destruct U as (Ew & _ & ->). apply sent_g in Z as (_ & ->). pose proof (sw_z _ _ (So k Lk) c) as Q. rewrite Ew in Q. lia.
  - intros k c i a m u (Lk & U). cbn in U. destruct U as (Ew & -> & ->). pose proof (Gr k M Lk (le_n _)) as Q. pose proof (front_at _ _ _ (on_us _ _ (ow_t _ _ _ _ Q) c) (le_n _)) as Qa. cbn [trim a_us] in Qa. destruct (ow_w _ _ _ _ Q c m u Ew) as [(Eu & m' & u' & Ew' & Lm & Uu)|(-> & x & Ex & Lx)].
    + right. exists m', u'. split; [|auto]. split; [apply le_n|]. cbn. split; [exact Ew'|]. split; [symmetry; exact Eu|]. exact (same_base _ _ Eu Qa).
    + left. split; [reflexivity|]. exists M, (length x). split; [apply le_n|]. apply tput. exists x. split; [exact Ex|]. pose proof (eq_trans Qa (eq_sym (us_all _))) as Qb. split; [exact (eq_sym Qb)|]. split; [reflexivity|]. pose proof (sw_z _ _ (So k Lk) c) as Z. rewrite Ew in Z. pose proof (ow_z _ _ _ _ Q c). lia.
  - intros k c i a m u i' a' m' u' (_ & U) (_ & U'). cbn in U, U'. destruct U as (Ew & -> & ->), U' as (Ew' & -> & ->). rewrite Ew in Ew'. injection Ew' as <- <-. auto.
  - intros k c i a n a' m u O U. pose proof (proj1 O) as Lk. destruct (asked_up _ M _ _ _ _ _ Lk (le_n _) (K_all _ _ _ _ _ _ O)) as (n1 & x1 & A2 & _ & Q). destruct (Q eq_refl) as (-> & _). destruct (part_last _ _ _ _ _ _ _ _ _ (K_part _ _ _ _ _ _ _ U) A2) as (_ & [(_ & _ & X & _)|(X & _)]); [discriminate X|lia].
  - intros k c z z' i a m u _ Z Z'. apply sent_g in Z as (Lk & ->), Z' as (_ & ->). exact (ow_z _ _ _ _ (Gr k M Lk (le_n _)) c).
  - intros * A B. apply aside in A, B; try exact I. exact (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ A B).
  - intros * A B. apply aside in A, B; try exact I. exact (ld_way _ _ L _ _ _ _ _ _ _ _ A B).
  - intros * A B. apply aside in A, B; try exact I. exact (ld_ways _ _ L _ _ _ _ A B).
  - intros * A. apply aside in A; try exact I. destruct (ld_read _ _ L _ _ _ _ _ _ _ A) as (t & X & Y). exists t. split; [apply aside; [exact I|exact X]|exact Y].
  - intros * A. apply aside in A; try exact I. destruct (ld_framed _ _ L _ _ _ _ _ _ _ A) as (X & t & Y & Z). split; [exact X|]. exists t. split; [apply aside; [exact I|exact Y]|exact Z].
  - intros * A B. apply aside in A, B; try exact I. exact (ld_fwd _ _ L _ _ _ _ _ A B).
  - intros * A B C. apply aside in A, B, C; try exact I. destruct (ld_from _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B C) as (k0 & X). exists k0. apply aside; [exact I|exact X].
  - intros * A B C. apply aside in A, B, C; try exact I. destruct (ld_from_way _ _ L _ _ _ _ _ _ _ _ _ _ _ A B C) as (k0 & X). exists k0. apply aside; [exact I|exact X].
  - intros * A. apply aside in A; try exact I. apply aside; [exact I|]. exact (ld_stays _ _ L _ _ _ _ _ _ _ A).
  - destruct (ld_come _ _ L) as (zf & zb & X1 & X2 & X3 & X4 & X5). exists zf, zb. split; [apply aside; [exact I|exact X1]|]. split; [apply aside; [exact I|exact X2]|]. split; [|split]; intros * A; apply aside in A; try exact I; eauto.
  - intros * A B C. apply aside in A, B, C; try exact I. exact (ld_shut _ _ L _ _ _ _ _ A B C).
  - intros k c z H. apply aside in H; [|exact I]. destruct (ld_all _ _ L _ _ _ _ H) as (z' & Z & Lz & A). exists z'. split; [apply aside; [exact I|exact Z]|]. split; [exact Lz|]. intros x Lx. destruct (A x Lx) as [(p & i & a & t & fin & X & R)|(g & X & Y & R)].
    + left. exists p, i, a, t, fin. split; [apply aside; [exact I|exact X]|exact R].
    + right. exists g. split; [exact X|]. split; [apply aside; [exact I|exact Y]|exact R].
Qed.
(** Taken, sent, made, decided: a run has one text sent at a moment, so
    nothing need be said of which one. *)
Theorem places (Pt : nat -> conn -> dir -> nat -> nat -> nat -> Prop) :
  (forall k c i a z, Pt k c ToServer i a z -> exists m b s, Ask_ G k c i a m b /\ old G k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s) ->
  forall k c i a m b y, k <= M -> Ask_ G k c i a m b -> Pt k c ToServer i a y -> y <= length (a_z (T k) c) /\ y <= a + m /\ (b = false -> length (a_z (T k) c) <= a + m) /\ forall k' n, old G k' (FPut c i a n) -> m <= n.
Proof. intros Ask k c i a m b y Lk A P. apply (four_places G M Pt table_laid_g Ask k c i a m b y (a_z (T k) c)); auto; [intros z' Z; apply sent_g in Z as (_ & ->); reflexivity|apply sent_g; auto]. Qed.
End LAID.
