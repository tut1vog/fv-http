(** * SD-2.0-VI: which request an intermediary's own number is

    An intermediary numbers what it reads from its client, and what it
    gives back it gives to a number.  The common core knows places only.
    Here is the place of each number, and that it does not change.

    - [Stand]: the request of number [i] stands at [a]: it has been taken
      there, or its header section was read there and the rest is awaited;
    - [stand_stays], [stand_one]: for good, and at one place only;
    - [stand_label]: a response given to number [i] was given to the
      request that stands there;
    - [shown_stand]: so has whatever is taken in hand. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy TRLine QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** What a server does not have before it, it does not pass over: only the
    rest of a request that it refused. *)
Definition Stops (r : rule) : Prop := forall v m z, r_pass r v m z -> v_mode v = Passing \/ z = v_in v /\ m = Halted.
Lemma stops_std d : Stops (std d).
Proof. intros v m z [(A & _)|(_ & A & B)]; auto. Qed.
Definition Taken_at (b : book) (i a : nat) : Prop := exists j n f, nth_error (bk_ent b) i = Some (Some j) /\ nth_error (bk_got b) j = Some (a, n, f).
Definition Stands_at (b : book) (i a : nat) : Prop := Taken_at b i a \/ i = len (bk_ent b) /\ a = bk_pos b /\ bk_at b = true.

Section Stand.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Hypothesis St : Stops r.
Local Abbreviation Run := (QARead.Run r cc sc).
Definition Stand (t : list xev) (b : cconn * sconn) (i a : nat) : Prop := Taken_at (book_of t) i a \/ i = len (bk_ent (book_of t)) /\ a = bk_pos (book_of t) /\ bk_at (book_of t) = true /\ (s_mode (snd b) = Halted \/ exists q, s_mode (snd b) = Bodying q).
Record Numbers (t : list xev) (b : cconn * sconn) : Prop := {
  nb_len : len (bk_ent (book_of t)) = len (s_log (snd b));
  nb_at : forall q, s_mode (snd b) = Bodying q -> bk_at (book_of t) = true;
  nb_took : forall i q, nth_error (s_log (snd b)) i = Some (Took q) -> exists a, Taken_at (book_of t) i a }.
Lemma nth_last {A} (l : list A) x : nth_error (l ++ [x]) (len l) = Some x.
Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma nth_more {A} (l l' : list A) i x : nth_error l i = Some x -> nth_error (l ++ l') i = Some x.
Proof. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
(** What was taken at a place stays taken there. *)
Lemma taken_stays t b e i a : Run t b -> (forall j x p z m d, e = XsTake j x p z m d -> p = bk_pos (book_of t)) -> Taken_at (book_of t) i a -> Taken_at (book_of (t ++ [e])) i a.
Proof.
  intros R P (j & n & f & N1 & N2). pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R)) as La. rewrite book_snoc. unfold Taken_at. destruct (book_of t) as [i0 p g en w bk]. cbn [bk_ent bk_got bk_at bk_pos] in *.
  destruct e; cbn [enter bk_ent bk_got]; try (exists j, n, f; split; [exact N1|exact N2]); try (exists j, n, f; split; [exact N1|apply nth_more; exact N2]).
  destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_ent bk_got]; try (exists j, n, f; split; apply nth_more; [exact N1|exact N2]); try (exists j, n, f; split; [apply nth_more; exact N1|exact N2]).
  destruct (La eq_refl) as (l & ->). rewrite removelast_last. destruct (Nat.lt_ge_cases j (len l)) as [L|L].
  - exists j, n, f. split; [apply nth_more; exact N1|]. rewrite nth_error_app1 in N2 |- * by exact L. exact N2.
  - assert (j = len l) as -> by (assert (j < len (l ++ [(p, 0, false)])) by (apply nth_error_Some; congruence); rewrite length_app in *; cbn in *; lia). rewrite nth_last in N2. injection N2 as <- <- <-. eexists (len l), _, _. split; [apply nth_more; exact N1|apply nth_last].
Qed.
Lemma take_place t b e b' : Run t b -> QARead.Step r cc sc b e b' -> forall j x p z m d, e = XsTake j x p z m d -> p = bk_pos (book_of t).
Proof. intros R (_ & _ & Fa) j x p z m d ->. cbn [xfacts] in Fa. destruct Fa as (_ & -> & _). symmetry. exact (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R)). Qed.
Lemma pass_still t b p z m b' : Run t b -> QARead.Step r cc sc b (XsPass p z m) b' -> s_mode (snd b) = Halted -> z = bk_pos (book_of t) /\ p = z /\ m = Halted.
Proof.
  destruct b as [k s]. intros R (O & _ & Fa) M. cbn [xfacts fst snd] in *. unfold Asks, SAsks in O. cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & _ & P) & _). rewrite (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R)). cbn [snd].
  pose proof (proj1 (in_kept _ _ _ _ _ R)) as Lk. cbn [snd] in Lk. destruct Fa as (-> & [L1 L2] & _). apply St in P as [P|[E ->]]; [cbn in P; congruence|]. cbn [view v_in] in E. apply (f_equal (@List.length _)) in E. rewrite length_skipn in E. unfold spos in *. repeat split; lia.
Qed.
Lemma numbers t b : Run t b -> Numbers t b.
Proof.
  induction 1 as [|t [k s] e b' R [L A T] S]; [constructor; [reflexivity|discriminate|intros [|i] q N; discriminate N]|]. pose proof (take_place _ _ _ _ R S) as Pl. pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R)) as La.
  assert (T' : forall i q, nth_error (s_log s) i = Some (Took q) -> exists a, Taken_at (book_of (t ++ [e])) i a) by (intros i q N; destruct (T i q N) as (a & H); exists a; exact (taken_stays _ _ _ _ _ R Pl H)).
  pose proof S as (O & -> & Fa). change (snd (xapply e (k, s))) with (sapply e s) in *. cbn [snd] in *.
  assert (Same : bk_ent (enter (book_of t) e) = bk_ent (book_of t) -> s_log (sapply e s) = s_log s -> (forall q, s_mode (sapply e s) = Bodying q -> s_mode s = Bodying q) -> bk_at (enter (book_of t) e) = bk_at (book_of t) -> Numbers (t ++ [e]) (xapply e (k, s))).
  { intros E1 E2 E3 E4. constructor; change (snd (xapply e (k, s))) with (sapply e s); rewrite ?book_snoc, ?E1, ?E2, ?E4; auto; [intros q M; exact (A q (E3 _ M))|]. rewrite <- book_snoc. exact T'. }
  unfold Asks, SAsks in O.
  destruct e; try (apply Same; destruct (book_of t); cbn; auto; fail); try (apply Same; destruct (book_of t); cbn; auto; try (destruct cl); intros; auto; discriminate).
  - (* taken *)
    cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & Nb & _) & _). constructor; change (snd (xapply ?e (k, s))) with (sapply e s); cbn [sapply s_log s_mode].
    + rewrite book_snoc, length_app, <- L. destruct (book_of t) as [i0 p g ens w bk]. cbn [enter bk_ent]. destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_ent]; now rewrite length_app.
    + intros q M. destruct (Nb _ M).
    + intros i0 q N. destruct (Nat.lt_ge_cases i0 (len (s_log s))) as [Q|Q]; [rewrite nth_error_app1 in N by exact Q; exact (T' _ _ N)|]. assert (i0 = len (s_log s)) as -> by (assert (i0 < len (s_log s ++ [en])) by (apply nth_error_Some; congruence); rewrite length_app in *; cbn in *; lia).
      rewrite nth_last in N. injection N as ->. pose proof (QABound.solid_step r cc sc So _ _ _ _ _ _ _ _ _ R S) as Lt. pose proof (Pl _ _ _ _ _ _ eq_refl) as Ea. exists a. rewrite <- L, book_snoc. unfold Taken_at. destruct (book_of t) as [i1 p g ens w bk]. cbn [bk_ent bk_got bk_at bk_pos] in *. subst p. cbn [enter]. destruct w.
      * destruct (La eq_refl) as (l & ->). rewrite removelast_last. cbn [bk_ent bk_got]. eexists (len l), _, _. split; [|apply nth_last]. rewrite nth_last. do 2 f_equal. rewrite length_app. cbn. lia.
      * rewrite (proj2 (Nat.ltb_lt _ _) Lt). cbn [bk_ent bk_got]. eexists (len g), _, _. split; apply nth_last.
  - (* a header section *)
    constructor; change (snd (xapply ?e (k, s))) with (sapply e s); cbn [sapply s_log s_mode]; [rewrite book_snoc; destruct (book_of t); exact L|intros _ _; rewrite book_snoc; destruct (book_of t); reflexivity|exact T'].
  - (* passed over *)
    cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & Nb & _) & _). constructor; change (snd (xapply ?e (k, s))) with (sapply e s); cbn [sapply s_log s_mode]; [rewrite book_snoc; destruct (book_of t); exact L|intros q M; destruct (Nb _ M)|exact T'].
Qed.
Theorem stand_step t b e b' i a : Run t b -> QARead.Step r cc sc b e b' -> Stand t b i a -> Stand (t ++ [e]) b' i a.
Proof.
  intros R S [H|(-> & -> & At & M)]; [left; exact (taken_stays _ _ _ _ _ R (take_place _ _ _ _ R S) H)|]. pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R) At) as (l & La). pose proof (take_place _ _ _ _ R S) as Pl. pose proof S as (O & -> & Fa). destruct b as [k s]. unfold Stand. rewrite book_snoc. change (snd (xapply e (k, s))) with (sapply e s) in *. cbn [snd] in *.
  assert (Same : enter (book_of t) e = book_of t \/ (exists y bk', enter (book_of t) e = Bk y (bk_pos (book_of t)) (bk_got (book_of t)) (bk_ent (book_of t)) (bk_at (book_of t)) bk') -> (s_mode (sapply e s) = s_mode s \/ s_mode (sapply e s) = Halted) ->
    Taken_at (enter (book_of t) e) (len (bk_ent (book_of t))) (bk_pos (book_of t)) \/ len (bk_ent (book_of t)) = len (bk_ent (enter (book_of t) e)) /\ bk_pos (book_of t) = bk_pos (enter (book_of t) e) /\ bk_at (enter (book_of t) e) = true /\ (s_mode (sapply e s) = Halted \/ exists q, s_mode (sapply e s) = Bodying q)).
  { intros E1 E2. right. destruct E1 as [E1|(y & bk' & E1)]; rewrite E1; cbn; (split; [reflexivity|split; [reflexivity|split; [exact At|]]]); destruct E2 as [->| ->]; auto. }
  destruct e; try (apply Same; [left; now destruct (book_of t)|now left]; fail); try (apply Same; [destruct (book_of t); cbn; eauto|cbn; try destruct cl; auto]; fail).
  - left. pose proof (Pl _ _ _ _ _ _ eq_refl) as Ea. unfold Taken_at. destruct (book_of t) as [i1 p g en1 w bk]. cbn [bk_ent bk_got bk_at bk_pos] in *. subst w g a. cbn [enter]. rewrite removelast_last. cbn [bk_ent bk_got]. eexists (len l), _, _. split; [|apply nth_last]. rewrite nth_last. do 2 f_equal. rewrite length_app. cbn. lia.
  - exfalso. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Fa). destruct M as [M|(q0 & M)]; congruence.
  - destruct M as [M|(q0 & M)]; [|exfalso; cbn [xfacts snd] in Fa; destruct Fa as (_ & _ & Fa); exact (Fa _ M)]. destruct (pass_still _ _ _ _ _ _ R S M) as (Ez & <- & ->). right. destruct (book_of t) as [i1 p g en1 w bk]. cbn [bk_ent bk_pos bk_at bk_got enter sapply s_mode] in *. subst. rewrite Nat.ltb_irrefl. auto.
Qed.
Lemma stand_one t b i a a' : Stand t b i a -> Stand t b i a' -> a = a'.
Proof.
  intros [(j & n & f & N1 & N2)|(E & -> & _)] [(j' & n' & f' & N1' & N2')|(E' & -> & _)]; [congruence| | |reflexivity]; exfalso; [rewrite E' in N1|rewrite E in N1']; [assert (len (bk_ent (book_of t)) < len (bk_ent (book_of t))) by (apply nth_error_Some; congruence)|assert (len (bk_ent (book_of t)) < len (bk_ent (book_of t))) by (apply nth_error_Some; congruence)]; lia.
Qed.
Theorem stand_stays t t' b b' i a : Run t b -> Run (t ++ t') b' -> Stand t b i a -> (forall b1, Run t b1 -> b1 = b) -> Stand (t ++ t') b' i a.
Proof.
  intros R. revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R' H U; [rewrite app_nil_r in *; now rewrite (U _ R')|]. rewrite app_assoc in *. destruct (run_last _ _ _ _ _ _ R') as (b0 & R0 & S). exact (stand_step _ _ _ _ _ _ R0 S (IH _ R0 H U)).
Qed.
Lemma run_det t b b' : Run t b -> Run t b' -> b = b'.
Proof.
  intros R. revert b'. induction R as [|t b e b1 R IH S]; intros b' R'; [inversion R' as [|t0 b0 e0 b2 _ _ E]; [reflexivity|destruct t0; discriminate E]|]. destruct (run_last _ _ _ _ _ _ R') as (b0 & R0 & S'). rewrite <- (IH _ R0) in S'. destruct S as (_ & -> & _), S' as (_ & -> & _). reflexivity.
Qed.
Theorem stand_label t b g a n : Run t b -> In g (gens t) -> nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) -> Stand t b (ri_group g) a.
Proof.
  intros R. induction R as [|t b e b' R IH S]; intros I N; [destruct I|]. pose proof (QARead.Run_step _ _ _ _ _ _ _ R S) as R'. unfold gens in I. rewrite flat_map_app in I. cbn [flat_map] in I. rewrite app_nil_r in I. apply (stand_step _ _ _ _ _ _ R S). apply in_app_or in I as [I|I].
  - apply (IH I). destruct (back_more t [e]) as (z & E). pose proof (gen_low _ _ _ So _ _ _ R I) as Lo. pose proof (gen_some _ _ _ _ _ _ R I). rewrite E, nth_error_app1 in N by lia. exact N.
  - destruct (gens_lie _ _ _ So _ _ R) as [_ Le]. destruct (gens_lie _ _ _ So _ _ R') as [T' _]. unfold gens in T'. rewrite flat_map_app, map_app in T'. apply tiles_app in T' as [_ T']. cbn [flat_map] in T'. rewrite app_nil_r in T'. pose proof (tiles_low _ _ _ T' (in_map IRsp _ _ I)) as [Lo _]. cbn [mi_at] in Lo. unfold gens in Le.
    destruct (numbers _ _ R) as [Nl Na _]. pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R)) as La. destruct b as [k s]. destruct S as (_ & _ & Fa). cbn [snd] in *. rewrite book_snoc in N. unfold Stand, Taken_at.
    assert (An : forall i gs, HFXRun.Answers s i gs -> In g gs -> bk_back (enter (book_of t) e) = bk_back (book_of t) ++ told_ (book_of t) (nth i (bk_ent (book_of t)) None) gs -> exists j n f, nth_error (bk_ent (book_of t)) (ri_group g) = Some (Some j) /\ nth_error (bk_got (book_of t)) j = Some (a, n, f)).
    { intros i gs (_ & -> & E & _) J Eb. rewrite E in J. rewrite (proj1 (insts_in _ _ _ _ _ _ J)). rewrite Eb, nth_error_app2 in N by lia. apply told_at in N. symmetry in N. destruct (nth (s_done s) (bk_ent (book_of t)) None) as [j|] eqn:Nj; [|discriminate N]. unfold rest_ in N. destruct (nth_error (bk_got (book_of t)) j) as [[[a0 n0] f]|] eqn:Ng; [|discriminate N]. injection N as -> ->.
      exists j, n, f. split; [|exact Ng]. rewrite <- Nj. apply nth_error_nth'. destruct (Nat.lt_ge_cases (s_done s) (len (bk_ent (book_of t)))) as [Q|Q]; [exact Q|]. rewrite nth_overflow in Nj by exact Q. discriminate Nj. }
    destruct e; try contradiction I; cbn [ev_gens] in I; cbn [xfacts snd] in Fa; [left; apply (An _ _ Fa I); now destruct (book_of t)|left; apply (An _ _ Fa I); now destruct (book_of t)|].
    destruct I as [<-|[]]. right. destruct Fa as (_ & G & D & _ & _ & q & M & _). rewrite Nl, G, D. split; [reflexivity|]. pose proof (Na _ M) as At. destruct (La At) as (l & Lg). split; [|split; [exact At|right; eauto]].
    assert (Eb : bk_back (enter (book_of t) (XsEarly g0 cl)) = bk_back (book_of t) ++ told_ (book_of t) (Some (len (bk_got (book_of t)) - 1)) [g0]) by (now destruct (book_of t)). rewrite Eb, nth_error_app2 in N by lia. apply told_at in N. unfold rest_ in N. rewrite Lg in N. rewrite length_app in N. cbn [List.length] in N. replace (len l + 1 - 1) with (len l) in N by lia. rewrite nth_last in N. now injection N.
Qed.
Theorem shown_stand t b i v : Run t b -> shown b i v -> (exists a, Stands_at (book_of t) i a) /\ forall a, Stands_at (book_of t) i a -> Stand t b i a.
Proof.
  intros R Sh. destruct (numbers _ _ R) as [Nl Na Nt]. destruct b as [k s]. unfold Stands_at, Stand. cbn [snd] in *. destruct v as [q|q]; cbn [shown snd] in Sh.
  - destruct Sh as (-> & M). split; [exists (bk_pos (book_of t)); right; rewrite Nl; eauto|]. intros a [H|(E & -> & At)]; [now left|right; eauto 6].
  - destruct (Nt _ _ Sh) as (a & H). split; [exists a; now left|]. intros a' [H'|(E & _)]; [now left|]. exfalso. assert (i < len (s_log s)) by (apply nth_error_Some; congruence). lia.
Qed.
End Stand.
