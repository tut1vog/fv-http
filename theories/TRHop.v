(** * SD-2.0-VI: one connection of HTTP/1.1, seen by the common core

    A line each way, a unit an octet; the client names its exchanges by
    counting, the server names none.

    - [Wire]: what the two ends have claimed, as facts of [TRCommon];
    - [Commits]: how far a server has bound itself for a response, by what
      it has written and not by what it means to write (SD2-F25).  What
      delimits itself goes on until all of it is written, and is whole
      then if it does so for the method the server answers; what ends with
      the connection for that method is whole only once the server has
      closed, and where it did (SD2-F29);
    - [Ends_]: where they speak of the same response, they agree where it
      begins and whether it is the final one, and the client ends it where
      that is so;
    - [hop_is]: the core of these facts is the request boundary, the
      response's request, [Ends_], and agreement on leaving HTTP;
    - [hop_stays]: what is wrong stays wrong. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TREnd TRLevel TRSync QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** What the two ends say *)
(** The responses a server gives, each with whether it is the last of its
    exchange and whether the connection leaves HTTP with it. *)
Fixpoint marks (sw : bool) (gs : list HFXRun.rinst) : list (HFXRun.rinst * bool * bool) := match gs with [] => [] | [g] => [(g, true, sw)] | g :: gs => (g, false, false) :: marks sw gs end.
Definition ev_gives (e : xev) : list (HFXRun.rinst * bool * bool) := match e with
  | XsAnswer _ gs _ => marks false gs | XsSwitch _ gs => marks true gs | XsEarly g _ => [(g, negb (interim (rsp_status (ri_rsp g))), false)] | _ => [] end.
Definition gives_ (t : list xev) := flat_map ev_gives t.
Definition switched (m : cmode) : bool := match m with MSwitched => true | _ => false end.
Definition ev_files (e : xev) : list (nat * nat * nat * bool * bool) := match e with XcRead i _ a z f m | XcSkip i _ a z f m => [(i, a, z, f, switched m)] | _ => [] end.
Definition files_ (t : list xev) := flat_map ev_files t.
Definition stop (g : HFXRun.rinst) : nat := ri_at g + len (ri_text g).
(** The text says itself where it ends, for some method of a request. *)
Definition Framed (g : HFXRun.rinst) : Prop := exists m k, RspOctets rstrict m (ri_text g) (ri_rsp g) k.
Definition wrote_ (t : list xev) : nat := len (outs ToClient t).
(** As much of it as is written. *)
Definition put_of (t : list xev) (g : HFXRun.rinst) : bytes := firstn (wrote_ t - ri_at g) (ri_text g).
Inductive Commits (t : list xev) (g : HFXRun.rinst) : nat -> ext -> Prop :=
| C_sent : ri_at g < wrote_ t -> Commits t g (Nat.min (stop g) (wrote_ t)) Part          (* this much is of it *)
| C_more : Framed g -> ri_at g < wrote_ t < stop g -> Commits t g (S (wrote_ t)) Part    (* and more is *)
| C_done m k : Settled t g m -> RspOctets rstrict m (ri_text g) (ri_rsp g) k -> stop g <= wrote_ t -> Commits t g (stop g) Whole
| C_shut m r : Settled t g m -> ByClose rstrict m (put_of t g) r -> ri_at g < wrote_ t -> In XsShut t -> Commits t g (Nat.min (stop g) (wrote_ t)) Whole.
Definition over_ (x : nat) : nat := Nat.max 1 x.
Inductive Wire (t : list xev) : @fact nat bool -> Prop :=
| W_req i y : nth_error (begun t) i = Some y -> Wire t (Says (Claim_ (Some i) true (qi_at y) (qi_at y + len (qi_text y)) Whole true))
| W_got t1 t2 a n f : t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> Wire t (Says (Claim_ None true a (a + over_ n) (if f then Whole else Part) true))
| W_give t1 t2 g l s z e : t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Commits t1 g z e -> Wire t (Says (Claim_ None false (ri_at g) z e l))
| W_file i a z f s : In (i, a, z, f, s) (files_ t) -> Wire t (Says (Claim_ (Some i) false a z Whole f))
| W_for g l s a n : In (g, l, s) (gives_ t) -> nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) -> Wire t (Answers (false, ri_at g) (true, a))
| W_none g l s : In (g, l, s) (gives_ t) -> nth_error (bk_back (book_of t)) (ri_at g) = Some None -> Wire t (Stray (false, ri_at g))
| W_out_s g s : In (g, true, s) (gives_ t) -> Wire t (Exits (false, ri_at g) s)
| W_out_c i a z s : In (i, a, z, true, s) (files_ t) -> a < z -> Wire t (Exits (false, a) s).
(** The client begins a response where the server put it, and has it for a
    final one if it is; it ends it at its own end, or, where that is the end
    of the connection, not before all that was written. *)
Definition Ends_ (t : list xev) : Prop := forall g l s i a z f s', In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z ->
  ri_at g = a /\ l = f /\ (Framed g -> stop g = z) /\ Nat.min (stop g) (wrote_ t) <= z.
Definition Out_ (t : list xev) : Prop := forall g s i z s', In (g, true, s) (gives_ t) -> In (i, ri_at g, z, true, s') (files_ t) -> ri_at g < z -> s = s'.

Lemma marks_in sw gs : map (fun x => fst (fst x)) (marks sw gs) = gs.
Proof. induction gs as [|g [|h gs] IH]; [reflexivity|reflexivity|]. change (marks sw (g :: h :: gs)) with ((g, false, false) :: marks sw (h :: gs)). cbn [map fst]. now rewrite IH. Qed.
Lemma gives_gens t : map (fun x => fst (fst x)) (gives_ t) = gens t.
Proof. unfold gives_, gens. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. f_equal. destruct e; try reflexivity; apply marks_in. Qed.
Lemma gives_in t g l s : In (g, l, s) (gives_ t) -> In g (gens t).
Proof. intros I. rewrite <- gives_gens. exact (in_map (fun x => fst (fst x)) _ _ I). Qed.
Lemma files_took t : map (fun x => let '(i, a, z, _, _) := x in (i, a, z)) (files_ t) = took_in t.
Proof. unfold files_, took_in. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. f_equal. now destruct e. Qed.
Lemma file_took t i a z f s : In (i, a, z, f, s) (files_ t) -> In (i, a, z) (took_in t).
Proof. intros I. rewrite <- files_took. exact (in_map (fun x => let '(i, a, z, _, _) := x in (i, a, z)) _ _ I). Qed.
Lemma took_file t i a z : In (i, a, z) (took_in t) -> exists f s, In (i, a, z, f, s) (files_ t).
Proof. rewrite <- files_took, in_map_iff. intros ([[[[i' a'] z'] f] s] & [= -> -> ->] & I). eauto. Qed.
Lemma wire_answers t m q : Wire t (Answers m q) -> exists g l s a n, In (g, l, s) (gives_ t) /\ nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ m = (false, ri_at g) /\ q = (true, a).
Proof. intros W. inversion W; subst. eauto 10. Qed.
Lemma wire_stray t m : Wire t (Stray m) -> exists g l s, In (g, l, s) (gives_ t) /\ nth_error (bk_back (book_of t)) (ri_at g) = Some None /\ m = (false, ri_at g).
Proof. intros W. inversion W; subst. eauto 7. Qed.
Lemma wire_exits t m s : Wire t (Exits m s) -> (exists g, In (g, true, s) (gives_ t) /\ m = (false, ri_at g)) \/ exists i a z, In (i, a, z, true, s) (files_ t) /\ a < z /\ m = (false, a).
Proof. intros W. inversion W; subst; [left; eauto|right; eauto 7]. Qed.
Lemma wire_more t t' f : Wire t f -> Wire (t ++ t') f.
Proof.
  assert (G : forall x, In x (gives_ t) -> In x (gives_ (t ++ t'))) by (intros x I; unfold gives_; rewrite flat_map_app; apply in_or_app; now left).
  assert (H : forall x, In x (files_ t) -> In x (files_ (t ++ t'))) by (intros x I; unfold files_; rewrite flat_map_app; apply in_or_app; now left).
  assert (K : forall p o, nth_error (bk_back (book_of t)) p = Some o -> nth_error (bk_back (book_of (t ++ t'))) p = Some o).
  { intros p o N. destruct (back_more t t') as (z & ->). rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. }
  destruct 1 as [i y N|t1 t2 a n f -> I|t1 t2 g l s z e -> I C|i a z f s I|g l s a n I N|g l s I N|g s I|i a z s I L]; [|eapply W_got; [symmetry; apply app_assoc|exact I]|eapply W_give; [symmetry; apply app_assoc|exact I|exact C]|..]; try (econstructor; eauto; fail).
  constructor. rewrite begun_app. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.

Section Wire.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation Run := (QARead.Run r cc sc).

(** ** What a run gives *)
Lemma gens_lie t b : Run t b -> Tiles 0 (map IRsp (gens t)) /\ len (texts (map IRsp (gens t))) = len (bk_back (book_of t)).
Proof.
  intros R. destruct (mades_lie _ _ _ ToClient _ _ R) as [T Tx]. assert (E : mades ToClient t = map IRsp (gens t)) by (unfold mades, gens; clear; induction t as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite E in *. split; [exact T|].
  rewrite Tx, length_app, <- (state_outs _ _ _ ToClient _ _ R), (sd_len _ _ (sound _ _ _ (so_head _ So) _ _ R)). reflexivity.
Qed.
Lemma gen_some t b g : Run t b -> In g (gens t) -> ri_at g < stop g.
Proof. intros R I. pose proof (gens_text _ _ _ _ _ _ R I) as N. unfold stop. destruct (ri_text g); [now destruct N|cbn; lia]. Qed.
Lemma gen_same t b g g' p : Run t b -> In g (gens t) -> In g' (gens t) -> ri_at g <= p < stop g -> ri_at g' <= p < stop g' -> g = g'.
Proof. intros R I I' L L'. destruct (gens_lie _ _ R) as [T _]. assert (E : IRsp g = IRsp g') by (apply (tile_one _ _ _ _ p T); [now apply in_map|now apply in_map|exact L|exact L']). now injection E. Qed.
Lemma gen_at t b p : Run t b -> p < len (bk_back (book_of t)) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g <= p < stop g.
Proof.
  intros R L. destruct (gens_lie _ _ R) as [T E]. destruct (tile_at _ _ p T) as (m & I & O & _); [lia|]. apply in_map_iff in I as (g & <- & I). rewrite <- gives_gens in I. apply in_map_iff in I as ([[g' l] s] & <- & I). exists g', l, s. split; [exact I|exact O].
Qed.
Lemma gen_low t b g : Run t b -> In g (gens t) -> stop g <= len (bk_back (book_of t)).
Proof. intros R I. destruct (gens_lie _ _ R) as [T E]. destruct (tiles_low _ _ _ T (in_map IRsp _ _ I)) as [_ L]. rewrite E in L. exact L. Qed.
(** The same place, the same response with the same marks. *)
Lemma tiles_once {A} (f : A -> HFXRun.rinst) l a : Tiles a (map IRsp (map f l)) -> (forall x, In x l -> ri_text (f x) <> []) -> forall x y, In x l -> In y l -> ri_at (f x) = ri_at (f y) -> x = y.
Proof.
  revert a. induction l as [|h l IH]; intros a T F x y Ix Iy E; [destruct Ix|]. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (f h))) with (ri_at (f h) + len (ri_text (f h))) in T2.
  assert (N : forall z, In z l -> ri_at (f h) < ri_at (f z)).
  { intros z I. destruct (tiles_low _ _ _ T2 (in_map IRsp _ _ (in_map f _ _ I))) as [L _]. cbn [mi_at] in L. pose proof (F h (or_introl eq_refl)) as Fh. destruct (ri_text (f h)); [now destruct Fh|cbn in L; lia]. }
  destruct Ix as [->|Ix], Iy as [->|Iy]; [reflexivity|specialize (N _ Iy); lia|specialize (N _ Ix); lia|]. apply (IH _ T2 (fun z I => F z (or_intror I))); auto.
Qed.
Lemma give_same t b x y : Run t b -> In x (gives_ t) -> In y (gives_ t) -> ri_at (fst (fst x)) = ri_at (fst (fst y)) -> x = y.
Proof.
  intros R. destruct (gens_lie _ _ R) as [T _]. rewrite <- gives_gens in T. apply (tiles_once (fun x => fst (fst x)) _ _ T). intros [[g l] s] I. exact (gens_text _ _ _ _ _ _ R (gives_in _ _ _ _ I)).
Qed.
(** The label is the same all over a response, and is of a request that
    was come upon. *)
Lemma told_at b o gs p x : nth_error (told_ b o gs) p = Some x -> x = rest_ b o.
Proof. intros N. apply nth_error_In in N. unfold told_ in N. apply in_flat_map in N as (g & _ & I). exact (repeat_spec _ _ _ I). Qed.
Lemma rest_in b o a n : rest_ b o = Some (a, n) -> exists f, In (a, n, f) (bk_got b).
Proof. destruct o as [j|]; [|discriminate]. cbn. destruct (nth_error (bk_got b) j) as [[[a' n'] f]|] eqn:E; [|discriminate]. intros [= -> ->]. exists f. exact (nth_error_In _ _ E). Qed.
Lemma back_from t p a n : nth_error (bk_back (book_of t)) p = Some (Some (a, n)) -> exists t1 t2 f, t = t1 ++ t2 /\ In (a, n, f) (bk_got (book_of t1)).
Proof.
  induction t as [|e t IH] using rev_ind; [destruct p; discriminate|]. intros N. destruct (Nat.lt_ge_cases p (len (bk_back (book_of t)))) as [L|L].
  - destruct (back_more t [e]) as (z & E). rewrite E, nth_error_app1 in N by exact L. destruct (IH N) as (t1 & t2 & f & -> & I). exists t1, (t2 ++ [e]), f. split; [now rewrite app_assoc|exact I].
  - assert (G : exists o gs, nth_error (told_ (book_of t) o gs) (p - len (bk_back (book_of t))) = Some (Some (a, n))).
    { rewrite book_snoc in N. destruct (book_of t) as [i q g en w bk]. cbn [bk_back] in *. destruct e; cbn [enter bk_back] in N; try (rewrite (proj2 (nth_error_None _ _) L) in N; discriminate N); try (rewrite nth_error_app2 in N by exact L; eauto; fail).
      destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_back] in N; rewrite (proj2 (nth_error_None _ _) L) in N; discriminate N. }
    destruct G as (o & gs & G). apply told_at in G. symmetry in G. destruct (rest_in _ _ _ _ G) as (f & I). exists t, [e], f. auto.
Qed.
Lemma one_label t b g p : Run t b -> In g (gens t) -> ri_at g <= p < stop g -> nth_error (bk_back (book_of t)) p = nth_error (bk_back (book_of t)) (ri_at g).
Proof.
  intros R. revert g p. induction R as [|t b e b' R IH S]; intros g p I Lp; [destruct I|]. pose proof (QARead.Run_step _ _ _ _ _ _ _ R S) as R'. unfold gens in I. rewrite flat_map_app in I. cbn [flat_map] in I. rewrite app_nil_r in I. apply in_app_or in I as [I|I].
  - pose proof (gen_low _ _ _ R I) as Lo. destruct (back_more t [e]) as (z & ->). rewrite !nth_error_app1 by lia. exact (IH _ _ I Lp).
  - pose proof (gen_low _ _ _ R' ltac:(unfold gens; rewrite flat_map_app; apply in_or_app; right; cbn; rewrite app_nil_r; exact I)) as Hi. destruct (gens_lie _ _ R) as [_ Le]. destruct (gens_lie _ _ R') as [T' _].
    assert (Lo : len (bk_back (book_of t)) <= ri_at g).
    { unfold gens in T'. rewrite flat_map_app, map_app in T'. apply tiles_app in T' as [_ T']. cbn [flat_map] in T'. rewrite app_nil_r in T'. pose proof (tiles_low _ _ _ T' (in_map IRsp _ _ I)) as [L _]. cbn [mi_at] in L. unfold gens in Le. lia. }
    assert (G : exists o gs, bk_back (book_of (t ++ [e])) = bk_back (book_of t) ++ told_ (book_of t) o gs).
    { rewrite book_snoc. destruct (book_of t) as [i q g0 en w bk]. destruct e; try destruct I; cbn [enter bk_back]; eauto. }
    destruct G as (o & gs & G). rewrite G in *. rewrite length_app in Hi. rewrite !nth_error_app2 by lia.
    destruct (nth_error (told_ (book_of t) o gs) (p - _)) as [x|] eqn:E1; [|apply nth_error_None in E1; lia]. destruct (nth_error (told_ (book_of t) o gs) (ri_at g - _)) as [y|] eqn:E2; [|apply nth_error_None in E2; lia]. now rewrite (told_at _ _ _ _ _ E1), (told_at _ _ _ _ _ E2).
Qed.
(** What the client files comes in order, and for each request ends with
    its final response. *)
Definition Filed (t : list xev) (k : cconn) : Prop := len (c_wait k) <= len (c_sent k) /\ (forall i a z f s, In (i, a, z, f, s) (files_ t) -> a <= z <= kpos k /\ i <= c_owner k /\ (f = true -> i < c_owner k)) /\
  forall x y, In x (files_ t) -> In y (files_ t) -> x = y \/ (let '(i, a, z, f, _) := x in let '(i', a', z', f', _) := y in (z <= a' /\ i <= i' /\ (f = true -> i < i')) \/ (z' <= a /\ i' <= i /\ (f' = true -> i' < i))).
Lemma filed t b : Run t b -> Filed t (fst b).
Proof.
  induction 1 as [|t [k s] e b' R (I1 & I2 & I3) S]; [split; [apply Nat.le_refl|split; [intros ? ? ? ? ? []|intros ? ? []]]|]. pose proof (proj2 (in_kept _ _ _ _ _ R)) as Lk. destruct S as (_ & -> & Fa). cbn [fst snd] in *.
  assert (Q : files_ (t ++ [e]) = files_ t ++ ev_files e) by (unfold files_; rewrite flat_map_app; cbn; now rewrite app_nil_r). unfold Filed. rewrite Q. change (fst (xapply e (k, s))) with (kapply e k).
  assert (Mo : kpos k <= kpos (kapply e k) /\ c_owner k <= c_owner (kapply e k) /\ len (c_wait (kapply e k)) <= len (c_sent (kapply e k))).
  { unfold kpos, c_owner in *. destruct e; cbn [kapply with_mode c_all c_in c_sent c_wait] in *; rewrite ?length_app, ?length_skipn; cbn [List.length]; try lia; destruct fin; try lia; destruct (c_wait k); cbn [tl List.length] in *; lia. }
  assert (Nw : forall x, In x (ev_files e) -> ev_files e = [x] /\ let '(i, a, z, f, _) := x in a = kpos k /\ i = c_owner k /\ a <= z <= kpos (kapply e k) /\ (f = true -> i < c_owner (kapply e k))).
  { intros x I. destruct e; try contradiction I; destruct I as [<-|[]]; (split; [reflexivity|]); cbn [xfacts fst] in Fa; destruct Fa as (-> & -> & Lz & q & os & W & _); (split; [reflexivity|split; [reflexivity|]]); unfold kpos, c_owner in *; cbn [kapply c_all c_in c_sent c_wait]; rewrite ?length_skipn, W in *; cbn [tl List.length] in *; (split; [lia|intros ->; lia]). }
  split; [apply Mo|]. split.
  - intros i a z f s0 I. apply in_app_or in I as [I|I]; [destruct (I2 _ _ _ _ _ I) as (A & B & C); split; [lia|]; split; [lia|]; intros F; specialize (C F); lia|]. destruct (Nw _ I) as (_ & -> & -> & L & F). split; [lia|]. split; [lia|exact F].
  - intros x y Ix Iy. apply in_app_or in Ix as [Ix|Ix]; apply in_app_or in Iy as [Iy|Iy]; [exact (I3 _ _ Ix Iy)|right|right|left].
    + destruct x as [[[[i a] z] f] s1], y as [[[[i' a'] z'] f'] s2]. destruct (Nw _ Iy) as (_ & -> & -> & _). destruct (I2 _ _ _ _ _ Ix) as (A & B & C). left. repeat split; auto; lia.
    + destruct x as [[[[i a] z] f] s1], y as [[[[i' a'] z'] f'] s2]. destruct (Nw _ Ix) as (_ & -> & -> & _). destruct (I2 _ _ _ _ _ Iy) as (A & B & C). right. repeat split; auto; lia.
    + destruct (Nw _ Ix) as (E & _). rewrite E in Iy. destruct Iy as [<-|[]]. reflexivity.
Qed.
Lemma got_some t b a n : Run t b -> In (a, n, true) (bk_got (book_of t)) -> 0 < n.
Proof.
  intros R. enough (H : forall a n, In (a, n, true) (bk_got (book_of t)) -> 0 < n) by apply H. clear a n. induction R as [|t b e b' R IH S]; intros a n I; [destruct I|]. rewrite book_snoc in I. pose proof (QABound.solid_step r cc sc So) as Ss. pose proof (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R)) as Ps.
  destruct (book_of t) as [i p g en w bk] eqn:Eb. cbn [bk_got bk_pos] in *. destruct e; try exact (IH _ _ I); cbn [enter] in I.
  - destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_got] in I; try (apply in_app_or in I as [I|[[= <- <- T]|[]]]); try exact (IH _ _ I); try exact (IH _ _ (removelast_in _ _ I)).
    all: destruct en0 as [q|?|?]; try discriminate T; pose proof (Ss _ _ _ _ _ _ _ _ _ R S) as L; destruct S as (_ & _ & Fa); cbn [xfacts] in Fa; destruct Fa as (_ & -> & _); lia.
  - cbn [bk_got] in I. apply in_app_or in I as [I|[E|[]]]; [exact (IH _ _ I)|discriminate E].
Qed.
Lemma req_over t b p : Run t b -> p < bk_in (book_of t) -> exists i, Of_req t p i.
Proof.
  intros R L. pose proof (in_sent _ _ _ (so_head _ So) _ _ R) as Le. pose proof (proj2 (begun_place _ _ _ _ _ R)) as Pl. revert Pl L Le. unfold Of_req. generalize (begun t), (bk_in (book_of t)). intros l m Pl L Le.
  assert (Lt : p < list_sum (map (fun y => len (qi_text y)) l)) by lia. clear Le L m. induction l as [|y l IH] using rev_ind; [cbn in Lt; lia|]. rewrite map_app, list_sum_app in Lt. cbn in Lt. destruct (Nat.lt_ge_cases p (list_sum (map (fun y => len (qi_text y)) l))) as [Q|Q].
  - destruct IH as (i & z & N & Z); [|exact Q|exists i, z; split; [rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact N|exact Z]].
    intros i z N. destruct (Pl i z) as (A & B & C); [rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact N|]. repeat split; auto. rewrite B, firstn_app. replace (i - len l) with 0 by (assert (i < len l) by (apply nth_error_Some; congruence); lia). cbn [firstn]. now rewrite app_nil_r.
  - exists (len l), y. assert (N : nth_error (l ++ [y]) (len l) = Some y) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). split; [exact N|]. destruct (Pl _ _ N) as (_ & A & _). rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r in A. lia.
Qed.

(** ** What a server is bound to *)
Lemma wrote_more t t' : wrote_ t <= wrote_ (t ++ t').
Proof. unfold wrote_, outs. rewrite flat_map_app, length_app. lia. Qed.
Lemma shut_still t t' b : Run (t ++ t') b -> In XsShut t -> wrote_ (t ++ t') = wrote_ t.
Proof.
  intros R I. assert (Sh : forall t b, Run t b -> In XsShut t -> s_write (snd b) = WShut \/ s_write (snd b) = WGone).
  { clear. induction 1 as [|t [k s] e b' R IH S]; [intros []|]. intros I. apply in_app_or in I as [I|[->|[]]]; [|destruct S as (_ & -> & _); now left]. specialize (IH I). destruct S as (O & -> & _). unfold Asks, SAsks in O. cbn [fst snd] in *. change (snd (xapply e (k, s))) with (sapply e s).
    destruct e; cbn [server_ev asks SOccurs sapply s_write] in *; auto; destruct O as (O & _); try (destruct O as (O & _); destruct IH; congruence); destruct O as (_ & [O|[O|O]]); destruct IH; congruence. }
  revert b R. induction t' as [|e t' IH] using rev_ind; intros b R; [now rewrite app_nil_r|]. rewrite app_assoc in *. destruct (run_last _ _ _ _ _ _ R) as ([k s] & R0 & S). rewrite <- (IH _ R0). specialize (Sh _ _ R0 (in_or_app _ _ _ (or_introl I))). cbn [snd] in Sh.
  unfold wrote_, outs. rewrite flat_map_app, length_app. cbn [flat_map]. rewrite app_nil_r. destruct e; cbn [put List.length]; try lia. exfalso. destruct S as (O & _). unfold Asks, SAsks in O. cbn [fst snd server_ev asks SOccurs] in O. destruct O as ((_ & [O|[O|O]]) & _); destruct Sh; congruence.
Qed.
Lemma commit_low t g z e : ri_at g < stop g -> Commits t g z e -> ri_at g < z <= stop g /\ e <> Broken.
Proof. intros L C. destruct C; (split; [lia|discriminate]). Qed.
Lemma file_out t b i a z f s : Run t b -> In (i, a, z, f, s) (files_ t) -> z <= wrote_ t.
Proof.
  intros R I. destruct (filed _ _ R) as (_ & Fk & _). destruct (Fk _ _ _ _ _ I) as (L & _). destruct (both_begin _ _ _ _ _ R) as (_ & (x & E)). unfold wrote_. rewrite <- (state_outs _ _ _ ToClient _ _ R). cbn [s_side]. apply (f_equal (@List.length _)) in E. rewrite length_app in E. unfold kpos in L. lia.
Qed.
(** What has been said of one response, at two times. *)
Lemma commits_agree t b t1 t2 u1 u2 g z e z' e' : Run t b -> In g (gens t) -> t = t1 ++ t2 -> t = u1 ++ u2 -> Commits t1 g z e -> Commits u1 g z' e' -> e = Whole -> z' <= z /\ e' <> Broken.
Proof.
  intros R Ig E1 E2 C D ->. pose proof (gen_some _ _ _ R Ig) as L. destruct (commit_low _ _ _ _ L D) as [Lz Ne]. split; [|exact Ne]. pose proof (wrote_more u1 u2) as Mo. rewrite <- E2 in Mo. inversion C as [|? ? |m k M F Le|m r0 M By Lt Sh]; subst z; try discriminate; [lia|].
  assert (W : wrote_ t = wrote_ t1) by (rewrite E1 in R |- *; exact (shut_still _ _ _ R Sh)). destruct D as [?|(m' & k' & Fr) Lw|? ? _ _ ?|? ? _ _ ? _]; try lia.
  destruct (Nat.le_gt_cases (S (wrote_ u1)) (Nat.min (stop g) (wrote_ t1))) as [Q|Q]; [exact Q|exfalso]. rewrite <- (firstn_skipn (wrote_ t1 - ri_at g) (ri_text g)) in Fr. destruct (close_whole _ _ _ _ _ _ _ By Fr) as [_ Z]. apply (f_equal (@List.length _)) in Z. rewrite length_skipn in Z. unfold stop in *. cbn in Z. lia.
Qed.
(** Nor does it end one beyond what the server meant it to have. *)
Lemma end_in t b g l s i a z f s' : Run t b -> Ends_ t -> In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> z <= stop g.
Proof.
  intros R En I J M. destruct (En _ _ _ _ _ _ _ _ I J M) as (Ea & _). destruct (Nat.le_gt_cases z (stop g)) as [Q|Q]; [exact Q|exfalso].
  pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R) _ _ _ (file_took _ _ _ _ _ _ J)) as Z. destruct (gen_at _ _ (stop g) R ltac:(lia)) as (g' & l' & s0 & I' & Lg). destruct (En _ _ _ _ _ _ _ _ I' J ltac:(lia)) as (Ea' & _).
  assert (X : (g', l', s0) = (g, l, s)) by (apply (give_same _ _ _ _ R I' I); cbn; congruence). injection X as -> _ _. lia.
Qed.
(** At the end of the execution, all this comes to two things. *)
Lemma ends_commit t b g l s i a z f s' : Run t b -> Ends_ t -> In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> forall t1 t2 z0 e, t = t1 ++ t2 -> Commits t1 g z0 e -> Nat.max (ri_at g) a < Nat.min z0 z -> ri_at g = a /\ l = f /\ z0 <= z /\ (e = Whole -> z <= z0).
Proof.
  intros R En I J t1 t2 z0 e E C M. pose proof (gen_some _ _ _ R (gives_in _ _ _ _ I)) as L. destruct (commit_low _ _ _ _ L C) as [Lz _]. destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (Ea & El & Fr & Lo). pose proof (wrote_more t1 t2) as Mo. rewrite <- E in Mo. split; [exact Ea|]. split; [exact El|].
  destruct C as [Lt|F Lt|m k Mt F Le|m r0 Mt By Lt Sh]; [split; [lia|discriminate]|specialize (Fr F); split; [lia|discriminate]|specialize (Fr (ex_intro _ m (ex_intro _ k F))); split; lia|].
  assert (W : wrote_ t = wrote_ t1) by (rewrite E in R |- *; exact (shut_still _ _ _ R Sh)). split; [lia|intros _]. pose proof (file_out _ _ _ _ _ _ _ R J) as Lw. pose proof (end_in _ _ _ _ _ _ _ _ _ _ R En I J ltac:(lia)). lia.
Qed.

(** ** The core on one connection *)
Local Ltac both := split; [intros ? ? [= <-] [= <-]; auto|].
Lemma agree_sym (c d : @claim nat bool) : Agree c d -> Agree d c.
Proof. intros (A & B & C & D & E). split; [intros x y Hx Hy; symmetry; exact (A _ _ Hy Hx)|]. auto. Qed.
Lemma meet_sym (c d : @claim nat bool) : Meet c d -> Meet d c.
Proof. intros (A & B). split; [auto|lia]. Qed.
(** Under the boundary condition whatever is said of a place on the way up
    is said of the request there. *)
Definition Of_begun (t : list xev) (c : @claim nat bool) : Prop := exists i y, nth_error (begun t) i = Some y /\ c_from c = qi_at y /\ c_to c <= qi_at y + len (qi_text y) /\ c_last c = true /\ (forall x, c_who c = Some x -> x = i) /\ (c_ext c = Whole -> c_to c = qi_at y + len (qi_text y)) /\ c_ext c <> Broken.
Lemma up_claims t b c : Run t b -> BoundaryB t -> Wire t (Says c) -> c_line c = true -> Of_begun t c.
Proof.
  intros R B W L. inversion W as [i y N|t1 t2 a n f E I|? ? g l s ? ? ? I ?|i a z f s I| | | |]; subst c; try discriminate L.
  - exists i, y. cbn. repeat split; auto; [intros x [= <-]; reflexivity|discriminate].
  - rewrite E in R. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). pose proof (boundary_back _ _ _ (so_head _ So) _ _ _ R ltac:(now rewrite <- E)) as B1. destruct (B1 _ _ _ I) as (y & Y & At & Le & Al). apply In_nth_error in Y as (i & Y). destruct (proj2 (begun_place _ _ _ _ _ R1) _ _ Y) as (_ & _ & Ps).
    exists i, y. split; [rewrite E, begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y|]. cbn [c_from c_to c_last c_who c_ext]. unfold over_. subst a. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [discriminate|]. split; [|destruct f; discriminate]. destruct f; [|discriminate]. intros _. rewrite (Al eq_refl). lia.
Qed.
Lemma begun_agree t b c d : Run t b -> Of_begun t c -> Of_begun t d -> Meet c d -> Agree c d.
Proof.
  intros R (i & y & Y & C1 & C2 & C3 & C4 & C5 & C6) (j & y' & Y' & D1 & D2 & D3 & D4 & D5 & D6) (_ & M).
  assert (i = j) as <-. { apply (of_one _ _ _ _ _ (Nat.max (c_from c) (c_from d)) _ _ R); [exists y|exists y']; (split; [assumption|lia]). }
  rewrite Y in Y'. injection Y' as <-. split; [intros x z Hx Hz; rewrite (C4 _ Hx), (D4 _ Hz); reflexivity|]. split; [congruence|]. split; [congruence|]. split; intros W; [rewrite (C5 W)|rewrite (D5 W)]; auto.
Qed.
Lemma of_req_one t b q i y : Run t b -> nth_error (begun t) i = Some y -> forall j, Of_req t q j -> qi_at y <= q < qi_at y + len (qi_text y) -> j = i.
Proof. intros R Y j O L. apply (of_one _ _ _ _ _ q _ _ R O). exists y. auto. Qed.
Theorem hop_core t b : Run t b -> BoundaryB t -> HopB t -> Ends_ t -> Out_ t -> Core (Wire t).
Proof.
  intros R B H En Ou. destruct (filed _ _ R) as (_ & Fk & Fo). constructor.
  - assert (GF : forall t1 t2 g l s z0 e i a z f s', t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Commits t1 g z0 e -> In (i, a, z, f, s') (files_ t) -> Meet (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Agree (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f)).
    { intros t1 t2 g l s z0 e i a z f s' E I C J (_ & M). cbn in M. assert (I0 : In (g, l, s) (gives_ t)) by (rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). destruct (ends_commit _ _ _ _ _ _ _ _ _ _ R En I0 J _ _ _ _ E C M) as (E1 & E2 & E3 & E4). pose proof (proj2 (commit_low _ _ _ _ (gen_some _ _ _ R (gives_in _ _ _ _ I0)) C)) as Ne.
      split; [discriminate|]. split; [exact E1|]. split; [exact E2|]. split; intros W; cbn in *; (split; [auto|auto; discriminate]). }
    intros c d Pc Pd M. destruct (c_line c) eqn:L.
    + apply (begun_agree _ _ _ _ R); [exact (up_claims _ _ _ R B Pc L)| |exact M]. apply (up_claims _ _ _ R B Pd). destruct M as [E _]. congruence.
    + inversion Pc as [| |t1 t2 g l s z0 e Et I Cm|i a z f s I| | | |]; subst c; try discriminate L; inversion Pd as [| |u1 u2 g' l' s' z1 e' Eu I' Cm'|i' a' z' f' s' I'| | | |]; subst d; try (destruct M as [E _]; discriminate E).
      * assert (J : In (g, l, s) (gives_ t)) by (rewrite Et; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). assert (J' : In (g', l', s') (gives_ t)) by (rewrite Eu; unfold gives_; rewrite flat_map_app; apply in_or_app; now left).
        destruct M as [_ M]. cbn in M. pose proof (commit_low _ _ _ _ (gen_some _ _ _ R (gives_in _ _ _ _ J)) Cm) as [Lc _]. pose proof (commit_low _ _ _ _ (gen_some _ _ _ R (gives_in _ _ _ _ J')) Cm') as [Lc' _].
        assert (g = g') as <- by (apply (gen_same _ _ _ _ (Nat.max (ri_at g) (ri_at g')) R (gives_in _ _ _ _ J) (gives_in _ _ _ _ J')); lia). assert (E : (g, l, s) = (g, l', s')) by (exact (give_same _ _ _ _ R J J' eq_refl)). injection E as <- <-. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        split; intros W; cbn in *; [exact (commits_agree _ _ _ _ _ _ _ _ _ _ _ R (gives_in _ _ _ _ J) Et Eu Cm Cm' W)|exact (commits_agree _ _ _ _ _ _ _ _ _ _ _ R (gives_in _ _ _ _ J) Eu Et Cm' Cm W)].
      * exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Et I Cm I' M).
      * apply agree_sym. exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Eu I' Cm' I (meet_sym _ _ M)).
      * destruct M as [_ M]. cbn in M. destruct (Fo _ _ I I') as [E|E]; [injection E as <- <- <- <- <-|destruct (Fk _ _ _ _ _ I), (Fk _ _ _ _ _ I'); lia]. split; [cbn; congruence|]. repeat split; cbn; auto; discriminate.
  - intros m q c d x y A Pc Pd Ec Ed Sc Sd Wc Wd. destruct (wire_answers _ _ _ A) as (g & l & s & a & n & I & N & Em & Eq). rewrite Em in Ec. rewrite Eq in Ed. clear Em Eq A. inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s' I'| | | |]; subst c; unfold c_at in *; cbn [c_line c_from c_who] in *; try discriminate Ec; try discriminate Wc. cbn in *. injection Ec as ->. injection Wc as ->.
    destruct (H _ _ _ (ri_at g) (file_took _ _ _ _ _ _ I')) as (a0 & n0 & N0 & Al); [unfold Some_unit in Sc; cbn in Sc; lia|]. rewrite N in N0. injection N0 as <- <-. specialize (Al a ltac:(lia)).
    inversion Pd as [i y' Y| | | | | | |]; subst d; unfold c_at in *; cbn [c_line c_from c_who] in *; try discriminate Ed; try discriminate Wd. cbn in *. injection Ed as <-. injection Wd as ->. apply (of_req_one _ _ _ _ _ R Y _ Al). unfold Some_unit in Sd. cbn in Sd. lia.
  - intros m q r0 q' _ Re. inversion Re.
  - intros m c St Pc Ec Sc. destruct (wire_stray _ _ St) as (g & l & s & I & N & Em). rewrite Em in Ec. clear Em St. inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s' I'| | | |]; subst c; unfold c_at in *; cbn [c_line c_from c_who] in *; try discriminate Ec; [reflexivity|]. cbn in *. injection Ec as ->.
    destruct (H _ _ _ (ri_at g) (file_took _ _ _ _ _ _ I')) as (a0 & n0 & N0 & _); [unfold Some_unit in Sc; cbn in Sc; lia|]. rewrite N in N0. discriminate N0.
  - intros m r0 c d Re. inversion Re.
  - intros c d x Pc Pd Wc Wd L Sc Sd La. inversion Pc as [i y Y| | |i a z f s I| | | |]; subst c; try discriminate Wc; inversion Pd as [i' y' Y'| | |i' a' z' f' s' I'| | | |]; subst d; try discriminate Wd; try discriminate L; cbn in *; injection Wc as ->; injection Wd as ->.
    + rewrite Y in Y'. injection Y' as <-. lia.
    + subst f. destruct (Fo _ _ I I') as [E|[(E1 & E2 & E3)|(E1 & E2 & E3)]]; [injection E as <- <- <- <-; lia|specialize (E3 eq_refl); lia|]. destruct (Fk _ _ _ _ _ I'). lia.
  - intros m s s' P1 P2. destruct (wire_exits _ _ _ P1) as [(g & I & ->)|(i & a & z & I & L & ->)]; destruct (wire_exits _ _ _ P2) as [(g' & I' & E')|(i' & a' & z' & I' & L' & E')]; injection E' as E'.
    + assert (X : (g, true, s) = (g', true, s')) by (apply (give_same _ _ _ _ R I I'); exact E'). now injection X.
    + subst a'. exact (Ou _ _ _ _ _ I I' L').
    + subst a. symmetry. exact (Ou _ _ _ _ _ I' I L).
    + subst a'. destruct (Fo _ _ I I') as [X|X]; [now injection X|]. destruct (Fk _ _ _ _ _ I), (Fk _ _ _ _ _ I'). lia.
Qed.
Theorem core_hop t b : Run t b -> Core (Wire t) -> BoundaryB t /\ HopB t /\ Ends_ t /\ Out_ t.
Proof.
  intros R C.
  assert (Gt : forall t1 t2 a n f, t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y))).
  { intros t1 t2 a n f E I. pose proof R as R0. rewrite E in R0. destruct (whole_front _ _ _ _ _ _ R0) as (b1 & R1). pose proof (sd_got _ _ (sound _ _ _ (so_head _ So) _ _ R1) _ _ _ I) as Q. unfold in_reach in Q. cbn [fst snd] in Q.
    destruct (req_over _ _ a R1 ltac:(lia)) as (i & y & Y & L). assert (Y' : nth_error (begun t) i = Some y) by (rewrite E, begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y). exists i, y. split; [exact Y'|].
    destruct (k_line _ C _ _ (W_got _ _ _ _ _ _ E I) (W_req _ _ _ Y')) as (_ & Fr & _ & W1 & W2); [split; [reflexivity|cbn [c_from c_to]; unfold over_; lia]|]. cbn [c_from c_to c_ext] in *. split; [congruence|]. destruct (W2 eq_refl) as [W3 _]. cbn [c_from c_to c_ext] in W3. unfold over_ in *. split; [lia|]. intros ->. destruct (W1 eq_refl) as [W4 _]. cbn [c_from c_to c_ext] in W4. pose proof (got_some _ _ _ _ R1 I). lia. }
  assert (Gv : forall g l s i a z f s', In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ l = f /\ (Framed g -> stop g = z) /\ Nat.min (stop g) (wrote_ t) <= z).
  { intros g l s i a z f s' I J M. pose proof (file_out _ _ _ _ _ _ _ R J) as Lw. assert (Gi : forall z0 e, Commits t g z0 e -> Nat.max (ri_at g) a < Nat.min z0 z -> Agree (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f)).
    { intros z0 e Cm Mt. apply (k_line _ C _ _ (W_give _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I Cm) (W_file _ _ _ _ _ _ J)). split; [reflexivity|exact Mt]. }
    destruct (Gi _ _ (C_sent t g ltac:(lia)) ltac:(lia)) as (_ & Fr & La & _ & W2). cbn in *. destruct (W2 eq_refl) as [W3 _]. cbn in W3. split; [exact Fr|]. split; [exact La|]. split; [|exact W3]. intros F. destruct (Nat.le_gt_cases (stop g) (wrote_ t)) as [Q|Q].
    - destruct (Nat.le_gt_cases z (stop g)) as [Z|Z]; [lia|exfalso]. pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R) _ _ _ (file_took _ _ _ _ _ _ J)) as Zz. destruct (gen_at _ _ (stop g) R ltac:(lia)) as (g' & l' & s0 & I' & Lg).
      destruct (k_line _ C _ _ (W_give _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I' (C_sent t g' ltac:(lia))) (W_file _ _ _ _ _ _ J)) as (_ & Fr' & _); [split; [reflexivity|cbn; lia]|]. cbn in Fr'.
      assert (X : (g', l', s0) = (g, l, s)) by (apply (give_same _ _ _ _ R I' I); cbn; congruence). injection X as -> _ _. lia.
    - destruct (Gi _ _ (C_more t g F ltac:(lia)) ltac:(lia)) as (_ & _ & _ & _ & W5). destruct (W5 eq_refl). cbn in *. lia. }
  assert (Fi : forall i a z f s p, In (i, a, z, f, s) (files_ t) -> a <= p < z -> exists g l s', In (g, l, s') (gives_ t) /\ ri_at g <= p < stop g /\ ri_at g = a /\ l = f).
  { intros i a z f s p I L. pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R) _ _ _ (file_took _ _ _ _ _ _ I)) as Z. destruct (gen_at _ _ p R ltac:(lia)) as (g & l & s' & J & Lp). exists g, l, s'. split; [exact J|]. split; [exact Lp|].
    destruct (Gv _ _ _ _ _ _ _ _ J I ltac:(lia)) as (Ea & El & _). auto. }
  split; [|split; [|split]].
  - intros a n f I. destruct (Gt t [] a n f (eq_sym (app_nil_r t)) I) as (i & y & Y & G). exists y. split; [exact (nth_error_In _ _ Y)|exact G].
  - intros i a z p I L. destruct (took_file _ _ _ _ I) as (f & s & J). destruct (Fi _ _ _ _ _ _ J L) as (g & l & s' & G & Lp & <- & ->). unfold Rests. rewrite (one_label _ _ _ _ R (gives_in _ _ _ _ G) Lp).
    pose proof (gen_low _ _ _ R (gives_in _ _ _ _ G)) as Lo. destruct (nth_error (bk_back (book_of t)) (ri_at g)) as [[[a n]|]|] eqn:N; [| |apply nth_error_None in N; lia].
    + exists a, n. split; [reflexivity|]. destruct (back_from _ _ _ _ N) as (t1 & t2 & f1 & E & K). destruct (Gt _ _ _ _ _ E K) as (j & y & Y & At & Le & _). pose proof (proj2 (proj2 (proj2 (begun_place _ _ _ _ _ R) _ _ Y))) as Ps.
      assert (i = j) as ->. { apply (k_answer _ C _ _ _ _ _ _ (W_for _ _ _ _ _ _ G N) (W_file _ _ _ _ _ _ J) (W_req _ _ _ Y)); try reflexivity; unfold c_at, Some_unit; cbn; try lia. now rewrite At. }
      intros q Lq. exists y. split; [exact Y|]. lia.
    + exfalso. pose proof (k_stray _ C _ _ (W_none _ _ _ _ G N) (W_file _ _ _ _ _ _ J) eq_refl) as X. cbn in X. discriminate X. unfold Some_unit. cbn. lia.
  - exact Gv.
  - intros g s i z s' I J L. exact (k_out _ C _ _ _ (W_out_s _ _ _ I) (W_out_c _ _ _ _ _ J L)).
Qed.
Theorem hop_is t b : Run t b -> (Core (Wire t) <-> BoundaryB t /\ HopB t /\ Ends_ t /\ Out_ t).
Proof. intros R. split; [exact (core_hop _ _ R)|]. intros (B & H & E & O). exact (hop_core _ _ R B H E O). Qed.
(** Whatever is said of a response where it begins, it says rightly
    whether that is the final one. *)
Lemma claim_last t b g l s c : Run t b -> Core (Wire t) -> In (g, l, s) (gives_ t) -> Wire t (Says c) -> c_line c = false -> c_from c = ri_at g -> Some_unit c -> c_last c = l.
Proof.
  intros R C I W L F U. unfold Some_unit in U. inversion W as [| |t1 t2 g' l' s' z e E I' Cm|i a z f s' J| | | |]; subst c; cbn in L, F, U |- *; try discriminate L.
  - assert (X : (g', l', s') = (g, l, s)) by (apply (give_same _ _ _ _ R); [rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left|exact I|exact F]). congruence.
  - pose proof (gen_some _ _ _ R (gives_in _ _ _ _ I)). destruct (core_hop _ _ R C) as (_ & _ & En & _). destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (_ & El & _). now symmetry.
Qed.
Lemma claim_give t b c : Run t b -> Core (Wire t) -> Wire t (Says c) -> c_line c = false -> Some_unit c -> exists g s, In (g, c_last c, s) (gives_ t) /\ ri_at g = c_from c.
Proof.
  intros R C W L U. unfold Some_unit in U. inversion W as [| |t1 t2 g' l' s' z e E I' Cm|i a z f s' J| | | |]; subst c; cbn in L, U |- *; try discriminate L.
  - exists g', s'. split; [rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left|reflexivity].
  - pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R) _ _ _ (file_took _ _ _ _ _ _ J)) as Z. destruct (gen_at _ _ a R ltac:(lia)) as (g & l & s & I & Lp). destruct (core_hop _ _ R C) as (_ & _ & En & _). destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (Ea & <- & _). exists g, s. auto.
Qed.
Lemma sent_claim t g l s : In (g, l, s) (gives_ t) -> ri_at g < wrote_ t -> Wire t (Says (Claim_ None false (ri_at g) (Nat.min (stop g) (wrote_ t)) Part l)).
Proof. intros I L. exact (W_give _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I (C_sent _ _ L)). Qed.
Corollary hop_stays t t' : ~ Core (Wire t) -> ~ Core (Wire (t ++ t')).
Proof. apply conflict_stays. intros f. apply wire_more. Qed.
End Wire.
