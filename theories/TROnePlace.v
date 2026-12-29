(** * SD-2.0-VI: one place, one number (SD2-F19)

    [TRFound.fair_is] asks that no two of the requests an intermediary
    holds stand at one place.  For the rule by which HF's servers read this
    is no condition: it follows.

    - [Moves]: a rule takes only while it reads; to read on it has to have
      passed something; and so has what completes a request whose header
      section was read.  [moves_std]: HF's does.
    - [held_one]: then a request that was held stands where no other does.
    - [stand_labelled]: a response with the number of a request that stands
      somewhere is one to a request: a server has a number for a request
      only where it stood before one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy TRLine QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRStand.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Moves (r : rule) : Prop :=
  (forall v a m due z, r_take r v a m due z -> (v_mode v = Reading \/ exists q, v_mode v = Bodying q) /\ (m = Reading \/ (exists q, v_mode v = Bodying q) -> len z < len (v_in v))) /\
  forall v m z, r_pass r v m z -> v_mode v = Passing /\ len z < len (v_in v) \/ z = v_in v /\ m = Halted.
Lemma req_less z q r c : Req lenient_req z q r c -> len r < len z.
Proof. intros Rq. apply req_octets in Rq as (u & -> & Nu & _). rewrite length_app. destruct u; [contradiction|cbn; lia]. Qed.
Lemma passed_less px z r : PassedBy px z r -> len r < len z.
Proof.
  intros (m & t & minor & fs & x1 & b & tr & H & B & _). destruct (head_cut _ _ _ _ _ H) as (u & -> & Nu & _). enough (len r <= len x1) by (rewrite length_app; destruct u; [contradiction|cbn; lia]).
  unfold ReqBody in B. destruct (bytes_eqb m s_CONNECT); [destruct B as (_ & _ & -> & _); lia|]. destruct (body_cut _ _ _ _ _ _ _ _ B) as (w & -> & _). rewrite length_app. lia.
Qed.
Lemma moves_std d : Moves (std d).
Proof.
  split.
  - intros v a m due z (H & _). inversion H as [|q r c m0 z0 Rq D|st a0 m0 z0 r E D|z0 r P|z0 a0 E|q z0 Hq|q r c m0 z0 Rq D|q z0]; subst; (split; [first [left; congruence|right; eexists; symmetry; eassumption|right; eexists; reflexivity]|]); intros X; try exact (req_less _ _ _ _ Rq).
    + destruct D as [[_ [->| ->]]|[P _]]; [destruct X as [X|(q & X)]; congruence..|exact (passed_less _ _ _ P)].
    + destruct X as [X|(q & X)]; congruence.
  - intros v m z [(M & P & _)|(_ & E & Hm)]; [left; split; [exact M|exact (passed_less _ _ _ P)]|auto].
Qed.

Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Hypothesis Mv : Moves r.
Hypothesis St : Stops r.
Local Abbreviation Run := (QARead.Run r cc sc).
Local Abbreviation mode b := (s_mode (snd b)).
Definition Reading_ (m : smode) : Prop := m = Reading \/ exists q, m = Bodying q.
Record Inv (b : book) (m : smode) (lg : list entry) : Prop := {
  iv_in : forall i j, nth_error (bk_ent b) i = Some (Some j) -> j < len (bk_got b);
  iv_low : forall i a, Taken_at b i a -> a <= bk_pos b /\ (Reading_ m -> a < bk_pos b);
  iv_one : forall i i' a, Taken_at b i a -> Taken_at b i' a -> i = i';
  iv_took : forall i q a, nth_error lg i = Some (Took q) -> Taken_at b i a -> a < bk_pos b }.
Lemma nth_out {A} (l : list A) x i y : nth_error (l ++ [x]) i = Some y -> nth_error l i = Some y \/ i = len l /\ y = x.
Proof.
  intros N. destruct (Nat.lt_ge_cases i (len l)) as [L|L]; [left; now rewrite nth_error_app1 in N by exact L|right].
  assert (i < len (l ++ [x])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. assert (i = len l) as -> by lia. rewrite nth_last in N. split; congruence.
Qed.
(** A place more, or none. *)
Lemma inv_more b b' m m' lg lg' : Inv b m lg -> bk_pos b <= bk_pos b' -> (Reading_ m' -> Reading_ m \/ bk_pos b < bk_pos b') ->
  (forall i j, nth_error (bk_ent b') i = Some (Some j) -> j < len (bk_got b')) ->
  (forall i a, Taken_at b' i a -> Taken_at b i a \/ i = len (bk_ent b) /\ a = bk_pos b /\ (Reading_ m' -> bk_pos b < bk_pos b') /\ (forall q, nth_error lg' i = Some (Took q) -> bk_pos b < bk_pos b') /\ Reading_ m) ->
  (forall i q, i < len (bk_ent b) -> nth_error lg' i = Some (Took q) -> nth_error lg i = Some (Took q)) -> Inv b' m' lg'.
Proof.
  intros [I1 I2 I3 I4] Lp Md In Ta Lg. assert (Sh : forall i a, Taken_at b i a -> i < len (bk_ent b)) by (intros i a (j & n & f & N & _); apply nth_error_Some; congruence). constructor; [exact In| | |].
  - intros i a T. destruct (Ta _ _ T) as [T0|(_ & -> & A & _)]; [|split; [exact Lp|exact A]]. destruct (I2 _ _ T0) as [L1 L2]. split; [lia|]. intros M. destruct (Md M) as [M'|]; [specialize (L2 M'); lia|lia].
  - intros i i' a T T'. destruct (Ta _ _ T) as [T0|(-> & -> & _ & _ & M)], (Ta _ _ T') as [T1|(-> & E & _ & _ & M')]; [exact (I3 _ _ _ T0 T1)|subst a; pose proof (proj2 (I2 _ _ T0) M'); lia|pose proof (proj2 (I2 _ _ T1) M); lia|reflexivity].
  - intros i q a N T. destruct (Ta _ _ T) as [T0|(-> & -> & _ & A & _)]; [|exact (A _ N)]. pose proof (I4 _ _ _ (Lg _ _ (Sh _ _ T0) N) T0). lia.
Qed.
Definition Same_place (b b' : book) : Prop := bk_got b' = bk_got b /\ bk_ent b' = bk_ent b /\ bk_pos b' = bk_pos b /\ bk_at b' = bk_at b.
Lemma inv_same b b' m m' lg : Inv b m lg -> Same_place b b' -> (Reading_ m' -> Reading_ m) -> Inv b' m' lg.
Proof. intros I (E1 & E2 & E3 & E4) M. apply (inv_more b _ m m' lg lg I); unfold Taken_at; rewrite ?E1, ?E2, ?E3; auto; try exact (iv_in _ _ _ I). Qed.
Lemma halted_not : ~ Reading_ Halted.
Proof. intros [M|(q & M)]; discriminate M. Qed.

Lemma invs t b : Run t b -> Inv (book_of t) (mode b) (s_log (snd b)).
Proof.
  assert (No : forall i a, ~ Taken_at (book_of []) i a) by (intros i a (j & n & f & N & _); destruct i; discriminate N).
  induction 1 as [|t [k s] e b' R I S]; [constructor; [intros [|i] j N; discriminate N|intros i a T; destruct (No _ _ T)|intros i i' a T; destruct (No _ _ T)|intros [|i] q a N; discriminate N]|].
  pose proof (take_place _ _ _ So _ _ _ _ R S) as Pl. pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R)) as La. pose proof (nb_len _ _ (numbers _ _ _ So _ _ R)) as Ll. pose proof (proj1 (in_kept _ _ _ _ _ R)) as Lk. cbn [snd] in Lk.
  pose proof S as (O & -> & Fa). change (snd (xapply e (k, s))) with (sapply e s). cbn [snd] in *. rewrite book_snoc.
  assert (Sm : Same_place (book_of t) (enter (book_of t) e) -> s_log (sapply e s) = s_log s -> (Reading_ (s_mode (sapply e s)) -> Reading_ (s_mode s)) -> Inv (enter (book_of t) e) (s_mode (sapply e s)) (s_log (sapply e s))) by (intros A -> M; exact (inv_same _ _ _ _ _ I A M)).
  unfold Asks, SAsks in O.
  destruct e; try (apply Sm; [destruct (book_of t); repeat split; reflexivity|reflexivity|cbn; auto]; fail); try (apply Sm; [destruct (book_of t); repeat split; reflexivity|reflexivity|]; cbn; try destruct cl; auto; intros X; now destruct (halted_not X)).
  - (* taken *)
    cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & Nb & Tk) & _). pose proof (proj2 Mv) as _. destruct (proj1 Mv _ _ _ _ _ Tk) as [Rm Ls]. cbn [view v_mode v_in] in Rm, Ls. cbn [xfacts fst snd] in Fa. destruct Fa as (Ei & Ea & Le & _).
    assert (Z : Reading_ m -> a < e) by (intros [->|(q & ->)]; [specialize (Ls (or_introl eq_refl)); rewrite length_skipn in Ls; lia|destruct (Nb _ eq_refl)]).
    assert (Zt : forall q, en = Took q -> a < e) by (intros q ->; exact (QABound.solid_step r cc sc So _ _ _ _ _ _ _ _ _ R S)).
    pose proof (Pl _ _ _ _ _ _ eq_refl) as Ep. rewrite Ep in *. clear Ep Ea. cbn [sapply s_mode s_log].
    pose proof I as [I1 I2 I3 I4].
    assert (Old : forall i0 q, i0 < len (bk_ent (book_of t)) -> nth_error (s_log s ++ [en]) i0 = Some (Took q) -> nth_error (s_log s) i0 = Some (Took q)) by (intros i0 q L N; rewrite nth_error_app1 in N by lia; exact N).
    assert (New : forall q, nth_error (s_log s ++ [en]) (len (bk_ent (book_of t))) = Some (Took q) -> bk_pos (book_of t) < e) by (intros q N; rewrite Ll, nth_last in N; injection N as ->; eauto).
    destruct (book_of t) as [i1 p g ens w bk]. cbn [enter bk_ent bk_got bk_at bk_pos] in *. destruct w.
    + destruct (La eq_refl) as (l & ->). rewrite removelast_last, length_app. cbn [List.length]. replace (len l + 1 - 1) with (len l) by lia.
      apply (inv_more _ _ (s_mode s) m (s_log s) _ I); cbn [bk_ent bk_got bk_at bk_pos]; [lia|intros X; right; auto| | |exact Old].
      * intros i0 j N. rewrite length_app in *. cbn. apply nth_out in N as [N|[_ [= ->]]]; [specialize (I1 _ _ N); cbn in *; lia|lia].
      * intros i0 a0 (j & n & f & N1 & N2). cbn [bk_ent bk_got] in *. apply nth_out in N1 as [N1|[-> [= ->]]]; [left|rewrite nth_last in N2; injection N2 as <- _ _; right; repeat split; eauto].
        apply nth_out in N2 as [N2|[-> [= -> -> ->]]]; [exists j, n, f; split; [exact N1|]; cbn; now apply nth_more|]. exists (len l), 0, false. split; [exact N1|]. cbn. apply nth_last.
    + destruct (Nat.ltb_spec p e) as [Lt|Ge]; [|assert (e = p) as -> by lia; destruct (_ && _)]; cbn [bk_ent bk_got bk_at bk_pos].
      * apply (inv_more _ _ (s_mode s) m (s_log s) _ I); cbn [bk_ent bk_got bk_at bk_pos]; [lia|intros X; right; auto| | |exact Old].
        -- intros i0 j N. rewrite length_app. cbn. apply nth_out in N as [N|[_ [= ->]]]; [specialize (I1 _ _ N); lia|lia].
        -- intros i0 a0 (j & n & f & N1 & N2). cbn [bk_ent bk_got] in *. apply nth_out in N1 as [N1|[-> [= ->]]]; [left|rewrite nth_last in N2; injection N2 as <- _ _; right; repeat split; eauto].
           exists j, n, f. split; [exact N1|]. cbn. rewrite nth_error_app1 in N2 by exact (I1 _ _ N1). exact N2.
      * apply (inv_more _ _ (s_mode s) m (s_log s) _ I); cbn [bk_ent bk_got bk_at bk_pos]; [lia|intros X; right; auto| | |exact Old].
        -- intros i0 j N. rewrite length_app. cbn. apply nth_out in N as [N|[_ [= ->]]]; [specialize (I1 _ _ N); lia|lia].
        -- intros i0 a0 (j & n & f & N1 & N2). cbn [bk_ent bk_got] in *. apply nth_out in N1 as [N1|[-> [= ->]]]; [left|rewrite nth_last in N2; injection N2 as <- _ _; right; repeat split; eauto].
           exists j, n, f. split; [exact N1|]. cbn. rewrite nth_error_app1 in N2 by exact (I1 _ _ N1). exact N2.
      * apply (inv_more _ _ (s_mode s) m (s_log s) _ I); cbn [bk_ent bk_got bk_at bk_pos]; [lia|intros X; right; auto| | |exact Old].
        -- intros i0 j N. apply nth_out in N as [N|[_ [=]]]. exact (I1 _ _ N).
        -- intros i0 a0 (j & n & f & N1 & N2). cbn [bk_ent bk_got] in *. apply nth_out in N1 as [N1|[-> [=]]]. left. exists j, n, f. auto.
  - (* a header section *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (_ & M). cbn [sapply s_mode s_log]. pose proof I as [I1 I2 I3 I4]. destruct (book_of t) as [i1 p g ens w bk]. cbn [enter bk_ent bk_got bk_at bk_pos] in *.
    apply (inv_more _ _ (s_mode s) _ (s_log s) _ I); cbn [bk_ent bk_got bk_at bk_pos]; [lia|intros _; left; now left| | |auto].
    + intros i0 j N. rewrite length_app. specialize (I1 _ _ N). lia.
    + intros i0 a0 (j & n & f & N1 & N2). cbn [bk_ent bk_got] in *. left. exists j, n, f. split; [exact N1|]. rewrite nth_error_app1 in N2 by exact (I1 _ _ N1). exact N2.
  - (* passed over *)
    cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & Nb & P) & _). pose proof (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R)) as Ps. cbn [xfacts fst snd] in *. destruct Fa as (Ea & Le & _). rewrite <- Ps in Ea. cbn [sapply s_mode s_log].
    apply (proj2 Mv) in P. cbn [view v_mode v_in] in P. pose proof I as [I1 I2 I3 I4]. destruct (book_of t) as [i1 p g ens w bk]. cbn [enter bk_ent bk_got bk_at bk_pos] in *. subst a.
    apply (inv_more _ _ (s_mode s) m (s_log s) _ I); cbn [bk_ent bk_got bk_at bk_pos]; [lia| |exact I1|auto|auto].
    intros X. right. destruct P as [(_ & P)|(_ & ->)]; [rewrite length_skipn in P; lia|destruct (halted_not X)].
Qed.

(** ** What was held *)
Definition Held_at (t : list xev) (b : cconn * sconn) (i a : nat) : Prop := Taken_at (book_of t) i a /\ a < bk_pos (book_of t) \/
  i = len (bk_ent (book_of t)) /\ a = bk_pos (book_of t) /\ bk_at (book_of t) = true /\ (mode b = Halted \/ exists q, mode b = Bodying q) /\ forall i' a', Taken_at (book_of t) i' a' -> a' < bk_pos (book_of t).
Lemma held_step t b e b' i a : Run t b -> QARead.Step r cc sc b e b' -> Held_at t b i a -> Held_at (t ++ [e]) b' i a.
Proof.
  intros R S H. pose proof (take_place _ _ _ So _ _ _ _ R S) as Pl. pose proof (QARead.Run_step _ _ _ _ _ _ _ R S) as R'. pose proof (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R)) as Ps. pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R)) as La.
  assert (Lp : bk_pos (book_of t) <= bk_pos (book_of (t ++ [e]))).
  { rewrite book_snoc. destruct S as (_ & _ & Fa). destruct b as [k s]. cbn [fst snd] in *. destruct e; try (destruct (book_of t); cbn; lia); cbn [xfacts fst snd] in Fa.
    - destruct Fa as (_ & Ea & Le & _). rewrite <- Ps in Ea. destruct (book_of t) as [? p g en1 w bk]. cbn [enter bk_pos] in *. destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn; lia.
    - destruct Fa as (Ea & Le & _). rewrite <- Ps in Ea. destruct (book_of t); cbn in *; lia. }
  destruct H as [[T L]|(-> & -> & At & M & Al)]; [left; split; [exact (taken_stays _ _ _ So _ _ _ _ _ R Pl T)|lia]|].
  destruct (La At) as (l & Lg). destruct b as [k s]. pose proof S as (O & -> & Fa). unfold Held_at. rewrite book_snoc in *. change (snd (xapply e (k, s))) with (sapply e s) in *. cbn [snd] in *. unfold Asks, SAsks in O.
  assert (Sm : Same_place (book_of t) (enter (book_of t) e) -> s_mode (sapply e s) = s_mode s \/ s_mode (sapply e s) = Halted ->
    len (bk_ent (book_of t)) = len (bk_ent (enter (book_of t) e)) /\ bk_pos (book_of t) = bk_pos (enter (book_of t) e) /\ bk_at (enter (book_of t) e) = true /\ (s_mode (sapply e s) = Halted \/ exists q, s_mode (sapply e s) = Bodying q) /\ forall i' a', Taken_at (enter (book_of t) e) i' a' -> a' < bk_pos (enter (book_of t) e)).
  { intros (E1 & E3 & E4 & E5) E2. unfold Taken_at. rewrite E1, E3, E4, E5. repeat (split; [auto; fail|]). split; [destruct E2 as [->| ->]; auto|exact Al]. }
  destruct e; try (right; apply Sm; [destruct (book_of t); repeat split; reflexivity|cbn; try destruct cl; auto]; fail).
  - left. cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & Nb & Tk) & _). destruct (proj1 Mv _ _ _ _ _ Tk) as [Rm Ls]. cbn [view v_mode v_in] in Rm, Ls. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ea & Le & _). rewrite <- Ps in Ea. pose proof (proj1 (in_kept _ _ _ _ _ R)) as Lk. cbn [snd] in Lk.
    destruct M as [M|M]; [destruct Rm as [Rm|(q & Rm)]; congruence|]. specialize (Ls (or_intror M)). rewrite length_skipn in Ls. unfold Taken_at. destruct (book_of t) as [i1 p g en1 w bk]. cbn [bk_ent bk_got bk_at bk_pos] in *. subst w g a. cbn [enter]. rewrite removelast_last. cbn [bk_ent bk_got bk_pos]. split; [|lia].
    eexists (len l), _, _. split; [|apply nth_last]. rewrite nth_last. do 2 f_equal. rewrite length_app. cbn. lia.
  - exfalso. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Fa). destruct M as [M|(q0 & M)]; congruence.
  - destruct M as [M|(q0 & M)]; [|exfalso; cbn [xfacts snd] in Fa; destruct Fa as (_ & _ & Fa); exact (Fa _ M)]. destruct (pass_still _ _ _ So St _ _ _ _ _ _ R S M) as (Ez & <- & ->). right. destruct (book_of t) as [i1 p g en1 w bk]. cbn [bk_ent bk_pos bk_at bk_got enter sapply s_mode] in *. subst. rewrite Nat.ltb_irrefl. repeat (split; [auto; fail|]). exact Al.
Qed.
Lemma held_stays t t' b b' i a : Run t b -> Run (t ++ t') b' -> Held_at t b i a -> Held_at (t ++ t') b' i a.
Proof.
  intros R. revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R' H; [rewrite app_nil_r in *; now rewrite (run_det _ _ _ _ _ _ R' R)|]. rewrite app_assoc in *. destruct (run_last _ _ _ _ _ _ R') as (b0 & R0 & S). exact (held_step _ _ _ _ _ _ R0 S (IH _ R0 H)).
Qed.
Lemma shown_held t b i v : Run t b -> shown b i v -> exists a, Held_at t b i a.
Proof.
  intros R Sh. destruct (numbers _ _ _ So _ _ R) as [Nl Na Nt]. pose proof (invs _ _ R) as I. destruct b as [k s]. cbn [snd] in *. destruct v as [q|q]; cbn [shown snd] in Sh.
  - destruct Sh as (-> & M). exists (bk_pos (book_of t)). right. rewrite Nl. cbn [snd]. repeat (split; [eauto; fail|]). intros i' a' T. apply (proj2 (iv_low _ _ _ I _ _ T)). right. eauto.
  - destruct (Nt _ _ Sh) as (a & H). exists a. left. split; [exact H|exact (iv_took _ _ _ I _ _ _ Sh H)].
Qed.
Lemma held_stand t b i a : Held_at t b i a -> Stand t b i a.
Proof. intros [[T _]|(A & B & C & D & _)]; [now left|right; auto]. Qed.
Lemma held_alone t b i i' a : Run t b -> Held_at t b i a -> Stand t b i' a -> i' = i.
Proof.
  intros R [[T L]|(-> & -> & _ & _ & Al)] [T'|(-> & E & _)]; [exact (iv_one _ _ _ (invs _ _ R) _ _ _ T' T)|lia|pose proof (Al _ _ T'); lia|reflexivity].
Qed.
(** What was once held stands where nothing else does. *)
Theorem held_one t t' b b' i v i' a : Run t b -> shown b i v -> Run (t ++ t') b' -> Stand (t ++ t') b' i a -> Stand (t ++ t') b' i' a -> i' = i.
Proof.
  intros R Sh R' Sa Sb. destruct (shown_held _ _ _ _ R Sh) as (a0 & H). pose proof (held_stays _ _ _ _ _ _ R R' H) as H'. pose proof (stand_one _ _ _ _ _ Sa (held_stand _ _ _ _ H')) as ->. exact (held_alone _ _ _ _ _ R' H' Sb).
Qed.
(** ** A response of a request that stands somewhere has its place on it *)
Lemma ent_more t t' : exists z, bk_ent (book_of (t ++ t')) = bk_ent (book_of t) ++ z.
Proof.
  induction t' as [|e t' (z & IH)] using rev_ind; [exists []; now rewrite !app_nil_r|]. rewrite app_assoc, book_snoc. assert (X : exists y, bk_ent (enter (book_of (t ++ t')) e) = bk_ent (book_of (t ++ t')) ++ y).
  { destruct (book_of (t ++ t')) as [i p g en w bk]. destruct e; cbn [enter bk_ent]; try (exists []; now rewrite app_nil_r). destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_ent]; eauto. }
  destruct X as (y & ->). rewrite IH, <- app_assoc. eauto.
Qed.
Theorem stand_labelled t b g a : Run t b -> In g (gens t) -> Stand t b (ri_group g) a -> exists a' n, nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a', n)).
Proof.
  intros R I Sd. unfold gens in I. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (t1 & t2 & E). assert (E' : t = (t1 ++ [e]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R2. rewrite E' in R2. destruct (whole_front _ _ _ _ _ _ R2) as (b2 & R'). destruct (QAKeep.run_last _ _ _ _ _ _ R') as (b1 & R1 & S). pose proof (invs _ _ R1) as Iv. destruct (numbers r cc sc So _ _ R1) as [Nl Na _]. pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R1)) as La.
  assert (Ig : In g (gens (t1 ++ [e]))) by (unfold gens; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; apply in_or_app; now right).
  pose proof (gen_some _ _ _ _ _ _ R' Ig) as Po. pose proof (gen_low _ _ _ So _ _ _ R' Ig) as Hi. destruct (gens_lie _ _ _ So _ _ R1) as [_ Le]. destruct (gens_lie _ _ _ So _ _ R') as [T' _]. unfold gens in T'. rewrite flat_map_app, map_app in T'. apply tiles_app in T' as [_ T']. cbn [flat_map] in T'. rewrite app_nil_r in T'.
  pose proof (tiles_low _ _ _ T' (in_map IRsp _ _ I)) as [Lo _]. cbn [mi_at] in Lo. unfold gens in Le.
  destruct (back_more (t1 ++ [e]) t2) as (z & Bz). rewrite E', Bz, nth_error_app1 by lia. clear Bz z.
  assert (Lab : forall o, bk_back (enter (book_of t1) e) = bk_back (book_of t1) ++ told_ (book_of t1) o (ev_gens e) -> (exists j, o = Some j /\ j < len (bk_got (book_of t1))) -> exists a' n, nth_error (bk_back (book_of (t1 ++ [e]))) (ri_at g) = Some (Some (a', n))).
  { intros o Eb (j & -> & Lj). rewrite book_snoc in *. rewrite Eb in *. rewrite nth_error_app2 by lia. destruct (nth_error (told_ _ _ _) _) as [x|] eqn:N; [|apply nth_error_None in N; rewrite length_app in Hi; lia]. apply told_at in N as ->. cbn [rest_].
    destruct (nth_error (bk_got (book_of t1)) j) as [[[a' n] f]|] eqn:G; [|apply nth_error_None in G; lia]. cbn. eauto. }
  assert (An : forall i gs, HFXRun.Answers (snd b1) i gs -> ev_gens e = gs -> bk_back (enter (book_of t1) e) = bk_back (book_of t1) ++ told_ (book_of t1) (nth i (bk_ent (book_of t1)) None) gs -> exists a' n, nth_error (bk_back (book_of (t1 ++ [e]))) (ri_at g) = Some (Some (a', n))).
  { intros i gs (_ & -> & Eg & en & Lg & _) Q Eb. rewrite <- Q in Eb. refine (Lab _ Eb _). rewrite Q, Eg in I. rewrite (proj1 (insts_in _ _ _ _ _ _ I)) in Sd. assert (Li : s_done (snd b1) < len (bk_ent (book_of t1))) by (rewrite Nl; apply nth_error_Some; congruence).
    destruct (ent_more t1 (e :: t2)) as (z & Ez). rewrite <- E in Ez. destruct Sd as [(j & n & f & N1 & N2)|(Q1 & _)]; [|exfalso; rewrite Ez, length_app in Q1; lia].
    rewrite Ez, nth_error_app1 in N1 by exact Li. exists j. split; [exact (nth_error_nth _ _ None N1)|exact (iv_in _ _ _ Iv _ _ N1)]. }
  destruct b1 as [k s]. destruct S as (_ & _ & Fa). cbn [snd] in *. destruct e; try contradiction I; cbn [xfacts snd] in Fa; [apply (An _ _ Fa eq_refl); now destruct (book_of t1)|apply (An _ _ Fa eq_refl); now destruct (book_of t1)|].
  destruct Fa as (_ & _ & _ & _ & _ & q & M & _). destruct (La (Na _ M)) as (l & Lg). apply (Lab (Some (len (bk_got (book_of t1)) - 1))); [now destruct (book_of t1)|]. eexists. split; [reflexivity|]. rewrite Lg, length_app. cbn. lia.
Qed.
End One.
