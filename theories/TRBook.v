(** * SD-2.0-V: one connection, by what happened on it (SD2-44 to SD2-46)

    [TRLine] judges a connection through the octet machine of [TRGround].
    That machine has no act for a response passed over (SD2-F04), and to
    give a refusal a request to be about, the construction let the origin
    take an octet that it did not take (SD2-F05).  Here the account is of
    the events and of nothing else.

    What is told apart, for each request that the origin came upon:
    - recognised: there is an entry in [bk_got], with the place where the
      origin stood;
    - examined: it stood there with input before it ([bk_pos] < [bk_in]);
    - taken: how many octets, and that may be none;
    - refused: the entry in the log is one, and is not marked as whole;
    - answered: each octet of a response says on which of them it rests
      ([bk_back]), or on none.

    - [BoundaryB], [HopB]: that requests are cut rightly, and that what
      was read or passed over as the response to a request rests on that
      request.  Nothing is left out: they are of every execution of
      [QARead.Run].
    - [book_boundary], [book_hop]: where [TRLine] has a history they are
      its [BoundaryOK] and [Answers].  So the octet that was made up
      changed no verdict. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRReader QARead QAKeep TRLine.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The account *)
Record book := Bk {
  bk_in : nat;                          (* octets that came in *)
  bk_pos : nat;                         (* how far the origin has gone *)
  bk_got : list (nat * nat * bool);     (* requests come upon: where, octets taken, taken for whole *)
  bk_ent : list (option nat);           (* which of them each entry of the log is about *)
  bk_at : bool;                         (* it still stands at the last of them *)
  bk_back : list (option (nat * nat))   (* for each octet of a response: where the request stands, octets taken *) }.
Definition rest_ (b : book) (o : option nat) : option (nat * nat) := match o with Some j => option_map fst (nth_error (bk_got b) j) | None => None end.
Definition told_ (b : book) (o : option nat) (gs : list HFXRun.rinst) : list (option (nat * nat)) := flat_map (fun g => repeat (rest_ b o) (len (ri_text g))) gs.
Definition enter (b : book) (e : xev) : book := let (i, p, g, en, w, bk) := b in match e with
  | XsArrive y => Bk (i + len y) p g en w bk
  | XsHead _ _ => Bk i p (g ++ [(p, 0, false)]) en true bk
  | XsTake _ x a z _ _ => if w then Bk i z (removelast g ++ [(p, z - p, took x)]) (en ++ [Some (len g - 1)]) false bk
      else if p <? z then Bk i z (g ++ [(p, z - p, took x)]) (en ++ [Some (len g)]) false bk
      else if refused x && (p <? i) then Bk i z (g ++ [(p, 0, false)]) (en ++ [Some (len g)]) true bk
      else Bk i z g (en ++ [None]) false bk
  | XsPass a z _ => Bk i z g en (w && negb (p <? z)) bk
  | XsAnswer j gs _ | XsSwitch j gs => Bk i p g en w (bk ++ told_ b (nth j en None) gs)
  | XsEarly x _ => Bk i p g en w (bk ++ told_ b (Some (len g - 1)) [x])
  | _ => b end.
Definition book0 : book := Bk 0 0 [] [] false [].
Definition book_of (t : list xev) : book := fold_left enter t book0.
Lemma book_snoc t e : book_of (t ++ [e]) = enter (book_of t) e.
Proof. unfold book_of. now rewrite fold_left_app. Qed.

(** ** What is right *)
(** Octet [q] of the way up is of the request number [i]. *)
Definition Of_req (t : list xev) (q i : nat) : Prop := exists y, nth_error (begun t) i = Some y /\ qi_at y <= q < qi_at y + len (qi_text y).
Definition BoundaryB (t : list xev) : Prop := forall a n f, In (a, n, f) (bk_got (book_of t)) -> exists y, In y (begun t) /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y)).
(** What the gateway took for a response, whether it kept it or not. *)
Definition ev_took (e : xev) : list (nat * nat * nat) := match e with XcRead i _ a z _ _ | XcSkip i _ a z _ _ => [(i, a, z)] | _ => [] end.
Definition took_in (t : list xev) : list (nat * nat * nat) := flat_map ev_took t.
(** An octet rests on a request: it was made at one, and that one, as far
    as it had been taken, is this. *)
Definition Rests (t : list xev) (p i : nat) : Prop := exists a n, nth_error (bk_back (book_of t)) p = Some (Some (a, n)) /\ forall q, a <= q < a + Nat.max 1 n -> Of_req t q i.
Definition HopB (t : list xev) : Prop := forall i a z p, In (i, a, z) (took_in t) -> a <= p < z -> Rests t p i.
Lemma took_reads t : forallb (fun e => negb (skips e)) t = true -> took_in t = map (fun y => (rd_owner y, rd_from y, rd_to y)) (reads_in t).
Proof.
  unfold took_in, reads_in. induction t as [|e t IH]; intros F; [reflexivity|]. cbn in F. apply andb_true_iff in F as [F1 F2]. cbn [flat_map]. rewrite map_app, (IH F2). f_equal. destruct e; try reflexivity. discriminate F1.
Qed.

(** ** The requests, on any connection *)
Section Begun.
Variables (r : rule) (c : ccfg) (d : scfg).
Theorem begun_place t b : QARead.Run r c d t b -> len (c_out (fst b)) + len (c_left (fst b)) = list_sum (map (fun y => len (qi_text y)) (begun t)) /\
  forall i y, nth_error (begun t) i = Some y -> qi_num y = i /\ qi_at y = list_sum (map (fun y => len (qi_text y)) (firstn i (begun t))) /\ 0 < len (qi_text y).
Proof.
  intros R. pose proof (fun t b R => QAKeep.begun_num r c d t b R) as Nm. induction R as [|t b e b' R [I1 I2] S]; [split; [reflexivity|intros [|i] y E; discriminate E]|].
  destruct S as (A & -> & Fa). unfold begun in *. rewrite flat_map_app. destruct b as [k s]. cbn [xapply fst snd] in *.
  assert (Q : (exists i q u a, e = XcStart i q u a) \/ flat_map ev_begun [e] = [] /\ len (c_out (kapply e k)) + len (c_left (kapply e k)) = len (c_out k) + len (c_left k)).
  { destruct e; try (right; split; reflexivity); [left; eauto 6|]. right. split; [reflexivity|]. cbn in Fa. destruct Fa as (u & Lf). cbn [kapply c_out c_left]. rewrite Lf, skipn_app, skipn_all, Nat.sub_diag, !length_app. cbn. lia. }
  destruct Q as [(i & q & u & a & ->)|[-> ->]]; [|rewrite app_nil_r; auto]. cbn in Fa. destruct Fa as (Ei & Ea & Lf & cl & U). assert (Lu : 0 < len u) by (destruct U as (N & _); destruct u; [now destruct N|cbn; lia]).
  rewrite Lf in I1. cbn [kapply c_out c_left flat_map ev_begun app]. cbn in I1. rewrite map_app, list_sum_app. cbn. split; [lia|]. intros j y E. destruct (Nm _ _ R) as [Nq _]. apply (f_equal (@List.length _)) in Nq. rewrite length_map in Nq. unfold begun in Nq. cbn [fst] in Nq.
  destruct (Nat.lt_ge_cases j (len (flat_map ev_begun t))) as [L|L]; [rewrite nth_error_app1 in E by exact L; rewrite firstn_app; replace (j - len _) with 0 by lia; cbn; rewrite app_nil_r; exact (I2 _ _ E)|].
  rewrite nth_error_app2 in E by exact L. destruct (j - len _) as [|x] eqn:Q; [|destruct x; discriminate E]. injection E as <-. cbn. assert (j = len (flat_map ev_begun t)) as -> by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. repeat split; lia.
Qed.
(** Each octet is of one request at most. *)
Lemma sum_first (l : list qinst) i j y : nth_error l i = Some y -> i < j -> list_sum (map (fun y => len (qi_text y)) (firstn i l)) + len (qi_text y) <= list_sum (map (fun y => len (qi_text y)) (firstn j l)).
Proof. intros E L. rewrite <- (firstn_skipn (S i) (firstn j l)), firstn_firstn, Nat.min_l, map_app, list_sum_app by lia. rewrite (firstn_S _ _ _ E), map_app, list_sum_app. cbn. lia. Qed.
Theorem of_one t b q i j : QARead.Run r c d t b -> Of_req t q i -> Of_req t q j -> i = j.
Proof.
  intros R (y & E & L) (y' & E' & L'). destruct (proj2 (begun_place _ _ R) _ _ E) as (_ & A & _). destruct (proj2 (begun_place _ _ R) _ _ E') as (_ & A' & _).
  destruct (Nat.lt_trichotomy i j) as [Q|[Q|Q]]; [|exact Q|]; [pose proof (sum_first _ _ _ _ E Q)|pose proof (sum_first _ _ _ _ E' Q)]; lia.
Qed.
Theorem owner_begun t b : QARead.Run r c d t b -> forall i a z, In (i, a, z) (took_in t) -> i < len (begun t).
Proof.
  induction 1 as [|t b e b' R IH S]; intros i a z I; [destruct I|]. unfold took_in, begun in *. rewrite flat_map_app in *. rewrite length_app. apply in_app_or in I as [I|I]; [specialize (IH _ _ _ I); lia|]. enough (i < len (flat_map ev_begun t)) by lia.
  pose proof (proj1 (QAKeep.begun_num _ _ _ _ _ R)) as Nq. apply (f_equal (@List.length _)) in Nq. rewrite length_map in Nq. unfold begun in Nq. rewrite Nq. destruct S as (_ & _ & Fa). destruct e; cbn in I; try contradiction; destruct I as [[= <- <- <-]|[]]; cbn in Fa; destruct Fa as (-> & _ & _ & q & os & W & _); unfold c_owner; rewrite W; cbn;
    (enough (0 < len (c_sent (fst b))) by lia); pose proof (QAKeep.run_client _ _ _ _ _ R) as Rk; destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed); rewrite Ed, W, length_app; cbn; lia.
Qed.
End Begun.

(** ** Against the history (SD2-F05) *)
Definition up1 (x : nat * nat * bool) : nat * nat * bool := let '(a, n, f) := x in (a, Nat.max 1 n, f).
Definition lab (up : list nat) (o : option (nat * nat)) : list nat := match o with Some (a, n) => slice a (Nat.max 1 n) up | None => [] end.
Section Against.
Variables (r : rule) (c : ccfg) (d : scfg).
Hypothesis Or : Orderly r.
Local Abbreviation P s := (st_pipe s 0).
Definition whole_up (t : list xev) : list nat := flat_map (fun y => repeat (qi_num y) (len (qi_text y))) (begun t).
Record Same_ (t : list xev) (u : lstate) (s : state) : Prop := {
  sm_in : bk_in (book_of t) = len (s_all (snd (fst u))); sm_pos : bk_pos (book_of t) = spos (snd (fst u));
  sm_got : l_eps (snd u) = map up1 (bk_got (book_of t)); sm_ent : l_eo (snd u) = bk_ent (book_of t); sm_at : l_in (snd u) = bk_at (book_of t);
  sm_up : p_up (P s) = whole_up t; sm_back : p_back (P s) = map (lab (p_up (P s))) (bk_back (book_of t));
  sm_far : forall a n, In (Some (a, n)) (bk_back (book_of t)) -> a + Nat.max 1 n <= len (p_up (P s));
  sm_full : forall a n, In (a, n, true) (bk_got (book_of t)) -> 0 < n }.
Definition still (a : act) : bool := match a with Pass 0 _ | Begin 0 _ | More 0 _ | End 0 | Hear 0 _ => true | _ => false end.
Lemma still_play e : forall s s', forallb still e = true -> play false s e = Some s' -> p_up (P s') = p_up (P s) /\ p_back (P s') = p_back (P s).
Proof.
  induction e as [|a e IH]; intros s s' F E; [injection E as <-; auto|]. cbn [forallb play negb orb] in *. apply andb_true_iff in F as [F1 F2]. destruct (does s a) as [s1|] eqn:D; [|discriminate E]. destruct (IH _ _ F2 E) as [-> ->]. clear -F1 D. destruct s as [f o l rr].
  destruct a as [|[|]| [|]|[|]|[|]| | |[|]| | | | | |]; try discriminate F1; cbn [does] in D; repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; rewrite ?set_same; auto.
Qed.
Lemma says_back o l : forall s s', play false s (map (say_ o) l) = Some s' -> p_up (P s') = p_up (P s) /\ p_eps (P s') = p_eps (P s) /\
  p_back (P s') = p_back (P s) ++ flat_map (fun n => repeat (match o with Some j => match nth_error (p_eps (P s)) j with Some (a, m) => slice a m (p_up (P s)) | None => [] end | None => [] end) n) l.
Proof.
  induction l as [|n l IH]; intros s s' E; [injection E as <-; cbn; now rewrite app_nil_r|]. cbn [map play negb orb] in E. destruct (does s (say_ o n)) as [s1|] eqn:D; [|discriminate E]. destruct (IH _ _ E) as (-> & -> & ->). clear E IH. destruct s as [f ou lg rd]. destruct o as [j|]; cbn [say_ does] in D.
  - cbn [st_pipe]. destruct (nth_error (p_eps (f 0)) j) as [[a m]|] eqn:N; [|discriminate D]. destruct (0 <? n); [|discriminate D]. injection D as <-. cbn [st_pipe]. rewrite set_same. cbn [p_up p_eps p_back]. rewrite N. cbn [flat_map]. now rewrite <- app_assoc.
  - injection D as <-. cbn [st_pipe]. rewrite set_same. cbn [p_up p_eps p_back flat_map]. now rewrite <- app_assoc.
Qed.
Lemma lab_more up x o : (forall a n, o = Some (a, n) -> a + Nat.max 1 n <= len up) -> lab (up ++ x) o = lab up o.
Proof. destruct o as [[a n]|]; [|reflexivity]. intros H. cbn. apply slice_app. exact (H _ _ eq_refl). Qed.
Lemma removelast_map {A C} (g : A -> C) l : removelast (map g l) = map g (removelast l).
Proof. induction l as [|x [|y l] IH]; [reflexivity|reflexivity|]. cbn [map removelast] in *. now rewrite <- IH. Qed.
(** One step.  An event that says no response leaves the way back as it is. *)
Lemma same_step t u s e u' x s' : Inv r t u s -> Same_ t u s -> Inv r (t ++ [e]) u' s' -> TRGround.Run false s -> QARead.Step r c d (fst u) e (fst u') -> skips e = false ->
  snd u' = line_on (snd (fst u)) (snd u) e -> x = acts_of (snd (fst u)) (snd u) e -> play false s x = Some s' -> Same_ (t ++ [e]) u' s'.
Proof.
  intros V [S1 S2 S3 S4 S5 S6 S7 S8 S9] V' Rn (A & E1 & Fa) K E2 -> Pl. destruct u as [[k v] L], u' as [b' L']. cbn [fst snd] in *. subst b' L'. pose proof (i_sin _ _ _ _ V) as Lin. cbn [fst snd] in Lin.
  assert (Nb : begun (t ++ [e]) = begun t ++ begun [e]) by apply flat_map_app. assert (Nu : whole_up (t ++ [e]) = whole_up t ++ whole_up [e]) by (unfold whole_up; rewrite Nb; apply flat_map_app).
  destruct (book_of t) as [i p g en w bk] eqn:Bt. cbn [bk_in bk_pos bk_got bk_ent bk_at bk_back] in *. destruct L as [ep eo w']. cbn [l_eps l_eo l_in] in *. subst ep eo w'.
  assert (Quiet_ : forall i' p' g' en' w', whole_up [e] = [] -> forallb still (acts_of v (Ln (map up1 g) en w) e) = true -> enter (Bk i p g en w bk) e = Bk i' p' g' en' w' bk -> i' = len (s_all (sapply e v)) -> p' = spos (sapply e v) -> line_on v (Ln (map up1 g) en w) e = Ln (map up1 g') en' w' -> (forall a n, In (a, n, true) g' -> 0 < n) ->
    Same_ (t ++ [e]) (xapply e (k, v), line_on v (Ln (map up1 g) en w) e) s').
  { intros i' p' g' en' w' W1 W2 W3 W4 W5 W6 W7. destruct (still_play _ _ _ W2 Pl) as [U B]. constructor; rewrite ?book_snoc, ?Bt, ?W3, ?W6; cbn [fst snd xapply l_eps l_eo l_in bk_in bk_pos bk_got bk_ent bk_at bk_back]; auto; rewrite ?U; [rewrite Nu, W1, app_nil_r; exact S6|rewrite B; exact S7|exact S8]. }
  assert (Said_ : forall o gs, whole_up [e] = [] -> acts_of v (Ln (map up1 g) en w) e = map (say_ o) (map (fun g => len (ri_text g)) gs) -> enter (Bk i p g en w bk) e = Bk i p g en w (bk ++ told_ (Bk i p g en w bk) o gs) -> s_all (sapply e v) = s_all v -> spos (sapply e v) = spos v -> line_on v (Ln (map up1 g) en w) e = Ln (map up1 g) en w ->
    Same_ (t ++ [e]) (xapply e (k, v), line_on v (Ln (map up1 g) en w) e) s').
  { intros o gs W1 W2 W3 W4 W5 W6. rewrite W2 in Pl. destruct (says_back _ _ _ _ Pl) as (U & _ & B). pose proof (i_eps _ _ _ _ V) as Ep. cbn [snd l_eps] in Ep. rewrite map_map in Ep.
    assert (Lb : forall y, In y (told_ (Bk i p g en w bk) o gs) -> y = rest_ (Bk i p g en w bk) o) by (intros y I; apply in_flat_map in I as (z & _ & I); exact (repeat_spec _ _ _ I)).
    constructor; rewrite ?book_snoc, ?Bt, ?W3, ?W6; cbn [fst snd xapply l_eps l_eo l_in bk_in bk_pos bk_got bk_ent bk_at bk_back]; rewrite ?W4, ?W5; auto; rewrite ?U.
    - rewrite Nu, W1, app_nil_r. exact S6.
    - rewrite B, S7, map_app. f_equal. rewrite Ep. unfold told_. clear. induction gs as [|x gs IH]; [reflexivity|]. cbn [map flat_map]. rewrite map_app, map_repeat, IH. do 2 f_equal. destruct o as [j|]; [|reflexivity]. cbn. rewrite nth_error_map. destruct (nth_error g j) as [[[a n] f]|]; reflexivity.
    - intros a n I. apply in_app_or in I as [I|I]; [exact (S8 _ _ I)|]. apply Lb in I. destruct o as [j|]; [|discriminate I]. cbn in I. destruct (nth_error g j) as [[[a' n'] f]|] eqn:N; [|discriminate I]. injection I as <- <-.
      pose proof (told_run _ _ Rn) as T. destruct (t_eps _ _ _ T 0 j a (Nat.max 1 n)) as (_ & _ & Le); [rewrite Ep, nth_error_map, N; reflexivity|]. pose proof (t_pos _ _ _ T 0). lia. }
  destruct e as [y|e|j q y a|y|j r0 a z fin m|j st a z fin m|a z| | |y|e|j x a z m due|j q|j q|a z m|j gs cl|j gs|x cl|y| |]; try discriminate K;
    try (apply (Quiet_ i p g en w); try reflexivity; cbn [sapply]; try assumption; fail).
  - (* a request *)
    cbn [acts_of play negb orb] in Pl. destruct s as [f ou lg rd]. cbn [does] in Pl. destruct (0 <? len y); [|discriminate Pl]. injection Pl as <-. cbn [st_pipe] in *.
    constructor; rewrite ?book_snoc, ?Bt; cbn [fst snd xapply sapply line_on enter l_eps l_eo l_in bk_in bk_pos bk_got bk_ent bk_at bk_back st_pipe]; rewrite ?set_same; cbn [p_up p_back]; auto.
    + rewrite Nu, S6. unfold whole_up at 3. cbn. now rewrite app_nil_r.
    + rewrite S7. apply map_ext_in. intros o I. symmetry. apply lab_more. intros a0 n ->. exact (S8 _ _ I).
    + intros a0 n I. rewrite length_app. specialize (S8 _ _ I). lia.
  - (* octets come in *)
    apply (Quiet_ (i + len y) p g en w); try reflexivity; try exact S9; cbn [sapply]; unfold spos in *; cbn [s_all s_in]; rewrite ?length_app; lia.
  - (* taken *)
    cbn in Fa. destruct Fa as (_ & Ea & Le). rewrite <- S2 in Ea. subst a. assert (Sp : z = spos (sapply (XsTake j x p z m due) v)) by (unfold spos in *; cbn [sapply s_all s_in]; rewrite length_skipn; lia).
    assert (Up : p < z -> up1 (p, z - p, took x) = (p, z - p, took x)) by (intros Z; unfold up1; now rewrite Nat.max_r by lia). assert (Fu : p < z -> forall g0, (forall a n, In (a, n, true) g0 -> 0 < n) -> forall a n, In (a, n, true) (g0 ++ [(p, z - p, took x)]) -> 0 < n) by (intros Z g0 H a n I; apply in_app_or in I as [I|[[= <- <- _]|[]]]; [exact (H _ _ I)|lia]).
    assert (Fz : forall a n, In (a, n, true) (g ++ [(p, 0, false)]) -> 0 < n) by (intros a n I; apply in_app_or in I as [I|[I|[]]]; [exact (S9 _ _ I)|discriminate I]).
    destruct w.
    + assert (Z : p < z). { pose proof (i_in _ _ _ _ V eq_refl) as (_ & W & Ns & _). cbn [fst snd] in W. unfold Asks, SAsks in A. cbn in A. destruct A as ((_ & _ & T) & _). destruct (s_mode v) as [| | |q] eqn:M; [now destruct W|destruct (o_pass _ Or (view v) _ _ _ _ (or_introl M) Ns T)|destruct (o_pass _ Or (view v) _ _ _ _ (or_intror M) Ns T)|].
        pose proof (o_body _ Or (view v) q _ _ _ _ M T) as G. cbn [view v_in] in G. rewrite length_skipn in G. lia. }
      apply (Quiet_ i z (removelast g ++ [(p, z - p, took x)]) (en ++ [Some (len g - 1)]) false); try reflexivity; try assumption; [cbn; unfold ends_; now destruct (took x)| |].
      * cbn [line_on]. rewrite length_map, map_app, removelast_map. cbn [map]. now rewrite (Up Z).
      * apply (Fu Z). intros a n I. apply (S9 a n). clear -I. induction g as [|y [|y' g] IH]; [destruct I|destruct I|]. destruct I as [->|I]; [now left|right; exact (IH I)].
    + destruct (Nat.ltb_spec p z) as [Lt|Ge].
      * apply (Quiet_ i z (g ++ [(p, z - p, took x)]) (en ++ [Some (len g)]) false); try reflexivity; try assumption; cbn [acts_of line_on enter l_in l_eps l_eo]; rewrite ?(proj2 (Nat.ltb_lt _ _) Lt); [cbn; unfold ends_; now destruct (took x)|reflexivity| |exact (Fu Lt _ S9)]. rewrite length_map, map_app. cbn [map]. now rewrite (Up Lt).
      * assert (Q : (0 <? len (s_in v)) = (p <? i)) by (apply Bool.eq_iff_eq_true; rewrite !Nat.ltb_lt; unfold spos in *; lia). destruct (refused x && (p <? i)) eqn:W.
        -- apply (Quiet_ i z (g ++ [(p, 0, false)]) (en ++ [Some (len g)]) true); try reflexivity; try assumption; cbn [acts_of line_on enter l_in l_eps l_eo]; rewrite ?(proj2 (Nat.ltb_ge _ _) Ge), ?Q, ?W; try reflexivity. now rewrite length_map, map_app.
        -- apply (Quiet_ i z g (en ++ [None]) false); try reflexivity; try assumption; cbn [acts_of line_on enter l_in l_eps l_eo]; rewrite ?(proj2 (Nat.ltb_ge _ _) Ge), ?Q, ?W; reflexivity.
  - (* a header section *)
    apply (Quiet_ i p (g ++ [(p, 0, false)]) en true); try reflexivity; try assumption; [cbn; now rewrite map_app, <- S2|].
    intros a n I. apply in_app_or in I as [I|[I|[]]]; [exact (S9 _ _ I)|discriminate I].
  - (* passed over *)
    cbn in Fa. destruct Fa as (Ea & Le & _). rewrite <- S2 in Ea. subst a. apply (Quiet_ i z g en (w && negb (p <? z))); try reflexivity; try assumption; [cbn [acts_of l_in]; destruct w; [destruct (p <? z)|]; reflexivity|]. unfold spos in *. cbn [sapply s_all s_in]. rewrite length_skipn. lia.
  - apply (Said_ (nth j en None) gs); try reflexivity; try assumption. cbn. unfold says_. now rewrite map_map.
  - apply (Said_ (nth j en None) gs); try reflexivity; try assumption. cbn. unfold says_. now rewrite map_map.
  - apply (Said_ (Some (len g - 1)) [x]); try reflexivity; try assumption. cbn. now rewrite length_map.
Qed.
Theorem book_follows u h : URun l0 (lstep r c d) u h -> exists s, Laid h s /\ Inv r (wire 0 h) u s /\ Same_ (wire 0 h) u s.
Proof.
  induction 1 as [|u h x u' U (s & La & V & Sm) (e & S & K & -> & E)].
  - exists start. split; [constructor|]. split; [apply inv_start|]. constructor; try reflexivity; intros a n [].
  - destruct (step_inv r c d Or _ _ _ _ _ _ ltac:(rewrite <- surjective_pairing; exact V) S K) as (s' & P & V'). destruct (follow r c d Or _ _ (Ur_more _ _ _ _ _ _ U (ex_intro _ e (conj S (conj K (conj eq_refl E)))))) as (s2 & L2 & V2).
    assert (s2 = s') as ->. { inversion L2 as [Q|h1 x1 s0 s1 L1 P1 T C Q1 Q2]; [now destruct h|]. apply app_inj_tail in Q1 as [-> ->]. pose proof (laid_state _ _ L1) as Q. rewrite (laid_state _ _ La) in Q. injection Q as ->. cbn [tn_acts] in P1. congruence. }
    exists s'. split; [exact L2|]. split; [exact V2|]. rewrite wire_app, wire_one in *. cbn [on_wire tn_wire flat_map fst snd Nat.eqb app] in *.
    exact (same_step _ _ _ _ _ _ _ V Sm V2 (play_run _ _ _ _ (R_start false) (laid_state _ _ La)) S K E eq_refl P).
Qed.

(** The same verdicts, though the history has an octet more. *)
Lemma line_runs u h : URun l0 (lstep r c d) u h -> QARead.Run r c d (wire 0 h) (fst u) /\ forallb (fun e => negb (skips e)) (wire 0 h) = true.
Proof. intros U. apply (line_run r c d). exists (snd u), h. rewrite <- surjective_pairing. auto. Qed.
Theorem book_boundary u h s : URun l0 (lstep r c d) u h -> Laid h s -> (BoundaryOK s <-> BoundaryB (wire 0 h)).
Proof.
  intros U L. rewrite (line_boundary r c d Or _ _ _ U L). destruct (book_follows _ _ U) as (s0 & _ & _ & Sm). pose proof (sm_got _ _ _ Sm) as G. pose proof (sm_full _ _ _ Sm) as Fu. destruct (line_runs _ _ U) as [R _]. pose proof (proj2 (begun_place _ _ _ _ _ R)) as Pl.
  assert (Ps : forall y, In y (begun (wire 0 h)) -> 0 < len (qi_text y)) by (intros y I; apply In_nth_error in I as (i & I); exact (proj2 (proj2 (Pl _ _ I)))). unfold Framed, BoundaryB. rewrite G. split.
  - intros H a n f I. destruct (H _ _ _ (in_map up1 _ _ I)) as (y & Y & At & Le & Al). exists y. split; [exact Y|]. split; [exact At|]. split; [lia|]. intros ->. specialize (Al eq_refl). specialize (Fu _ _ I). lia.
  - intros H a m f I. apply in_map_iff in I as ([[a' n] f'] & [= <- <- <-] & I). destruct (H _ _ _ I) as (y & Y & At & Le & Al). specialize (Ps _ Y). exists y. split; [exact Y|]. split; [exact At|]. split; [apply (Nat.max_lub 1 n); lia|]. intros ->. specialize (Al eq_refl). change (Nat.max 1 n = len (qi_text y)). lia.
Qed.
Lemma up_nth l : forall q i, nth_error (flat_map (fun y => repeat (qi_num y) (len (qi_text y))) l) q = Some i <-> exists k y, nth_error l k = Some y /\ qi_num y = i /\ list_sum (map (fun y => len (qi_text y)) (firstn k l)) <= q < list_sum (map (fun y => len (qi_text y)) (firstn k l)) + len (qi_text y).
Proof.
  induction l as [|x l IH]; intros q i; cbn [flat_map]; [split; [destruct q; discriminate|intros (k & y & E & _); destruct k; discriminate E]|]. assert (Sm : forall k, list_sum (map (fun y => len (qi_text y)) (firstn (S k) (x :: l))) = len (qi_text x) + list_sum (map (fun y => len (qi_text y)) (firstn k l))) by reflexivity. destruct (Nat.lt_ge_cases q (len (qi_text x))) as [L|L].
  - rewrite nth_error_app1 by now rewrite repeat_length. rewrite nth_error_repeat by exact L. split; [intros [= <-]; exists 0, x; cbn; repeat split; lia|]. intros ([|k] & y & E & N & Q); [injection E as ->; now rewrite N|]. rewrite Sm in Q. lia.
  - rewrite nth_error_app2, repeat_length, IH by now rewrite repeat_length. split; [intros (k & y & E & N & Q); exists (S k), y; rewrite Sm; repeat split; try assumption; lia|]. intros ([|k] & y & E & N & Q); [injection E as ->; cbn in Q; lia|]. exists k, y. cbn in E. rewrite Sm in Q. repeat split; try assumption; lia.
Qed.
Lemma whole_req t b q i : QARead.Run r c d t b -> (nth_error (whole_up t) q = Some i <-> Of_req t q i).
Proof.
  intros R. pose proof (proj2 (begun_place _ _ _ _ _ R)) as Pl. unfold whole_up. rewrite up_nth. split.
  - intros (k & y & E & N & Q). destruct (Pl _ _ E) as (Nk & At & _). exists y. rewrite At. rewrite Nk in N. subst k. auto.
  - intros (y & E & Q). destruct (Pl _ _ E) as (Nk & At & _). exists i, y. rewrite At in Q. auto.
Qed.
Lemma ids_there l : forall k i, nth_error (sent_ids 0 l) k = Some i -> exists a b, nth_error (sent_at 0 l) k = Some (a, b) /\ In (Sent i 0 a b) l.
Proof.
  unfold sent_ids, sent_at. induction l as [|x l IH]; intros k i E; [destruct k; discriminate E|]. cbn [flat_map] in *. destruct x as [j c' a b| | | | | | | | |]; cbn [app] in *; try (destruct (IH _ _ E) as (a0 & b0 & E' & I); exists a0, b0; split; [exact E'|now right]). destruct (Nat.eqb_spec c' 0) as [->|D]; cbn [app] in *.
  - destruct k as [|k]; [injection E as <-; exists a, b; split; [reflexivity|now left]|]. destruct (IH _ _ E) as (a0 & b0 & E' & I). exists a0, b0. split; [exact E'|now right].
  - destruct (IH _ _ E) as (a0 & b0 & E' & I). exists a0, b0. split; [exact E'|now right].
Qed.
Lemma ids_len l : len (sent_ids 0 l) = len (sent_at 0 l).
Proof. unfold sent_ids, sent_at. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map]. rewrite !length_app, IH. destruct x as [j c' a b| | | | | | | | |]; try reflexivity. now destruct (c' =? 0). Qed.
Theorem book_hop u h s : URun l0 (lstep r c d) u h -> Laid h s -> (TRCore.Answers s h <-> HopB (wire 0 h)).
Proof.
  intros U L. destruct (book_follows _ _ U) as (s1 & L1 & V & Sm). pose proof (laid_state _ _ L) as Q. rewrite (laid_state _ _ L1) in Q. injection Q as ->. destruct (line_runs _ _ U) as [R F]. set (t := wire 0 h) in *.
  pose proof (play_run _ _ _ _ (R_start false) (laid_state _ _ L)) as Rn. pose proof (told_run _ _ Rn) as T. pose proof (took_reads _ F) as Tk. pose proof (sm_up _ _ _ Sm) as Up. pose proof (sm_back _ _ _ Sm) as Bk_.
  assert (Ids : forall i j, nth_error (sent_ids 0 (st_log s)) i = Some j -> j = i).
  { intros i j E. destruct (ids_there _ _ _ E) as (a & b & E' & I). rewrite (i_sent _ _ _ _ V) in E'. unfold begun_spans in E'. rewrite nth_error_map in E'. destruct (nth_error (begun t) i) as [y|] eqn:Y; [|discriminate E']. injection E' as <- <-.
    destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y) as (_ & _ & Ps). pose proof (t_up _ _ _ T _ _ _ _ (qi_at y) I ltac:(lia)) as Q. rewrite Up in Q. apply (whole_req _ _ _ _ R) in Q. apply (of_one _ _ _ _ _ _ _ _ R Q). exists y. split; [exact Y|lia]. }
  assert (Idn : forall i a z, In (i, a, z) (took_in t) -> nth_error (sent_ids 0 (st_log s)) i = Some i).
  { intros i a z I. pose proof (owner_begun _ _ _ _ _ R _ _ _ I) as Li. destruct (nth_error (sent_ids 0 (st_log s)) i) as [j|] eqn:E; [now rewrite (Ids _ _ E)|]. apply nth_error_None in E. rewrite ids_len, (i_sent _ _ _ _ V) in E. unfold begun_spans in E. rewrite length_map in E. fold t in E. lia. }
  assert (Far : forall i a z, In (i, a, z) (took_in t) -> z <= len (p_back (P s))).
  { intros i a z I. assert (O : In (a, z) (overs ToClient t)). { unfold took_in, overs in *. apply in_flat_map in I as (e & I & J). apply in_flat_map. exists e. split; [exact I|]. destruct e; cbn in J |- *; try contradiction; destruct J as [[= <- <- <-]|[]]; now left. }
    pose proof (QAKeep.over_there _ _ _ _ _ _ _ _ R O) as [_ Z]. pose proof (QAKeep.state_ins _ _ _ ToClient _ _ R) as Z1. cbn in Z1. pose proof (i_here _ _ _ _ V). pose proof (i_back _ _ _ _ V). rewrite <- Z1 in Z. lia. }
  split.
  - intros H i a z p I Lp. pose proof I as I'. rewrite Tk in I'. apply in_map_iff in I' as (y & [= <- <- <-] & J). apply In_nth_error in J as (n & J). specialize (Far _ _ _ I). destruct (nth_error (p_back (P s)) p) as [A|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (H 0 n y p A J Lp E) as [Ne Al]. rewrite Bk_, nth_error_map in E. destruct (nth_error (bk_back (book_of t)) p) as [o|] eqn:Eo; [|discriminate E]. injection E as <-. destruct o as [[a n0]|]; [|now destruct Ne]. exists a, n0. split; [exact Eo|]. intros q Lq.
    pose proof (sm_far _ _ _ Sm _ _ (nth_error_In _ _ Eo)) as Lf. destruct (nth_error (p_up (P s)) q) as [j|] eqn:Ej; [|apply nth_error_None in Ej; lia]. assert (j = rd_owner y) as ->. { apply (Al j); [|exact (Idn _ _ _ I)]. cbn [lab]. apply in_slice. eauto. }
    rewrite Up in Ej. now apply (whole_req _ _ _ _ R).
  - intros H c0 n y p A N Lp E. destruct (Nat.eq_dec c0 0) as [->|D]; [|rewrite (wire_else r c d _ _ U _ D) in N; destruct n; discriminate N]. fold t in N. assert (I : In (rd_owner y, rd_from y, rd_to y) (took_in t)) by (rewrite Tk; apply in_map_iff; exists y; split; [reflexivity|exact (nth_error_In _ _ N)]).
    destruct (H _ _ _ _ I Lp) as (a & m & Eo & Al). rewrite Bk_, nth_error_map, Eo in E. injection E as <-. pose proof (sm_far _ _ _ Sm _ _ (nth_error_In _ _ Eo)) as Lf. cbn [lab]. split.
    + intros Z. apply (f_equal (@List.length _)) in Z. rewrite slice_len in Z by exact Lf. change (Nat.max 1 m = 0) in Z. lia.
    + intros j i J Ei. rewrite (Idn _ _ _ I) in Ei. injection Ei as <-. apply in_slice in J as (q & Lq & J). rewrite Up in J. apply (whole_req _ _ _ _ R) in J. exact (of_one _ _ _ _ _ _ _ _ R J (Al _ Lq)).
Qed.
End Against.
