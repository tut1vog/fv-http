(** * HSD-III-B part 2, B18: on S₂, each octet read for a response rests on its request

    [TRBook.HopB]: every octet the client read, or passed over, as the
    response to its request [i] was made by the server at that request.
    It was a premise wherever it was used.  Here it is proved of every run
    of HF under S₂ on which the ends of the responses agree and the
    client threw nothing away.

    - [NI], [run_ni]: the account of [TRBook] numbers as the client does.
      An entry of the log is about the request come upon with its own
      number, and that request is the client's request of the number.
    - [run_back]: under S₂ the label of each response the server gives
      is the place of the client's request of the response's number.
    - [s2_hop]: with [Ends_] and [Straight_] ([TRNumber.same_number]),
      [HopB].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFDuplex HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRLine TRBook TRSafe TRHop TRNumber HSDInterp HSDUnasked HSDBound HSDStraight.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Record NIb (b : book) (bg : list qinst) (m : smode) : Prop := {
  ni_idx : forall j o, nth_error (bk_ent b) j = Some (Some o) -> o = j;
  ni_pos : forall o a n f, nth_error (bk_got b) o = Some (a, n, f) -> exists y, nth_error bg o = Some y /\ qi_at y = a;
  ni_len : m = Reading \/ m = Passing -> len (bk_got b) = len (bk_ent b);
  ni_body : forall q, m = Bodying q -> len (bk_got b) = S (len (bk_ent b)) /\ bk_at b = true }.

Lemma ni_with b b' bg l m m' : NIb b bg m -> bk_ent b' = bk_ent b -> bk_got b' = bk_got b -> (m' = Reading \/ m' = Passing -> m = Reading \/ m = Passing) ->
  (forall q, m' = Bodying q -> m = Bodying q /\ bk_at b' = bk_at b) -> NIb b' (bg ++ l) m'.
Proof.
  intros [Ix Ps Ln Bd] Ee Eg Mr Mb. split.
  - rewrite Ee. exact Ix.
  - rewrite Eg. intros o a n f N. destruct (Ps _ _ _ _ N) as (y & Ny & Ay). exists y. split; [|exact Ay]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Ny.
  - intros M. rewrite Ee, Eg. exact (Ln (Mr M)).
  - intros q M. destruct (Mb q M) as (M0 & A). rewrite Ee, Eg, A. exact (Bd q M0).
Qed.
Lemma nth_out {A} (l : list A) x i y : nth_error (l ++ [x]) i = Some y -> nth_error l i = Some y \/ i = len l /\ y = x.
Proof.
  intros N. destruct (Nat.lt_ge_cases i (len l)) as [L|L]; [left; rewrite nth_error_app1 in N by exact L; exact N|right].
  rewrite nth_error_app2 in N by exact L. destruct (i - len l) as [|k] eqn:K; [injection N as <-; split; [lia|reflexivity]|destruct k; discriminate N].
Qed.
Lemma nth_removelast {A} (l : list A) i : i < len (removelast l) -> nth_error (removelast l) i = nth_error l i.
Proof.
  destruct l as [|x l] using rev_ind; [reflexivity|]. rewrite removelast_last. intros L. rewrite nth_error_app1 by exact L. reflexivity.
Qed.
Lemma len_removelast {A} (l : list A) : len (removelast l) = len l - 1.
Proof. destruct l as [|x l] using rev_ind; [reflexivity|]. rewrite removelast_last, length_app. cbn. lia. Qed.
Lemma reads_not_body px lim lv md z x m r : Reads1 px lim lv md z (Some x) m r -> forall q, m <> Bodying q.
Proof. intros H q E. subst m. inversion H; subst; repeat match goal with H : _ \/ _ |- _ => destruct H end; intuition discriminate. Qed.
Lemma reads_rest px lim lv q0 z x m r : Reads1 px lim lv (Bodying q0) z (Some x) m r -> m = Halted \/ m = Reading.
Proof. intros H. inversion H; subst; intuition. Qed.
Lemma reads_idle px lim lv md z a m r : Reads1 px lim lv md z (Some (Idled a)) m r -> m = Halted.
Proof. intros H. inversion H; subst; reflexivity. Qed.
Lemma reads_from px lim lv md z x m r : Reads1 px lim lv md z (Some x) m r -> md = Reading \/ exists q, md = Bodying q.
Proof. intros H. inversion H; subst; eauto. Qed.

(** The next request, where something of it is in. *)
Lemma next_at c d t : XRun c d t (replay t) -> Opening (s_mode (snd (replay t))) -> s_in (snd (replay t)) <> [] ->
  exists y, nth_error (begun t) (len (s_log (snd (replay t)))) = Some y /\ qi_at y = spos (snd (replay t)).
Proof.
  intros X Op Ne. destruct (boundary_here _ _ _ X Op) as (bb & E & A). destruct (skipn (len (s_log (snd (replay t)))) (begun t)) as [|y rest] eqn:K.
  - cbn in E. apply app_eq_nil in E as [? _]. contradiction.
  - pose proof (skipn_cons_nth _ _ _ _ K) as N. exists y. split; [exact N|exact (A _ N)].
Qed.

Theorem run_ni c d t b : XRun c d t b -> NIb (book_of t) (begun t) (s_mode (snd b)).
Proof.
  induction 1 as [|t b e b' X IH S1].
  { split; cbn; [intros [|j] o N; discriminate N|intros [|o] a n f N; discriminate N|reflexivity|intros q E; discriminate E]. }
  pose proof (xrun_state _ _ _ _ X) as Eb. subst b. pose proof (run_bi _ _ _ _ X) as Bi. pose proof (at_mode _ _ _ _ X) as Am. pose proof (next_at _ _ _ X) as Nx. pose proof (boundary_here _ _ _ X) as Bh.
  destruct S1 as (O & -> & F). rewrite book_snoc, begun_snoc. unfold Occurs in O.
  destruct (book_of t) as [i0 p0 g en w0 bk] eqn:Bt. destruct Bi as [Ii Ip Ie In Is Ia Ib]. cbn [bk_in bk_pos bk_ent bk_got bk_at bk_back] in *.
  destruct (replay t) as [k s] eqn:Rt. cbn [fst snd] in *. unfold xapply. cbn [snd].
  pose proof IH as IH0. destruct IH as [Ix Ps Ln Bd]. cbn [bk_ent bk_got bk_at] in Ix, Ps, Ln, Bd.
  assert (Same : forall b' m', bk_ent b' = en -> bk_got b' = g -> (m' = Reading \/ m' = Passing -> s_mode s = Reading \/ s_mode s = Passing) ->
    (forall q, m' = Bodying q -> s_mode s = Bodying q /\ bk_at b' = w0) -> NIb b' (begun t ++ ev_begun e) m').
  { intros b' m' E1 E2 M1 M2. exact (ni_with _ _ _ _ _ _ IH0 E1 E2 M1 M2). }
  assert (Same0 : forall b', bk_ent b' = en -> bk_got b' = g -> bk_at b' = w0 -> NIb b' (begun t ++ ev_begun e) (s_mode s)) by (intros b' E1 E2 E3; apply Same; auto).
  assert (Halt : forall b', bk_ent b' = en -> bk_got b' = g -> NIb b' (begun t ++ ev_begun e) Halted) by (intros b' E1 E2; apply Same; [exact E1|exact E2|intros [H|H]; discriminate H|intros q H; discriminate H]).
  destruct e; cbn [server_ev] in O; cbn [enter sapply s_mode].
  all: try (apply Same0; reflexivity).
  - (* XsTake *) cbn [ev_begun]. rewrite app_nil_r. destruct O as ((_ & Rd & _) & _). cbn [xfacts fst snd] in F. destruct F as (Fi & Fa & Fz).
    rename en0 into x, a into a0, e into z.
    assert (Lin : len (s_in s) <= len (s_all s)) by (destruct (srun_suffix _ _ (proj1 (proj2 (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X))))) as (v & Ev); rewrite Ev, length_app; lia).
    destruct w0.
    + destruct (reads_from _ _ _ _ _ _ _ _ Rd) as [Mr|(q0 & Mq)]; [destruct (Am eq_refl Mr)|]. rewrite Mq in Rd. destruct (Bd q0 Mq) as (Lg & _).
      pose proof (reads_rest _ _ _ _ _ _ _ _ Rd) as Mm. split; cbn [bk_ent bk_got bk_at].
      * intros j o N. destruct (nth_out _ _ _ _ N) as [N'|(-> & E)]; [exact (Ix _ _ N')|injection E as E; lia].
      * intros o a n f N. destruct (nth_out _ _ _ _ N) as [N'|(Eo & E)].
        -- rewrite nth_removelast in N' by (apply nth_error_Some; congruence). exact (Ps _ _ _ _ N').
        -- injection E as -> _ _. rewrite len_removelast in Eo. subst o.
           destruct (nth_error g (len g - 1)) as [[[a1 n1] f1]|] eqn:G; [|apply nth_error_None in G; lia]. destruct (Ps _ _ _ _ G) as (y & Ny & _).
           exists y. split; [exact Ny|]. assert (len g - 1 = len (s_log s)) as E by lia. rewrite E in Ny. destruct (Bh (or_intror (ex_intro _ q0 Mq))) as (_ & _ & A). rewrite (A _ Ny). lia.
      * intros _. rewrite length_app, len_removelast, length_app. cbn. lia.
      * intros q E. destruct Mm as [-> | ->]; discriminate E.
    + assert (Mr : s_mode s = Reading).
      { destruct (reads_from _ _ _ _ _ _ _ _ Rd) as [Mr|(q0 & Mq)]; [exact Mr|]. destruct (Bd q0 Mq) as (_ & D). discriminate D. }
      specialize (Ln (or_introl Mr)). pose proof (reads_not_body _ _ _ _ _ _ _ _ Rd) as Nb.
      assert (New : forall nn ff, p0 < i0 -> NIb (Bk i0 z (g ++ [(p0, nn, ff)]) (en ++ [Some (len g)]) false bk) (begun t) m /\ NIb (Bk i0 z (g ++ [(p0, nn, ff)]) (en ++ [Some (len g)]) true bk) (begun t) m).
      { intros nn ff L. destruct (Nx (or_introl Mr)) as (y & Ny & Ay).
        { intros Z. unfold spos in Ip. rewrite Z in Ip. cbn in Ip. lia. }
        assert (Ng : forall o a n f, nth_error (g ++ [(p0, nn, ff)]) o = Some (a, n, f) -> exists y, nth_error (begun t) o = Some y /\ qi_at y = a).
        { intros o a n f N. destruct (nth_out _ _ _ _ N) as [N'|(-> & E)]; [exact (Ps _ _ _ _ N')|]. injection E as -> _ _. exists y. rewrite Ln, Ie. split; [exact Ny|lia]. }
        assert (Ne : forall j o, nth_error (en ++ [Some (len g)]) j = Some (Some o) -> o = j).
        { intros j o N. destruct (nth_out _ _ _ _ N) as [N'|(-> & E)]; [exact (Ix _ _ N')|injection E as E; lia]. }
        split; (split; [exact Ne|exact Ng|intros _; cbn; rewrite !length_app; cbn; lia|intros q E; destruct (Nb q E)]). }
      destruct (p0 <? z) eqn:Lz; [apply Nat.ltb_lt in Lz; exact (proj1 (New _ _ ltac:(lia)))|apply Nat.ltb_ge in Lz].
      destruct (refused x && (p0 <? i0)) eqn:Rf; [apply andb_true_iff in Rf as [_ Rf]; apply Nat.ltb_lt in Rf; exact (proj2 (New _ _ Rf))|].
      assert (z = a0) as -> by lia. rewrite Nat.sub_diag in Rd. cbn [skipn] in Rd.
      destruct (take_none _ _ _ _ _ _ _ Rd) as [(a1 & ->)|(st & a1 & -> & Ne)].
      * rewrite (reads_idle _ _ _ _ _ _ _ _ Rd). split; cbn [bk_ent bk_got bk_at].
        -- intros j o N. destruct (nth_out _ _ _ _ N) as [N'|(_ & E)]; [exact (Ix _ _ N')|discriminate E].
        -- exact Ps.
        -- intros [H|H]; discriminate H.
        -- intros q H; discriminate H.
      * exfalso. cbn [refused andb] in Rf. assert (p0 < i0) by (rewrite Ii, Ip; unfold spos; destruct (s_in s); [now destruct Ne|cbn [List.length] in *; lia]). apply Nat.ltb_lt in H. rewrite H in Rf. discriminate Rf.
  - (* XsHead *) cbn [ev_begun]. rewrite app_nil_r. destruct O as ((_ & Mr & Hq) & _). specialize (Ln (or_introl Mr)).
    destruct (Nx (or_introl Mr)) as (y & Ny & Ay).
    { destruct Hq as (x1 & Hh & _). destruct (head_cut _ _ _ _ _ Hh) as (u & Eu & Nu & _). intros Z. rewrite Z in Eu. symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    split; cbn [bk_ent bk_got bk_at].
    + exact Ix.
    + intros o a n f N. destruct (nth_out _ _ _ _ N) as [N'|(-> & E)]; [exact (Ps _ _ _ _ N')|]. injection E as -> _ _. exists y. rewrite Ln, Ie. split; [exact Ny|lia].
    + intros [H|H]; discriminate H.
    + intros q0 _. rewrite length_app. cbn. split; [lia|reflexivity].
  - (* XsDrop *) apply Halt; reflexivity.
  - (* XsPass *) destruct O as ((_ & [(Mp & _ & ->)|(_ & _ & ->)]) & _); (apply Same; [reflexivity|reflexivity| |intros q H; discriminate H]); [intros _; now right|intros [H|H]; discriminate H].
  - destruct cl; [apply Halt; reflexivity|apply Same0; reflexivity].
  - apply Halt; reflexivity.
  - destruct cl; [apply Halt; reflexivity|apply Same0; reflexivity].
  - apply Halt; reflexivity.
Qed.

(** ** The label of each response *)
Lemma back_new c d t e b' o gs g : XRun c d (t ++ [e]) b' -> bk_back (book_of (t ++ [e])) = bk_back (book_of t) ++ told_ (book_of t) o gs -> In g (ev_gens e) ->
  nth_error (bk_back (book_of (t ++ [e]))) (ri_at g) = Some (rest_ (book_of t) o).
Proof.
  intros X' G I. pose proof (proj2 (run_std c d _ _) X') as R'. destruct (xrun_split _ _ _ _ _ X') as (b0 & X & _). pose proof (proj2 (run_std c d _ _) X) as R. pose proof (solid_std d) as So.
  assert (I' : In g (gens (t ++ [e]))) by (unfold gens; rewrite flat_map_app; apply in_or_app; right; cbn; rewrite app_nil_r; exact I).
  pose proof (gen_low _ _ _ So _ _ _ R' I') as Hi. pose proof (gen_some _ _ _ _ _ _ R' I') as Ls. destruct (gens_lie _ _ _ So _ _ R) as [_ Le]. destruct (gens_lie _ _ _ So _ _ R') as [T' _].
  assert (Lo : len (bk_back (book_of t)) <= ri_at g).
  { unfold gens in T'. rewrite flat_map_app, map_app in T'. apply tiles_app in T' as [_ T']. cbn [flat_map] in T'. rewrite app_nil_r in T'. pose proof (tiles_low _ _ _ T' (in_map IRsp _ _ I)) as [L _]. cbn [mi_at] in L. unfold gens in Le. lia. }
  rewrite G in Hi |- *. rewrite length_app, told_len in Hi. rewrite nth_error_app2 by lia.
  destruct (nth_error (told_ (book_of t) o gs) (ri_at g - len (bk_back (book_of t)))) as [x|] eqn:N; [rewrite (told_at _ _ _ _ _ N); reflexivity|apply nth_error_None in N; rewrite told_len in N; lia].
Qed.

Theorem run_back c d t b : XRun c d t b -> ServerIdled t -> forall g, In g (gens t) ->
  exists a n y, nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ nth_error (begun t) (ri_group g) = Some y /\ qi_at y = a.
Proof.
  induction 1 as [|t b e b' X IH S1]; intros Si g I; [destruct I|].
  pose proof (ser_prefix _ _ Si) as Si0. pose proof (ser_last _ _ Si) as Nl. pose proof (XR_step _ _ _ _ _ _ X S1) as X'.
  pose proof (xrun_state _ _ _ _ X) as Eb. subst b. pose proof (run_bi _ _ _ _ X) as Bi. pose proof (run_ni _ _ _ _ X) as Ni.
  pose proof (proj2 (run_std c d _ _) X) as R. pose proof (solid_std d) as So.
  assert (Lb : forall j y, nth_error (begun t) j = Some y -> nth_error (begun (t ++ [e])) j = Some y) by (intros j y N; rewrite begun_snoc, nth_error_app1 by (apply nth_error_Some; congruence); exact N).
  unfold gens in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I].
  - destruct (IH Si0 g I) as (a & n & y & Nb & Ny & Ay). exists a, n, y. split; [|split; [exact (Lb _ _ Ny)|exact Ay]].
    destruct (back_more t [e]) as (z & ->). rewrite nth_error_app1; [exact Nb|]. pose proof (gen_some _ _ _ _ _ _ R I) as L1. pose proof (gen_low _ _ _ So _ _ _ R I) as L2. lia.
  - cbn [flat_map] in I. rewrite app_nil_r in I.
    (* a label at entry [j] that is about its own request *)
    assert (At : forall j, j < len (s_log (snd (replay t))) -> nth_error (bk_ent (book_of t)) j <> Some None ->
      exists a n y, rest_ (book_of t) (nth j (bk_ent (book_of t)) None) = Some (a, n) /\ nth_error (begun t) j = Some y /\ qi_at y = a).
    { intros j L Nn. rewrite <- (bi_ent _ _ Bi) in L. destruct (nth_error (bk_ent (book_of t)) j) as [oo|] eqn:N; [|apply nth_error_None in N; lia].
      destruct oo as [o|]; [|destruct (Nn eq_refl)]. pose proof (ni_idx _ _ _ Ni _ _ N) as ->. pose proof (bi_some _ _ Bi _ _ N) as Lo.
      destruct (nth_error (bk_got (book_of t)) j) as [[[a n] f]|] eqn:G; [|apply nth_error_None in G; lia].
      destruct (ni_pos _ _ _ Ni _ _ _ _ G) as (y & Ny & Ay). exists a, n, y. rewrite (nth_error_nth _ _ None N). cbn [rest_]. rewrite G. auto. }
    destruct S1 as (O & _ & F). unfold Occurs in O.
    destruct e; cbn [ev_gens server_ev] in I, O; try (destruct I; fail); cbn [xfacts] in F.
    + destruct F as (_ & Ei & Eg & en1 & Ne1 & _). pose proof I as I0. rewrite Eg in I0. apply insts_in in I0 as (Gi & _). rewrite Gi.
      assert (Nn : nth_error (bk_ent (book_of t)) i <> Some None).
      { intros N. destruct (bi_none _ _ Bi _ N) as (m & Em). apply Nl. exists i, gs, cl, m. split; [reflexivity|exact Em]. }
      destruct (At i ltac:(apply nth_error_Some; congruence) Nn) as (a & n & y & Ra & Ny & Ay). exists a, n, y.
      rewrite (back_new _ _ _ _ _ (nth i (bk_ent (book_of t)) None) gs _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) I), Ra. auto.
    + destruct F as (_ & Ei & Eg & en1 & Ne1 & _). pose proof I as I0. rewrite Eg in I0. apply insts_in in I0 as (Gi & _). rewrite Gi.
      assert (Nn : nth_error (bk_ent (book_of t)) i <> Some None).
      { intros N. destruct (bi_none _ _ Bi _ N) as (m & Em). destruct O as ((_ & _ & a & Na & _ & Rp & _) & _). rewrite <- Ei, Em in Na. injection Na as <-. exact (idled_not_tunnel _ _ _ Rp). }
      destruct (At i ltac:(apply nth_error_Some; congruence) Nn) as (a & n & y & Ra & Ny & Ay). exists a, n, y.
      rewrite (back_new _ _ _ _ _ (nth i (bk_ent (book_of t)) None) gs _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) I), Ra. auto.
    + destruct I as [<-|[]]. destruct F as (_ & Gg & Ed & _ & _ & q & M & _). destruct (ni_body _ _ _ Ni q M) as (Lg & _). rewrite <- (bi_ent _ _ Bi) in Ed.
      destruct (nth_error (bk_got (book_of t)) (len (bk_ent (book_of t)))) as [[[a n] f]|] eqn:G; [|apply nth_error_None in G; lia].
      destruct (ni_pos _ _ _ Ni _ _ _ _ G) as (y & Ny & Ay). exists a, n, y. rewrite Gg, Ed. split; [|split; [exact (Lb _ _ Ny)|exact Ay]].
      rewrite (back_new _ _ _ _ _ (Some (len (bk_got (book_of t)) - 1)) [g0] _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) (or_introl eq_refl)).
      cbn [rest_]. replace (len (bk_got (book_of t)) - 1) with (len (bk_ent (book_of t))) by lia. rewrite G. reflexivity.
Qed.

(** ** [HopB] *)
Theorem s2_hop c d t b : XRun c d t b -> ServerIdled t -> Straight_ t -> Ends_ t -> HopB t.
Proof.
  intros X Si St En i a z p I L. pose proof (proj2 (run_std c d _ _) X) as R. pose proof (solid_std d) as So.
  assert (J : exists f s', In (i, a, z, f, s') (files_ t)) by (rewrite <- files_took in I; apply in_map_iff in I as ([[[[i' a'] z'] f] s'] & E & J); injection E as -> -> ->; eauto).
  destruct J as (f & s' & J). pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R) _ _ _ I) as Lz.
  destruct (gen_at _ _ _ So _ _ p R ltac:(lia)) as (g & l & s0 & Ig & Lg).
  destruct (En _ _ _ _ _ _ _ _ Ig J ltac:(lia)) as (Ea & _). rewrite <- Ea in J.
  pose proof (same_number _ _ _ So _ _ R St En _ _ _ _ _ _ _ Ig J) as Eg.
  pose proof (one_label _ _ _ So _ _ _ _ R (gives_in _ _ _ _ Ig) Lg) as Ol.
  destruct (run_back _ _ _ _ X Si g (gives_in _ _ _ _ Ig)) as (a1 & n & y & Nb & Ny & Ay). rewrite Eg in Ny.
  unfold Rests. exists a1, n. split; [rewrite Ol; exact Nb|].
  assert (Ne : forall y, In y (begun t) -> 0 < len (qi_text y)) by (intros y0 I0; destruct (proj2 (run_texts _ _ _ _ X) y0 I0) as (cl & U & _); destruct (qi_text y0); [now destruct U|cbn; lia]).
  destruct (back_from _ _ _ _ Nb) as (t1 & t2 & f1 & Et & Ig1).
  assert (X1 : exists b1, XRun c d t1 b1) by (rewrite Et in X; destruct (xrun_split _ _ _ _ _ X) as (b1 & X1 & _); eauto). destruct X1 as (b1 & X1).
  destruct (run_boundary _ _ _ _ X1 _ _ _ Ig1) as (y' & Iy' & Ay' & Ln' & _).
  assert (Iy : In y' (begun t)) by (rewrite Et; unfold begun; rewrite flat_map_app; apply in_or_app; now left).
  pose proof (Ne _ Iy) as P'. pose proof (Ne _ (nth_error_In _ _ Ny)) as P.
  apply In_nth_error in Iy as (j & Nj).
  assert (Ej : j = i) by (apply (of_req_one _ _ _ _ _ a1 i y R Ny j); [exists y'; split; [exact Nj|lia]|lia]).
  subst j. rewrite Ny in Nj. injection Nj as <-.
  intros q Q. exists y. split; [exact Ny|lia].
Qed.
