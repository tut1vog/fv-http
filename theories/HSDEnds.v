(** * HSD-III-B part 2, B14: the ends of the responses, with framing asked only where the server answered

    [TRStandard.ends_standard] asks [HFMulti.Framings]: at every entry of
    the server's log, the method its answer is framed for says the same of
    the content as the client's request.  On the runs of S₂ that is too
    much: an [Idled] entry is never framed for a HEAD
    ([HFDuplex.AnswersFor]), the client's request there may be one, and
    under S₂ that entry is never answered.  The proof uses the condition
    only at the entries the server answered.

    - [FramingsG]: [HFMulti.FramedAt] at the group of every response the
      server made in the run.
    - [ends_answered]: [FramingsG] and [TRNumber.Straight_] give
      [TRHop.Ends_]; [framings_g]: [Framings] gives [FramingsG], so this is
      [TRStandard.ends_standard] with a weaker hypothesis.

    The proofs are those of [TRStandard] and [HXRead.cut_client], with the
    condition taken at one place.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSAlign TRLevel QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber HXRead Server TRStand TREnd TRPairs TROrigin TRAcross TRFound TRStandard.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition FramingsG (t : list xev) (k : cconn) (s : sconn) : Prop := forall g, In g (gens t) -> FramedAt (ri_group g) k s.
Lemma framings_g t k s : Framings k s -> FramingsG t k s.
Proof. intros F g _. exact (F (ri_group g)). Qed.
Lemma framed_back c d i b b' : JStep c d b b' -> FramedAt i (fst b') (snd b') -> FramedAt i (fst b) (snd b).
Proof.
  intros H F a m q N Fa Q. destruct H as [k k' s S1 _|k s s' S1 _]; cbn [fst snd] in *.
  - exact (F a m q N Fa (grows_nth _ _ _ _ (kstep_grows _ _ _ S1) Q)).
  - exact (F a m q (grows_nth _ _ _ _ (proj1 (sstep_grows _ _ _ S1)) N) Fa Q).
Qed.
Lemma cut_client_at c d t k s m ws us q j : XRun c d t (k, s) -> FramedAt j k s -> nth_error (vgroups s) j = Some ws -> nth_error (c_sent k) j = Some q -> Cut m ws us ->
  (forall a, nth_error (s_log s) j = Some a -> m = amethod a) -> (nth_error (s_log s) j = None -> exists q, nth_error (c_sent k) j = Some q /\ m = req_method q) ->
  Cut (req_method q) ws us.
Proof.
  intros R F Nw Q C Ha Hn. pose proof (xrun_jrun _ _ _ _ R) as J. destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (HFMulti.said_done _ _ Rs) as Ls.
  destruct (nth_error (s_log s) j) as [a|] eqn:Na; [|destruct (Hn eq_refl) as (q' & Q' & ->); rewrite Q in Q'; injection Q' as <-; exact C].
  rewrite (Ha _ eq_refl) in C. destruct a as [q'|st m'|m'].
  { destruct (conn_requests _ _ _ _ _ _ J Na) as (q0 & Q0 & X & _). rewrite Q in Q0. injection Q0 as <-. cbn [amethod] in C. rewrite <- (proj1 X) in C. exact C. }
  all: assert (Ns : nth_error (s_said s) j = Some ws) by
    (unfold vgroups in Nw; destruct (Nat.lt_ge_cases j (length (s_said s))) as [L|L]; [rewrite nth_error_app1 in Nw by exact L; exact Nw|exfalso];
     rewrite nth_error_app2 in Nw by exact L; destruct (s_pre s) as [|x p] eqn:Ep; [destruct (j - length (s_said s)); discriminate Nw|];
     assert (Ej : j = s_done s) by (destruct (j - length (s_said s)) as [|[|y]] eqn:X; try discriminate Nw; lia);
     destruct (jrun_prefrom _ _ _ J ltac:(cbn [snd]; rewrite Ep; discriminate)) as (_ & T & _); cbn [snd] in T; rewrite <- Ej in T; destruct (T _ Na) as (q0 & X); discriminate X).
  all: destruct (server_reply _ _ _ _ Rs Ns) as (a & w & h & Na' & Rp & _); rewrite Na in Na'; injection Na' as <-; destruct Rp as (r & dd & -> & St & _).
  - destruct (refused_in _ _ _ _ _ _ _ _ _ (server_log _ _ Rs) (nth_error_In _ _ Na)) as (y & u & v & e & _ & _ & H).
    exact (cut_swap _ _ _ _ _ C St (refused_status _ _ _ _ _ H) (F _ _ _ Na eq_refl Q)).
  - exact (cut_swap _ _ _ _ _ C St ltac:(cbn; tauto) (F _ _ _ Na eq_refl Q)).
Qed.


Section Std.
Variables (c : ccfg) (d : scfg).
Lemma framings_front t t' b b' : XRun c d t b -> XRun c d (t ++ t') b' -> FramingsG (t ++ t') (fst b') (snd b') -> FramingsG t (fst b) (snd b).
Proof.
  intros R R' F g I. pose proof (F g ltac:(unfold gens; rewrite flat_map_app; apply in_or_app; now left)) as Fg. clear F I.
  destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R), <- (xrun_state _ _ _ _ R0). clear - J Fg. induction J as [|b1 b2 J IH S]; [exact Fg|]. exact (IH (framed_back _ _ _ _ _ S Fg)).
Qed.

Lemma asked_text t k s g q : XRun c d t (k, s) -> FramingsG t k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q ->
  (exists h, RspOctets rstrict (req_method q) (ri_text g) (ri_rsp g) h) \/ ByClose rstrict (req_method q) (ri_text g) (ri_rsp g).
Proof.
  intros R F I Q. pose proof (F g I) as Fg. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  exact (cut_in _ _ _ _ _ _ (cut_client_at _ _ _ _ _ _ _ _ _ _ R Fg Nw Q C A B) N1 N2).
Qed.

Lemma closes_last t k s g q : XRun c d t (k, s) -> FramingsG t k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q -> ByClose rstrict (req_method q) (ri_text g) (ri_rsp g) ->
  stop g = len (texts (map IRsp (gens t))).
Proof.
  intros R F I Q C. pose proof (F g I) as Fg. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->).
  pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1. replace (t1 ++ e :: t2) with ((t1 ++ [e]) ++ t2) in * by (now rewrite <- app_assoc).
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (run_std c d _ _) R1) as X1. pose proof (xrun_jrun _ _ _ _ R) as J.
  assert (Gr : HFMulti.Kept b0 (k, s)) by (rewrite <- app_assoc in R; exact (kept_front c d _ _ _ _ X0 R)). pose proof (kept_front c d _ _ _ _ X1 R) as Gr1.
  destruct b0 as [k0 s0]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  assert (End : forall gs l, ev_gens e = gs -> gs = l ++ [g] -> s_write (sapply e s0) <> WOpen -> stop g = len (texts (map IRsp (gens ((t1 ++ [e]) ++ t2))))).
  { intros gs l E1 E2 Nw. destruct (no_more _ _ _ _ _ _ _ R1 Rs Nw) as [_ Eg]. rewrite Eg. destruct (gens_lie _ _ _ (solid_std d) _ _ R1) as [T _]. unfold gens in *. rewrite flat_map_app in *. cbn [flat_map] in *. rewrite app_nil_r, E1, E2, app_assoc, map_app in *. apply tiles_app in T as [_ (T & _)]. unfold stop, texts in *. cbn [mi_at] in T. rewrite map_app, concat_app, length_app. cbn. rewrite app_nil_r. lia. }
  assert (Main : forall i gs a kk w, HFXRun.Answers s0 i gs -> gs = ev_gens e -> nth_error (s_log s0) (s_done s0) = Some a -> Replied a (map fst (s_pre s0) ++ news gs) w kk -> (kk = CClose -> s_write (sapply e s0) <> WOpen) -> stop g = len (texts (map IRsp (gens ((t1 ++ [e]) ++ t2))))).
  { intros i gs a kk w An Eg Na Rp Wr. rewrite <- Eg in Ig. destruct An as (_ & Ei & Ea & _). assert (Gi : ri_group g = s_done s0) by (rewrite Ea in Ig; rewrite (insts_group _ _ _ _ _ _ Ig); exact Ei). rewrite Gi in Q, Fg.
    destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W).
    assert (Kd : kk = CClose \/ kk <> CClose) by (destruct kk; (now left) || (right; discriminate)). destruct Kd as [Kc|Kc].
    2: { exfalso. exact (wrote_open _ _ _ _ _ _ _ _ W Kc (in_or_app _ _ _ (or_intror (in_map ri_rsp _ _ Ig))) C). }
    destruct (@exists_last _ gs) as (l & h & El); [intros ->; contradiction|]. rewrite El in Ig. apply in_app_or in Ig as [Il|[->|[]]].
    - exfalso. refine (wrote_front _ _ _ _ _ _ (ri_rsp g) _ (map fst (s_pre s0) ++ news l) (ri_rsp h) W _ _ C); [rewrite El; unfold news; rewrite map_app, app_assoc; reflexivity|apply in_or_app; right; exact (in_map ri_rsp _ _ Il)].
    - exact (End gs l (eq_sym Eg) El (Wr Kc)). }
  destruct e; cbn [ev_gens] in Ig; try contradiction; cbn [server_ev SAsks asks SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - destruct O as (_ & _ & a & kk & Na & Rp & _ & Cl & _). refine (Main _ _ _ _ _ Fa eq_refl Na Rp _). intros X. cbn. rewrite (Cl X). discriminate.
  - destruct O as (_ & _ & a & Na & _ & Rp & _). refine (Main _ _ _ _ _ Fa eq_refl Na Rp _). discriminate.
  - destruct Ig as [->|[]]. exfalso. destruct Fa as (_ & Gd & _). destruct (jrun_prefrom _ _ _ (xrun_jrun _ _ _ _ X1)) as ((q' & Nq & W) & _); [cbn; destruct (s_pre s0); discriminate|].
    change (fst (xapply (XsEarly g cl) (k0, s0))) with k0 in *. cbn in Nq, W. pose proof (grows_nth _ _ _ _ (proj1 (proj2 (proj2 Gr))) Nq) as Q'. cbn [fst] in Q'. rewrite <- Gd, Q in Q'. injection Q' as <-.
    apply prewell_texts in W. rewrite !map_app in W. apply Forall2_app_inv_l in W as (l1 & l2 & _ & W & _). inversion W as [|? u ? ? (h & U) _]; subst. exact (keep_open _ _ _ _ _ U C).
Qed.

Lemma offered t k s g q : XRun c d t (k, s) -> FramingsG t k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q -> rsp_status (ri_rsp g) = 101 -> offers_upgrade q = true.
Proof.
  intros R F I Q C. pose proof (F g I) as Fg. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->).
  pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1.
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (run_std c d _ _) R1) as X1. pose proof (xrun_jrun _ _ _ _ R) as J. pose proof (kept_front c d _ _ _ _ X0 R) as Gr.
  destruct b0 as [k0 s0]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  assert (Main : forall i gs a kk w, HFXRun.Answers s0 i gs -> gs = ev_gens e -> nth_error (s_log s0) (s_done s0) = Some a -> Replied a (map fst (s_pre s0) ++ news gs) w kk -> offers_upgrade q = true).
  { intros i gs a kk w An Eg Na Rp. rewrite <- Eg in Ig. destruct An as (_ & Ei & Ea & _). assert (Gi : ri_group g = s_done s0) by (rewrite Ea in Ig; rewrite (insts_group _ _ _ _ _ _ Ig); exact Ei). rewrite Gi in Q, Fg.
    destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W). exact (wrote_offered _ _ _ _ _ _ _ W (in_or_app _ _ _ (or_intror (in_map ri_rsp _ _ Ig))) C). }
  destruct e; cbn [ev_gens] in Ig; try contradiction; cbn [server_ev SAsks asks SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - destruct O as (_ & _ & a & kk & Na & Rp & _). exact (Main _ _ _ _ _ Fa eq_refl Na Rp).
  - destruct O as (_ & _ & a & Na & _ & Rp & _). exact (Main _ _ _ _ _ Fa eq_refl Na Rp).
  - destruct Ig as [->|[]]. exfalso. destruct (jrun_prefrom _ _ _ (xrun_jrun _ _ _ _ X1)) as ((q' & Nq & W) & _); [cbn; destruct (s_pre s0); discriminate|].
    cbn in W. inversion W as [E|l r t0 k1 _ _ _ N _ E|l r t0 k1 _ _ _ _ N E]; [destruct (s_pre s0); discriminate E|..]; apply app_inj_tail in E as [_ E]; injection E as -> _; [rewrite C in N; discriminate N|contradiction].
Qed.


Theorem next_read t1 e t2 b i a z f w : XRun c d (t1 ++ e :: t2) b -> FramingsG (t1 ++ e :: t2) (fst b) (snd b) -> Straight_ (t1 ++ e :: t2) -> Ends_ t1 -> In (i, a, z, f, w) (ev_files e) ->
  exists g l s, In (g, l, s) (gives_ t1) /\ ri_at g = a /\ ri_group g = i /\ l = f /\ z <= stop g /\ (Framed g -> stop g = z) /\ Nat.min (stop g) (wrote_ (t1 ++ e :: t2)) <= z.
Proof.
  intros R F St En I. pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp). pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (framings_front _ _ _ _ X0 R F) as F0. cbn [fst snd] in F0.
  assert (St1 : Straight_ t1) by (unfold Straight_ in *; rewrite forallb_app in St; now apply andb_true_iff in St). pose proof (solid_std d) as So.
  assert (Laz : a < z) by (apply (file_some _ _ _ _ _ i a z f w Rs St); unfold files_; rewrite flat_map_app; apply in_or_app; right; cbn; apply in_or_app; now left).
  destruct (TRStandard.file_takes _ _ _ _ _ _ _ _ _ _ _ _ X0 (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) I) as (Ei & Ea & Lz & q & r & x' & Q & Lx & -> & T).
  destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB. assert (Wr : wrote_ t1 = len (s_out s)) by (unfold wrote_; now rewrite <- (state_outs _ _ _ ToClient _ _ R0)).
  assert (Lo : len (s_out s) = len (c_all k) + len B) by (now rewrite EB, length_app).
  destruct (next_start _ _ _ _ _ So R0 St1 En) as (g & l & s0 & Ig & Ag); [cbn [fst]; lia|]. cbn [fst] in Ag. pose proof (gives_in _ _ _ _ Ig) as Gg. pose proof (gen_some _ _ _ _ _ _ R0 Gg) as Sg. destruct (gens_lie _ _ _ So _ _ R0) as [Ti _].
  assert (Gn : ri_group g = i).
  { destruct (client_counts _ _ _ _ _ R0) as [Cf Rw]. pose proof (server_counts _ _ _ _ _ R0) as Cg. cbn [fst snd] in *. pose proof Ti as Ti'. rewrite <- gives_gens in Ti'.
    refine (both_count (files_ t1 ++ [(i, a, S a, l, false)]) (gives_ t1) 0 0 (if l then S i else i) _ (S a) (row_app _ _ _ _ (Rw St1) _ _) Ti' _ _ Cg _ g l s0 i (S a) l false Ig _).
    - cbn. repeat split; lia.
    - intros [[g1 l1] s1] J. exact (gens_text _ _ _ _ _ _ R0 (gives_in _ _ _ _ J)).
    - rewrite map_app. apply counts_app. exists i. split; [rewrite Ei; exact Cf|]. cbn. destruct l; auto.
    - intros g1 l1 s1 i1 a1 z1 f1 s1' J J' M. apply in_app_or in J' as [J'|[[= <- <- <- <- <-]|[]]]; [destruct (En _ _ _ _ _ _ _ _ J J' M) as (E1 & E2 & _); auto|].
      assert (E : g1 = g) by (apply (gen_same _ _ _ So _ _ _ _ a R0 (gives_in _ _ _ _ J) Gg); lia). subst g1. pose proof (give_same _ _ _ So _ _ _ _ R0 J Ig eq_refl) as E. injection E as -> ->. split; [lia|reflexivity].
    - apply in_or_app. right. left. rewrite Ag, Ea. reflexivity. }
  rewrite <- Gn in Q. destruct (text_place t1 g Ti Gg) as (P & Y & Ex & Lp).
  assert (Es : c_in k ++ B ++ s_left s = ri_text g ++ Y).
  { destruct (mades_tile ToClient _ _ _ _ X0) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx. assert (Em : mades ToClient t1 = map IRsp (gens t1)) by (unfold mades, gens; clear; induction t1 as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em, Ex, EB in Tx.
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Kr)) as (p & Ep). rewrite Ep, <- !app_assoc in Tx. symmetry. refine (same_front _ _ _ _ Tx _). rewrite Lp, Ag. unfold kpos. rewrite Ep, length_app. lia. }
  assert (Kp : kpos k + len (c_in k) = len (c_all k)) by (pose proof (proj2 (in_kept _ _ _ _ _ R0)); cbn [fst] in *; unfold kpos; lia).
  assert (Fin : rsp_status (ri_rsp g) = rsp_status r -> l = is_final q r) by (intros E; exact (TRStandard.mark_final _ _ _ _ _ _ _ _ _ R0 Ig E (offered _ _ _ _ _ X0 F0 Gg Q))).
  exists g, l, s0. split; [exact Ig|]. split; [lia|]. split; [exact Gn|].
  assert (Le : forall x r, ByClose rlenient (req_method q) x r -> ByClose rlenient (req_method q) x r) by auto. pose proof (fun x r => byclose_mono (req_method q) x r) as Ls.
  destruct (asked_text _ _ _ _ _ X0 F0 Gg Q) as [(h & U)|C]; destruct T as [(u & h' & Eu & U')|(Ef & C' & ->)].
  - (* both end by themselves *)
    pose proof (proj2 (U false) Y) as Z1. pose proof (proj2 (U' false) (x' ++ B ++ s_left s)) as Z2. cbv beta in Z1, Z2. rewrite app_assoc, <- Eu, Es in Z2. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Z1 Z2) as [Sm Er].
    assert (Zt : stop g = z). { unfold stop. apply (f_equal (@List.length _)) in Er, Es. rewrite !length_app in *. lia. }
    split; [exact (Fin (proj1 (proj2 Sm)))|]. split; [lia|]. split; [auto|lia].
  - exfalso. exact (not_close _ _ _ _ _ _ _ _ _ _ U C' (eq_sym Es) (rprofile_le_lenient _) Le).
  - exfalso. rewrite Eu, <- app_assoc in Es. exact (not_close _ _ _ _ _ _ _ _ _ _ U' C Es (rprofile_le_lenient _) Ls).
  - (* both end with the connection *)
    destruct (saw_end _ _ _ _ _ R0 Ef) as [We Al]. cbn [fst snd] in We, Al. destruct (all_out _ _ _ _ _ _ _ R0 Rs We) as [_ Wn]. cbn [List.length] in Lx.
    pose proof (closes_last _ _ _ _ _ X0 F0 Gg Q C) as La. rewrite Ex in La. apply (f_equal (@List.length _)) in Es as Es'. rewrite !length_app in Es'; rewrite !length_app in La. unfold stop in La |- *.
    destruct C as (mi & st & rs & fs & hd & Hd & Eh & Nh & Er & Tn & Nb & Dn). destruct C' as (mi' & st' & rs' & fs' & hd' & Hd' & Eh' & Nh' & Er' & _).
    destruct (rhead_cut _ _ _ _ _ _ _ Hd) as (v & Ev & _ & Hv). destruct (rhead_cut _ _ _ _ _ _ _ Hd') as (v' & Ev' & _ & Hv').
    pose proof (Hv (rsp_body (ri_rsp g) ++ Y)) as G1. pose proof (Hv' (rsp_body r ++ B ++ s_left s)) as G2. rewrite app_assoc, <- Ev in G1. rewrite app_assoc, <- Ev', Es in G2.
    destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) G1 G2) as [Est Eb].
    split; [apply Fin; rewrite Er, Er'; exact Est|]. split; [lia|]. split; [|rewrite Wn, Wr, <- Al; lia].
    intros (m & h & U). pose proof (proj2 (U false) []) as R1. cbv beta in R1. rewrite app_nil_r, Er in R1. inversion R1 as [? maj minor' st1 rs1 fs1 x1 b0 tr ? c0 ? Hh' V Bd K]; subst.
    destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) Hd Hh') as [_ <-].
    assert (Nb0 : rsp_body (ri_rsp g) = []).
    { inversion Bd; subst; try congruence. exfalso. match goal with X : Body _ _ _ _ _ _ _ _, Y : _ \/ _ |- _ => apply Body_framing in X; destruct Dn as [(D1 & D3 & D4 & D2 & D5)|[D1 D2]] end; [|tauto].
      eapply (faulty_not_framed _ _ _ _ _ (fs_sim_refl _)); [left; split; eassumption|eassumption]. }
    rewrite Nb0 in *. cbn [app] in Eb. apply (f_equal (@List.length _)) in Eb. rewrite !length_app in Eb. cbn [List.length] in *. lia.
Qed.

Theorem ends_answered t b : XRun c d t b -> FramingsG t (fst b) (snd b) -> Straight_ t -> Ends_ t.
Proof.
  revert b. remember (len t) as n eqn:En. revert t En. induction n as [n IH] using lt_wf_ind. intros t -> b R F St g l s i a z f s' I J M.
  apply in_flat_map in J as (e & Ie & J). apply in_split in Ie as (t1 & t2 & ->). pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & _ & R0 & _). pose proof (proj1 (run_std c d _ _) R0) as X0.
  assert (En1 : Ends_ t1). { apply (IH (len t1) ltac:(rewrite length_app; cbn; lia) t1 eq_refl b0 X0); [exact (framings_front _ _ _ _ X0 R F)|]. unfold Straight_ in *. rewrite forallb_app in St. now apply andb_true_iff in St. }
  destruct (next_read _ _ _ _ _ _ _ _ _ R F St En1 J) as (g1 & l1 & s1 & I1 & <- & _ & <- & L1 & Fr & Wm). apply (gives_split _ (e :: t2)) in I1.
  assert (E : g = g1) by (apply (gen_same _ _ _ (solid_std d) _ _ _ _ (Nat.max (ri_at g) (ri_at g1)) Rs (gives_in _ _ _ _ I) (gives_in _ _ _ _ I1)); lia). subst g1. pose proof (give_same _ _ _ (solid_std d) _ _ _ _ Rs I I1 eq_refl) as E. injection E as -> ->. auto.
Qed.
End Std.
