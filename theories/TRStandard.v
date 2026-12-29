(** * SD-2.0-VI: do the ends of the responses agree by themselves?
      (SD2-F21)

    [TRHop.Ends_] is a condition of its own in [TRActual.InStep].  Of the
    executions of HF's own reading rules it does not hold in general, and
    this is what it takes ([ends_standard]):

    - [HFMulti.Framings]: where the server answered without having read the
      request, it framed the answer for a method that says the same of the
      content as the client's own (HEAD or not HEAD);
    - [TRNumber.Straight_]: the client threw no octets away.

    Nothing is asked about which request a response belongs to, nor that
    the responses were written whole.  [TRBlindEx.blind_ends]: without the
    first it fails, on an execution in which every "should" of the reading
    rules is kept and in which nothing else is out of step.

    - [next_read]: what is read next begins where a response does, is a
      final one if that is, and ends where that ends; if that ends with
      the connection, it ends with all that was written.
    - [asked_text]: the text of each response, for the client's method;
      [closes_last]: one that ends with the connection is the last;
      [offered]: a change of protocol is one that the client offered. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSAlign TRLevel QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber HXRead Server  TRStand TREnd TRPairs TROrigin TRAcross TRFound.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Octets *)
Lemma keep_open m u u' r k : RspOctets rstrict m u r k -> ByClose rstrict m u' r -> False.
Proof.
  intros U (minor & st & rs & fs & h & Hh & _ & _ & E & T & N & D). pose proof (proj2 (U false) []) as R. rewrite E in R. inversion R as [? maj minor' st' rs' fs' x1 b tr ? c0 ? Hh' V B K]; subst. inversion B; subst; try congruence.
  match goal with X : Body _ _ _ _ _ _ _ _, Y : _ \/ _ |- _ => apply Body_framing in X; destruct D as [(D1 & D3 & D4 & D2 & D5)|[D1 D2]] end; [|tauto].
  eapply (faulty_not_framed fs fs _ _ _ (fs_sim_refl _)); [left; split; eassumption|eassumption].
Qed.
Lemma not_close p1 p2 m u r k u' r' b1 b2 : RspOctets p1 m u r k -> ByClose p2 m u' r' -> u ++ b1 = u' ++ b2 -> rprofile_le p1 rlenient -> (forall x r, ByClose p2 m x r -> ByClose rlenient m x r) -> False.
Proof.
  intros U C E L1 L2. apply app_eq_app in E as (z & [[E _]|[E _]]); [|].
  2: { subst u'. pose proof (proj2 (U false) z) as R1. cbv beta in R1. exact (byclose_only _ _ _ _ _ _ (L2 _ _ C) (Resp_mono _ _ L1 _ _ _ _ _ _ R1)). }
  subst u. destruct (byclose_more _ _ _ _ z C) as (r2 & C2). pose proof (proj2 (U false) []) as R1. cbv beta in R1. rewrite app_nil_r in R1.
  exact (byclose_only _ _ _ _ _ _ (L2 _ _ C2) (Resp_mono _ _ L1 _ _ _ _ _ _ R1)).
Qed.
Lemma wrote_open m up ws w d k r u' : Wrote m up ws w d k -> k <> CClose -> In r ws -> ByClose rstrict m u' r -> False.
Proof. intros W Nk. induction W as [r0 u k U _ _|r0 u _|r0 u k0 ws w d k U _ _ W IH]; [| now destruct Nk|]; intros [<-|I] C; try contradiction; try exact (keep_open _ _ _ _ _ U C). exact (IH Nk I C). Qed.
Lemma wrote_front m up ws w d k r u' l h : Wrote m up ws w d k -> ws = l ++ [h] -> In r l -> ByClose rstrict m u' r -> False.
Proof.
  intros W. revert l. induction W as [r0 u k U _ _|r0 u _|r0 u k0 ws w d k U _ _ W IH]; intros l E I C.
  - destruct l as [|x [|]]; [contradiction|discriminate E..].
  - destruct l as [|x [|]]; [contradiction|discriminate E..].
  - destruct l as [|x l]; [contradiction|]. injection E as <- E. destruct I as [<-|I]; [exact (keep_open _ _ _ _ _ U C)|exact (IH _ E I C)].
Qed.
Lemma cut_in m ws us n r u : Cut m ws us -> nth_error ws n = Some r -> nth_error us n = Some u -> (exists k, RspOctets rstrict m u r k) \/ ByClose rstrict m u r.
Proof.
  intros C. revert n. induction C as [|r0 u0 B|r0 u0 k ws us U C IH]; intros n N1 N2; [destruct n; discriminate N1|destruct n as [|[|]]; try discriminate N1; injection N1 as <-; injection N2 as <-; now right|].
  destruct n as [|n]; [injection N1 as <-; injection N2 as <-; left; eauto|exact (IH _ N1 N2)].
Qed.
(** The head of a response, read twice. *)
Lemma head_twice p1 p2 x v1 st1 rs1 fs1 x1 v2 st2 rs2 fs2 x2 : rprofile_le p1 rlenient -> rprofile_le p2 rlenient -> RHead p1 x v1 st1 rs1 fs1 x1 -> RHead p2 x v2 st2 rs2 fs2 x2 -> st1 = st2 /\ x1 = x2.
Proof.
  intros L1 L2 H1 H2. apply (RHead_mono _ _ L1) in H1. apply (RHead_mono _ _ L2) in H2.
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H1 (S (length x))) as (f1 & E1 & _); [lia|]. destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H2 (S (length x))) as (f2 & E2 & _); [lia|]. rewrite E1 in E2. injection E2 as <- <- <- <- <-. auto.
Qed.

(** ** A server that has stopped *)
Section Stop.
Variables (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation Run := (QARead.Run r c d).
Lemma no_more t t' b b' : Run t b -> Run (t ++ t') b' -> s_write (snd b) <> WOpen -> s_write (snd b') <> WOpen /\ gens (t ++ t') = gens t.
Proof.
  intros R R' N. revert b' R'. induction t' as [|e t' IH] using rev_ind; intros b' R'; [rewrite app_nil_r in *; rewrite (run_det _ _ _ _ _ _ R' R); auto|]. rewrite app_assoc in *. destruct (run_last _ _ _ _ _ _ R') as ([k s] & R0 & S). destruct (IH _ R0) as [N0 E0]. unfold gens in *. rewrite flat_map_app, E0. cbn [flat_map]. rewrite app_nil_r.
  destruct S as (O & -> & _). unfold Asks, SAsks in O. cbn [fst snd] in *. change (snd (xapply e (k, s))) with (sapply e s).
  destruct e; cbn [server_ev asks SOccurs sapply s_write ev_gens] in *; rewrite ?app_nil_r; try (split; [assumption|reflexivity]); destruct O as (O & _); try (destruct O as (O & _); congruence); try congruence; split; try reflexivity; discriminate.
Qed.
Lemma all_out t t' b b' : Run t b -> Run (t ++ t') b' -> s_write (snd b) = WShut \/ s_write (snd b) = WGone -> (s_write (snd b') = WShut \/ s_write (snd b') = WGone) /\ wrote_ (t ++ t') = wrote_ t.
Proof.
  intros R R' N. revert b' R'. induction t' as [|e t' IH] using rev_ind; intros b' R'; [rewrite app_nil_r in *; rewrite (run_det _ _ _ _ _ _ R' R); auto|]. rewrite app_assoc in *. destruct (run_last _ _ _ _ _ _ R') as ([k s] & R0 & S). destruct (IH _ R0) as [N0 E0]. unfold wrote_, outs in *. rewrite flat_map_app, length_app, E0. cbn [flat_map]. rewrite app_nil_r.
  destruct S as (O & -> & _). unfold Asks, SAsks in O. cbn [fst snd] in *. change (snd (xapply e (k, s))) with (sapply e s).
  destruct e; cbn [server_ev asks SOccurs sapply s_write put List.length] in *; rewrite ?Nat.add_0_r; auto; exfalso; destruct O as (O & _); try (destruct O as (O & _); destruct N0; congruence); destruct O as (_ & [O|[O|O]]); destruct N0; congruence.
Qed.
Lemma saw_end t b : Run t b -> c_end (fst b) = EFin -> (s_write (snd b) = WShut \/ s_write (snd b) = WGone) /\ c_all (fst b) = s_out (snd b).
Proof.
  induction 1 as [|t [k s] e b' R IH S]; [discriminate|]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *. change (fst (xapply e (k, s))) with (kapply e k). change (snd (xapply e (k, s))) with (sapply e s). intros E. destruct (server_ev e) eqn:Sv.
  - rewrite (kapply_server _ _ Sv) in E |- *. destruct (IH E) as [W A]. destruct O as (O & B & _).
    destruct e; try discriminate Sv; cbn [SAsks asks SOccurs sapply s_write s_out] in *; auto; exfalso; try (destruct O as (O & _); destruct W; congruence); destruct O as (_ & [O|[O|O]]); destruct W; congruence.
  - rewrite (sapply_client _ s Sv). destruct O as (O & B & Fi). destruct e; try discriminate Sv; cbn [kapply c_end c_all with_mode] in *; try (exact (IH E)); try discriminate E.
    destruct O as (O & _). exact (Fi O E).
Qed.
End Stop.

(** ** What the server wrote, for the method the client asked with *)
Section Std.
Variables (c : ccfg) (d : scfg).
Lemma framings_front t t' b b' : XRun c d t b -> XRun c d (t ++ t') b' -> Framings (fst b') (snd b') -> Framings (fst b) (snd b).
Proof.
  intros R R' F. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R), <- (xrun_state _ _ _ _ R0). clear - J F. induction J as [|b1 b2 J IH S]; [exact F|]. exact (IH (framings_back _ _ _ _ S F)).
Qed.
Lemma kept_front t t' b b' : XRun c d t b -> XRun c d (t ++ t') b' -> HFMulti.Kept b b'.
Proof.
  intros R R' . destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R), <- (xrun_state _ _ _ _ R0). exact (completed_kept _ _ _ _ J).
Qed.
Lemma asked_text t k s g q : XRun c d t (k, s) -> Framings k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q ->
  (exists h, RspOctets rstrict (req_method q) (ri_text g) (ri_rsp g) h) \/ ByClose rstrict (req_method q) (ri_text g) (ri_rsp g).
Proof.
  intros R F I Q. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  exact (cut_in _ _ _ _ _ _ (cut_client _ _ _ _ _ _ _ _ _ _ R F Nw Q C A B) N1 N2).
Qed.
Lemma closes_last t k s g q : XRun c d t (k, s) -> Framings k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q -> ByClose rstrict (req_method q) (ri_text g) (ri_rsp g) ->
  stop g = len (texts (map IRsp (gens t))).
Proof.
  intros R F I Q C. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->).
  pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1. replace (t1 ++ e :: t2) with ((t1 ++ [e]) ++ t2) in * by (now rewrite <- app_assoc).
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (run_std c d _ _) R1) as X1. pose proof (xrun_jrun _ _ _ _ R) as J.
  assert (Gr : HFMulti.Kept b0 (k, s)) by (rewrite <- app_assoc in R; exact (kept_front _ _ _ _ X0 R)). pose proof (kept_front _ _ _ _ X1 R) as Gr1.
  destruct b0 as [k0 s0]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  assert (End : forall gs l, ev_gens e = gs -> gs = l ++ [g] -> s_write (sapply e s0) <> WOpen -> stop g = len (texts (map IRsp (gens ((t1 ++ [e]) ++ t2))))).
  { intros gs l E1 E2 Nw. destruct (no_more _ _ _ _ _ _ _ R1 Rs Nw) as [_ Eg]. rewrite Eg. destruct (gens_lie _ _ _ (solid_std d) _ _ R1) as [T _]. unfold gens in *. rewrite flat_map_app in *. cbn [flat_map] in *. rewrite app_nil_r, E1, E2, app_assoc, map_app in *. apply tiles_app in T as [_ (T & _)]. unfold stop, texts in *. cbn [mi_at] in T. rewrite map_app, concat_app, length_app. cbn. rewrite app_nil_r. lia. }
  assert (Main : forall i gs a kk w, HFXRun.Answers s0 i gs -> gs = ev_gens e -> nth_error (s_log s0) (s_done s0) = Some a -> Replied a (map fst (s_pre s0) ++ news gs) w kk -> (kk = CClose -> s_write (sapply e s0) <> WOpen) -> stop g = len (texts (map IRsp (gens ((t1 ++ [e]) ++ t2))))).
  { intros i gs a kk w An Eg Na Rp Wr. rewrite <- Eg in Ig. destruct An as (_ & Ei & Ea & _). assert (Gi : ri_group g = s_done s0) by (rewrite Ea in Ig; rewrite (insts_group _ _ _ _ _ _ Ig); exact Ei). rewrite Gi in Q.
    destruct (group_client _ _ _ _ _ _ _ _ _ _ J F (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W).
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
(** A change of protocol is one the client offered. *)
Lemma wrote_offered m up ws w dd kk r : Wrote m up ws w dd kk -> In r ws -> rsp_status r = 101 -> up = true.
Proof.
  induction 1 as [r0 u k _ _ H|r0 u C|r0 u k0 ws w d0 k _ N _ _ IH]; intros [<-|I] E; try contradiction; auto; [now destruct (proj2 (byclose_final _ _ _ C))|]. rewrite E in N. discriminate N.
Qed.
Lemma offered t k s g q : XRun c d t (k, s) -> Framings k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q -> rsp_status (ri_rsp g) = 101 -> offers_upgrade q = true.
Proof.
  intros R F I Q C. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->).
  pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1.
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (run_std c d _ _) R1) as X1. pose proof (xrun_jrun _ _ _ _ R) as J. pose proof (kept_front _ _ _ _ X0 R) as Gr.
  destruct b0 as [k0 s0]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  assert (Main : forall i gs a kk w, HFXRun.Answers s0 i gs -> gs = ev_gens e -> nth_error (s_log s0) (s_done s0) = Some a -> Replied a (map fst (s_pre s0) ++ news gs) w kk -> offers_upgrade q = true).
  { intros i gs a kk w An Eg Na Rp. rewrite <- Eg in Ig. destruct An as (_ & Ei & Ea & _). assert (Gi : ri_group g = s_done s0) by (rewrite Ea in Ig; rewrite (insts_group _ _ _ _ _ _ Ig); exact Ei). rewrite Gi in Q.
    destruct (group_client _ _ _ _ _ _ _ _ _ _ J F (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W). exact (wrote_offered _ _ _ _ _ _ _ W (in_or_app _ _ _ (or_intror (in_map ri_rsp _ _ Ig))) C). }
  destruct e; cbn [ev_gens] in Ig; try contradiction; cbn [server_ev SAsks asks SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - destruct O as (_ & _ & a & kk & Na & Rp & _). exact (Main _ _ _ _ _ Fa eq_refl Na Rp).
  - destruct O as (_ & _ & a & Na & _ & Rp & _). exact (Main _ _ _ _ _ Fa eq_refl Na Rp).
  - destruct Ig as [->|[]]. exfalso. destruct (jrun_prefrom _ _ _ (xrun_jrun _ _ _ _ X1)) as ((q' & Nq & W) & _); [cbn; destruct (s_pre s0); discriminate|].
    cbn in W. inversion W as [E|l r t0 k1 _ _ _ N _ E|l r t0 k1 _ _ _ _ N E]; [destruct (s_pre s0); discriminate E|..]; apply app_inj_tail in E as [_ E]; injection E as -> _; [rewrite C in N; discriminate N|contradiction].
Qed.
End Std.

(** ** What the client takes *)
Lemma same_front {A} (p x p' x' : list A) : p ++ x = p' ++ x' -> len p = len p' -> x = x'.
Proof. intros E L. apply (f_equal (skipn (len p))) in E. rewrite skipn_app, skipn_all, Nat.sub_diag in E. rewrite L, skipn_app, skipn_all, Nat.sub_diag in E. exact E. Qed.
Lemma text_place t g : Tiles 0 (map IRsp (gens t)) -> In g (gens t) -> exists x y, texts (map IRsp (gens t)) = x ++ ri_text g ++ y /\ len x = ri_at g.
Proof.
  intros T I. apply in_split in I as (l1 & l2 & E). rewrite E, map_app in *. apply tiles_app in T as [_ (T & _)]. exists (texts (map IRsp l1)), (texts (map IRsp l2)). unfold texts in *. rewrite map_app, concat_app. cbn in *. split; [reflexivity|lia].
Qed.
Section Taken.
Variables (c : ccfg) (d : scfg).
Definition Takes_ (k : cconn) (i a z : nat) (f : bool) : Prop := exists q r x', nth_error (c_sent k) i = Some q /\ len (c_in k) = z - a + len x' /\ f = is_final q r /\
  ((exists u h, c_in k = u ++ x' /\ RspOctets rlenient (req_method q) u r h) \/ (c_end k = EFin /\ ByClose rlenient (req_method q) (c_in k) r /\ x' = [])).
Lemma file_takes t k s e b' i a z f w : XRun c d t (k, s) -> XStep c d (k, s) e b' -> In (i, a, z, f, w) (ev_files e) -> i = c_owner k /\ a = kpos k /\ a <= z <= len (c_all k) /\ Takes_ k i a z f.
Proof.
  intros R (O & _ & Fa) I. pose proof (proj2 (in_kept _ _ _ _ _ (proj2 (run_std c d _ _) R))) as Lk. cbn [fst] in Lk. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Kr & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Kr) as Ki. destruct (ki_waits _ _ Ki) as (dn & Ew).
  assert (Q : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os E; rewrite (owner_at _ _ Ew), Ew, E, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct e; cbn [ev_files] in I; try contradiction; destruct I as [[= <- <- <- <- _]|[]]; unfold Occurs in O; cbn [server_ev KOccurs xfacts fst snd] in *; destruct O as ((_ & O) & _); destruct Fa as (-> & -> & L & _); unfold kpos in *; (do 2 (split; [reflexivity|])); (split; [lia|]).
  - destruct O as (q & os & ck & W & Cs & -> & _). exists q, r, (skipn (e - (len (c_all k) - len (c_in k))) (c_in k)). split; [exact (Q _ _ W)|]. split; [rewrite length_skipn; lia|]. split; [reflexivity|].
    destruct (client_reads _ _ _ _ _ _ _ Cs) as [(u & E & U)|(E & B & X & _)]; [left; eauto|right; auto].
  - destruct O as (q & os & W & _ & Sk & -> & _). apply skipped_resp in Sk as (r & Rs & <- & _). exists q, r, (skipn (e - (len (c_all k) - len (c_in k))) (c_in k)). split; [exact (Q _ _ W)|]. split; [rewrite length_skipn; lia|]. split; [reflexivity|].
    apply rsp_octets in Rs as (u & E & U). left. eauto.
Qed.
Lemma mark_final t b g l s q r : QARead.Run (std d) c d t b -> In (g, l, s) (gives_ t) -> rsp_status (ri_rsp g) = rsp_status r -> (rsp_status (ri_rsp g) = 101 -> offers_upgrade q = true) -> l = is_final q r.
Proof.
  intros R I E U. unfold is_final, interim_up. rewrite <- E. destruct l.
  - rewrite (last_final _ _ _ _ _ _ _ R I). destruct (rsp_status (ri_rsp g) =? 101) eqn:X; [apply Nat.eqb_eq in X; now rewrite (U X)|now rewrite andb_false_r].
  - now rewrite (front_true _ _ _ _ _ _ _ R I).
Qed.
(** The boundary of what is read next, once all read so far was read
    where it was written. *)
Theorem next_read t1 e t2 b i a z f w : XRun c d (t1 ++ e :: t2) b -> Framings (fst b) (snd b) -> Straight_ (t1 ++ e :: t2) -> Ends_ t1 -> In (i, a, z, f, w) (ev_files e) ->
  exists g l s, In (g, l, s) (gives_ t1) /\ ri_at g = a /\ ri_group g = i /\ l = f /\ z <= stop g /\ (Framed g -> stop g = z) /\ Nat.min (stop g) (wrote_ (t1 ++ e :: t2)) <= z.
Proof.
  intros R F St En I. pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp). pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (framings_front _ _ _ _ _ _ X0 R F) as F0. cbn [fst snd] in F0.
  assert (St1 : Straight_ t1) by (unfold Straight_ in *; rewrite forallb_app in St; now apply andb_true_iff in St). pose proof (solid_std d) as So.
  assert (Laz : a < z) by (apply (file_some _ _ _ _ _ i a z f w Rs St); unfold files_; rewrite flat_map_app; apply in_or_app; right; cbn; apply in_or_app; now left).
  destruct (file_takes _ _ _ _ _ _ _ _ _ _ X0 (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) I) as (Ei & Ea & Lz & q & r & x' & Q & Lx & -> & T).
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
  assert (Fin : rsp_status (ri_rsp g) = rsp_status r -> l = is_final q r) by (intros E; exact (mark_final _ _ _ _ _ _ _ R0 Ig E (offered _ _ _ _ _ _ _ X0 F0 Gg Q))).
  exists g, l, s0. split; [exact Ig|]. split; [lia|]. split; [exact Gn|].
  assert (Le : forall x r, ByClose rlenient (req_method q) x r -> ByClose rlenient (req_method q) x r) by auto. pose proof (fun x r => byclose_mono (req_method q) x r) as Ls.
  destruct (asked_text _ _ _ _ _ _ _ X0 F0 Gg Q) as [(h & U)|C]; destruct T as [(u & h' & Eu & U')|(Ef & C' & ->)].
  - (* both end by themselves *)
    pose proof (proj2 (U false) Y) as Z1. pose proof (proj2 (U' false) (x' ++ B ++ s_left s)) as Z2. cbv beta in Z1, Z2. rewrite app_assoc, <- Eu, Es in Z2. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Z1 Z2) as [Sm Er].
    assert (Zt : stop g = z). { unfold stop. apply (f_equal (@List.length _)) in Er, Es. rewrite !length_app in *. lia. }
    split; [exact (Fin (proj1 (proj2 Sm)))|]. split; [lia|]. split; [auto|lia].
  - exfalso. exact (not_close _ _ _ _ _ _ _ _ _ _ U C' (eq_sym Es) (rprofile_le_lenient _) Le).
  - exfalso. rewrite Eu, <- app_assoc in Es. exact (not_close _ _ _ _ _ _ _ _ _ _ U' C Es (rprofile_le_lenient _) Ls).
  - (* both end with the connection *)
    destruct (saw_end _ _ _ _ _ R0 Ef) as [We Al]. cbn [fst snd] in We, Al. destruct (all_out _ _ _ _ _ _ _ R0 Rs We) as [_ Wn]. cbn [List.length] in Lx.
    pose proof (closes_last _ _ _ _ _ _ _ X0 F0 Gg Q C) as La. rewrite Ex in La. apply (f_equal (@List.length _)) in Es as Es'. rewrite !length_app in Es'; rewrite !length_app in La. unfold stop in La |- *.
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
(** F21. *)
Theorem ends_standard t b : XRun c d t b -> Framings (fst b) (snd b) -> Straight_ t -> Ends_ t.
Proof.
  revert b. remember (len t) as n eqn:En. revert t En. induction n as [n IH] using lt_wf_ind. intros t -> b R F St g l s i a z f s' I J M.
  apply in_flat_map in J as (e & Ie & J). apply in_split in Ie as (t1 & t2 & ->). pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & _ & R0 & _). pose proof (proj1 (run_std c d _ _) R0) as X0.
  assert (En1 : Ends_ t1). { apply (IH (len t1) ltac:(rewrite length_app; cbn; lia) t1 eq_refl b0 X0); [exact (framings_front _ _ _ _ _ _ X0 R F)|]. unfold Straight_ in *. rewrite forallb_app in St. now apply andb_true_iff in St. }
  destruct (next_read _ _ _ _ _ _ _ _ _ R F St En1 J) as (g1 & l1 & s1 & I1 & <- & _ & <- & L1 & Fr & Wm). apply (gives_split _ (e :: t2)) in I1.
  assert (E : g = g1) by (apply (gen_same _ _ _ (solid_std d) _ _ _ _ (Nat.max (ri_at g) (ri_at g1)) Rs (gives_in _ _ _ _ I) (gives_in _ _ _ _ I1)); lia). subst g1. pose proof (give_same _ _ _ (solid_std d) _ _ _ _ Rs I I1 eq_refl) as E. injection E as -> ->. auto.
Qed.
End Taken.
