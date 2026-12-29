(** * SD-2.0-VI: when nothing is out of step, exactly

    [TRActual.fair_core] the other way round, and what it means for the
    numbered interface of the HTTP/1.1 instance.

    - [hand_start]: a response taken in hand, read whole or still arriving,
      stands where the server put one.
    - [core_fair], [fair_is]: where each response was given to a request
      that had been come upon ([Placed]) and no octet was thrown away
      upstream, [TRActual.Fair] is exactly that what happened does not
      contradict itself.
    - [fair_old]: then the boundary, the attribution, the state and the
      kinds are right by the old interface too, whatever its number [own]:
      what it finds wrong of these is wrong.  [Living] and [Consistent] are
      left out; the second is about a reading of the octets given from
      outside (the parameter [ref]), and with a wrong one it fails where
      nothing is out of step. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy HFGiven HFClientRead QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** One that is not the last of its exchange is an interim one. *)
Lemma interim_last r : interim (rsp_status r) = true -> last_ r = false.
Proof. unfold interim, last_. rewrite !andb_true_iff, Nat.leb_le, Nat.ltb_lt, negb_true_iff. intros [[A B] C]. rewrite (proj2 (Nat.leb_gt _ _) B), C. reflexivity. Qed.
Lemma marks_front sw gs g s : In (g, false, s) (marks sw gs) -> exists l h, gs = l ++ [h] /\ In g l.
Proof.
  induction gs as [|h [|k gs] IH]; [intros []|intros [[=]|[]]|]. change (marks sw (h :: k :: gs)) with ((h, false, false) :: marks sw (k :: gs)). intros [[= <- _]|I].
  - destruct (exists_last (l := k :: gs) ltac:(discriminate)) as (l & x & E). exists (h :: l), x. rewrite E. split; [reflexivity|now left].
  - destruct (IH I) as (l & x & E & J). exists (h :: l), x. rewrite E. split; [reflexivity|now right].
Qed.
Lemma front_true r cc sc t b g s : QARead.Run r cc sc t b -> In (g, false, s) (gives_ t) -> interim (rsp_status (ri_rsp g)) = true.
Proof.
  intros R I. unfold gives_ in I. apply in_flat_map in I as (e & I & J). apply in_split in I as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as ([k v] & b1 & R0 & (O & _)). unfold Asks, SAsks in O.
  assert (An : forall gs sw a w c, In (g, false, s) (marks sw gs) -> HFServerConn.Replied a (map fst (s_pre v) ++ news gs) w c -> interim (rsp_status (ri_rsp g)) = true).
  { intros gs sw a w c M Rp. apply marks_front in M as (l & h & -> & Il). apply replied_last in Rp as (l' & r0 & E & _ & Fo). unfold news in E. rewrite map_app, app_assoc in E. apply app_inj_tail in E as [E _]. rewrite <- E in Fo. apply Forall_app in Fo as [_ Fo]. rewrite Forall_forall in Fo. apply Fo. exact (in_map ri_rsp _ _ Il). }
  destruct e; try contradiction J; cbn [server_ev asks SOccurs fst snd] in O.
  - destruct O as ((_ & _ & a & k0 & _ & Rp & _) & _). exact (An _ _ _ _ _ J Rp).
  - destruct O as ((_ & _ & a & _ & _ & Rp & _) & _). exact (An _ _ _ _ _ J Rp).
  - destruct J as [[= -> E _]|[]]. now apply negb_false_iff.
Qed.
Lemma front_interim r cc sc t b g s : QARead.Run r cc sc t b -> In (g, false, s) (gives_ t) -> last_ (ri_rsp g) = false.
Proof. intros R I. exact (interim_last _ (front_true _ _ _ _ _ _ _ R I)). Qed.

Section Found.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Local Abbreviation read_of := (read_of cd sd).
Local Abbreviation hop_ev := (hop_ev cd sd).
Local Abbreviation Actual := (Actual cd sd).
Local Abbreviation Began := (Began cd sd).
Local Abbreviation wrote := (wrote cd sd).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Hypothesis Pd : Stops rd.

(** What has been put out in part was begun. *)
Lemma reached_began t s x src : PairR t s -> In (x, src) (gives (F := F) t) -> ri_at x < wrote t -> ri_at x < ends x -> Began t x src.
Proof.
  intros R I L Ne. enough (H : exists u z v, t = u ++ PDown (F := F) (XsWrite z) :: v /\ In (x, src) (gives (F := F) u) /\ wrote u <= ri_at x < wrote u + len z).
  { destruct H as (u & z & v & -> & I' & L'). exists u, z, v. split; [reflexivity|]. split; [exact I'|]. split; [lia|]. lia. }
  clear Ne. induction R as [|t0 s0 e s' R0 IH S]; [destruct I|]. pose proof (wrote_one cd sd t0 e) as Wr. unfold gives in I. rewrite flat_one in I. apply in_app_or in I.
  destruct (Nat.lt_ge_cases (ri_at x) (wrote t0)) as [Z|Z].
  - assert (I0 : In (x, src) (gives (F := F) t0)).
    { destruct I as [I|I]; [exact I|]. exfalso. destruct (given_lie _ _ _ _ _ _ _ _ _ (Jt_step _ _ _ _ _ _ _ _ _ _ _ R0 S)) as [T _]. destruct (given_lie _ _ _ _ _ _ _ _ _ R0) as [T0 Tx]. unfold gives in T. rewrite flat_one, !map_app in T. apply tiles_app in T as [_ T].
      destruct (tiles_low _ _ _ T (in_map IRsp _ _ (in_map fst _ _ I))) as [Lo _]. cbn [fst mi_at] in Lo. apply (f_equal (@List.length _)) in Tx. rewrite length_app in Tx. apply (Nat.lt_irrefl (ri_at x)). refine (Nat.lt_le_trans _ _ _ Z (Nat.le_trans _ _ _ _ Lo)). cbn [Nat.add]. exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (Nat.eq_le_incl _ _ (eq_sym Tx))). }
    destruct (IH I0 Z) as (u & z & v & -> & H). exists u, z, (v ++ [e]). split; [now rewrite <- app_assoc|exact H].
  - destruct e as [e|e srcs| | | | |]; try (cbn in Wr; lia); [|destruct e; try (cbn in Wr; lia); exfalso; inversion S as [|? ? ? ? ? _ Pn _| | |? ? ? In_ _]; [apply Pn; reflexivity|discriminate In_]]. destruct e; try (cbn in Wr; lia). destruct I as [I|[]]. exists t0, v, []. split; [reflexivity|]. split; [exact I|]. cbn in Wr. rewrite app_nil_r in Wr. lia.
Qed.
Lemma put_began t s x src : PairR t s -> Put_out cd sd t x src -> Began t x src.
Proof.
  intros R (t1 & y & t2 & E & I & L). assert (W : wrote t1 + len y <= wrote t).
  { rewrite E. replace (t1 ++ PDown (F := F) (XsWrite y) :: t2) with ((t1 ++ [PDown (F := F) (XsWrite y)]) ++ t2) by (now rewrite <- app_assoc). unfold TRPairs.wrote, down_ev, outs. rewrite !flat_map_app, !length_app. cbn. rewrite app_nil_r. lia. }
  apply (reached_began _ _ _ _ R); [rewrite E; unfold gives; rewrite flat_map_app; apply in_or_app; now left|lia|lia].
Qed.
(** Where the next response begins that an end has not read. *)
Lemma began_wrote t x src : Began t x src -> ri_at x < wrote_ (down_ev (F := F) t).
Proof.
  intros (t1 & y & t2 & -> & _ & _ & L). assert (E : exists n, wrote_ (down_ev (F := F) (t1 ++ PDown (F := F) (XsWrite y) :: t2)) = wrote t1 + (len y + n)).
  { exists (len (outs ToClient (down_ev (F := F) t2))). unfold wrote_, TRPairs.wrote, down_ev. rewrite flat_map_app. unfold outs. rewrite flat_map_app, length_app. f_equal. change (len (y ++ flat_map (put ToClient) (flat_map (ev_down F) t2)) = len y + len (flat_map (put ToClient) (flat_map (ev_down F) t2))). apply length_app. }
  destruct E as (n & ->). lia.
Qed.
Lemma row_end l : forall a z, Row a l z -> a = z \/ exists i a' f s, In (i, a', z, f, s) l /\ a' < z.
Proof.
  induction l as [|[[[[i a'] z'] f] s] l IH]; intros a z H; [now left|]. destruct H as (-> & L & H). right. destruct (IH _ _ H) as [<-|(i1 & a1 & f1 & s1 & I & L1)]; [exists i, a, f, s; split; [now left|exact L]|exists i1, a1, f1, s1; split; [now right|exact L1]].
Qed.
Lemma next_start r cc sc t b : Solid r -> QARead.Run r cc sc t b -> Straight_ t -> Ends_ t -> kpos (fst b) < wrote_ t -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = kpos (fst b).
Proof.
  intros So R St En L0. assert (L : kpos (fst b) < len (bk_back (book_of t))) by (pose proof (sd_len _ _ (sound _ _ _ (so_head _ So) _ _ R)) as Ls; pose proof (state_outs _ _ _ ToClient _ _ R) as Eo; cbn [s_side] in Eo; unfold wrote_ in L0; rewrite <- Eo in L0; lia).
  destruct (gen_at _ _ _ So _ _ _ R L) as (g & l & s & I & Lg). exists g, l, s. split; [exact I|]. destruct (row_end _ _ _ (proj2 (client_counts _ _ _ _ _ R) St)) as [E|(i & a & f & s' & J & La)]; [lia|].
  destruct (Nat.eq_dec (ri_at g) (kpos (fst b))) as [E|N]; [exact E|]. destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (_ & _ & _ & E). lia.
Qed.
Lemma part_some m x h d : RspPart m x h d -> x <> [].
Proof. destruct h as [[[mi st] rs] fs]. intros (x1 & H & _). apply rhead_cut in H as (u & -> & N & _). destruct u; [now destruct N|discriminate]. Qed.
(** A response taken in hand stands where the server put one. *)
Lemma hand_start t s src h : PairR t s -> Straight_ (up_ev (h_conn h) t) -> Ends_ (up_ev (h_conn h) t) -> hand_of cd sd t src = Some h -> exists g l w, In (g, l, w) (gives_ (up_ev (h_conn h) t)) /\ ri_at g = h_at h /\ h_at h < wrote_ (up_ev (h_conn h) t).
Proof.
  intros R St En H. destruct src as [|k|k]; try discriminate H. cbn in H. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (h_view h) as [n r|hd] eqn:V.
  - destruct (read_stays _ _ _ _ _ _ _ _ _ _ _ _ _ R H V) as (e & fin & N). destruct (read_file _ _ (nth_error_In _ _ N)) as (w & J). cbn in J. pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru St J) as Lt. pose proof (proj2 (reach_far _ _ _ (so_head _ Su) _ _ Ru) _ _ _ (file_took _ _ _ _ _ _ J)) as Le.
    destruct (gen_at _ _ _ Su _ _ (h_at h) Ru ltac:(lia)) as (g & l & w' & I & L). exists g, l, w'. split; [exact I|]. split; [exact (proj1 (En _ _ _ _ _ _ _ _ I J ltac:(lia)))|]. pose proof (file_out _ _ _ _ _ _ _ _ _ _ Ru J). lia.
  - destruct (picked_before _ _ _ _ _ _ _ _ _ _ _ R H) as (t1 & t2 & s1 & Et & _ & R1 & (k0 & s0 & Nc & _ & Ok)). rewrite V in Ok. destruct Ok as (_ & _ & _ & Ea & Pa). pose proof (proj1 (qa_pair_up _ _ _ _ _ _ _ _ _ R1) _ _ Nc) as R0.
    assert (Eu : up_ev (h_conn h) t = up_ev (h_conn h) t1 ++ up_ev (h_conn h) (PPick (F := F) h :: t2)) by (rewrite Et; apply flat_map_app). rewrite Eu in *.
    assert (Gi : forall x, In x (gives_ (up_ev (h_conn h) t1)) -> In x (gives_ (up_ev (h_conn h) t1 ++ up_ev (h_conn h) (PPick (F := F) h :: t2)))) by (intros x I; now apply gives_split).
    assert (Fi : forall x, In x (files_ (up_ev (h_conn h) t1)) -> In x (files_ (up_ev (h_conn h) t1 ++ up_ev (h_conn h) (PPick (F := F) h :: t2)))) by (intros x I; unfold files_; rewrite flat_map_app; apply in_or_app; now left).
    assert (Lw : h_at h < wrote_ (up_ev (h_conn h) t1)).
    { pose proof (part_some _ _ _ _ Pa) as Ne. pose proof (proj2 (in_kept _ _ _ _ _ R0)) as Lk. pose proof (proj2 (both_begin _ _ _ _ _ R0)) as (x & Be). pose proof (state_outs _ _ _ ToClient _ _ R0) as Eo. cbn [fst snd s_side] in *.
      apply (f_equal (@List.length _)) in Be. rewrite length_app in Be. unfold wrote_. rewrite <- Eo, Ea. unfold kpos. destruct (c_in k0); [now destruct Ne|cbn [List.length] in *; lia]. }
    assert (Ek : h_at h = kpos (fst (k0, s0))) by exact Ea.
    destruct (next_start _ _ _ _ _ Su R0) as (g & l & w & I & E).
    + unfold Straight_ in *. rewrite forallb_app in St. now apply andb_true_iff in St.
    + intros g l w i a z f w' I J L. destruct (En _ _ _ _ _ _ _ _ (Gi _ I) (Fi _ J) L) as (A & B & C & D). repeat split; auto. pose proof (wrote_more (up_ev (h_conn h) t1) (up_ev (h_conn h) (PPick (F := F) h :: t2))). lia.
    + rewrite Ek in Lw. exact Lw.
    + exists g, l, w. split; [exact (Gi _ I)|]. rewrite Ek in *. split; [exact E|]. pose proof (wrote_more (up_ev (h_conn h) t1) (up_ev (h_conn h) (PPick (F := F) h :: t2))). lia.
Qed.

Lemma actual_hop t s h : PairR t s -> Core (Actual t) -> Core (Wire (hop_ev t h)).
Proof. intros R C. refine (proj1 (core_hops _ _ _ C) h). intros h' m r' W. inversion W. Qed.
(** What is given was given to a request that had been come upon, no other
    request in hand stands there, and what it is made of answers one too. *)
Definition Placed (t : list (pev F)) (s : pst F) : Prop := forall x src h, Began t x src -> hand_of cd sd t src = Some h ->
  (exists a na, nth_error (bk_back (book_of (down_ev (F := F) t))) (ri_at x) = Some (Some (a, na)) /\ forall i v, In (i, v) (holds (F := F) t) -> Stand (down_ev (F := F) t) (p_dn s) i a -> i = ri_group x) /\
  exists b nb, nth_error (bk_back (book_of (up_ev (h_conn h) t))) (h_at h) = Some (Some (b, nb)).
Theorem core_fair t s : PairR t s -> (forall c, Straight_ (up_ev c t)) -> Placed t s -> Core (Actual t) -> Fair cd sd t.
Proof.
  intros R St Pl C. assert (Fh : Fair_hops cd sd t) by (intros h; destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh); exact (core_hop _ _ _ So _ _ Rh (actual_hop _ _ h R C))).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. split; [exact Fh|]. split.
  - intros x src h B H. destruct (Pl _ _ _ B H) as ((a & na & La & One) & b & nb & Lb). destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
    destruct (Fh (Some (h_conn h))) as (Bo & _ & En & _). cbn [TRAcross.hop_ev] in Bo, En. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (hand_start _ _ _ _ R (St _) En H) as (g & lg & sg & Ig & Eg & Wg).
    destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f & Eu & Iu). destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. unfold over_ in Ly.
    destruct (nth_error (on_conn cd sd t (h_conn h)) j) as [z|] eqn:Nz. 2:{ pose proof (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R) as Br. unfold on_conn in Nz. rewrite <- Br, nth_error_map, Nz in Ny. discriminate Ny. }
    assert (y = sd_inst z) as -> by (unfold on_conn in Nz; rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz in Ny; cbn in Ny; congruence).
    exists j, z. split; [exists b, nb; split; [exact Lb|]; intros q Lq; exists (sd_inst z); split; [exact Ny|lia]|]. split; [exact Nz|].
    pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez.
    destruct (k_cross _ C _ _ _ _ (J_answers _ _ None _ _ (W_for _ _ _ _ _ _ Mx La)) (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) ltac:(unfold up_at; rewrite <- Eg; refine (J_answers _ _ (Some (h_conn h)) (false, ri_at g) (true, b) (W_for _ _ _ _ _ _ Ig _)); rewrite Eg; exact Lb)) as [No Ro].
    assert (Pz : up_at (sd_conn z) true (qi_at (sd_inst z)) = spot_on (Some (h_conn h)) (true, b)) by (unfold up_at, spot_on; cbn; now rewrite Ez, Fy).
    destruct (origin_known _ _ _ _ _ _ _ _ _ _ R Iz) as (o & Oz). destruct (sd_src z) as [k|] eqn:Sz; [|destruct No; rewrite <- Pz; apply J_own, A_made; now constructor].
    cbn [origin_of] in *. destruct (nth_error (holds (F := F) t) k) as [[i v]|] eqn:Nh; [|discriminate Oz]. cbn [option_map fst]. do 2 f_equal. apply (One i v (nth_error_In _ _ Nh)).
    destruct (held_before _ _ _ _ _ _ _ _ _ _ _ _ R Nh) as (t1 & t2 & s1 & Et & K & R1 & Sh). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. destruct (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) as [(a' & At) Q1]. specialize (Q1 _ At).
    assert (Ea : down_at true a' = spot_on None (true, a)) by (apply Ro; rewrite <- Pz; apply J_relays, A_made; exact (M_req cd sd t z k i v t1 t2 a' Iz Sz Et K At)).
    unfold down_at, spot_on in Ea. cbn in Ea. injection Ea as <-.
    assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) i v :: t2)) by (rewrite Et; apply flat_map_app). rewrite Ed in Rd |- *.
    exact (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)).
  - intros x src h w g l s0 B H Mx Ig Eg. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). pose proof (gen_some _ _ _ _ _ _ Rd (gives_in _ _ _ _ Mx)) as Lx. pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)) as Lg.
    destruct (Fh (Some (h_conn h))) as (_ & _ & En & _). cbn [TRAcross.hop_ev] in En. destruct (hand_start _ _ _ _ R (St _) En H) as (_ & _ & _ & _ & _ & Wg). assert (Wx : ri_at x < wrote_ (down_ev (F := F) t)) by exact (began_wrote _ _ _ B).
    refine (k_kind _ C _ _ _ _ (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) (J_says _ _ None _ (sent_claim _ _ _ _ Mx Wx)) (J_says _ _ (Some (h_conn h)) _ (sent_claim _ _ _ _ Ig ltac:(cbn [TRAcross.hop_ev]; congruence))) eq_refl _ _ _ eq_refl); [unfold c_at, up_at; cbn; now rewrite Eg|unfold Some_unit; cbn; lia|unfold Some_unit; cbn; lia].
Qed.
(** So on these executions [Fair] is just that nothing is out of step. *)
Theorem fair_is t s : PairR t s -> (forall c, Straight_ (up_ev c t)) -> Placed t s -> (Fair cd sd t <-> Core (Actual t)).
Proof. intros R St Pl. split; [exact (fair_core _ _ _ _ _ _ _ Sd Su Pd _ _ R)|exact (core_fair _ _ R St Pl)]. Qed.

(** What the old interface asks of attribution follows, for any number
    [own]: whatever it finds wrong of that is wrong. *)
Theorem fair_old t s own : PairR t s -> (forall h, Straight_ (hop_ev t h)) -> Fair cd sd t -> DownE cd sd t /\ (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) /\ GivenBack cd sd own t /\ FinalToo cd sd t.
Proof.
  intros R St (Fh & Bt & Fl). assert (Lv : forall h, BoundaryB (hop_ev t h) /\ HopB (hop_ev t h) /\ Level (hop_ev t h)).
  { intros h. destruct (Fh h) as (A & B & E & O). destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh). split; [exact A|]. split; [exact B|]. now apply (level_out _ _ _ So _ _ Rh (St h) E). }
  split; [exact (Lv None)|]. split; [intros c; exact (Lv (Some c))|]. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. split.
  - intros x src h n r Po E. pose proof (put_began _ _ _ _ R Po) as B. destruct (read_hand _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (H & e & fin & N). destruct (read_file _ _ (nth_error_In _ _ N)) as (w & J). cbn in J. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru).
    pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru (St (Some (h_conn h))) J) as Lt. destruct (Bt _ _ _ B H) as (j & z & (a & na & La & Al) & Nz & Oz). destruct (proj1 (proj2 (Fh (Some (h_conn h)))) _ _ _ (h_at h) (file_took _ _ _ _ _ _ J) ltac:(lia)) as (a' & n' & La' & Al'). cbn [TRAcross.hop_ev] in La', Al'. rewrite La in La'. injection La' as <- <-.
    assert (j = h_for h) as -> by (apply (of_one _ _ _ _ _ a _ _ Ru); [apply Al|apply Al']; lia). apply old_numbers. exists z. auto.
  - intros x src h n r B E Ls. destruct (read_hand _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (H & e & fin & N). eexists. split; [exact N|]. cbn. destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
    destruct l; [|rewrite (front_interim _ _ _ _ _ _ _ Rd Mx) in Ls; discriminate Ls]. destruct (read_file _ _ (nth_error_In _ _ N)) as (w' & J). cbn in J. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru (St (Some (h_conn h))) J) as Lt.
    destruct (Fh (Some (h_conn h))) as (_ & _ & En & _). cbn [TRAcross.hop_ev] in En. destruct (hand_start _ _ _ _ R (St (Some (h_conn h))) En H) as (g & lg & sg & Ig & Eg & Wg). pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)). destruct (En _ _ _ _ _ _ _ _ Ig J ltac:(lia)) as (_ & <- & _). exact (Fl _ _ _ _ _ _ _ B H Mx Ig Eg).
Qed.
End Found.
