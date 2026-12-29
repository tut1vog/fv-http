(** * SD-2.0-VI: what the HTTP/1.1 instance finds out of step, is

    The other way round from [TRActual.secure_actual]: where a condition of
    [TRPairs.SafeW] fails, the facts themselves contradict each other
    ([TRActual.ActualDesync]).

    - [found_wire]: for the request boundary, the response's request and the
      connection's state, on any connection;
    - [found_final]: for an interim response handed on as a final one;
    - [found_back]: for a response handed to the wrong request;
    - [found]: these together.

    [Living] and [Consistent] are left out.  The second is about a reading
    of the octets that is given from outside (the parameter [ref]), and
    with a wrong one it fails where nothing is out of step. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TRAcross TRActual.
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
Lemma front_interim r cc sc t b g s : QARead.Run r cc sc t b -> In (g, false, s) (gives_ t) -> last_ (ri_rsp g) = false.
Proof.
  intros R I. apply interim_last. unfold gives_ in I. apply in_flat_map in I as (e & I & J). apply in_split in I as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as ([k v] & b1 & R0 & (O & _)). unfold Asks, SAsks in O.
  assert (An : forall gs sw a w c, In (g, false, s) (marks sw gs) -> HFServerConn.Replied a (map fst (s_pre v) ++ news gs) w c -> interim (rsp_status (ri_rsp g)) = true).
  { intros gs sw a w c M Rp. apply marks_front in M as (l & h & -> & Il). apply replied_last in Rp as (l' & r0 & E & _ & Fo). unfold news in E. rewrite map_app, app_assoc in E. apply app_inj_tail in E as [E _]. rewrite <- E in Fo. apply Forall_app in Fo as [_ Fo]. rewrite Forall_forall in Fo. apply Fo. exact (in_map ri_rsp _ _ Il). }
  destruct e; try contradiction J; cbn [server_ev asks SOccurs fst snd] in O.
  - destruct O as ((_ & _ & a & k0 & _ & Rp & _) & _). exact (An _ _ _ _ _ J Rp).
  - destruct O as ((_ & _ & a & _ & _ & Rp & _) & _). exact (An _ _ _ _ _ J Rp).
  - destruct J as [[= -> E _]|[]]. now apply negb_false_iff.
Qed.

Section Found.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Variable own : nat.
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
Lemma put_began t s x src : PairR t s -> Put_out cd sd t x src -> Began t x src.
Proof.
  intros R (t1 & y & t2 & E & I & L). destruct (Nat.le_gt_cases (wrote t1) (ri_at x)) as [Q|Q]; [exists t1, y, t2; auto|]. rewrite E in R. destruct (joint_at _ _ _ _ _ _ _ _ _ _ _ R) as (s1 & s2 & R1 & _).
  enough (H : exists u z v, t1 = u ++ PDown (F := F) (XsWrite z) :: v /\ In (x, src) (gives (F := F) u) /\ wrote u <= ri_at x < wrote u + len z).
  { destruct H as (u & z & v & -> & I' & L'). exists u, z, (v ++ PDown (F := F) (XsWrite y) :: t2). split; [rewrite E, <- app_assoc; reflexivity|]. split; [exact I'|]. split; [lia|]. unfold ends in *. lia. }
  clear E L R s2 t2 y. induction R1 as [|t0 s0 e s' R0 IH S]; [destruct I|]. pose proof (wrote_one cd sd t0 e) as Wr. unfold gives in I. rewrite flat_one in I. apply in_app_or in I.
  destruct (Nat.lt_ge_cases (ri_at x) (wrote t0)) as [Z|Z].
  - assert (I0 : In (x, src) (gives (F := F) t0)).
    { destruct I as [I|I]; [exact I|]. exfalso. destruct (given_lie _ _ _ _ _ _ _ _ _ (Jt_step _ _ _ _ _ _ _ _ _ _ _ R0 S)) as [T _]. destruct (given_lie _ _ _ _ _ _ _ _ _ R0) as [T0 Tx]. unfold gives in T. rewrite flat_one, !map_app in T. apply tiles_app in T as [_ T].
      destruct (tiles_low _ _ _ T (in_map IRsp _ _ (in_map fst _ _ I))) as [Lo _]. cbn [fst mi_at] in Lo. apply (f_equal (@List.length _)) in Tx. rewrite length_app in Tx. apply (Nat.lt_irrefl (ri_at x)). refine (Nat.lt_le_trans _ _ _ Z (Nat.le_trans _ _ _ _ Lo)). cbn [Nat.add]. exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (Nat.eq_le_incl _ _ (eq_sym Tx))). }
    destruct (IH I0 Z) as (u & z & v & -> & H). exists u, z, (v ++ [e]). split; [now rewrite <- app_assoc|exact H].
  - destruct e as [e|e srcs| | | | |]; try (cbn in Wr; lia); [|destruct e; try (cbn in Wr; lia); exfalso; inversion S as [|? ? ? ? ? _ Pn _| | |? ? ? In_ _]; [apply Pn; reflexivity|discriminate In_]]. destruct e; try (cbn in Wr; lia). destruct I as [I|[]]. exists t0, v, []. split; [reflexivity|]. split; [exact I|]. cbn in Wr. rewrite app_nil_r in Wr. lia.
Qed.

Lemma actual_hop t s h : PairR t s -> Core (Actual t) -> Core (Wire (hop_ev t h)).
Proof. intros R C. refine (proj1 (core_hops _ _ _ C) h). intros h' m r' W. inversion W. Qed.
(** The connections. *)
Theorem found_wire t s h : PairR t s -> Core (Actual t) -> BoundaryB (hop_ev t h) /\ HopB (hop_ev t h) /\ Ends_ (hop_ev t h) /\ (Straight_ (hop_ev t h) -> Level (hop_ev t h)).
Proof.
  intros R C. destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh). destruct (core_hop _ _ _ So _ _ Rh (actual_hop _ _ h R C)) as (A & B & E & O). split; [exact A|]. split; [exact B|]. split; [exact E|]. intros St. now apply (level_out _ _ _ So _ _ Rh St E).
Qed.
(** A final response made of an interim one. *)
Theorem found_final t s : PairR t s -> (forall h, Straight_ (hop_ev t h)) -> Core (Actual t) -> FinalToo cd sd t.
Proof.
  intros R St C x src h n r B E Ls. destruct (read_hand _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (H & e & fin & N). eexists. split; [exact N|]. cbn. destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. destruct l; [|rewrite (front_interim _ _ _ _ _ _ _ Rd Mx) in Ls; discriminate Ls].
  destruct (read_file _ _ (nth_error_In _ _ N)) as (w' & J). cbn in J. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru (St (Some (h_conn h))) J) as Lt. pose proof (gen_some _ _ _ _ _ _ Rd (gives_in _ _ _ _ Mx)) as Lg.
  exact (k_kind _ C _ _ _ _ (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) (J_says _ _ None _ (W_give _ _ _ _ Mx)) (J_says _ _ (Some (h_conn h)) _ (W_file _ _ _ _ _ _ J)) eq_refl eq_refl Lg Lt eq_refl).
Qed.
(** To whom a response goes: the request sent for it was made of the one
    that stands where the one answered does. *)
Theorem found_place t s x src h n r a na : PairR t s -> (forall h, Straight_ (hop_ev t h)) -> Core (Actual t) -> Began t x src -> read_of t src = Some (h, n, r) ->
  nth_error (bk_back (book_of (down_ev (F := F) t))) (ri_at x) = Some (Some (a, na)) ->
  exists z k i v, nth_error (filter (fun y => sd_conn y =? h_conn h) (sends (F := F) t)) (h_for h) = Some z /\ sd_src z = Some k /\ nth_error (holds (F := F) t) k = Some (i, v) /\ Stand (down_ev (F := F) t) (p_dn s) i a.
Proof.
  intros R St C B E La. destruct (read_hand _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (H & e & fin & N). destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd.
  destruct (read_file _ _ (nth_error_In _ _ N)) as (w' & J). cbn in J. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru (St (Some (h_conn h))) J) as Lt.
  destruct (found_wire _ _ (Some (h_conn h)) R C) as (Bo & Ho & En & _). cbn [TRAcross.hop_ev] in Bo, Ho, En. destruct (Ho _ _ _ (h_at h) (file_took _ _ _ _ _ _ J) ltac:(lia)) as (b & nb & Lb & Al).
  destruct (gen_at _ _ _ Su _ _ (h_at h) Ru ltac:(apply nth_error_Some; congruence)) as (g & lg & sg & Ig & Lg). destruct (En _ _ _ _ _ _ _ _ Ig J ltac:(lia)) as (Eg & _ & _).
  destruct (Al b ltac:(lia)) as (y & Ny & Ly). destruct (nth_error (filter (fun y => sd_conn y =? h_conn h) (sends (F := F) t)) (h_for h)) as [z|] eqn:Nz.
  2:{ pose proof (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R) as Br. rewrite <- Br, nth_error_map, Nz in Ny. discriminate Ny. }
  assert (y = sd_inst z) as -> by (rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz in Ny; cbn in Ny; congruence).
  assert (Eb : b = qi_at (sd_inst z)).
  { destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f & Eu & Iu). destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y' & Ny' & Fy & Ly' & _). cbn [c_from c_to] in Fy, Ly'. unfold over_ in Ly'.
    assert (Oj : Of_req (up_ev (h_conn h) t) b (h_for h)) by (exists (sd_inst z); auto). rewrite (of_req_one _ _ _ _ _ _ _ _ Ru Ny' _ Oj ltac:(lia)) in Ny. rewrite Ny in Ny'. injection Ny' as <-. exact Fy. }
  pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez.
  destruct (k_cross _ C _ _ _ _ (J_answers _ _ None _ _ (W_for _ _ _ _ _ _ Mx La)) (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) ltac:(unfold up_at; rewrite <- Eg; refine (J_answers _ _ (Some (h_conn h)) (false, ri_at g) (true, b) (W_for _ _ _ _ _ _ Ig _)); rewrite Eg; exact Lb)) as [No Ro].
  assert (Pz : up_at (sd_conn z) true (qi_at (sd_inst z)) = spot_on (Some (h_conn h)) (true, b)) by (unfold up_at, spot_on; cbn; now rewrite Ez, Eb).
  destruct (sd_src z) as [k|] eqn:Sz; [|destruct No; rewrite <- Pz; apply J_own, A_made; now constructor].
  apply In_nth_error in Iz as (mz & Nmz). assert (Hd : exists i v, nth_error (holds (F := F) t) k = Some (i, v)).
  { destruct (sent_before _ _ _ _ _ _ _ _ _ _ _ R Nmz) as (t1 & e1 & t2 & Et & _ & _ & M). rewrite Sz in M. destruct M as (i & v & Nh & _). exists i, v. rewrite Et. destruct (records_kept F t1 (PSend (sd_conn z) e1 (sd_src z) :: t2)) as (Eh & _). rewrite Eh. exact (nth_kept _ _ _ _ Nh). }
  destruct Hd as (i & v & Nh). destruct (held_before _ _ _ _ _ _ _ _ _ _ _ _ R Nh) as (t1 & t2 & s0 & Et & K & _). exists z, k, i, v. split; [reflexivity|]. split; [exact Sz|]. split; [exact Nh|].
  pose proof R as R'. rewrite Et in R'. destruct (joint_at _ _ _ _ _ _ _ _ _ _ _ R') as (s1 & s2 & R1 & Hs). assert (Sh : shown (p_dn s1) i v) by (inversion Hs as [| | | |? ? ? _ Hp']; subst; inversion Hp'; subst; assumption).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. destruct (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) as [(a' & At) Q1]. specialize (Q1 _ At).
  assert (Ea : down_at true a' = spot_on None (true, a)). { apply Ro. rewrite <- Pz. apply J_relays, A_made. apply (M_req cd sd t z k i v t1 t2 a'); auto. apply (nth_error_In _ _ Nmz). }
  unfold down_at, spot_on in Ea. cbn in Ea. injection Ea as <-.
  assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) i v :: t2)) by (rewrite Et; apply flat_map_app). rewrite Ed in Rd |- *.
  exact (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)).
Qed.
(** The number an exchange has with the intermediary, and the place its
    request stands at: a response was given to a request that had been
    come upon, and of those in hand no other stands there. *)
Definition Placed (t : list (pev F)) (s : pst F) : Prop := forall x src, Began t x src -> exists a na, nth_error (bk_back (book_of (down_ev (F := F) t))) (ri_at x) = Some (Some (a, na)) /\
  forall i v, In (i, v) (holds (F := F) t) -> Stand (down_ev (F := F) t) (p_dn s) i a -> i = ri_group x.
Theorem found_back t s : PairR t s -> (forall h, Straight_ (hop_ev t h)) -> Placed t s -> Core (Actual t) -> GivenBack cd sd own t.
Proof.
  intros R St Pl C x src h n r Po E. pose proof (put_began _ _ _ _ R Po) as B. destruct (Pl _ _ B) as (a & na & La & One). destruct (found_place _ _ _ _ _ _ _ _ _ R St C B E La) as (z & k & i & v & Nz & Sz & Nh & Q).
  exists z. split; [exact Nz|]. rewrite Sz. cbn [for_whom]. rewrite Nh. exact (One _ _ (nth_error_In _ _ Nh) Q).
Qed.
Theorem found t s : PairR t s -> (forall h, Straight_ (hop_ev t h)) -> Placed t s ->
  ~ (DownE cd sd t /\ (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) /\ GivenBack cd sd own t /\ FinalToo cd sd t) -> ActualDesync cd sd t.
Proof.
  intros R St Pl N C. apply N. split; [destruct (found_wire _ _ None R C) as (A & B & _ & D); exact (conj A (conj B (D (St None))))|]. split; [intros c; destruct (found_wire _ _ (Some c) R C) as (A & B & _ & D); exact (conj A (conj B (D (St (Some c)))))|].
  split; [exact (found_back _ _ R St Pl C)|exact (found_final _ _ R St C)].
Qed.
End Found.
