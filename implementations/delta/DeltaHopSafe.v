(** * IV-XI, IV934 to IV938 (file DeltaHopSafe): the observation of a
      connection, and the judgement of a settled one

    [UHfx.hx] puts an HF-X execution of one connection in the form HCC-X
    judges.  [hopV] is the same projection with the two views left open:
    [vq] is what is said of a request (with where its content starts),
    [vr] what is said of a response (with the method it answers).
    [hopV_hx]: with the views of [UHfx] it is [UHfx.hx] itself.  A view is
    the same function at both ends; so whether a view says more or less
    of a message does not touch who wrote it, who read it, for which
    exchange, and in which octets.

    [hop_safe]: a settled ordinary execution is [XOneH1B.HSafe], under
    any full view.  It uses [HSXNormal]'s lemmas on a direction in which
    everything written was read ([NormalDir]); [HSXNormal.NormalObs]
    itself asks for one response an exchange, so the exchanges with a 1xx
    are taken care of here ([one_final]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops.
From FvHttp Require H1Joint SMCore.
From FvHttp Require Import HSXViews HSXObs HSXNormal XOne XOneH1B UHfx.
From IVDelta Require Import DeltaExact DeltaHop.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

Section View.
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin).

Definition wrowV (x : qinst) : span * option nat * hv :=
  ((qi_at x, qi_at x + length (qi_text x)), Some (qi_num x), vq (length (qi_text x) - length (req_body (qi_req x))) (qi_req x)).
Definition trowV (k : taking) : list (span * option nat * hv) :=
  match tk_entry k with
  | Took q => [((tk_from k, tk_to k), Some (tk_num k), vq (tk_to k - tk_from k - length (req_body q)) q)]
  | Refused _ _ => [((tk_from k, tk_to k), Some (tk_num k), blankq)]
  | Idled _ => []
  end.
Definition growV (t : list xev) (g : rinst) : span * option nat * hv := (ri_span g, Some (ri_group g), vr (smeth t (ri_group g)) (ri_rsp g)).
Definition rrowV (t : list xev) (y : reading) : span * option nat * hv := ((rd_from y, rd_to y), Some (rd_owner y), vr (cmeth t (rd_owner y)) (rd_rsp y)).
Definition hopV (t : list xev) : hobs :=
  HObs (BDir (map wrowV (begun t)) (flat_map trowV (takes t)) None true true)
       (BDir (map (growV t) (gens t)) (map (rrowV t) (reads_in t)) None true true)
       []
       (map (fun x => (qi_num x, stage_of (sent_out t x) (c_over t))) (begun t))
       (map (fun x => (qi_num x, stage_of (final_in t (qi_num x)) (c_over t))) (begun t))
       (map (fun k => (tk_num k, Ended)) (takes t) ++ map (fun i => (i, Aborted)) (dropped t))
       (map (fun k => (tk_num k, stage_of (final_out t (tk_num k)) (s_over t))) (takes t) ++
        map (fun i => (i, stage_of (final_out t i) (s_over t))) (dropped t))
       org org (existsb (fun e => match e with XcClose => true | _ => false end) t).
End View.
Theorem hopV_hx t : hopV reqv_at rspv FromHF t = hx t.
Proof. reflexivity. Qed.

(** ** A settled execution *)
Definition Settled (t : list xev) (k : cconn) : Prop :=
  c_wait k = [] /\ length (takes t) = length (begun t) /\ length (reads_in t) = length (gens t).

Lemma calm_dropped t : Forall calm t -> dropped t = [].
Proof. induction 1 as [|e t C _ IH]; [reflexivity|]. unfold dropped in *. cbn [flat_map]. rewrite IH. destruct e; try reflexivity. destruct C. Qed.

(** The final responses, counted: the [i]-th of them stands after [i]. *)
Lemma nth_final l i : i < fins l -> exists m g, nth_error l m = Some g /\ fin_g g = true /\ fins (firstn m l) = i.
Proof.
  revert i. induction l as [|g l IH]; intros i L; [cbn in L; lia|]. unfold fins in L. cbn [filter] in L. destruct (fin_g g) eqn:F.
  - destruct i as [|i]; [exists 0, g; auto|]. cbn [length] in L. assert (Li : i < fins l) by (unfold fins; lia). destruct (IH i Li) as (m & x & N & Fx & E). exists (S m), x.
    split; [exact N|]. split; [exact Fx|]. cbn [firstn]. unfold fins in *. cbn [filter]. rewrite F. cbn [length]. lia.
  - destruct (IH i L) as (m & x & N & Fx & E). exists (S m), x. split; [exact N|]. split; [exact Fx|]. cbn [firstn]. unfold fins in *. cbn [filter]. rewrite F. exact E.
Qed.
Lemma fins_le l n : fins (firstn n l) <= fins l.
Proof. rewrite <- (firstn_skipn n l) at 2. rewrite fins_app. lia. Qed.
Lemma final_once l m1 m2 g1 g2 : nth_error l m1 = Some g1 -> nth_error l m2 = Some g2 -> fin_g g1 = true -> m1 < m2 -> fins (firstn m1 l) < fins (firstn m2 l).
Proof.
  intros N1 _ F L. pose proof (fins_le (firstn m2 l) (S m1)) as Le. rewrite firstn_firstn, Nat.min_l, (firstn_more _ _ _ N1), fins_app in Le by lia.
  unfold fins at 2 in Le. cbn [filter] in Le. rewrite F in Le. cbn [length] in Le. lia.
Qed.

(** ** The octets, as intervals *)
Definition mspan (m : minst) : span := (mi_at m, mi_end m).
Lemma tiles_seq a l : Tiles a l -> (forall m, In m l -> mi_text m <> []) -> Seq (map mspan l).
Proof.
  intros T N. split.
  - revert a T N. induction l as [|x l IH]; intros a T N i j Lij Lj; [cbn in Lj; lia|]. destruct T as [E T]. rewrite length_map in Lj. destruct j as [|j]; [lia|]. destruct i as [|i]; cbn [map nth].
    + destruct (nth_error l j) as [m|] eqn:Nj; [|apply nth_error_None in Nj; cbn in Lj; lia].
      rewrite (nth_indep _ (0, 0) (mspan m)) by (rewrite length_map; cbn in Lj; lia). rewrite map_nth, (nth_error_nth _ _ _ Nj). exact (proj1 (tiles_low _ _ _ T (nth_error_In _ _ Nj))).
    + apply (IH _ T (fun m I => N m (or_intror I))); [lia|rewrite length_map; cbn in Lj; lia].
  - intros j Lj. rewrite length_map in Lj. destruct (nth_error l j) as [m|] eqn:Nj; [|apply nth_error_None in Nj; lia].
    rewrite (nth_indep _ (0, 0) (mspan m)) by (rewrite length_map; lia). rewrite map_nth, (nth_error_nth _ _ _ Nj). cbn. unfold mi_end.
    specialize (N _ (nth_error_In _ _ Nj)). destruct (mi_text m); [contradiction|cbn; lia].
Qed.
Lemma seq_nodup l : Seq l -> NoDup l.
Proof.
  intros [E N]. apply NoDup_nth_error. intros i j Li Eq. assert (Lj : j < length l) by (apply nth_error_Some; rewrite <- Eq; apply nth_error_Some; exact Li).
  assert (Q : nth i l (0, 0) = nth j l (0, 0)) by (destruct (nth_error l i) as [x|] eqn:Ni; [|apply nth_error_None in Ni; lia]; rewrite (nth_error_nth _ _ _ Ni), (nth_error_nth _ _ _ (eq_sym Eq)); reflexivity).
  destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [|exact L|].
  - pose proof (E _ _ L Lj). pose proof (N _ Lj). pose proof (N _ Li). rewrite Q in *. lia.
  - pose proof (E _ _ L Li). pose proof (N _ Lj). pose proof (N _ Li). rewrite Q in *. lia.
Qed.
Lemma begun_full c d t b : XRun c d t b -> forall x, In x (begun t) -> qi_text x <> [].
Proof.
  destruct b as [k s]. intros R. destruct (begun_sent _ _ _ _ _ R) as (us & _ & E & _ & F). rewrite E. clear -F. generalize 0 at 1 as i. generalize 0 as a.
  induction F as [|q u qs us (cl & Nu & _) F IH]; intros a i x I; [destruct I|]. destruct I as [<-|I]; [exact Nu|exact (IH _ _ _ I)].
Qed.

Section Safe.
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin).
Local Notation hopV := (hopV vq vr org).
Variables (c : ccfg) (d : scfg) (t : list xev) (k : cconn) (s : sconn).
Hypothesis R : XRun c d t (k, s).
Hypothesis Od : Ordinary t.
Hypothesis St : Settled t k.

Lemma sk : Kept t k s.
Proof. destruct Od as (C & M & F). exact (ordinary_kept _ _ _ _ _ R C F). Qed.
Lemma st_takes : takes t = map took (begun t).
Proof. rewrite (kp_takes _ _ _ sk), (proj1 (proj2 St)), firstn_all. reflexivity. Qed.
Lemma st_reads : reads_in t = map readof (gens t).
Proof. rewrite (kp_reads _ _ _ sk), (proj2 (proj2 St)), firstn_all. reflexivity. Qed.
Lemma st_fins : fins (gens t) = length (begun t).
Proof.
  pose proof (kp_owner _ _ _ sk) as E. rewrite (proj2 (proj2 St)), firstn_all in E. rewrite <- E. unfold c_owner. rewrite (proj1 St).
  destruct (begun_sent _ _ _ _ _ R) as (us & L & Eb & _). rewrite Eb. cbn [length]. rewrite Nat.sub_0_r. clear -L.
  generalize 0 at 1 as i. generalize 0 as a. revert us L. induction (c_sent k) as [|q qs IH]; intros [|u us] L a i; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. cbn in L. lia.
Qed.
Lemma st_nums : map qi_num (begun t) = seq 0 (length (begun t)).
Proof. destruct (begun_sent _ _ _ _ _ R) as (us & _ & E & _). rewrite E. apply qinsts_nums. Qed.
Lemma st_num i x : nth_error (begun t) i = Some x -> qi_num x = i.
Proof. intros N. exact (proj2 (begun_back _ _ _ _ _ _ _ R N)). Qed.
Lemma st_has i : i < length (begun t) -> exists x, In x (begun t) /\ qi_num x = i.
Proof. intros L. destruct (nth_error (begun t) i) as [x|] eqn:N; [|apply nth_error_None in N; lia]. exists x. split; [exact (nth_error_In _ _ N)|exact (st_num _ _ N)]. Qed.
Lemma st_group g : In g (gens t) -> ri_group g < length (begun t).
Proof. intros I. rewrite <- (proj1 (proj2 St)). exact (kp_said _ _ _ sk _ I). Qed.
Lemma st_method i : smeth t i = cmeth t i.
Proof. unfold smeth, cmeth. rewrite st_takes. induction (begun t) as [|x l IH]; [reflexivity|]. cbn. destruct (qi_num x =? i); [reflexivity|exact IH]. Qed.
Lemma st_some i : i < length (begun t) -> exists m, smeth t i = Some m.
Proof.
  intros L. rewrite st_method. unfold cmeth. destruct (find _ (begun t)) as [x|] eqn:F; [eauto|]. destruct (st_has i L) as (x & I & E).
  pose proof (find_none _ _ F _ I) as X. cbn in X. rewrite E, Nat.eqb_refl in X. discriminate X.
Qed.
(** The final response of an exchange. *)
Lemma st_final i : i < length (begun t) -> exists g, In g (gens t) /\ ri_group g = i /\ fin_g g = true.
Proof.
  intros L. rewrite <- st_fins in L. destruct (nth_final _ _ L) as (m & g & N & F & E). exists g. split; [exact (nth_error_In _ _ N)|]. split; [|exact F].
  rewrite (kp_group _ _ _ sk _ _ N). exact E.
Qed.
Lemma one_final m1 m2 g1 g2 : nth_error (gens t) m1 = Some g1 -> nth_error (gens t) m2 = Some g2 -> ri_group g1 = ri_group g2 -> fin_g g1 = true -> fin_g g2 = true -> m1 = m2.
Proof.
  intros N1 N2 E F1 F2. rewrite (kp_group _ _ _ sk _ _ N1), (kp_group _ _ _ sk _ _ N2) in E.
  destruct (Nat.lt_trichotomy m1 m2) as [L|[L|L]]; [pose proof (final_once _ _ _ _ _ N1 N2 F1 L); lia|exact L|pose proof (final_once _ _ _ _ _ N2 N1 F2 L); lia].
Qed.

Lemma st_rows_q : flat_map (trowV vq) (takes t) = map (wrowV vq) (begun t).
Proof.
  rewrite st_takes. induction (begun t) as [|x l IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold trowV, wrowV, took. cbn [tk_entry tk_from tk_to tk_num app].
  replace (qi_at x + length (qi_text x) - qi_at x) with (length (qi_text x)) by lia. reflexivity.
Qed.
Lemma st_rows_r : map (rrowV vr t) (reads_in t) = map (growV vr t) (gens t).
Proof. rewrite st_reads, map_map. apply map_ext. intros g. unfold rrowV, growV, readof, ri_span. cbn [rd_owner rd_from rd_to rd_rsp]. rewrite st_method. reflexivity. Qed.

Lemma seq_q : Seq (map bsp (map (wrowV vq) (begun t))).
Proof.
  replace (map bsp (map (wrowV vq) (begun t))) with (map mspan (mades ToServer t)) by (rewrite mades_begun, !map_map; reflexivity).
  apply (tiles_seq 0); [exact (proj1 (mades_tile ToServer _ _ _ _ R))|]. rewrite mades_begun. intros m I. apply in_map_iff in I as (x & <- & I). exact (begun_full _ _ _ _ R _ I).
Qed.
Lemma seq_r : Seq (map bsp (map (growV vr t) (gens t))).
Proof.
  replace (map bsp (map (growV vr t) (gens t))) with (map mspan (mades ToClient t)) by (rewrite mades_gens, !map_map; reflexivity).
  apply (tiles_seq 0); [exact (proj1 (mades_tile ToClient _ _ _ _ R))|]. rewrite mades_gens. intros m I. apply in_map_iff in I as (x & <- & I). exact (proj2 (gens_apart _ _ _ _ R) _ I).
Qed.
Lemma normal_q : NormalDir (hq (hopV t)).
Proof. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact st_rows_q|exact (seq_nodup _ seq_q)]. Qed.
Lemma normal_r : NormalDir (hr (hopV t)).
Proof. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact st_rows_r|exact (seq_nodup _ seq_r)]. Qed.

(** ** Everything went out, and everything final came in *)
Lemma out_q x : In x (begun t) -> sent_out t x = true.
Proof.
  intros I. apply Nat.leb_le. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _). destruct (srun_suffix _ _ Rs) as (v & Ev).
  pose proof (kp_spos _ _ _ sk) as P. unfold qpos in P. rewrite (proj1 (proj2 St)), firstn_all2 in P by (rewrite mades_begun, length_map; lia).
  pose proof (begins_le _ _ (ins_outs ToServer _ _ _ _ R)) as Le. rewrite <- (ins_state ToServer _ _ _ _ R) in Le. cbn [r_side snd] in Le.
  pose proof (proj2 (tiles_low 0 (mades ToServer t) (IReq x) (proj1 (mades_tile ToServer _ _ _ _ R)) ltac:(rewrite mades_begun; apply in_map; exact I))) as X.
  unfold mi_end in X. cbn [mi_at mi_text] in X. unfold spos in P. lia.
Qed.
Lemma out_r i : i < length (begun t) -> final_out t i = true.
Proof.
  intros L. destruct (st_final i L) as (g & I & E & F). unfold final_out. apply existsb_exists. exists g. split; [exact I|].
  rewrite E, Nat.eqb_refl. unfold fin_g in F. rewrite F. cbn [andb]. apply Nat.leb_le.
  pose proof (kp_kpos _ _ _ sk) as P. unfold rpos in P. rewrite (proj2 (proj2 St)), firstn_all2 in P by (rewrite mades_gens, length_map; lia).
  pose proof (begins_le _ _ (ins_outs ToClient _ _ _ _ R)) as Le. rewrite <- (ins_state ToClient _ _ _ _ R) in Le. cbn [r_side fst] in Le.
  pose proof (proj2 (tiles_low 0 (mades ToClient t) (IRsp g) (proj1 (mades_tile ToClient _ _ _ _ R)) ltac:(rewrite mades_gens; apply in_map; exact I))) as X.
  unfold mi_end in X. cbn [mi_at mi_text] in X. unfold kpos in P. lia.
Qed.
Lemma in_r i : i < length (begun t) -> final_in t i = true.
Proof.
  intros L. destruct (st_final i L) as (g & I & E & F). unfold final_in. apply existsb_exists. exists (readof g). split; [rewrite st_reads; apply in_map; exact I|].
  cbn [readof rd_owner rd_final]. rewrite E, Nat.eqb_refl. exact F.
Qed.

(** ** The tables *)
Definition ends : list (nat * st) := map (fun i => (i, Ended)) (seq 0 (length (begun t))).
Lemma tab {A : Type} (f : A -> nat) (g : A -> st) l : map f l = seq 0 (length (begun t)) -> (forall x, In x l -> g x = Ended) -> map (fun x => (f x, g x)) l = ends.
Proof. intros E H. unfold ends. rewrite <- E, map_map. apply map_ext_in. intros x I. rewrite (H _ I). reflexivity. Qed.
Lemma num_low x : In x (begun t) -> qi_num x < length (begun t).
Proof. intros I. apply (in_map qi_num) in I. rewrite st_nums in I. apply in_seq in I. lia. Qed.
Lemma tk_nums : map tk_num (takes t) = seq 0 (length (begun t)).
Proof. rewrite st_takes, map_map. exact st_nums. Qed.
Lemma tables : hcq (hopV t) = ends /\ hcr (hopV t) = ends /\ hsq (hopV t) = ends /\ hsr (hopV t) = ends.
Proof.
  cbn [hopV DeltaHopSafe.hopV hcq hcr hsq hsr]. rewrite (calm_dropped _ (proj1 Od)). cbn [map]. rewrite !app_nil_r. repeat split; apply tab; try exact st_nums; try exact tk_nums; intros x I.
  - rewrite (out_q _ I). reflexivity.
  - rewrite (in_r _ (num_low _ I)). reflexivity.
  - reflexivity.
  - rewrite out_r; [reflexivity|]. apply (in_map tk_num) in I. rewrite tk_nums in I. apply in_seq in I. lia.
Qed.
Lemma ends_ended : AllEnded ends.
Proof. intros p I. apply in_map_iff in I as (i & <- & _). reflexivity. Qed.
Lemma ends_fst : map fst ends = seq 0 (length (begun t)).
Proof. unfold ends. rewrite map_map. apply map_id. Qed.
Lemma ends_look i : i < length (begun t) -> lookup ends i = Some Ended.
Proof.
  intros L. assert (I : In (i, Ended) ends) by (unfold ends; apply (in_map (fun i => (i, Ended))), in_seq; lia).
  revert I. generalize ends_ended. unfold lookup. induction ends as [|[a x] l IH]; intros A I; [destruct I|]. cbn. destruct (Nat.eqb_spec a i) as [_|N].
  - exact (f_equal Some (A _ (or_introl eq_refl))).
  - apply IH; [intros p P; exact (A p (or_intror P))|]. destruct I as [I|I]; [injection I as I; contradiction|exact I].
Qed.
Lemma ends_low i x : lookup ends i = Some x -> i < length (begun t).
Proof. intros E. apply lookup_in, (in_map fst) in E. rewrite ends_fst in E. apply in_seq in E. cbn in E. lia. Qed.

Lemma keys_q : map bkey (map (wrowV vq) (begun t)) = map Some (seq 0 (length (begun t))).
Proof. rewrite <- st_nums, !map_map. reflexivity. Qed.
Lemma wk_q : wkeys (rqs (xone (hopV t))) = seq 0 (length (begun t)).
Proof. exact (xwkeys_of (hq (hopV t)) _ keys_q). Qed.
Lemma wk_r i : In i (wkeys (rsp (xone (hopV t)))) -> i < length (begun t).
Proof.
  intros I. apply (proj1 (somes_in _ _)), in_map_iff in I as (y & E & I). cbn [xone rsp] in I. rewrite normal_dir_writes in I. apply in_map_iff in I as ([n x] & <- & I).
  apply indexed_in in I. apply in_map_iff in I as (g & <- & I). cbn in E. injection E as <-. exact (st_group _ I).
Qed.

(** ** The judgement *)
Hypothesis Full_q : forall x, In x (begun t) -> hfull (vq (length (qi_text x) - length (req_body (qi_req x))) (qi_req x)).
Hypothesis Full_r : forall g m, In g (gens t) -> hfull (vr (Some m) (ri_rsp g)).
Hypothesis Meth_r : forall g m, In g (gens t) -> hmeth (vr (Some m) (ri_rsp g)).
Hypothesis Final_r : forall g m, In g (gens t) -> hfinal (vr m (ri_rsp g)) = fin_g g.
Hypothesis Own : org <> Mirrored.

Lemma no_conflict : ~ HConflict (hopV t).
Proof.
  destruct tables as (T1 & T2 & T3 & T4). intros ([C|[Bq|[Br|[Oq|[Or|Cc]]]]] & _).
  - destruct C as [Dq|[Dr|[Orp|[Ef|[Ec|Ec]]]]].
    + exact (normal_dir_noconflict _ normal_q Dq).
    + exact (normal_dir_noconflict _ normal_r Dr).
    + destruct Orp as [(_ & i & Ik & Nk)|(_ & i & Ik & Nk)]; apply Nk.
      * cbn [xone rqs]. rewrite (normal_dir_keys _ normal_q). change (In i (wkeys (rqs (xone (hopV t))))). rewrite wk_q. apply in_seq. pose proof (wk_r _ Ik). lia.
      * cbn [xone rsp] in Ik. rewrite (normal_dir_keys _ normal_r) in Ik. rewrite wk_q. apply in_seq. pose proof (wk_r _ Ik). lia.
    + destruct Ef as (x & y & i & Ix & Iy & Ep & Kx & Ky & Fx & Fy). cbn [xone rsp] in Ix, Iy. rewrite (normal_dir_rows _ normal_r) in Ix, Iy.
      apply in_map_iff in Ix as ([n1 x1] & <- & I1). apply in_map_iff in Iy as ([n2 x2] & <- & I2). cbn [rp rk rv fst snd] in *.
      pose proof (indexed_nth _ _ _ I1) as N1. pose proof (indexed_nth _ _ _ I2) as N2. cbn [hopV DeltaHopSafe.hopV hr bw fst snd] in N1, N2. rewrite nth_error_map in N1, N2.
      destruct (nth_error (gens t) n1) as [g1|] eqn:G1; [|discriminate N1]. destruct (nth_error (gens t) n2) as [g2|] eqn:G2; [|discriminate N2]. injection N1 as <-. injection N2 as <-.
      unfold growV, bkey, bval in *. cbn [fst snd] in *. rewrite Final_r in Fx, Fy by (eapply nth_error_In; eassumption). apply Ep. apply (one_final _ _ _ _ G1 G2); congruence.
    + cbn [xone cq sq] in Ec. rewrite T1 in Ec. exact (all_ended_no_endconflict _ _ ends_ended Ec).
    + cbn [xone cr sr] in Ec. rewrite T4 in Ec. exact (all_ended_no_endconflict _ _ ends_ended Ec).
  - exact (normal_dir_no_boundary _ normal_q Bq).
  - exact (normal_dir_no_boundary _ normal_r Br).
  - exact (normal_dir_no_overlap _ normal_q Oq).
  - exact (normal_dir_no_overlap _ normal_r Or).
  - destruct Cc as (x & [] & _).
Qed.

Lemma st_closed ks : (forall i, In i ks -> i < length (begun t)) -> Closed ends ks.
Proof. intros H i I. exists Ended. split; [exact (ends_look _ (H _ I))|reflexivity]. Qed.

Lemma complete : HComplete (hopV t).
Proof.
  destruct tables as (T1 & T2 & T3 & T4). assert (Lw : forall i, In i (wkeys (rqs (xone (hopV t)))) -> i < length (begun t)) by (intros i I; rewrite wk_q in I; apply in_seq in I; lia).
  assert (Fr : forall x, In x (bw (hr (hopV t))) -> hfull (bval x) /\ hmeth (bval x)).
  { intros x I. apply in_map_iff in I as (g & <- & I). unfold growV, bval. cbn [snd]. destruct (st_some _ (st_group _ I)) as (m & ->). auto. }
  split; [|split].
  - split; [split; exact Own|]. split; [split; reflexivity|]. split; [split; reflexivity|].
    split; [exact (normal_dir_sourced _ normal_q)|]. split; [exact (normal_dir_sourced _ normal_r)|].
    split; [exact (normal_dir_traced _ normal_q)|]. split; [exact (normal_dir_traced _ normal_r)|].
    split; [apply (normal_dir_full _ normal_q)|apply (normal_dir_full _ normal_r); intros x I; exact (proj1 (Fr x I))].
    intros x I. apply in_map_iff in I as (y & <- & I). exact (Full_q _ I).
  - split.
    + intros y Iy _. cbn [xone rsp] in Iy. rewrite normal_dir_writes in Iy. apply in_map_iff in Iy as (p & <- & Ip). destruct p as [pn px]. cbn [wv fst snd].
      exact (proj2 (Fr _ (indexed_in _ _ _ Ip))).
    + intros x Ix _. cbn [xone rsp] in Ix. rewrite (normal_dir_rows _ normal_r) in Ix. apply in_map_iff in Ix as (p & <- & Ip). destruct p as [pn px]. cbn [rv fst snd].
      exact (proj2 (Fr _ (indexed_in _ _ _ Ip))).
  - unfold HFinished. cbv zeta. cbn [xone cq cr sq sr]. rewrite T1, T2, T3, T4.
    split; [exact (st_closed _ Lw)|]. split; [exact (st_closed _ Lw)|].
    split.
    { intros i I. left. split; [cbn [xone rqs]; rewrite (normal_dir_keys _ normal_q); exact I|].
      split; apply st_closed; intros j [<-|[]]; exact (Lw _ I). }
    split; [intros y Iy; left; exact (normal_dir_taken _ y normal_q Iy)|]. split; [intros y Iy; left; exact (normal_dir_taken _ y normal_r Iy)|].
    split; [|split; reflexivity].
    intros i E. destruct (st_final i (ends_low _ _ E)) as (g & I & Eg & Fg).
    destruct (normal_dir_take_of _ (growV vr t g) normal_r (in_map _ _ _ I)) as (y & Iy & Ky & Vy). exists y. split; [exact Iy|].
    split; [rewrite Ky; cbn; rewrite Eg; reflexivity|]. rewrite Vy. cbn [growV bval snd]. rewrite (Final_r _ _ I). exact Fg.
Qed.

Lemma well_formed : HWF (hopV t).
Proof.
  destruct tables as (T1 & T2 & T3 & T4). split; [|split].
  - apply (xobs_wf_crit _ (length (begun t)) (length (begun t))); try reflexivity; try (rewrite ?T1, ?T2, ?T3, ?T4; exact ends_fst).
    + exact keys_q.
    + cbn [hopV DeltaHopSafe.hopV hq br]. rewrite st_rows_q. exact keys_q.
  - split; [exact seq_q|]. split; [cbn [hopV DeltaHopSafe.hopV hq br]; rewrite st_rows_q; exact seq_q|intros p E; discriminate E].
  - split; [exact seq_r|]. split; [cbn [hopV DeltaHopSafe.hopV hr br]; rewrite st_rows_r; exact seq_r|intros p E; discriminate E].
Qed.

Theorem hop_safe : HSafe (hopV t).
Proof. exact (conj well_formed (conj no_conflict complete)). Qed.
End Safe.
