(** * SD-TR: what HCC-X v0.2 sees of a gateway that makes representations (TR63)

    The observation is the one that v0.2 is given: the records of the hop
    to the origin are read off HF's events ([hop_is]), those of the
    gateway off its answers, and of a made representation the length
    only.  [fconf_is] says which answers v0.2 finds wrong, [fsafe_is]
    which executions it finds Safe. *)
From Stdlib Require Import List Bool Arith Lia Finite.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst
  XOneView XOne XOneH1B XTwo TREnd TRRep TRConv TRJoint TRMake.
From FvHttp Require H1Joint SMCore UHfx UBegun UObsC UObsD UFinalI UV02T UV02U UV02 UCand UCand2 UViewC UBoundOK UConsume UConvR UConvR3 UConvR4 UConvR5 UTargetRT XOneH13 XOneH1Ex.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation J := UV02T.J21q.
Local Abbreviation Jr := UConvR5.J21r.
Local Abbreviation brow_ := (nat * nat * option nat * hv)%type.

(** ** A direction of which each side has all, in order *)
Lemma nth_seq_map {A} (f : nat -> A) n j d : j < n -> nth j (map f (seq 0 n)) d = f j.
Proof. intros L. rewrite (nth_indep _ d (f 0)) by (rewrite length_map, length_seq; exact L). rewrite map_nth, seq_nth by exact L. reflexivity. Qed.
Lemma in_seq_map {A} (f : nat -> A) n x : In x (map f (seq 0 n)) <-> exists j, j < n /\ x = f j.
Proof. rewrite in_map_iff. split; [intros (j & <- & I); apply in_seq in I; exists j; split; [lia|reflexivity]|intros (j & L & ->); exists j; split; [reflexivity|apply in_seq; lia]]. Qed.
Lemma indexed_seq {A} (f : nat -> A) n : indexed (map f (seq 0 n)) = map (fun j => (j, f j)) (seq 0 n).
Proof. unfold indexed. rewrite length_map, length_seq. generalize 0 as b. induction n as [|n IH]; intros b; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Lemma nodup_seq_map {A} (f : nat -> A) n : (forall i j, i < n -> j < n -> f i = f j -> i = j) -> NoDup (map f (seq 0 n)).
Proof.
  intros H. induction n as [|n IH]; [constructor|]. rewrite seq_last, map_app. apply nodup_snoc; [apply IH; intros i j Li Lj; apply H; lia|]. intros I. apply in_seq_map in I as (j & L & E). apply H in E; lia.
Qed.
Lemma somes_all {A} (f : A -> nat) l : somes (map (fun x => Some (f x)) l) = map f l.
Proof. induction l; [reflexivity|]. cbn. now f_equal. Qed.
Lemma dec_inj n k : H1Ser.dec n = H1Ser.dec k -> n = k.
Proof. intros E. rewrite <- (proj2 (H1Ser.dec_ok n)), E. apply H1Ser.dec_ok. Qed.
Lemma o_inj (o : nat -> nat) n (Up : forall i j, i < j <= n -> o i < o j) i j : i < n -> j < n -> o i = o j -> i = j.
Proof. intros Li Lj E. destruct (Nat.lt_trichotomy i j) as [K|[K|K]]; [pose proof (Up i j ltac:(lia)); lia|exact K|pose proof (Up j i ltac:(lia)); lia]. Qed.
Lemma o_mono (o : nat -> nat) n (Up : forall i j, i < j <= n -> o i < o j) i j : i <= j <= n -> o i <= o j.
Proof. intros L. destruct (Nat.eq_dec i j) as [->|N]; [lia|]. pose proof (Up i j ltac:(lia)). lia. Qed.
Lemma singles {A} (l : list A) : flat_map (fun x => [x]) l = l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma firsts_of (l : list nat) : forall b, map fst (combine l (seq b (len l))) = l.
Proof. induction l as [|a l IH]; intros b; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Section Neat.
Variables (o : nat -> nat) (v : nat -> hv) (n m : nat).
Hypothesis Up : forall i j, i < j <= n -> o i < o j.
Hypothesis Le : m <= n.
Definition row j : brow_ := ((o j, o (S j)), Some j, v j).
Definition neat := BDir (map row (seq 0 n)) (map row (seq 0 m)) None true true.
Definition neat_x : @dir hv := Dir (map (fun j => Wr (0, j) (Some j) (v j)) (seq 0 n)) (map (fun j => Rd j (Some j) (Some (0, j)) (v j)) (seq 0 m)) true true.
Theorem neat_dir : xdir neat = neat_x.
Proof.
  unfold xdir, neat, neat_x. cbn [bw br bp bwc brc]. rewrite app_nil_r, !indexed_seq, !map_map. f_equal. apply map_ext_in. intros j I. apply in_seq in I. cbn [fst snd]. f_equal. unfold srcof. rewrite indexed_seq.
  rewrite (find_seq _ _ _ j); [reflexivity|lia|now apply span_eqb_ok|]. intros i Li E. apply span_eqb_ok in E. injection E as E _. apply (o_inj _ _ Up); [exact Li|lia|exact E].
Qed.
Lemma neat_spans k : k <= n -> H1Joint.Excl (map bsp (map row (seq 0 k))) /\ SMCore.NonEmptyReads (map bsp (map row (seq 0 k))).
Proof.
  intros L. rewrite map_map. split.
  - intros i j Lt Lj. rewrite length_map, length_seq in Lj. rewrite !nth_seq_map by lia. cbn. apply (o_mono _ _ Up). lia.
  - intros j Lj. rewrite length_map, length_seq in Lj. rewrite nth_seq_map by lia. cbn. apply Up. lia.
Qed.
Theorem neat_seq : BSeq neat.
Proof. split; [now apply neat_spans|]. split; [now apply neat_spans|]. intros p E. discriminate E. Qed.
Theorem neat_bound : ~ XOneH1B.Boundary neat.
Proof.
  intros (_ & [(x & I & N)|(p & E & _)]); [|discriminate E]. apply in_seq_map in I as (j & L & ->). apply N. unfold neat. cbn [bw]. rewrite map_map. apply in_seq_map. exists j. split; [lia|reflexivity].
Qed.
Theorem neat_lap : ~ Overlap neat.
Proof. intros (p & x & E & _). discriminate E. Qed.
Theorem neat_wf : DirWF neat_x.
Proof. split; cbn; rewrite map_map; cbn; apply nodup_seq_map; intros i j _ _ E; [now injection E|exact E]. Qed.
Theorem neat_clean : ~ DirConflict hok neat_x.
Proof.
  apply noconf_dir; [exact (proj1 neat_wf)| |].
  - intros x y i X Y Sx Sy. cbn in X, Y. apply in_seq_map in X as (a & _ & ->). apply in_seq_map in Y as (b & _ & ->). cbn in *. congruence.
  - intros x X. cbn in X. apply in_seq_map in X as (a & L & ->). left. exists (Wr (0, a) (Some a) (v a)). cbn. split; [apply in_seq_map; exists a; split; [lia|reflexivity]|]. repeat (split; [reflexivity|]). apply hok_refl.
Qed.
Lemma neat_wkeys : wkeys neat_x = seq 0 n.
Proof. unfold wkeys. cbn. rewrite map_map. cbn. rewrite (somes_all (fun j => j)). apply map_id. Qed.
Lemma neat_rkeys : rkeys neat_x = seq 0 m.
Proof. unfold rkeys. cbn. rewrite map_map. cbn. rewrite (somes_all (fun j => j)). apply map_id. Qed.
End Neat.

Ltac same_key := match goal with |- context [iid_dec ?a ?b] => destruct (iid_dec a b) as [Ek|Ek] end.
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation jobq := (TRMake.jobq jobs).
Local Abbreviation jobr := (TRMake.jobr jobs site).
Local Abbreviation offq := (TRMake.offq jobs).
Local Abbreviation offr := (TRMake.offr jobs site).
Local Abbreviation Shape := (TRMake.Shape jobs site able).
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).

(** ** The observation *)
Section Obs.
(** [known]: whether what the gateway read of the responses of the origin
    is on record.  It is, but for [dim] below, where these records say
    nothing. *)
Variable known : bool.
Variable e : ex.
Local Abbreviation at_ j := (nth j (x_sent e) 0).
Definition qv i : view1 := h1req XOneH13.cx1 (jobq i).
Definition hqv j : hv := UHfx.reqv_at (qlen jobs (at_ j) - len (req_body (jobq (at_ j)))) (jobq (at_ j)).
Definition hrv j : hv := if known then XOneH1Ex.rspv (Some (req_method (jobq (at_ j)))) (jobr (at_ j)) else dark.
Definition going (b : bool) : st := if b then Ended else Going.
Definition hop_b : hobs := HObs (neat (offq e) hqv (len (x_sent e)) (x_served e)) (neat (offr e) hrv (x_served e) (x_got e)) []
  (map (fun j => (j, Ended)) (seq 0 (len (x_sent e)))) (map (fun j => (j, going (j <? x_got e))) (seq 0 (len (x_sent e))))
  (map (fun j => (j, Ended)) (seq 0 (x_served e))) (map (fun j => (j, Ended)) (seq 0 (x_served e))) FromHF FromHF false.
Definition has_answer i : bool := existsb (fun g => gv_to g =? i) (x_given e).
Definition asked_ : list (@wrec view1) := map (fun i => Wr (i, 0) (Some i) (qv i)) (x_sent e).
Definition told_ : list (@wrec view1) := map (fun g => Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))) (x_given e).
Definition stages (f : nat -> bool) := map (fun i => (i, going (f i))) (x_sent e).
Definition hop_a : @obs view1 := Obs (Dir asked_ (delivered asked_) true true) (Dir told_ (delivered told_) true true) (stages (fun _ => true)) (stages has_answer) (stages (fun _ => true)) (stages has_answer) External External.
Definition both : two (@obs view1) hobs := Two hop_a hop_b (combine (x_sent e) (seq 0 (len (x_sent e)))) true [] (map (fun g => ((gv_to g, 0), Relayed (0, gv_from g))) (x_given e)) true [] [].
Definition log_of : list (iid * nat) := flat_map (fun g => match log_len (gv_op g) with Some n => [((gv_to g, 0), n)] | None => [] end) (x_given e).
Definition see_ (seal : bool) : UFinalI.obsF := UFinalI.ObsF (UObsC.ObsC (UObsD.ObsD both (map (fun g => UBegun.BRow (gv_to g) (UBegun.BRelay (gv_from g) (Some (0, gv_from g))) [] true false) (x_given e))
  (map (fun i => UObsD.SRow i (has_answer i) true (has_answer i)) (x_sent e)) [] []) log_of) seal false.
End Obs.
Definition see := see_ true.
Definition dim := see_ false.

(** The records of the hop to the origin are the ones read off the events. *)
Lemma all_begun e h : Realizes e h -> begun (wire 0 h) = map (fun j => mkQinst j (jobq (nth j (x_sent e) 0)) (ser (jobq (nth j (x_sent e) 0))) (offq e j)) (seq 0 (len (x_sent e))).
Proof.
  induction 1 as [|e h m e' R IH St]; [reflexivity|]. unfold begun in *. rewrite wire_app, wire_one, flat_map_app, IH. destruct St as [e i L N|e L|e L|e g T N L A]; cbn [turn_of tn_wire on_wire flat_map fst snd Nat.eqb app ev_begun x_sent]; rewrite ?app_nil_r; try reflexivity.
  rewrite length_app, Nat.add_1_r, seq_last, map_app. f_equal; [apply map_seq_ext; intros j Lj; unfold TRMake.offq; cbn [x_sent]; now rewrite nth_more, off_app by lia|].
  cbn [map]. unfold TRMake.offq. cbn [x_sent]. rewrite app_nth2, Nat.sub_diag, off_app by lia. reflexivity.
Qed.
Lemma all_takes e h : Realizes e h -> takes (wire 0 h) = map (fun j => mkTaking j (Took (jobq (nth j (x_sent e) 0))) (offq e j) (offq e (S j))) (seq 0 (x_served e)).
Proof.
  induction 1 as [|e h m e' R IH St]; [reflexivity|]. pose proof (sh_served _ _ _ _ (shape_of _ _ _ _ _ R)) as L1. unfold takes in *. rewrite wire_app, wire_one, flat_map_app, IH. destruct St as [e i L N|e L|e L|e g T N L A]; cbn [turn_of tn_wire on_wire flat_map fst snd Nat.eqb app ev_takes x_sent x_served]; rewrite ?app_nil_r; try reflexivity.
  - apply map_seq_ext. intros j Lj. unfold TRMake.offq. cbn [x_sent]. now rewrite nth_more, !off_app by lia.
  - rewrite seq_last, map_app. cbn [map]. do 2 f_equal. destruct (sent_nth e _ L) as (i & E & ->). f_equal. symmetry. exact (offq_S _ _ _ _ E).
Qed.
Lemma all_gens e h : Realizes e h -> gens (wire 0 h) = map (fun j => mkRinst j 0 (jobr (nth j (x_sent e) 0)) (RSer.rser (jobr (nth j (x_sent e) 0))) (offr e j)) (seq 0 (x_served e)).
Proof.
  induction 1 as [|e h m e' R IH St]; [reflexivity|]. pose proof (sh_served _ _ _ _ (shape_of _ _ _ _ _ R)) as L1. unfold gens in *. rewrite wire_app, wire_one, flat_map_app, IH. destruct St as [e i L N|e L|e L|e g T N L A]; cbn [turn_of tn_wire on_wire flat_map fst snd Nat.eqb app ev_gens x_sent x_served]; rewrite ?app_nil_r; try reflexivity.
  - apply map_seq_ext. intros j Lj. unfold TRMake.offr. cbn [x_sent]. now rewrite nth_more, !off_app by lia.
  - rewrite seq_last, map_app. reflexivity.
Qed.
Theorem hop_is e h : Realizes e h -> hq (UHfx.hx (wire 0 h)) = hq (hop_b true e) /\ hr (UHfx.hx (wire 0 h)) = hr (hop_b true e).
Proof.
  intros R. pose proof (shape_of _ _ _ _ _ R) as Sh. pose proof (sh_served _ _ _ _ Sh) as L1. pose proof (sh_got _ _ _ _ Sh) as L2.
  assert (Sq : forall j, j < len (x_sent e) -> offq e j + len (ser (jobq (nth j (x_sent e) 0))) = offq e (S j)) by (intros j L; destruct (sent_nth e j L) as (i & E & ->); symmetry; exact (offq_S _ _ _ _ E)).
  assert (Sr : forall j, j < len (x_sent e) -> offr e j + len (RSer.rser (jobr (nth j (x_sent e) 0))) = offr e (S j)) by (intros j L; destruct (sent_nth e j L) as (i & E & ->); symmetry; exact (offr_S _ _ _ _ _ E)).
  unfold UHfx.hx. cbn [hq hr hop_b]. unfold neat. split; f_equal.
  - rewrite (all_begun _ _ R), map_map. apply map_seq_ext. intros j L. unfold UHfx.wrow, row, hqv, qlen. cbn [qi_at qi_text qi_num qi_req]. now rewrite Sq.
  - rewrite (all_takes _ _ R), flat_map_concat_map, map_map. unfold UHfx.trow. cbn [tk_entry tk_from tk_to tk_num]. rewrite <- (map_map (fun j => ((offq e j, offq e (S j)), Some j, UHfx.reqv_at (offq e (S j) - offq e j - len (req_body (jobq (nth j (x_sent e) 0)))) (jobq (nth j (x_sent e) 0)))) (fun x => [x])), <- flat_map_concat_map.
    rewrite singles. apply map_seq_ext. intros j L. unfold row, hqv, qlen. rewrite <- (Sq j) by lia. now rewrite (Nat.add_comm (offq e j)), Nat.add_sub.
  - rewrite (all_gens _ _ R), map_map. apply map_seq_ext. intros j L. unfold UHfx.grow, row, hrv, ri_span. cbn [ri_at ri_text ri_group ri_rsp]. rewrite Sr by lia. f_equal. unfold UHfx.rspv, UHfx.smeth. f_equal.
    rewrite (all_takes _ _ R). rewrite (find_seq _ _ _ j L); [reflexivity|apply Nat.eqb_refl|]. intros i _ E. now apply Nat.eqb_eq in E.
  - rewrite (says_reads _ _ _ _ _ R), map_map. apply map_seq_ext. intros j L. unfold UHfx.rrow, row, hrv. cbn [rd_owner rd_rsp rd_from rd_to]. f_equal. unfold UHfx.rspv, UHfx.cmeth. f_equal.
    rewrite (all_begun _ _ R). rewrite (find_seq _ _ _ j) by (try lia; try apply Nat.eqb_refl; intros i _ E; now apply Nat.eqb_eq in E). reflexivity.
Qed.

(** ** What v0.2 can find wrong *)
Section Judged.
Variable known : bool.
Variable e : ex.
Hypothesis Sh : Shape e.
Lemma up_q i j : i < j <= len (x_sent e) -> offq e i < offq e j.
Proof. intros L. apply off_lt; [intros k I; exact (qpos _ _ _ P _ Sh _ I)|lia]. Qed.
Lemma up_r i j : i < j <= x_served e -> offr e i < offr e j.
Proof. intros L. pose proof (sh_served _ _ _ _ Sh). apply off_lt; [intros k I; exact (rpos _ _ _ P _ Sh _ I)|lia]. Qed.
Lemma keys_len (l : list nat) (g : nat -> st) k s : lookup (map (fun j => (j, g j)) l) k = Some s -> s = g k /\ In k l.
Proof. intros E. apply lookup_in in E. apply in_map_iff in E as (j & [= -> <-] & I). auto. Qed.
Lemma lookup_there (l : list nat) (g : nat -> st) k : In k l -> lookup (map (fun j => (j, g j)) l) k = Some (g k).
Proof.
  intros I. unfold lookup. induction l as [|j l IH]; [destruct I|]. cbn. destruct (Nat.eqb_spec j k) as [->|N]; [reflexivity|]. destruct I as [->|I]; [congruence|exact (IH I)].
Qed.
Theorem hop_b_x : xone (hop_b known e) = Obs (neat_x (hqv e) (len (x_sent e)) (x_served e)) (neat_x (hrv known e) (x_served e) (x_got e)) (hcq (hop_b known e)) (hcr (hop_b known e)) (hsq (hop_b known e)) (hsr (hop_b known e)) FromHF FromHF.
Proof. unfold xone. cbn [hop_b hq hr hcq hcr hsq hsr hpc hps]. rewrite !neat_dir; [reflexivity|exact up_r|exact (sh_got _ _ _ _ Sh)|exact up_q|exact (sh_served _ _ _ _ Sh)]. Qed.
Theorem hop_b_none : ~ HConflict0 (hop_b known e).
Proof.
  pose proof (sh_served _ _ _ _ Sh) as L1. pose proof (sh_got _ _ _ _ Sh) as L2. intros C.
    destruct C as [C|[C|[C|[C|[C|(c & [] & _)]]]]]; [|revert C; apply neat_bound; lia|revert C; apply neat_bound; lia|exact (neat_lap _ _ _ _ C)|exact (neat_lap _ _ _ _ C)].
    rewrite hop_b_x in C. unfold Conflict in C. cbn [rqs rsp cq cr sq sr] in C. destruct C as [C|[C|[C|[C|[C|C]]]]].
    + exact (neat_clean _ _ _ L1 C).
    + exact (neat_clean _ _ _ L2 C).
    + unfold XOne.Orphan in C. cbn [rqs rsp] in C. rewrite !neat_wkeys, !neat_rkeys in C. destruct C as [(_ & k & I & N)|(_ & k & I & N)]; apply N; rewrite in_seq in *; lia.
    + destruct C as (x & y & k & X & Y & Np & Kx & Ky & _). cbn in X, Y. apply in_seq_map in X as (a & _ & ->). apply in_seq_map in Y as (b & _ & ->). cbn in *. congruence.
    + destruct C as (k & s & R & W & N). cbn in R, W. apply (keys_len _ (fun _ => Ended)) in W as [-> _]. now apply N.
    + destruct C as (k & s & R & W & N). cbn in R, W. apply (keys_len _ (fun _ => Ended)) in W as [-> _]. now apply N.
Qed.
Theorem hop_b_same : ~ UCand.SameStartD (hop_b known e).
Proof.
  pose proof (sh_served _ _ _ _ Sh) as L1. intros (y & x & Iy & Ix & E & N).
    cbn in Iy, Ix. apply in_seq_map in Iy as (a & La & ->). apply in_seq_map in Ix as (b & Lb & ->). unfold row, bsp in E, N. cbn [fst snd] in E, N. apply N. replace b with a; [reflexivity|]. symmetry. refine (o_inj _ _ up_q _ _ _ _ E); lia.
Qed.
Theorem hop_b_clean : ~ UV02.QConflict (hop_b known e).
Proof. intros [[C _]|C]; [exact (hop_b_none C)|exact (hop_b_same C)]. Qed.
Theorem hop_b_bound : UBoundOK.HBoundOK (hop_b known e).
Proof.
  pose proof (sh_served _ _ _ _ Sh) as L1.
  assert (K : forall x y, In x (br (hq (hop_b known e))) -> In y (bw (hq (hop_b known e))) -> fst (bsp y) <= fst (bsp x) < snd (bsp y) -> bsp x = bsp y).
  { intros x y X Y L. cbn in X, Y. apply in_seq_map in X as (a & La & ->). apply in_seq_map in Y as (b & Lb & ->). unfold row, bsp in *. cbn [fst snd] in *. replace a with b; [reflexivity|]. destruct (Nat.lt_trichotomy a b) as [Q|[Q|Q]]; [pose proof (up_q a b ltac:(lia)); lia|congruence|].
    pose proof (o_mono _ _ up_q (S b) a ltac:(lia)). lia. }
  split; [split|].
  - intros x X. unfold UConsume.taken in X. cbn [hop_b hq neat bp] in X. rewrite app_nil_r in X. cbn in X. apply in_seq_map in X as (a & La & ->). exists (row (offq e) (hqv e) a). split; [cbn; apply in_seq_map; exists a; split; [lia|reflexivity]|reflexivity].
  - intros x y X Y L. unfold UConsume.taken in X. cbn [hop_b hq neat bp] in X. rewrite app_nil_r in X. rewrite (K x y X Y L). lia.
  - intros x y X Y L. now rewrite (K x y X Y L).
Qed.
Theorem hop_a_clean : ~ Conflict vok1 final1 (hop_a e).
Proof.
  assert (N1 : NoDup (map wi (asked_ e))).
  { unfold asked_. rewrite map_map. cbn. apply Finite.Injective_map_NoDup; [intros a b E; now injection E|exact (sh_once _ _ _ _ Sh)]. }
  assert (N2 : NoDup (map wi (told_ e))).
  { unfold told_. rewrite map_map. cbn. rewrite <- (map_map gv_to (fun i => (i, 0))). apply Finite.Injective_map_NoDup; [intros a b E; now injection E|exact (sh_one _ _ _ _ Sh)]. }
  assert (Kq : forall k, In k (rkeys (Dir (asked_ e) (delivered (asked_ e)) true true)) <-> In k (x_sent e)).
  { intros k. unfold rkeys. rewrite somes_in. cbn [r]. rewrite in_map_iff. split.
    - intros (x & E & I). apply delivered_in in I as (n & y & I & ->). apply indexed_in in I. apply in_map_iff in I as (i & <- & I). cbn in E. now injection E as ->.
    - intros I. assert (I' : In (Wr (k, 0) (Some k) (qv k)) (asked_ e)) by (apply in_map_iff; eauto). apply In_nth_error in I' as (n & En). exists (Rd n (Some k) (Some (k, 0)) (qv k)). split; [reflexivity|]. unfold delivered. apply in_map_iff. exists (n, Wr (k, 0) (Some k) (qv k)). split; [reflexivity|now apply indexed_of_nth]. }
  assert (Kw : forall k, In k (wkeys (Dir (asked_ e) (delivered (asked_ e)) true true)) <-> In k (x_sent e)).
  { intros k. unfold wkeys. cbn [w]. unfold asked_. rewrite map_map. cbn. rewrite (somes_all (fun j => j)), map_id. reflexivity. }
  intros [C|[C|[C|[C|[C|C]]]]].
  - exact (delivered_noconf _ vok1_refl _ _ _ N1 C).
  - exact (delivered_noconf _ vok1_refl _ _ _ N2 C).
  - unfold XOne.Orphan in C. cbn [hop_a rqs rsp] in C. destruct C as [(_ & k & I & N)|(_ & k & I & N)]; apply N; [apply Kq|apply Kw].
    + unfold wkeys in I. cbn [w] in I. unfold told_ in I. rewrite map_map in I. cbn in I. rewrite somes_all in I. apply in_map_iff in I as (g & <- & I). exact (sh_to _ _ _ _ Sh _ I).
    + unfold rkeys in I. rewrite somes_in in I. cbn [r] in I. apply in_map_iff in I as (x & E & I). apply delivered_in in I as (n & y & I & ->). apply indexed_in in I. apply in_map_iff in I as (g & <- & I). cbn in E. injection E as <-. exact (sh_to _ _ _ _ Sh _ I).
  - destruct C as (x & y & k & X & Y & Np & Kx & Ky & _). cbn [hop_a rsp r] in X, Y. apply delivered_in in X as (n & a & A & ->). apply delivered_in in Y as (m & b & B & ->). cbn in *. apply Np. apply indexed_nth in A, B.
    apply (proj1 (NoDup_nth_error _) N2); [rewrite length_map; apply nth_error_Some; now rewrite A|]. rewrite !nth_error_map, A, B. cbn. pose proof (nth_error_In _ _ A) as Ia. pose proof (nth_error_In _ _ B) as Ib. apply in_map_iff in Ia as (g & <- & _). apply in_map_iff in Ib as (g' & <- & _). cbn in *. congruence.
  - destruct C as (k & s & _ & W & N). apply (keys_len _ (fun _ => Ended)) in W as [-> _]. now apply N.
  - destruct C as (k & s & R & W & N). cbn [hop_a sr cr] in R, W. unfold stages in *. rewrite R in W. injection W as <-. now apply N.
Qed.

(** *** The records of the gateway *)
Lemma fq_in i j : In (i, j) (fq (both known e)) <-> nth_error (x_sent e) j = Some i.
Proof.
  cbn [both fq]. split.
  - intros I. apply (in_map (fun p => (snd p, fst p))) in I. assert (S : forall (l : list nat) b, map (fun p => (snd p, fst p)) (combine l (seq b (len l))) = combine (seq b (len l)) l) by (induction l as [|x l IH]; intros b; [reflexivity|cbn; f_equal; apply IH]).
    rewrite S in I. exact (indexed_nth _ _ _ I).
  - intros E. apply indexed_of_nth in E. unfold indexed in E. apply (in_map (fun p => (snd p, fst p))) in E. assert (S : forall (l : list nat) b, map (fun p => (snd p, fst p)) (combine (seq b (len l)) l) = combine l (seq b (len l))) by (induction l as [|x l IH]; intros b; [reflexivity|cbn; f_equal; apply IH]).
    now rewrite S in E.
Qed.
Lemma told_in y : In y (w (rsp (hop_a e))) <-> exists g, In g (x_given e) /\ y = Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g)).
Proof. cbn. unfold told_. rewrite in_map_iff. split; intros (g & A & B); exists g; auto. Qed.
Lemma fr_in i b : In (i, Relayed b) (fr (both known e)) <-> exists g, In g (x_given e) /\ i = (gv_to g, 0) /\ b = (0, gv_from g).
Proof. cbn. rewrite in_map_iff. split; [intros (g & [= <- <-] & I); eauto|intros (g & I & -> & ->); exists g; auto]. Qed.
Lemma same_to g g' : In g (x_given e) -> In g' (x_given e) -> gv_to g = gv_to g' -> g = g'.
Proof.
  intros I I' E. pose proof (sh_one _ _ _ _ Sh) as N. apply In_nth_error in I as (n & En). apply In_nth_error in I' as (m & Em). assert (n = m) as ->; [|congruence].
  apply (proj1 (NoDup_nth_error _) N); [rewrite length_map; apply nth_error_Some; now rewrite En|]. now rewrite !nth_error_map, En, Em; cbn; rewrite E.
Qed.
(** A response given, with what it was made from: one answer. *)
Lemma relay_in y i x : In y (w (rsp (hop_a e))) -> In (wi y, Relayed i) (fr (both known e)) -> In x (r (rsp (xone (hop_b known e)))) -> rs x = Some i ->
  exists g, In g (x_given e) /\ y = Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g)) /\ i = (0, gv_from g) /\ x = Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv known e (gv_from g)).
Proof.
  intros Y F X S. apply told_in in Y as (g & I & ->). apply fr_in in F as (g' & I' & E & ->). cbn in E. injection E as E. pose proof (same_to _ _ I I' E) as <-. exists g. split; [exact I|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite hop_b_x in X. cbn in X. apply in_seq_map in X as (j & _ & ->). cbn in S. injection S as ->. reflexivity.
Qed.
Lemma in_relay g : In g (x_given e) -> In (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))) (w (rsp (hop_a e))) /\ In ((gv_to g, 0), Relayed (0, gv_from g)) (fr (both known e)) /\
  In (Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv known e (gv_from g))) (r (rsp (xone (hop_b known e)))).
Proof.
  intros I. split; [apply told_in; eauto|]. split; [apply fr_in; eauto|]. rewrite hop_b_x. cbn. apply in_seq_map. exists (gv_from g). split; [exact (sh_from _ _ _ _ Sh _ I)|reflexivity].
Qed.
Lemma v1_hrv j : v1of (hrv known e j) = if known then Some (h1rsp (jobr (nth j (x_sent e) 0))) else None.
Proof. unfold hrv. now destruct known. Qed.
Lemma pushed_none x v : In x (r (rsp (ob Jr (both known e)))) -> v1of (rv x) = Some v -> vt v = None.
Proof.
  intros X E. change (ob Jr (both known e)) with (xone (hop_b known e)) in X. rewrite hop_b_x in X. cbn in X. apply in_seq_map in X as (j & _ & ->). cbn [rv] in E. rewrite v1_hrv in E. destruct known; [now injection E as <-|discriminate E].
Qed.
Lemma v1_hqv j : v1of (hqv e j) = Some (qv (nth j (x_sent e) 0)).
Proof. reflexivity. Qed.
Local Abbreviation in_ g := (h1rsp (jobr (from_job e g))).
Local Abbreviation out_ g := (h1rsp (gv_out g)).

Theorem no_convq : ~ ConvQ J (both known e).
Proof.
  intros (kA & kB & x & y & F & X & Kx & Y & Ky & N & _). apply N. apply fq_in in F. change (oa J (both known e)) with (hop_a e) in X. change (ob J (both known e)) with (xone (hop_b known e)) in Y. rewrite hop_b_x in Y. cbn in X, Y.
  apply delivered_in in X as (n & a & A & ->). apply indexed_in in A. apply in_map_iff in A as (i & <- & _). apply in_seq_map in Y as (j & _ & ->). cbn in Kx, Ky. injection Kx as ->. injection Ky as ->. cbn [rv wv].
  exists (qv kA), (qv kA). split; [reflexivity|]. split; [change (UV02T.jdq x1p UV02T.h1q p1 v1of) with J; cbn [wv]; rewrite v1_hqv; now rewrite (nth_job _ _ _ F)|]. apply fwd1_refl.
Qed.
Theorem no_orphan : ~ XTwo.Orphan J (both known e).
Proof.
  intros (_ & _ & k & I & N & _). apply N. change (ob J (both known e)) with (xone (hop_b known e)) in I. rewrite hop_b_x in I. cbn [rqs] in I. rewrite neat_wkeys in I. apply in_seq in I. destruct (sent_nth e k ltac:(lia)) as (i & E & _). apply in_map_iff. exists (i, k). split; [reflexivity|now apply fq_in].
Qed.
Theorem assoc_is : Assoc J (both known e) <-> exists g, In g (x_given e) /\ ~ matched e g.
Proof.
  split.
  - intros (_ & y & i & x & kA & kB & Y & Ky & F & X & S & Kx & N). destruct (relay_in _ _ _ Y F X S) as (g & I & -> & -> & ->). cbn in Ky, Kx. injection Ky as <-. injection Kx as <-. exists g. split; [exact I|]. intros M. apply N. now apply fq_in.
  - intros (g & I & N). destruct (in_relay _ I) as (Y & F & X). split; [reflexivity|]. exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))), (0, gv_from g), (Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv known e (gv_from g))), (gv_to g), (gv_from g).
    repeat (split; [first [exact Y|exact F|exact X|reflexivity]|]). intros K. apply N. now apply fq_in.
Qed.
Theorem dup_wrong : DupRelay J (both known e) -> exists g, In g (x_given e) /\ ~ matched e g.
Proof.
  intros (y & y' & i & Y & Y' & N & F & F'). apply told_in in Y as (g & I & ->), Y' as (g' & I' & ->). apply fr_in in F as (g1 & I1 & E1 & ->), F' as (g2 & I2 & E2 & E). cbn in *. injection E1 as E1. injection E2 as E2. injection E as E.
  pose proof (same_to _ _ I I1 E1) as <-. pose proof (same_to _ _ I' I2 E2) as <-. unfold matched. destruct (nth_error (x_sent e) (gv_from g)) as [k|] eqn:K.
  - destruct (Nat.eq_dec k (gv_to g)) as [->|D]; [|exists g; split; [exact I|rewrite K; congruence]]. exists g'. split; [exact I'|]. rewrite <- E, K. intros [= Q]. apply N. now rewrite Q.
  - exists g. split; [exact I|]. rewrite K. discriminate.
Qed.
Theorem mis_wrong : UObsD.DMis (UObsC.oc_obs (UFinalI.of_c (see_ known e false))) -> exists g, In g (x_given e) /\ ~ matched e g.
Proof.
  intros (q & n & b & I & S & N). cbn [see_ UFinalI.of_c UObsC.oc_obs UObsD.od_begun UObsD.od_cut] in *. apply in_map_iff in I as (g & <- & I). cbn in S, N. injection S as <- <-. exists g. split; [exact I|]. intros M. apply N. now apply fq_in.
Qed.
(** What the reader of an answer is told wrongly, where it is on record. *)
Definition KnownR (t : two (@obs view1) hobs) : Prop := exists y i x a, In y (w (rsp (oa Jr t))) /\ In (wi y, Relayed i) (fr t) /\ In x (r (rsp (ob Jr t))) /\ rs x = Some i /\ v1of (rv x) = Some a /\ Misinformed a (wv y).
Theorem known_is : KnownR (both known e) <-> known = true /\ exists g, In g (x_given e) /\ Misinformed (in_ g) (out_ g).
Proof.
  split.
  - intros (y & i & x & a & Y & F & X & S & E & M). destruct (relay_in _ _ _ Y F X S) as (g & I & -> & -> & ->). cbn [rv wv] in E, M. rewrite v1_hrv in E. destruct known; [|discriminate E]. injection E as <-. split; [reflexivity|]. exists g. split; [exact I|exact M].
  - intros (K & g & I & M). destruct (in_relay _ I) as (Y & F & X). exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))), (0, gv_from g), (Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv known e (gv_from g))), (in_ g).
    split; [exact Y|]. split; [exact F|]. split; [exact X|]. split; [reflexivity|]. split; [cbn [rv]; rewrite v1_hrv, K; reflexivity|exact M].
Qed.
Theorem convr_k : ConvR Jr (both known e) <-> exists g, In g (x_given e) /\ (known = false \/ Misinformed (in_ g) (out_ g)).
Proof.
  rewrite convr_told by exact pushed_none. split.
  - intros (y & i & x & Y & F & X & S & H). destruct (relay_in _ _ _ Y F X S) as (g & I & -> & -> & ->). exists g. split; [exact I|]. cbn [rv wv] in H. unfold Unheard in H. rewrite v1_hrv in H. destruct known; [|now left]. right. destruct H as [H|(a & [= <-] & H)]; [discriminate H|exact H].
  - intros (g & I & M). destruct (in_relay _ I) as (Y & F & X). exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))), (0, gv_from g), (Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv known e (gv_from g))).
    split; [exact Y|]. split; [exact F|]. split; [exact X|]. split; [reflexivity|]. cbn [rv wv]. unfold Unheard. rewrite v1_hrv. destruct known; [right|now left]. destruct M as [M|M]; [discriminate M|]. exists (in_ g). split; [reflexivity|exact M].
Qed.

(** *** Lengths *)
Definition len_of (g : give) : UConvR3.cverdict := UConvR3.cl_judge (UConvR3.ClCtx (req_method (jobq (gv_to g))) (rsp_status (gv_out g))) (UConvR3.ClEv (log_len (gv_op g)))
  (lens (rsp_fields (jobr (from_job e g)))) (lens (rsp_fields (gv_out g))) (rsp_body (gv_out g)).
Lemma log_there g : In g (x_given e) -> UObsC.lookup (gv_to g, 0) (log_of e) = log_len (gv_op g).
Proof.
  intros I. pose proof (sh_one _ _ _ _ Sh) as N. unfold log_of. induction (x_given e) as [|g0 l IH]; [destruct I|]. cbn in N. inversion N as [|? ? N1 N2]; subst. cbn [flat_map].
  assert (Z : forall l', ~ In (gv_to g) (map gv_to l') -> UObsC.lookup (gv_to g, 0) (flat_map (fun g => match log_len (gv_op g) with Some n => [((gv_to g, 0), n)] | None => [] end) l') = None).
  { induction l' as [|g1 l' IH']; [reflexivity|]. cbn. intros Q. destruct (log_len (gv_op g1)); cbn [app UObsC.lookup]; [same_key; [injection Ek as Ek; destruct Q; left; congruence|]|]; apply IH'; tauto. }
  destruct I as [->|I].
  - destruct (log_len (gv_op g)) as [n|]; cbn [app UObsC.lookup]; [same_key; [reflexivity|congruence]|exact (Z _ N1)].
  - destruct (log_len (gv_op g0)) as [n|]; cbn [app UObsC.lookup]; [|exact (IH I N2)]. same_key; [|exact (IH I N2)]. injection Ek as Ek. destruct N1. rewrite <- Ek. now apply in_map.
Qed.
Local Abbreviation c_ := (UFinalI.of_c (see_ known e false)).
Lemma clat_is y x m st_ : UObsC.CLAt c_ y x m st_ -> exists g, In g (x_given e) /\ wv y = out_ g /\ m = req_method (jobq (gv_to g)) /\ st_ = rsp_status (gv_out g) /\ UObsC.judge_at c_ y x m st_ = if known then len_of g else UConvR3.CUnknown.
Proof.
  intros (Y & (i & F & X & S) & (kA & q & Ky & Q & Kq & M) & St). destruct (relay_in _ _ _ Y F X S) as (g & I & -> & -> & ->). exists g. split; [exact I|]. split; [reflexivity|]. cbn in Ky. injection Ky as <-.
  cbn [oa J UV02T.jdq PA po x1p] in Q. change (oa J (UObsD.od_cut (UObsC.oc_obs c_))) with (hop_a e) in Q. cbn [hop_a rqs r] in Q. apply delivered_in in Q as (n & a & A & ->). apply indexed_in in A. apply in_map_iff in A as (j & <- & _). cbn in Kq, M. injection Kq as ->. injection M as <-. split; [reflexivity|].
  cbn [wv] in St. unfold h1rsp in St. cbn [vm] in St. injection St as St. apply dec_inj in St. subst st_. split; [reflexivity|]. unfold UObsC.judge_at, len_of. cbn [rv wv wi]. change (UObsC.oc_len c_) with (log_of e). rewrite v1_hrv. destruct known; [|reflexivity]. cbn [h1rsp vf vc]. now rewrite (log_there _ I).
Qed.
Lemma clat_there g : In g (x_given e) -> exists y x, UObsC.CLAt c_ y x (req_method (jobq (gv_to g))) (rsp_status (gv_out g)) /\ UObsC.judge_at c_ y x (req_method (jobq (gv_to g))) (rsp_status (gv_out g)) = if known then len_of g else UConvR3.CUnknown.
Proof.
  intros I. destruct (in_relay _ I) as (Y & F & X). exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))), (Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv known e (gv_from g))). split.
  - split; [exact Y|]. split; [exists (0, gv_from g); split; [exact F|]; split; [exact X|reflexivity]|]. split; [|reflexivity]. exists (gv_to g).
    assert (I' : In (Wr (gv_to g, 0) (Some (gv_to g)) (qv (gv_to g))) (asked_ e)) by (apply in_map_iff; exists (gv_to g); split; [reflexivity|exact (sh_to _ _ _ _ Sh _ I)]). apply In_nth_error in I' as (n & En).
    exists (Rd n (Some (gv_to g)) (Some (gv_to g, 0)) (qv (gv_to g))). split; [reflexivity|]. split; [|split; reflexivity]. change (In (Rd n (Some (gv_to g)) (Some (gv_to g, 0)) (qv (gv_to g))) (delivered (asked_ e))). unfold delivered. apply in_map_iff. exists (n, Wr (gv_to g, 0) (Some (gv_to g)) (qv (gv_to g))). split; [reflexivity|now apply indexed_of_nth].
  - unfold UObsC.judge_at, len_of. cbn [rv wv wi]. change (UObsC.oc_len c_) with (log_of e). rewrite v1_hrv. destruct known; [|reflexivity]. cbn [h1rsp vf vc]. now rewrite (log_there _ I).
Qed.
Theorem length_k : UObsC.CLConf c_ <-> known = true /\ exists g, In g (x_given e) /\ len_of g = UConvR3.CConflict.
Proof.
  split.
  - intros (y & x & m & s & A & Jd). destruct (clat_is _ _ _ _ A) as (g & I & _ & _ & _ & E). destruct known; [|congruence]. split; [reflexivity|]. exists g. split; [exact I|congruence].
  - intros (K & g & I & E). destruct (clat_there _ I) as (y & x & A & Jd). rewrite K in Jd at 2. exists y, x, (req_method (jobq (gv_to g))), (rsp_status (gv_out g)). split; [exact A|congruence].
Qed.
Theorem unknown_k : UObsC.CLUnk c_ <-> exists g, In g (x_given e) /\ (known = false \/ len_of g = UConvR3.CUnknown).
Proof.
  split.
  - intros (y & x & m & s & A & Jd). destruct (clat_is _ _ _ _ A) as (g & I & _ & _ & _ & E). exists g. split; [exact I|]. destruct known; [right; congruence|now left].
  - intros (g & I & E). destruct (clat_there _ I) as (y & x & A & Jd). exists y, x, (req_method (jobq (gv_to g))), (rsp_status (gv_out g)). split; [exact A|]. rewrite Jd. destruct known; [destruct E as [E|E]; [discriminate E|exact E]|reflexivity].
Qed.

(** ** The conflicts of v0.2 on this domain *)
Theorem fconf_k seal : UFinalI.FConf (see_ known e seal) <-> exists g, In g (x_given e) /\ (known = false \/ ~ matched e g \/ Misinformed (in_ g) (out_ g) \/ len_of g = UConvR3.CConflict).
Proof.
  change (UFinalI.FConf (see_ known e seal)) with (UFinalI.FConf (see_ known e false)). unfold UFinalI.FConf, UFinalI.FConfA, UFinalI.FConfT, UFinalI.FConfH, UFinalI.FConfB. change (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c (see_ known e false)))) with (both known e). rewrite assoc_is, convr_k, length_k. split.
  - intros [[C|[C|[C|C]]]|[[C|[C|C]]|[[C|C]|[C|C]]]].
    + destruct C as (g & I & C); eauto.
    + destruct (no_orphan C).
    + destruct (dup_wrong C) as (g & I & C'); eauto.
    + destruct (mis_wrong C) as (g & I & C'); eauto.
    + destruct (no_convq C).
    + destruct C as (g & I & [C|C]); eauto 6.
    + destruct C as (_ & g & I & C); eauto 7.
    + destruct (hop_a_clean C).
    + destruct (hop_b_clean C).
    + destruct (C hop_b_bound).
    + discriminate C.
  - intros (g & I & [C|[C|[C|C]]]); [right; left; right; left; eauto|left; left; eauto|right; left; right; left; eauto|]. destruct known eqn:K; [right; left; right; right; eauto|right; left; right; left; eauto].
Qed.

(** ** Valid, and finished *)
Lemma asked_keys k : In k (rkeys (rqs (hop_a e))) <-> In k (x_sent e).
Proof.
  unfold rkeys. rewrite somes_in. cbn [hop_a rqs r]. rewrite in_map_iff. split.
  - intros (x & E & I). apply delivered_in in I as (n & y & I & ->). apply indexed_in in I. apply in_map_iff in I as (i & <- & I). cbn in E. now injection E as ->.
  - intros I. assert (I' : In (Wr (k, 0) (Some k) (qv k)) (asked_ e)) by (apply in_map_iff; eauto). apply In_nth_error in I' as (n & En). exists (Rd n (Some k) (Some (k, 0)) (qv k)). split; [reflexivity|]. unfold delivered. apply in_map_iff. exists (n, Wr (k, 0) (Some k) (qv k)). split; [reflexivity|now apply indexed_of_nth].
Qed.
Lemma asked_wkeys k : In k (wkeys (rqs (hop_a e))) <-> In k (x_sent e).
Proof. unfold wkeys. cbn [hop_a rqs w]. unfold asked_. rewrite map_map. cbn. rewrite (somes_all (fun j => j)), map_id. reflexivity. Qed.
Lemma delivered_wf {V} (l : list (@wrec V)) a b : NoDup (map wi l) -> DirWF (Dir l (delivered l) a b).
Proof. intros N. split; [exact N|]. cbn [r]. unfold delivered. rewrite map_map. cbn. rewrite XOneH1Hist.map_fst_indexed. apply seq_NoDup. Qed.
Lemma stage_wf (l : list nat) (g : nat -> st) ks : NoDup l -> (forall k, In k l -> In k ks) -> StWF (map (fun j => (j, g j)) l) ks.
Proof. intros N H. unfold StWF. rewrite map_map. cbn. rewrite map_id. auto. Qed.
Theorem valid_k seal : UFinalI.FValid (see_ known e seal).
Proof.
  pose proof (sh_served _ _ _ _ Sh) as L1. pose proof (sh_got _ _ _ _ Sh) as L2. pose proof (sh_once _ _ _ _ Sh) as No.
  assert (N1 : NoDup (map wi (asked_ e))).
  { unfold asked_. rewrite map_map. cbn. apply Finite.Injective_map_NoDup; [intros a b E; now injection E|exact No]. }
  assert (N2 : NoDup (map wi (told_ e))).
  { unfold told_. rewrite map_map. cbn. rewrite <- (map_map gv_to (fun i => (i, 0))). apply Finite.Injective_map_NoDup; [intros a b E; now injection E|exact (sh_one _ _ _ _ Sh)]. }
  split; [split; [split; [|split; [|split]]|split]|split].
  - change (WF (hop_a e)). split; [now apply delivered_wf|]. split; [now apply delivered_wf|]. split.
    { split; [intros y Y; cbn in Y; apply in_map_iff in Y as (i & <- & _); discriminate|]. intros x X. cbn in X. apply delivered_in in X as (n & y & Y & ->). apply indexed_in in Y. apply in_map_iff in Y as (i & <- & _). discriminate. }
    cbn [hop_a cq cr sq sr]. unfold stages. split; [apply stage_wf; [exact No|intros k I; now apply asked_wkeys]|]. split; [apply stage_wf; [exact No|intros k I; now apply asked_wkeys]|]. split; apply stage_wf; try exact No; intros k I; now apply asked_keys.
  - change (HWF (hop_b known e)). split; [|split; [apply neat_seq; [exact up_q|exact L1]|apply neat_seq; [exact up_r|exact L2]]]. rewrite hop_b_x. split; [apply neat_wf|]. split; [apply neat_wf|]. cbn [rqs cq cr sq sr hop_b hcq hcr hsq hsr]. split.
    { split; [intros y Y; cbn in Y; apply in_seq_map in Y as (j & _ & ->); discriminate|]. intros x X. cbn in X. apply in_seq_map in X as (j & _ & ->). discriminate. }
    rewrite neat_wkeys, neat_rkeys. split; [apply (stage_wf _ (fun _ => Ended)); [apply seq_NoDup|auto]|]. split; [apply (stage_wf _ (fun j => going (j <? x_got e))); [apply seq_NoDup|auto]|]. split; apply (stage_wf _ (fun _ => Ended)); (apply seq_NoDup || auto).
  - cbn. rewrite map_map. cbn. rewrite <- (map_map gv_to (fun i => (i, 0))). apply Finite.Injective_map_NoDup; [intros a b E; now injection E|exact (sh_one _ _ _ _ Sh)].
  - cbn. apply (NoDup_map_inv fst). replace (map fst (combine (x_sent e) (seq 0 (len (x_sent e))))) with (x_sent e); [exact No|]. now rewrite firsts_of.
  - intros (_ & y & i & Y & F & N). apply told_in in Y as (g & I & ->). apply fr_in in F as (g' & I' & E & ->). cbn in E. injection E as E. pose proof (same_to _ _ I I' E) as <-. apply N. eexists. split; [exact (proj2 (proj2 (in_relay _ I)))|reflexivity].
  - intros (kA & kB & F & [(_ & N)|(_ & N)]); apply fq_in in F; apply N.
    + change (ob J (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c (see_ known e seal))))) with (xone (hop_b known e)). rewrite hop_b_x. cbn [rqs]. rewrite neat_wkeys. apply in_seq. assert (kB < len (x_sent e)) by (apply nth_error_Some; now rewrite F). lia.
    + apply asked_keys. exact (nth_error_In _ _ F).
  - cbn [see_ UFinalI.of_c UObsC.oc_len]. unfold log_of. pose proof (sh_one _ _ _ _ Sh) as N. induction (x_given e) as [|g l IH]; [constructor|]. cbn in N. inversion N as [|? ? K1 K2]; subst. cbn [flat_map]. destruct (log_len (gv_op g)) as [n|]; [|exact (IH K2)]. cbn. constructor; [|exact (IH K2)].
    intros I. apply in_map_iff in I as ([i m] & E & I). cbn in E. subst i. apply in_flat_map in I as (g' & I' & I). destruct (log_len (gv_op g')); [|destruct I]. destruct I as [I|[]]. injection I as I _. apply K1. rewrite <- I. now apply in_map.
  - intros i n I. cbn [see_ UFinalI.of_c UObsC.oc_len] in I. unfold log_of in I. apply in_flat_map in I as (g & I & K). destruct (log_len (gv_op g)); [|destruct K]. destruct K as [K|[]]. injection K as <- _. exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))). split; [exact (proj1 (in_relay _ I))|reflexivity].
Qed.
(** Everything asked was served, read and answered. *)
Definition Settled : Prop := x_got e = len (x_sent e) /\ forall i, In i (x_sent e) -> In i (map gv_to (x_given e)).
Lemma answered i : has_answer e i = true <-> In i (map gv_to (x_given e)).
Proof. unfold has_answer. rewrite existsb_exists, in_map_iff. split; intros (g & A & B); exists g; [apply Nat.eqb_eq in B; auto|subst i; split; [exact B|apply Nat.eqb_refl]]. Qed.
(** The target of every request is known. *)
Definition Named : Prop := forall i, In i (x_sent e) -> UTargetRT.vfull2 (qv i).
Definition Fits_ (g : give) : Prop := matched e g /\ ~ Misinformed (in_ g) (out_ g) /\ len_of g = UConvR3.COK.
Hypothesis On : known = true.
Theorem fsafe_k : Named -> (UFinalI.FSafe (see_ known e false) <-> Settled /\ forall g, In g (x_given e) -> Fits_ g).
Proof.
  pose proof (sh_served _ _ _ _ Sh) as L1. pose proof (sh_got _ _ _ _ Sh) as L2. intros Nm. unfold UFinalI.FSafe. rewrite fconf_k. split.
  - intros (_ & N & D). split.
    + pose proof (UFinalI.fd_settled _ D) as Dd. split.
      * destruct (UObsD.dd_upstream _ Dd) as [C|C]; [discriminate C|]. cbn in C. rewrite !length_map, !length_seq in C. lia.
      * intros i I. apply answered. pose proof (UObsD.dd_streams _ Dd (UObsD.SRow i (has_answer e i) true (has_answer e i))) as K. cbn in K. specialize (K ltac:(apply in_map_iff; exists i; auto)). unfold UObsD.all_flags in K. cbn in K. now destruct (has_answer e i).
    + intros g I. unfold Fits_. assert (Q : ~ (known = false \/ ~ matched e g \/ Misinformed (in_ g) (out_ g) \/ len_of g = UConvR3.CConflict)) by (intros Q; apply N; eauto). split; [|split; [tauto|]].
      * unfold matched in *. destruct (nth_error (x_sent e) (gv_from g)) as [k|]; [|exfalso; apply Q; right; left; discriminate]. destruct (Nat.eq_dec k (gv_to g)) as [->|K]; [reflexivity|]. exfalso. apply Q. right. left. congruence.
      * destruct (len_of g) eqn:E; [reflexivity|exfalso; apply Q; right; right; right; first [exact E|reflexivity]|]. exfalso. apply (proj1 (UFinalI.fd_lengths _ D)). apply unknown_k. eauto.
  - intros ([Gt An] & H). split; [apply valid_k|]. split; [intros (g & I & [C|[C|[C|C]]]); destruct (H _ I) as (A & B & Lg); [congruence|tauto|tauto|congruence]|].
    assert (Rv : forall v, In v (r (rsp (xone (hop_b known e)))) -> exists j, j < x_got e /\ v = Rd j (Some j) (Some (0, j)) (hrv known e j)) by (intros v I; rewrite hop_b_x in I; cbn in I; now apply in_seq_map in I).
    constructor.
    + constructor.
      * intros q I. cbn in I. apply in_map_iff in I as (i & <- & I). apply An, answered in I. unfold UObsD.all_flags. cbn. now rewrite I.
      * right. cbn. rewrite !length_map, !length_seq. lia.
      * intros i I. left. apply (proj1 (asked_keys i)) in I. apply In_nth_error in I as (n & E). exists n. now apply fq_in.
      * intros v I _ i S. apply Rv in I as (j & Lj & ->). cbn in S. injection S as <-. left. destruct (sent_nth e j ltac:(lia)) as (k & E & _). pose proof (An _ (nth_error_In _ _ E)) as Ia. apply in_map_iff in Ia as (g & Eg & Ig). destruct (H _ Ig) as (M & _).
        assert (gv_from g = j) as <-. { unfold matched in M. rewrite Eg in M. apply (proj1 (NoDup_nth_error _) (sh_once _ _ _ _ Sh)); [apply nth_error_Some; now rewrite M|congruence]. }
        exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))). split; [exact (proj1 (in_relay _ Ig))|exact (proj1 (proj2 (in_relay _ Ig)))].
    + change (Full UTargetRT.vfull2 (rqs (hop_a e)) /\ Full UTargetRT.vfull2 (rsp (hop_a e))).
      assert (F1 : forall y, In y (asked_ e) -> UTargetRT.vfull2 (wv y)) by (intros y Y; apply in_map_iff in Y as (i & <- & I); exact (Nm _ I)).
      assert (F2 : forall y, In y (told_ e) -> UTargetRT.vfull2 (wv y)).
      { intros y Y. apply in_map_iff in Y as (g & <- & I). cbn [wv]. unfold UTargetRT.vfull2, h1rsp. destruct (rsp_status (gv_out g) <? 200); cbn; repeat split; discriminate. }
      split; split; cbn [hop_a rqs rsp w r]; try assumption; intros x X; apply delivered_in in X as (n & y & Y & ->); apply indexed_in in Y; cbn [rv]; auto.
    + split.
      * intros U. change (UFinalI.of_c (see_ known e false)) with c_ in U. apply unknown_k in U as (g & I & [E|E]); [congruence|]. destruct (H _ I) as (_ & _ & E'). congruence.
      * intros y x (Y & i & F & X & S). destruct (relay_in _ _ _ Y F X S) as (g & I & -> & -> & ->). exists (req_method (jobq (gv_to g))), (rsp_status (gv_out g)).
        split; [exact Y|]. split; [exists (0, gv_from g); split; [exact F|]; split; [exact X|exact S]|]. split; [|reflexivity]. exists (gv_to g).
        assert (Ia : In (Wr (gv_to g, 0) (Some (gv_to g)) (qv (gv_to g))) (asked_ e)) by (apply in_map_iff; exists (gv_to g); split; [reflexivity|exact (sh_to _ _ _ _ Sh _ I)]). apply In_nth_error in Ia as (n & En).
        exists (Rd n (Some (gv_to g)) (Some (gv_to g, 0)) (qv (gv_to g))). split; [reflexivity|]. split; [|split; reflexivity]. change (In (Rd n (Some (gv_to g)) (Some (gv_to g, 0)) (qv (gv_to g))) (delivered (asked_ e))). unfold delivered. apply in_map_iff. exists (n, Wr (gv_to g, 0) (Some (gv_to g)) (qv (gv_to g))). split; [reflexivity|now apply indexed_of_nth].
    + intros (_ & (y & Y & N) & _). cbn in Y. apply in_seq_map in Y as (j & Lj & ->). apply N. exists (row (offq e) (hqv e) j). split; [|reflexivity]. cbn. apply in_seq_map. exists j. split; [lia|reflexivity].
Qed.
End Judged.

(** *** All on record *)
Local Abbreviation in_ e g := (h1rsp (jobr (from_job e g))).
Local Abbreviation out_ g := (h1rsp (gv_out g)).
Theorem fconf_is e : Shape e -> forall seal, UFinalI.FConf (see e seal) <-> exists g, In g (x_given e) /\ (~ matched e g \/ Misinformed (in_ e g) (out_ g) \/ len_of e g = UConvR3.CConflict).
Proof. intros Sh seal. unfold see. rewrite (fconf_k _ _ Sh). split; intros (g & I & C); exists g; (split; [exact I|]); [destruct C as [C|C]; [discriminate C|exact C]|now right]. Qed.
Theorem valid_is e : Shape e -> forall seal, UFinalI.FValid (see e seal).
Proof. exact (valid_k true e). Qed.
Theorem fsafe_is e : Shape e -> Named e -> (UFinalI.FSafe (see e false) <-> Settled e /\ forall g, In g (x_given e) -> Fits_ e g).
Proof. intros Sh. exact (fsafe_k true e Sh eq_refl). Qed.
End System.
