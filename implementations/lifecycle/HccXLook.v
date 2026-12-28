(** * IV871 to IV879, the part on lists: when an observation of [HccXSeen.look]
      has no conflict, and when it is safe

    No program is here, only lists with what is asked of them.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5 RField5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess HccXSeen.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.


(** ** Lists with their numbers *)
Lemma nth_indexed {A : Type} (l : list A) n : nth_error (indexed l) n = option_map (pair n) (nth_error l n).
Proof.
  destruct (nth_error l n) as [a|] eqn:E; cbn [option_map].
  - unfold indexed. assert (G : forall (l : list A) b n a, nth_error l n = Some a -> nth_error (combine (seq b (length l)) l) n = Some (b + n, a)).
    { clear. induction l as [|c l IH]; intros b [|n] a E; try discriminate E; cbn in E |- *; [injection E as ->; rewrite Nat.add_0_r; reflexivity|]. rewrite (IH (S b) n a E). do 2 f_equal. lia. }
    exact (G l 0 n a E).
  - apply nth_error_None in E. apply nth_error_None. unfold indexed. rewrite length_combine, length_seq. lia.
Qed.
Lemma indexed_len {A : Type} (l : list A) : length (indexed l) = length l.
Proof. unfold indexed. rewrite length_combine, length_seq. lia. Qed.
Lemma indexed_fst {A : Type} (l : list A) : map fst (indexed l) = seq 0 (length l).
Proof. unfold indexed. generalize 0. induction l as [|a l IH]; intros b; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma indexed_snd {A B : Type} (f : A -> B) (l : list A) : map (fun p => f (snd p)) (indexed l) = map f l.
Proof. unfold indexed. generalize 0. induction l as [|a l IH]; intros b; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma lookup_map (f : nat -> st) l k : lookup (map (fun k => (k, f k)) l) k = if existsb (fun x => Nat.eqb x k) l then Some (f k) else None.
Proof.
  unfold lookup. induction l as [|x l IH]; [reflexivity|]. cbn [map find fst existsb]. destruct (Nat.eqb_spec x k) as [->|N]; [reflexivity|]. exact IH.
Qed.
Lemma lookup_at (f : nat -> st) l k : In k l -> lookup (map (fun k => (k, f k)) l) k = Some (f k).
Proof. intros I. rewrite lookup_map. replace (existsb _ l) with true; [reflexivity|]. symmetry. apply existsb_exists. exists k. split; [exact I|apply Nat.eqb_refl]. Qed.
Lemma lookup_is (f : nat -> st) l k s : lookup (map (fun k => (k, f k)) l) k = Some s -> In k l /\ s = f k.
Proof.
  rewrite lookup_map. destruct (existsb _ l) eqn:E; [|discriminate]. intros Q. injection Q as <-. apply existsb_exists in E as (x & I & Q). apply Nat.eqb_eq in Q as ->. auto.
Qed.
Lemma somes_map {A : Type} (f : A -> nat) l : somes (map (fun x => Some (f x)) l) = map f l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma somes_app a b : somes (a ++ b) = somes a ++ somes b.
Proof. induction a as [|[x|] a IH]; cbn; rewrite ?IH; reflexivity. Qed.

(** ** A direction with whole reads in order *)
Section DIR.
Variable b : bdir.
Hypothesis Sw : H1Joint.Excl (map bsp (bw b)) /\ SMCore.NonEmptyReads (map bsp (bw b)).
Lemma excl_at (l : list (nat * nat)) i j x y : H1Joint.Excl l -> i < j -> nth_error l i = Some x -> nth_error l j = Some y -> snd x <= fst y.
Proof. intros E L X Y. pose proof (E i j L (nth_lt _ _ _ Y)) as Q. rewrite (nth_error_nth _ _ _ X), (nth_error_nth _ _ _ Y) in Q. exact Q. Qed.
Lemma ne_at (l : list (nat * nat)) i x : SMCore.NonEmptyReads l -> nth_error l i = Some x -> fst x < snd x.
Proof. intros E X. pose proof (E i (nth_lt _ _ _ X)) as Q. rewrite (nth_error_nth _ _ _ X) in Q. exact Q. Qed.
Lemma start_one n m y x : nth_error (bw b) n = Some y -> nth_error (bw b) m = Some x -> fst (bsp y) = fst (bsp x) -> n = m.
Proof.
  intros Y X E. pose proof (map_nth_error bsp _ _ Y) as Y'. pose proof (map_nth_error bsp _ _ X) as X'. pose proof (ne_at _ _ _ (proj2 Sw) Y'). pose proof (ne_at _ _ _ (proj2 Sw) X').
  destruct (Nat.lt_trichotomy n m) as [L|[L|L]]; [|exact L|]; [pose proof (excl_at _ _ _ _ _ (proj1 Sw) L Y' X')|pose proof (excl_at _ _ _ _ _ (proj1 Sw) L X' Y')]; lia.
Qed.
Lemma src_at n y : nth_error (bw b) n = Some y -> srcof (bw b) (bsp y) = Some (0, n).
Proof.
  intros Y. destruct (srcof (bw b) (bsp y)) as [i|] eqn:E.
  - destruct (srcof_some _ _ _ E) as (m & x & -> & X & S). rewrite (start_one n m y x Y X ltac:(rewrite S; reflexivity)). reflexivity.
  - destruct (srcof_none _ _ E). apply in_map_iff. exists y. split; [reflexivity|exact (nth_error_In _ _ Y)].
Qed.
Lemma pre_at n y s : nth_error (bw b) n = Some y -> fst s = fst (bsp y) -> snd s <= snd (bsp y) -> srcpre (bw b) s = Some (0, n).
Proof.
  intros Y S L. unfold srcpre. destruct (find _ (indexed (bw b))) as [[m x]|] eqn:F.
  - apply find_some in F as (I & Q). cbn [snd fst] in *. apply andb_true_iff in Q as (Q & _). apply Nat.eqb_eq in Q. apply indexed_nth in I. rewrite (start_one n m y x Y I ltac:(congruence)). reflexivity.
  - pose proof (find_none _ _ F _ (indexed_of_nth _ _ _ Y)) as Q. cbn [snd] in Q. rewrite (proj2 (Nat.eqb_eq _ _) (eq_sym S)), (proj2 (Nat.leb_le _ _) L) in Q. discriminate Q.
Qed.
Lemma wrote y : In y (w (xdir b)) <-> exists n u, nth_error (bw b) n = Some u /\ y = Wr (0, n) (bkey u) (bval u).
Proof.
  unfold xdir. cbn [w]. rewrite in_map_iff. split.
  - intros ([n u] & <- & I). exists n, u. split; [exact (indexed_nth _ _ _ I)|reflexivity].
  - intros (n & u & E & ->). exists (n, u). split; [reflexivity|exact (indexed_of_nth _ _ _ E)].
Qed.
Lemma took x : In x (r (xdir b)) <-> (exists n u, nth_error (br b) n = Some u /\ x = Rd n (bkey u) (srcof (bw b) (bsp u)) (bval u)) \/ exists u, bp b = Some u /\ x = Rd (length (br b)) (bkey u) (srcpre (bw b) (bsp u)) (bval u).
Proof.
  unfold xdir. cbn [r]. rewrite in_app_iff, in_map_iff. split.
  - intros [([n u] & <- & I)|I]; [left; exists n, u; split; [exact (indexed_nth _ _ _ I)|reflexivity]|]. destruct (bp b) as [u|]; [|destruct I]. destruct I as [<-|[]]. right. eauto.
  - intros [(n & u & E & ->)|(u & -> & ->)]; [left; exists (n, u); split; [reflexivity|exact (indexed_of_nth _ _ _ E)]|right; left; reflexivity].
Qed.
Lemma dir_wf : DirWF (xdir b).
Proof.
  split; unfold xdir; cbn [w r].
  - rewrite map_map. cbn [wi]. change (fun x : nat * (nat * nat * option nat * hv) => (0, fst x)) with (fun x : nat * (nat * nat * option nat * hv) => (fun n : nat => (0, n)) (fst x)). rewrite <- (map_map fst (fun n : nat => (0, n))), indexed_fst. apply Finite.Injective_map_NoDup; [intros i j E; congruence|apply seq_NoDup].
  - rewrite map_app, map_map. cbn [rp]. change (map (fun x : nat * (nat * nat * option nat * hv) => fst x) (indexed (br b))) with (map fst (indexed (br b))). rewrite indexed_fst. destruct (bp b); cbn [map rp]; [|rewrite app_nil_r; apply seq_NoDup]. rewrite <- seq_S. apply seq_NoDup.
Qed.
Lemma keys_w : wkeys (xdir b) = somes (map bkey (bw b)).
Proof. unfold wkeys, xdir. cbn [w]. rewrite map_map. cbn [wk]. rewrite (indexed_snd bkey). reflexivity. Qed.
Lemma keys_r : rkeys (xdir b) = somes (map bkey (br b)) ++ match bp b with Some u => somes [bkey u] | None => [] end.
Proof. unfold rkeys, xdir. cbn [r]. rewrite map_app, map_map. cbn [rk]. rewrite (indexed_snd bkey), somes_app. destruct (bp b); reflexivity. Qed.

(** Read number [n] is of message [n]; a part is of the next one. *)
Hypothesis At : forall n u, nth_error (br b) n = Some u -> exists y, nth_error (bw b) n = Some y /\ bsp y = bsp u /\ bkey y = bkey u /\ hok (bval y) (bval u).
Hypothesis Pt : forall u, bp b = Some u -> exists y, nth_error (bw b) (length (br b)) = Some y /\ fst (bsp y) = fst (bsp u) /\ snd (bsp u) <= snd (bsp y) /\ fst (bsp u) < snd (bsp u) /\ bkey y = bkey u /\ hok (bval y) (bval u).
Lemma from_which x : In x (r (xdir b)) -> exists y, In y (w (xdir b)) /\ wi y = (0, rp x) /\ rs x = Some (wi y) /\ rk x = wk y /\ hok (wv y) (rv x).
Proof.
  intros [(n & u & E & ->)|(u & E & ->)]%took.
  - destruct (At n u E) as (y & Y & S & K & O). exists (Wr (0, n) (bkey y) (bval y)). split; [apply wrote; eauto|]. cbn. rewrite <- S, (src_at n y Y). auto.
  - destruct (Pt u E) as (y & Y & S & L & _ & K & O). exists (Wr (0, length (br b)) (bkey y) (bval y)). split; [apply wrote; eauto|]. cbn. rewrite (pre_at _ y _ Y (eq_sym S) L). auto.
Qed.
Lemma dir_ok : ~ DirConflict hok (xdir b).
Proof.
  apply noconf_dir; [exact (proj1 dir_wf)| |].
  - intros x x' i X X' S S'. destruct (from_which x X) as (y & _ & Wy & Sy & _). destruct (from_which x' X') as (y' & _ & Wy' & Sy' & _). rewrite S, Wy in Sy. rewrite S', Wy' in Sy'. congruence.
  - intros x X. left. destruct (from_which x X) as (y & Y & _ & S & K & O). eauto.
Qed.
Lemma dir_bound : ~ Boundary b.
Proof.
  intros (_ & [(x & X & N)|(u & E & N)]).
  - apply In_nth_error in X as (n & E). destruct (At n x E) as (y & Y & S & _). apply N. rewrite <- S. apply in_map, (nth_error_In _ _ Y).
  - destruct (Pt u E) as (y & Y & S & L & _). apply N. exists y. split; [exact (nth_error_In _ _ Y)|]. auto.
Qed.
Lemma dir_apart : ~ Overlap b.
Proof.
  intros (u & x & E & X & L). apply In_nth_error in X as (n & X). destruct (At n x X) as (y & Y & S & _). destruct (Pt u E) as (y' & Y' & S' & _).
  pose proof (excl_at _ _ _ _ _ (proj1 Sw) (nth_lt _ _ _ X) (map_nth_error bsp _ _ Y) (map_nth_error bsp _ _ Y')) as Q. rewrite S in Q. lia.
Qed.
Lemma read_front : map bsp (br b) = firstn (length (br b)) (map bsp (bw b)).
Proof.
  apply nth_error_ext. intros n. rewrite nth_error_firstn, !nth_error_map. destruct (nth_error (br b) n) as [u|] eqn:E.
  - pose proof (nth_lt _ _ _ E) as L. apply Nat.ltb_lt in L. rewrite L. destruct (At n u E) as (y & -> & S & _). cbn. congruence.
  - apply nth_error_None in E. replace (n <? length (br b)) with false by (symmetry; apply Nat.ltb_ge; exact E). reflexivity.
Qed.
Lemma dir_seq : BSeq b.
Proof.
  split; [exact Sw|]. split; [rewrite read_front; exact (HapRespObs.seq_firstn _ _ Sw)|]. intros u E. destruct (Pt u E) as (_ & _ & _ & _ & L & _). exact L.
Qed.
Lemma dir_sourced : Sourced (xdir b) /\ Traced (xdir b).
Proof.
  split; [intros x X; destruct (from_which x X) as (y & _ & _ & -> & _); discriminate|]. intros x i X S. destruct (from_which x X) as (y & Y & _ & S' & _). rewrite S in S'. injection S' as ->. exact (in_map wi _ _ Y).
Qed.
Lemma dir_taken y : length (br b) = length (bw b) -> In y (w (xdir b)) -> exists x, In x (r (xdir b)) /\ rs x = Some (wi y).
Proof.
  intros L (n & u & E & ->)%wrote. destruct (nth_some (br b) n ltac:(rewrite L; exact (nth_lt _ _ _ E))) as (x & X). destruct (At n x X) as (y & Y & S & _). exists (Rd n (bkey x) (srcof (bw b) (bsp x)) (bval x)). split; [apply took; left; eauto|]. cbn. rewrite <- S. exact (src_at n y Y).
Qed.
End DIR.

(** ** An observation of [look] *)
Section FITS.
Variables (log : list (HapEmit.phi * htx)) (sent : nat) (R : list ev) (ls : list (nat * nat)) (ip : option (nat * nat)) (over : bool) (E : list ev) (wc : bool) (v : views).
Local Abbreviation ts := (map HC.text log).
Local Abbreviation N := (length log).
Local Abbreviation O := (look log sent R ls ip over E true wc v).
(** What is asked of the lists: places, numbers, order, and views that agree.
    Nothing is said here of a verdict. *)
Record Fits : Prop := mkFits {
  ft_ne : Forall (fun t : bytes => t <> []) ts;
  ft_len : length ls <= N;
  ft_ls : forall k s, nth_error ls k = Some s -> s = place ts k /\ sent_whole log sent k = true;
  ft_ip : forall s, ip = Some s -> length ls < N /\ fst s = fst (place ts (length ls)) /\ fst s < snd s /\ snd s <= snd (place ts (length ls));
  ft_run : exists z, HapRelay.Run 0 (map ev_at E) z;
  ft_cnt : Counted E;
  ft_rd : R = firstn (length R) E;
  ft_no : forall x, In x E -> ev_no x < length ls \/ ev_no x = length ls /\ ip <> None;
  ft_q : forall k, k < length ls -> hok (HQ (v_wr v k)) (HQ (v_rd v k));
  ft_r : forall n, n < length R -> hok (v_ans v n) (v_got v n);
  ft_fin : forall n x, nth_error R n = Some x -> hfinal (v_got v n) = ev_fin x }.
Hypothesis F : Fits.

Lemma listed_all : listed log true = seq 0 N.
Proof. unfold listed. cbn [orb]. apply HccView.filter_all. reflexivity. Qed.
Lemma nth_seq0 n : nth_error (seq 0 N) n = if n <? N then Some n else None.
Proof. rewrite nth_error_seq. reflexivity. Qed.
Lemma bw_q n u : nth_error (bw (hq O)) n = Some u <-> n < N /\ u = (place ts n, Some n, HQ (v_wr v n)).
Proof.
  unfold look, look_q. cbn [hq bw]. rewrite listed_all, nth_error_map, nth_seq0. destruct (Nat.ltb_spec n N) as [L|L]; cbn [option_map]; split; [intros Q; injection Q as <-; auto|intros (_ & ->); reflexivity|discriminate|intros (Q & _); lia].
Qed.
Lemma br_q n u : nth_error (br (hq O)) n = Some u <-> exists s, nth_error ls n = Some s /\ u = (s, Some n, HQ (v_rd v n)).
Proof.
  unfold look, look_q. cbn [hq br]. rewrite nth_error_map, nth_indexed. destruct (nth_error ls n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma bw_r n u : nth_error (bw (hr O)) n = Some u <-> exists x, nth_error E n = Some x /\ u = (ev_at x, Some (ev_no x), v_ans v n).
Proof.
  unfold look, look_r. cbn [hr bw]. rewrite nth_error_map, nth_indexed. destruct (nth_error E n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma br_r n u : nth_error (br (hr O)) n = Some u <-> exists x, nth_error R n = Some x /\ u = (ev_at x, Some (ev_no x), v_got v n).
Proof.
  unfold look, look_r. cbn [hr br]. rewrite nth_error_map, nth_indexed. destruct (nth_error R n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma len_br_q : length (br (hq O)) = length ls. Proof. unfold look, look_q. cbn [hq br]. rewrite length_map. apply indexed_len. Qed.
Lemma len_bw_q : length (bw (hq O)) = N. Proof. unfold look, look_q. cbn [hq bw]. rewrite listed_all, length_map. apply length_seq. Qed.
Lemma len_br_r : length (br (hr O)) = length R. Proof. unfold look, look_r. cbn [hr br]. rewrite length_map. apply indexed_len. Qed.
Lemma len_bw_r : length (bw (hr O)) = length E. Proof. unfold look, look_r. cbn [hr bw]. rewrite length_map. apply indexed_len. Qed.
Lemma read_at n x : nth_error R n = Some x -> nth_error E n = Some x.
Proof. intros Q. rewrite (ft_rd F), nth_error_firstn in Q. destruct (_ <? _); [exact Q|discriminate Q]. Qed.

Lemma seq_q : H1Joint.Excl (map bsp (bw (hq O))) /\ SMCore.NonEmptyReads (map bsp (bw (hq O))).
Proof.
  replace (map bsp (bw (hq O))) with (places ts); [|unfold look, look_q, places; cbn [hq bw]; rewrite listed_all, map_map, length_map; reflexivity].
  rewrite <- (List.firstn_all (places ts)). exact (places_seq _ _ (ft_ne F)).
Qed.
Lemma seq_r : H1Joint.Excl (map bsp (bw (hr O))) /\ SMCore.NonEmptyReads (map bsp (bw (hr O))).
Proof.
  destruct (ft_run F) as (z & Z). replace (map bsp (bw (hr O))) with (map ev_at E); [exact (HapRespObs.run_seq _ _ _ Z)|].
  unfold look, look_r. cbn [hr bw]. rewrite map_map. symmetry. exact (indexed_snd ev_at E).
Qed.
Lemma at_q n u : nth_error (br (hq O)) n = Some u -> exists y, nth_error (bw (hq O)) n = Some y /\ bsp y = bsp u /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof.
  intros (s & Q & ->)%br_q. pose proof (nth_lt _ _ _ Q) as L. destruct (ft_ls F n s Q) as (-> & _). eexists. split; [apply bw_q; split; [pose proof (ft_len F); lia|reflexivity]|]. do 2 (split; [reflexivity|]). exact (ft_q F n L).
Qed.
Lemma unknown_ok q : hok (HQ q) (HQ XOneH1Hist.qnone).
Proof. repeat split; intros x y X Y; first [discriminate Y|cbn in X, Y; congruence]. Qed.
Lemma pt_q u : bp (hq O) = Some u -> exists y, nth_error (bw (hq O)) (length (br (hq O))) = Some y /\ fst (bsp y) = fst (bsp u) /\ snd (bsp u) <= snd (bsp y) /\ fst (bsp u) < snd (bsp u) /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof.
  rewrite len_br_q. unfold look, look_q at 1. cbn [hq bp]. destruct ip as [s|] eqn:Ei; [|discriminate]. intros Q. injection Q as <-. destruct (ft_ip F s Ei) as (L & A & B & D).
  eexists. split; [apply bw_q; split; [exact L|reflexivity]|]. cbn [bsp bkey bval fst snd] in *. split; [symmetry; exact A|]. split; [exact D|]. split; [exact B|]. split; [reflexivity|apply unknown_ok].
Qed.
Lemma at_r n u : nth_error (br (hr O)) n = Some u -> exists y, nth_error (bw (hr O)) n = Some y /\ bsp y = bsp u /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof.
  intros (x & Q & ->)%br_r. eexists. split; [apply bw_r; exists x; split; [exact (read_at n x Q)|reflexivity]|]. do 2 (split; [reflexivity|]). exact (ft_r F n (nth_lt _ _ _ Q)).
Qed.
Lemma pt_r u : bp (hr O) = Some u -> exists y, nth_error (bw (hr O)) (length (br (hr O))) = Some y /\ fst (bsp y) = fst (bsp u) /\ snd (bsp u) <= snd (bsp y) /\ fst (bsp u) < snd (bsp u) /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof. discriminate. Qed.

Lemma keys_qw : wkeys (rqs (xone O)) = seq 0 N.
Proof. unfold xone. cbn [rqs]. rewrite keys_w. unfold look, look_q. cbn [hq bw]. rewrite listed_all, map_map. cbn [bkey fst snd]. rewrite (somes_map (fun x => x)). apply map_id. Qed.
Lemma keys_qr : rkeys (rqs (xone O)) = reqs ls ip.
Proof.
  unfold xone. cbn [rqs]. rewrite keys_r. unfold look, look_q, reqs. cbn [hq br bp]. rewrite map_map. cbn [bkey fst snd]. rewrite (somes_map fst), indexed_fst. destruct ip; reflexivity.
Qed.
Lemma reqs_in k : In k (reqs ls ip) <-> k < length ls \/ k = length ls /\ ip <> None.
Proof. unfold reqs. rewrite in_app_iff, in_seq. destruct ip; cbn; intuition (try lia; try congruence). Qed.
Lemma reqs_once : NoDup (reqs ls ip).
Proof. unfold reqs. destruct ip; [|rewrite app_nil_r; apply seq_NoDup]. rewrite <- seq_S. apply seq_NoDup. Qed.
Lemma reqs_low k : In k (reqs ls ip) -> k < N.
Proof. intros [L|(-> & I)]%reqs_in; [pose proof (ft_len F); lia|]. destruct ip as [s|] eqn:Ei; [|congruence]. exact (proj1 (ft_ip F s Ei)). Qed.
Lemma keys_rw k : In k (wkeys (rsp (xone O))) -> exists x, In x E /\ ev_no x = k.
Proof.
  unfold xone. cbn [rsp]. rewrite keys_w, somes_in, in_map_iff. intros (u & K & I). apply In_nth_error in I as (n & I). apply bw_r in I as (x & X & ->). injection K as <-. exists x. split; [exact (nth_error_In _ _ X)|reflexivity].
Qed.
Lemma keys_rr k : In k (rkeys (rsp (xone O))) -> exists x, In x R /\ ev_no x = k.
Proof.
  unfold xone. cbn [rsp]. rewrite keys_r, in_app_iff. unfold look at 2. cbn [hr look_r bp]. intros [I|[]]. rewrite somes_in, in_map_iff in I. destruct I as (u & K & I). apply In_nth_error in I as (n & I). apply br_r in I as (x & X & ->). injection K as <-. exists x. split; [exact (nth_error_In _ _ X)|reflexivity].
Qed.
Lemma ev_key x : In x E -> In (ev_no x) (reqs ls ip). Proof. intros I. apply reqs_in. exact (ft_no F x I). Qed.
Lemma in_read x : In x R -> In x E. Proof. intros I. apply In_nth_error in I as (n & X). exact (nth_error_In _ _ (read_at n x X)). Qed.

Lemma st_wf (f : nat -> st) l keys : NoDup l -> (forall k, In k l -> In k keys) -> StWF (map (fun k => (k, f k)) l) keys.
Proof. intros D I. split; rewrite map_map; cbn [fst]; rewrite map_id; assumption. Qed.
Theorem fits_wf : HWF O.
Proof.
  split; [|split; [exact (dir_seq _ seq_q at_q pt_q)|exact (dir_seq _ seq_r at_r pt_r)]].
  split; [exact (dir_wf _)|]. split; [exact (dir_wf _)|]. split; [|rewrite keys_qw, keys_qr; unfold xone, look; cbn [cq cr sq sr hcq hcr hsq hsr]; rewrite listed_all; repeat split; try (rewrite map_map; cbn [fst]; rewrite map_id; first [apply seq_NoDup|apply reqs_once|auto])].
  apply keyed_xdir; intros x X.
  - apply In_nth_error in X as (n & X). apply bw_q in X as (_ & ->). discriminate.
  - apply In_nth_error in X as (n & X). apply br_q in X as (s & _ & ->). discriminate.
  - destruct (pt_q x X) as (y & Y & _ & _ & _ & K & _). apply bw_q in Y as (_ & ->). rewrite <- K. discriminate.
Qed.

Lemma fin_once i j x y : nth_error R i = Some x -> nth_error R j = Some y -> ev_fin x = true -> ev_no x = ev_no y -> i < j -> False.
Proof.
  intros X Y Fx Q L. pose proof (read_at _ _ X) as X'. pose proof (read_at _ _ Y) as Y'. pose proof (ft_cnt F _ _ X') as Cx. pose proof (ft_cnt F _ _ Y') as Cy. rewrite Cx, Cy in Q.
  assert (M : length (finals (firstn (S i) E)) <= length (finals (firstn j E))).
  { replace (firstn (S i) E) with (firstn (S i) (firstn j E)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn (S i) (firstn j E)) at 2. rewrite finals_app, length_app. lia. }
  rewrite (firstn_at _ _ _ X'), finals_app, length_app in M. unfold finals at 2 in M. cbn [filter] in M. rewrite Fx in M. cbn in M. lia.
Qed.
Lemma fin_is k l : fin_of k l = true <-> exists x, In x l /\ ev_fin x = true /\ ev_no x = k.
Proof. unfold fin_of. rewrite existsb_exists. split; intros (x & I & Q); exists x; (split; [exact I|]); [apply andb_true_iff in Q as (A & B); apply Nat.eqb_eq in B; auto|destruct Q as (-> & ->); apply Nat.eqb_refl]. Qed.
Theorem fits_quiet : ~ HConflict0 O.
Proof.
  intros [[C|[C|[C|[C|[C|C]]]]]|[C|[C|[C|[C|C]]]]].
  - exact (dir_ok _ seq_q at_q pt_q C).
  - exact (dir_ok _ seq_r at_r pt_r C).
  - destruct C as [(_ & k & I & No)|(_ & k & I & No)].
    + destruct (keys_rw k I) as (x & X & <-). apply No. rewrite keys_qr. exact (ev_key x X).
    + destruct (keys_rr k I) as (x & X & <-). apply No. rewrite keys_qw. apply in_seq. pose proof (reqs_low _ (ev_key x (in_read x X))). lia.
  - destruct C as (x & y & k & X & Y & P & Kx & Ky & Fx & Fy). unfold xone in X, Y. cbn [rsp] in X, Y.
    apply took in X as [(i & u & X & ->)|(u & X & _)]; [|discriminate X]. apply took in Y as [(j & u' & Y & ->)|(u' & Y & _)]; [|discriminate Y]. apply br_r in X as (a & X & ->). apply br_r in Y as (b & Y & ->). cbn [rp rk rv bkey bval fst snd] in *.
    rewrite (ft_fin F _ _ X) in Fx. rewrite (ft_fin F _ _ Y) in Fy. destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [|contradiction|]; [exact (fin_once i j a b X Y Fx ltac:(congruence) L)|exact (fin_once j i b a Y X Fy ltac:(congruence) L)].
  - revert C. apply noend. unfold xone, look. cbn [cq sq hcq hsq]. rewrite listed_all. intros k Q. apply lookup_is in Q as (I & Q). destruct (Nat.ltb_spec k (length ls)) as [L|L]; [|unfold open_st in Q; destruct over; discriminate Q].
    rewrite lookup_at by (apply in_seq; pose proof (reqs_low k I); lia). destruct (nth_some ls k L) as (s & S). destruct (ft_ls F k s S) as (_ & ->). reflexivity.
  - destruct C as (k & s & Rl & Wl & Ns). unfold xone, look in Rl, Wl. cbn [sr cr hsr hcr] in Rl, Wl. apply lookup_is in Rl as (_ & Rl). apply lookup_is in Wl as (_ & Wl). destruct (fin_of k R) eqn:Fk; [|discriminate Rl].
    apply fin_is in Fk as (x & X & Fx & Kx). apply Ns. rewrite Wl. replace (fin_of k E) with true; [reflexivity|]. symmetry. apply fin_is. exists x. split; [exact (in_read x X)|auto].
  - exact (dir_bound _ at_q pt_q C).
  - exact (dir_bound _ at_r pt_r C).
  - exact (dir_apart _ seq_q at_q pt_q C).
  - destruct C as (u & x & Q & _). discriminate Q.
  - destruct C as (c & I & _). destruct I.
Qed.
Corollary fits_not_viol : ~ HViol O.
Proof. intros (_ & C & _). exact (fits_quiet C). Qed.

(** ** Each request read to its end, and answered *)
Hypotheses (Wc : wc = true) (Ln : length ls = N) (An : forall k, k < N -> fin_of k R = true).
Hypotheses (Fq : forall k, k < N -> hfull (HQ (v_wr v k)) /\ hfull (HQ (v_rd v k))) (Fr : forall n, (n < length E -> hfull (v_ans v n) /\ hmeth (v_ans v n)) /\ (n < length R -> hfull (v_got v n) /\ hmeth (v_got v n))).
Lemma no_part : ip = None.
Proof. destruct ip as [s|] eqn:Ei; [|reflexivity]. destruct (ft_ip F s Ei) as (L & _). lia. Qed.
(** Nothing that nginx answered is not read yet. *)
Lemma all_read : length R = length E.
Proof.
  assert (Le : length R <= length E) by (rewrite (ft_rd F), length_firstn; lia). destruct (Nat.eq_dec (length R) (length E)) as [Q|Q]; [exact Q|]. exfalso.
  destruct (nth_some E (length R) ltac:(lia)) as (x & X). pose proof (ft_cnt F _ _ X) as C. rewrite <- (ft_rd F) in C.
  destruct (ft_no F x (nth_error_In _ _ X)) as [L|(_ & P)]; [|exact (P no_part)]. rewrite Ln in L. destruct (proj1 (fin_is _ _) (An _ L)) as (y & Y & Fy & Ky). apply In_nth_error in Y as (n & Y).
  pose proof (ft_cnt F _ _ (read_at _ _ Y)) as Cy. pose proof (nth_lt _ _ _ Y) as Ny. pose proof (firstn_skipn (S n) R) as Sp. apply (f_equal (fun l => length (finals l))) in Sp. rewrite finals_app, length_app, (firstn_at _ _ _ Y), finals_app, length_app in Sp. unfold finals at 2 in Sp. cbn [filter] in Sp. rewrite Fy in Sp. cbn [length] in Sp.
  replace (firstn n E) with (firstn n R) in Cy by (rewrite (ft_rd F), firstn_firstn; f_equal; lia). lia.
Qed.
Theorem fits_safe : HSafe O.
Proof.
  pose proof no_part as Np. pose proof all_read as Al.
  assert (Eq : length (br (hq O)) = length (bw (hq O))) by (rewrite len_br_q, len_bw_q; exact Ln). assert (Er : length (br (hr O)) = length (bw (hr O))) by (rewrite len_br_r, len_bw_r; exact Al).
  assert (Cl : forall (f : nat -> st) l k, In k l -> f k = Ended -> exists s, lookup (map (fun k => (k, f k)) l) k = Some s /\ closed s = true) by (intros f l k I Q; exists (f k); rewrite (lookup_at f l k I), Q; auto).
  assert (Iq : forall k, In k (seq 0 N) -> k < length ls /\ In k (reqs ls ip)) by (intros k I; apply in_seq in I; split; [lia|apply reqs_in; left; lia]).
  assert (E1 : forall k, k < length ls -> sent_whole log sent k = true) by (intros k L; destruct (nth_some ls k L) as (s & S); exact (proj2 (ft_ls F k s S))).
  assert (E2 : forall k, k < length ls -> fin_of k E = true) by (intros k L; destruct (proj1 (fin_is _ _) (An k ltac:(lia))) as (x & X & Q); apply fin_is; exists x; split; [exact (in_read x X)|exact Q]).
  split; [exact fits_wf|]. split; [intros (C & _); exact (fits_quiet C)|]. split; [|split].
  - split; [split; discriminate|]. split; [split; [exact Wc|reflexivity]|]. split; [split; reflexivity|]. destruct (dir_sourced _ seq_q at_q pt_q) as (S1 & T1). destruct (dir_sourced _ seq_r at_r pt_r) as (S2 & T2).
    split; [exact S1|]. split; [exact S2|]. split; [exact T1|]. split; [exact T2|]. split; split.
    + intros y (n & u & Q & ->)%wrote. apply bw_q in Q as (L & ->). exact (proj1 (Fq n L)).
    + intros x [(n & u & Q & ->)|(u & Q & ->)]%took; [apply br_q in Q as (s & S & ->); exact (proj2 (Fq n ltac:(pose proof (nth_lt _ _ _ S); lia)))|]. unfold look, look_q in Q. cbn [hq bp] in Q. rewrite Np in Q. discriminate Q.
    + intros y (n & u & Q & ->)%wrote. apply bw_r in Q as (x & X & ->). exact (proj1 (proj1 (Fr n) (nth_lt _ _ _ X))).
    + intros x [(n & u & Q & ->)|(u & Q & _)]%took; [apply br_r in Q as (s & S & ->); exact (proj1 (proj2 (Fr n) (nth_lt _ _ _ S)))|discriminate Q].
  - split.
    + intros y (n & u & Q & ->)%wrote _. apply bw_r in Q as (x & X & ->). exact (proj2 (proj1 (Fr n) (nth_lt _ _ _ X))).
    + intros x [(n & u & Q & ->)|(u & Q & _)]%took _; [apply br_r in Q as (s & S & ->); exact (proj2 (proj2 (Fr n) (nth_lt _ _ _ S)))|discriminate Q].
  - unfold HFinished. cbv zeta. rewrite keys_qw, keys_qr. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + intros k I. unfold xone, look. cbn [cq hcq]. rewrite listed_all. apply Cl; [exact I|]. cbn beta. rewrite (E1 k (proj1 (Iq k I))). reflexivity.
    + intros k I. unfold xone, look. cbn [cr hcr]. rewrite listed_all. apply Cl; [exact I|]. cbn beta. rewrite An by (apply in_seq in I; lia). reflexivity.
    + intros k I. destruct (Iq k I) as (L & J). left. split; [exact J|]. split; intros k' [<-|[]]; unfold xone, look; cbn [sq sr hsq hsr]; (apply Cl; [exact J|]); cbn beta; [rewrite (proj2 (Nat.ltb_lt _ _) L)|rewrite (E2 k L)]; reflexivity.
    + intros y Y. left. exact (dir_taken _ seq_q at_q y Eq Y).
    + intros y Y. left. exact (dir_taken _ seq_r at_r y Er Y).
    + intros k Q. unfold xone, look in Q. cbn [cr hcr] in Q. apply lookup_is in Q as (_ & Q). destruct (fin_of k R) eqn:Fk; [|discriminate Q]. apply fin_is in Fk as (x & X & Fx & Kx). apply In_nth_error in X as (n & X).
      eexists. split; [apply took; left; exists n; eexists; split; [apply br_r; exists x; split; [exact X|reflexivity]|reflexivity]|]. cbn. split; [congruence|]. rewrite (ft_fin F _ _ X). exact Fx.
    + unfold look, look_q. cbn [hq bp]. rewrite Np. reflexivity.
    + reflexivity.
Qed.
End FITS.

(** ** The converse: safe only when all was read and answered *)
Theorem safe_only log sent R ls ip over E wc v : length ls <= length log -> HSafe (look log sent R ls ip over E true wc v) -> ip = None /\ length ls = length log /\ forall k, k < length log -> fin_of k R = true.
Proof.
  intros Le (_ & _ & _ & _ & (_ & Cr & Rd & _ & _ & _ & P & _)). assert (Np : ip = None) by (unfold look, look_q in P; cbn [hq bp] in P; destruct ip; [discriminate P|reflexivity]).
  assert (Ks : wkeys (rqs (xone (look log sent R ls ip over E true wc v))) = seq 0 (length log)) by apply keys_qw. rewrite Ks in Cr, Rd. split; [exact Np|]. split.
  - destruct (Nat.eq_dec (length ls) (length log)) as [Q|Q]; [exact Q|]. exfalso. destruct (Rd (length ls) ltac:(apply in_seq; lia)) as [(I & _)|(N & [A|Z])].
    + rewrite keys_qr, Np in I. unfold reqs in I. rewrite app_nil_r, in_seq in I. lia.
    + unfold xone, look in A. cbn [cq hcq] in A. apply lookup_is in A as (_ & A). destruct (sent_whole _ _ _); discriminate A.
    + destruct Z as (pre & z & prew & y & _ & _ & _ & Bw & Ky & _). assert (I : In y (bw (hr (look log sent R ls ip over E true wc v)))) by (rewrite Bw; apply in_or_app; right; left; reflexivity). unfold look, look_r in I. cbn [hr bw] in I. apply in_map_iff in I as (z0 & <- & _). discriminate Ky.
  - intros k L. destruct (Cr k ltac:(apply in_seq; lia)) as (s & Q & Cs). unfold xone, look in Q. cbn [cr hcr] in Q. apply lookup_is in Q as (_ & ->). destruct (fin_of k R); [reflexivity|discriminate Cs].
Qed.
