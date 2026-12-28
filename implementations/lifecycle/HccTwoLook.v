(** * IV892 to IV899, the part on lists: the hop between client and proxy

    [HccXSeen.look] is for the hop between proxy and server; there what was
    written is a list of messages of HAProxy.  [front_look] is the same
    observation of HCC-X v0.1 when the writer is the client, and its
    messages are given by their places [ws].  The order of the parts, the
    keys, the lifecycle records and the choice for what is not known are
    those of [look].

    - [ws], [dn]: the places of the requests that the client has begun to
      write, and which of them it has written whole;
    - [ls], [ip]: the places at which HAProxy has read a request to its end,
      and the one it is reading;
    - [E], [R]: the responses that HAProxy has written, and those that the
      client has taken.

    [Front] says what is asked of the lists; [front_quiet]: then there is no
    conflict, [front_safe]: when all was read and answered the verdict is
    [HSafe].  The proofs are those of [HccXLook] with the generic lemmas on
    one direction taken from there.

    No program is here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RResp5 RField5.
From FvHttp Require SNTarget.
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


From IVLife Require Import HccXLook.

(** ** The observation *)
Section LOOK.
Variables (ws : list (nat * nat)) (dn : nat -> bool) (ls : list (nat * nat)) (ip : option (nat * nat)) (E R : list ev) (v : views).
Definition front_q : bdir :=
  BDir (map (fun x => (snd x, Some (fst x), HQ (v_wr v (fst x)))) (indexed ws)) (map (fun x => (snd x, Some (fst x), HQ (v_rd v (fst x)))) (indexed ls))
       (option_map (fun s => (s, Some (length ls), HQ XOneH1Hist.qnone)) ip) true true.
Definition front_look : hobs :=
  HObs front_q (look_r R E v) []
    (map (fun k => (k, if dn k then Ended else Going)) (seq 0 (length ws)))
    (map (fun k => (k, if fin_of k R then Ended else Going)) (seq 0 (length ws)))
    (map (fun k => (k, if k <? length ls then Ended else Going)) (reqs ls ip))
    (map (fun k => (k, if fin_of k E then Ended else Going)) (reqs ls ip))
    External External false.
End LOOK.

(** ** When it has no conflict *)
Section FITS.
Variables (ws : list (nat * nat)) (dn : nat -> bool) (ls : list (nat * nat)) (ip : option (nat * nat)) (E R : list ev) (v : views).
Local Abbreviation N := (length ws).
Local Abbreviation O := (front_look ws dn ls ip E R v).
(** Places, numbers, order, and views that agree.  Nothing is said here of a
    verdict. *)
Record Front : Prop := mkFront {
  ft_ws : H1Joint.Excl ws /\ SMCore.NonEmptyReads ws;
  ft_len : length ls <= N;
  ft_ls : forall k s, nth_error ls k = Some s -> nth_error ws k = Some s /\ dn k = true;
  ft_ip : forall s, ip = Some s -> exists s0, nth_error ws (length ls) = Some s0 /\ fst s = fst s0 /\ fst s < snd s /\ snd s <= snd s0;
  ft_run : exists z, HapRelay.Run 0 (map ev_at E) z;
  ft_cnt : Counted E;
  ft_rd : R = firstn (length R) E;
  ft_no : forall x, In x E -> ev_no x < length ls \/ ev_no x = length ls /\ ip <> None;
  ft_q : forall k, k < length ls -> hok (HQ (v_wr v k)) (HQ (v_rd v k));
  ft_r : forall n, n < length R -> hok (v_ans v n) (v_got v n);
  ft_fin : forall n x, nth_error R n = Some x -> hfinal (v_got v n) = ev_fin x }.
Hypothesis F : Front.

Lemma bw_q n u : nth_error (bw (hq O)) n = Some u <-> exists s, nth_error ws n = Some s /\ u = (s, Some n, HQ (v_wr v n)).
Proof.
  unfold front_look, front_q. cbn [hq bw]. rewrite nth_error_map, nth_indexed. destruct (nth_error ws n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma len_bw_q : length (bw (hq O)) = N. Proof. unfold front_look, front_q. cbn [hq bw]. rewrite length_map. apply indexed_len. Qed.
Lemma keys_qw : wkeys (rqs (xone O)) = seq 0 N.
Proof. unfold xone. cbn [rqs]. rewrite keys_w. unfold front_look, front_q. cbn [hq bw]. rewrite map_map. cbn [bkey fst snd]. rewrite (somes_map fst). apply indexed_fst. Qed.
Lemma seq_q : H1Joint.Excl (map bsp (bw (hq O))) /\ SMCore.NonEmptyReads (map bsp (bw (hq O))).
Proof.
  replace (map bsp (bw (hq O))) with ws; [exact (ft_ws F)|]. unfold front_look, front_q. cbn [hq bw]. rewrite map_map. cbn [bsp fst snd]. rewrite (indexed_snd (fun x => x) ws). symmetry. apply map_id.
Qed.
Lemma br_q n u : nth_error (br (hq O)) n = Some u <-> exists s, nth_error ls n = Some s /\ u = (s, Some n, HQ (v_rd v n)).
Proof.
  unfold front_look, front_q. cbn [hq br]. rewrite nth_error_map, nth_indexed. destruct (nth_error ls n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma bw_r n u : nth_error (bw (hr O)) n = Some u <-> exists x, nth_error E n = Some x /\ u = (ev_at x, Some (ev_no x), v_ans v n).
Proof.
  unfold front_look, look_r. cbn [hr bw]. rewrite nth_error_map, nth_indexed. destruct (nth_error E n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma br_r n u : nth_error (br (hr O)) n = Some u <-> exists x, nth_error R n = Some x /\ u = (ev_at x, Some (ev_no x), v_got v n).
Proof.
  unfold front_look, look_r. cbn [hr br]. rewrite nth_error_map, nth_indexed. destruct (nth_error R n) as [s|]; cbn [option_map fst snd]; split; [intros Q; injection Q as <-; eauto|intros (s' & Q & ->); injection Q as <-; reflexivity|discriminate|intros (s' & Q & _); discriminate Q].
Qed.
Lemma len_br_q : length (br (hq O)) = length ls. Proof. unfold front_look, front_q. cbn [hq br]. rewrite length_map. apply indexed_len. Qed.
Lemma len_br_r : length (br (hr O)) = length R. Proof. unfold front_look, look_r. cbn [hr br]. rewrite length_map. apply indexed_len. Qed.
Lemma len_bw_r : length (bw (hr O)) = length E. Proof. unfold front_look, look_r. cbn [hr bw]. rewrite length_map. apply indexed_len. Qed.
Lemma read_at n x : nth_error R n = Some x -> nth_error E n = Some x.
Proof. intros Q. rewrite (ft_rd F), nth_error_firstn in Q. destruct (_ <? _); [exact Q|discriminate Q]. Qed.

Lemma seq_r : H1Joint.Excl (map bsp (bw (hr O))) /\ SMCore.NonEmptyReads (map bsp (bw (hr O))).
Proof.
  destruct (ft_run F) as (z & Z). replace (map bsp (bw (hr O))) with (map ev_at E); [exact (HapRespObs.run_seq _ _ _ Z)|].
  unfold front_look, look_r. cbn [hr bw]. rewrite map_map. symmetry. exact (indexed_snd ev_at E).
Qed.
Lemma at_q n u : nth_error (br (hq O)) n = Some u -> exists y, nth_error (bw (hq O)) n = Some y /\ bsp y = bsp u /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof.
  intros (s & Q & ->)%br_q. pose proof (nth_lt _ _ _ Q) as L. destruct (ft_ls F n s Q) as (Y & _). eexists. split; [apply bw_q; eauto|]. do 2 (split; [reflexivity|]). exact (ft_q F n L).
Qed.
Lemma pt_q u : bp (hq O) = Some u -> exists y, nth_error (bw (hq O)) (length (br (hq O))) = Some y /\ fst (bsp y) = fst (bsp u) /\ snd (bsp u) <= snd (bsp y) /\ fst (bsp u) < snd (bsp u) /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof.
  rewrite len_br_q. unfold front_look, front_q at 1. cbn [hq bp]. destruct ip as [s|] eqn:Ei; [|discriminate]. intros Q. injection Q as <-. destruct (ft_ip F s Ei) as (s0 & L & A & B & D).
  eexists. split; [apply bw_q; eauto|]. cbn [bsp bkey bval fst snd] in *. split; [symmetry; exact A|]. split; [exact D|]. split; [exact B|]. split; [reflexivity|apply unknown_ok].
Qed.
Lemma at_r n u : nth_error (br (hr O)) n = Some u -> exists y, nth_error (bw (hr O)) n = Some y /\ bsp y = bsp u /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof.
  intros (x & Q & ->)%br_r. eexists. split; [apply bw_r; exists x; split; [exact (read_at n x Q)|reflexivity]|]. do 2 (split; [reflexivity|]). exact (ft_r F n (nth_lt _ _ _ Q)).
Qed.
Lemma pt_r u : bp (hr O) = Some u -> exists y, nth_error (bw (hr O)) (length (br (hr O))) = Some y /\ fst (bsp y) = fst (bsp u) /\ snd (bsp u) <= snd (bsp y) /\ fst (bsp u) < snd (bsp u) /\ bkey y = bkey u /\ hok (bval y) (bval u).
Proof. discriminate. Qed.

Lemma keys_qr : rkeys (rqs (xone O)) = reqs ls ip.
Proof.
  unfold xone. cbn [rqs]. rewrite keys_r. unfold front_look, front_q, reqs. cbn [hq br bp]. rewrite map_map. cbn [bkey fst snd]. rewrite (somes_map fst), indexed_fst. destruct ip; reflexivity.
Qed.
Lemma reqs_in k : In k (reqs ls ip) <-> k < length ls \/ k = length ls /\ ip <> None.
Proof. unfold reqs. rewrite in_app_iff, in_seq. destruct ip; cbn; intuition (try lia; try congruence). Qed.
Lemma reqs_once : NoDup (reqs ls ip).
Proof. unfold reqs. destruct ip; [|rewrite app_nil_r; apply seq_NoDup]. rewrite <- seq_S. apply seq_NoDup. Qed.
Lemma reqs_low k : In k (reqs ls ip) -> k < N.
Proof. intros [L|(-> & I)]%reqs_in; [pose proof (ft_len F); lia|]. destruct ip as [s|] eqn:Ei; [|congruence]. destruct (ft_ip F s Ei) as (s0 & L & _). exact (nth_lt _ _ _ L). Qed.
Lemma keys_rw k : In k (wkeys (rsp (xone O))) -> exists x, In x E /\ ev_no x = k.
Proof.
  unfold xone. cbn [rsp]. rewrite keys_w, somes_in, in_map_iff. intros (u & K & I). apply In_nth_error in I as (n & I). apply bw_r in I as (x & X & ->). injection K as <-. exists x. split; [exact (nth_error_In _ _ X)|reflexivity].
Qed.
Lemma keys_rr k : In k (rkeys (rsp (xone O))) -> exists x, In x R /\ ev_no x = k.
Proof.
  unfold xone. cbn [rsp]. rewrite keys_r, in_app_iff. unfold front_look at 2. cbn [hr look_r bp]. intros [I|[]]. rewrite somes_in, in_map_iff in I. destruct I as (u & K & I). apply In_nth_error in I as (n & I). apply br_r in I as (x & X & ->). injection K as <-. exists x. split; [exact (nth_error_In _ _ X)|reflexivity].
Qed.
Lemma ev_key x : In x E -> In (ev_no x) (reqs ls ip). Proof. intros I. apply reqs_in. exact (ft_no F x I). Qed.
Lemma in_read x : In x R -> In x E. Proof. intros I. apply In_nth_error in I as (n & X). exact (nth_error_In _ _ (read_at n x X)). Qed.

Lemma st_wf (f : nat -> st) l keys : NoDup l -> (forall k, In k l -> In k keys) -> StWF (map (fun k => (k, f k)) l) keys.
Proof. intros D I. split; rewrite map_map; cbn [fst]; rewrite map_id; assumption. Qed.
Theorem front_wf : HWF O.
Proof.
  split; [|split; [exact (dir_seq _ seq_q at_q pt_q)|exact (dir_seq _ seq_r at_r pt_r)]].
  split; [exact (dir_wf _)|]. split; [exact (dir_wf _)|]. split; [|rewrite keys_qw, keys_qr; unfold xone, front_look; cbn [cq cr sq sr hcq hcr hsq hsr]; repeat split; try (rewrite map_map; cbn [fst]; rewrite map_id; first [apply seq_NoDup|apply reqs_once|auto])].
  apply keyed_xdir; intros x X.
  - apply In_nth_error in X as (n & X). apply bw_q in X as (s & _ & ->). discriminate.
  - apply In_nth_error in X as (n & X). apply br_q in X as (s & _ & ->). discriminate.
  - destruct (pt_q x X) as (y & Y & _ & _ & _ & K & _). apply bw_q in Y as (s & _ & ->). rewrite <- K. discriminate.
Qed.

Lemma fin_once i j x y : nth_error R i = Some x -> nth_error R j = Some y -> ev_fin x = true -> ev_no x = ev_no y -> i < j -> False.
Proof.
  intros X Y Fx Q L. pose proof (read_at _ _ X) as X'. pose proof (read_at _ _ Y) as Y'. pose proof (ft_cnt F _ _ X') as Cx. pose proof (ft_cnt F _ _ Y') as Cy. rewrite Cx, Cy in Q.
  assert (M : length (finals (firstn (S i) E)) <= length (finals (firstn j E))).
  { replace (firstn (S i) E) with (firstn (S i) (firstn j E)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn (S i) (firstn j E)) at 2. rewrite finals_app, length_app. lia. }
  rewrite (firstn_at _ _ _ X'), finals_app, length_app in M. unfold finals at 2 in M. cbn [filter] in M. rewrite Fx in M. cbn in M. lia.
Qed.
Theorem front_quiet : ~ HConflict0 O.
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
  - revert C. apply noend. unfold xone, front_look. cbn [cq sq hcq hsq]. intros k Q. apply lookup_is in Q as (I & Q). destruct (Nat.ltb_spec k (length ls)) as [L|L]; [|discriminate Q].
    rewrite lookup_at by (apply in_seq; pose proof (reqs_low k I); lia). destruct (nth_some ls k L) as (s & S). destruct (ft_ls F k s S) as (_ & ->). reflexivity.
  - destruct C as (k & s & Rl & Wl & Ns). unfold xone, front_look in Rl, Wl. cbn [sr cr hsr hcr] in Rl, Wl. apply lookup_is in Rl as (_ & Rl). apply lookup_is in Wl as (_ & Wl). destruct (fin_of k R) eqn:Fk; [|discriminate Rl].
    apply fin_is in Fk as (x & X & Fx & Kx). apply Ns. rewrite Wl. replace (fin_of k E) with true; [reflexivity|]. symmetry. apply fin_is. exists x. split; [exact (in_read x X)|auto].
  - exact (dir_bound _ at_q pt_q C).
  - exact (dir_bound _ at_r pt_r C).
  - exact (dir_apart _ seq_q at_q pt_q C).
  - destruct C as (u & x & Q & _). discriminate Q.
  - destruct C as (c & I & _). destruct I.
Qed.
Corollary front_not_viol : ~ HViol O.
Proof. intros (_ & C & _). exact (front_quiet C). Qed.

(** ** Each request read to its end, and answered *)
Hypotheses (Ln : length ls = N) (An : forall k, k < N -> fin_of k R = true).
Hypotheses (Fq : forall k, k < N -> hfull (HQ (v_wr v k)) /\ hfull (HQ (v_rd v k))) (Fr : forall n, (n < length E -> hfull (v_ans v n) /\ hmeth (v_ans v n)) /\ (n < length R -> hfull (v_got v n) /\ hmeth (v_got v n))).
Lemma no_part : ip = None.
Proof. destruct ip as [s|] eqn:Ei; [|reflexivity]. destruct (ft_ip F s Ei) as (s0 & L & _). apply nth_lt in L. lia. Qed.
(** Nothing that nginx answered is not read yet. *)
Lemma all_read : length R = length E.
Proof.
  assert (Le : length R <= length E) by (rewrite (ft_rd F), length_firstn; lia). destruct (Nat.eq_dec (length R) (length E)) as [Q|Q]; [exact Q|]. exfalso.
  destruct (nth_some E (length R) ltac:(lia)) as (x & X). pose proof (ft_cnt F _ _ X) as C. rewrite <- (ft_rd F) in C.
  destruct (ft_no F x (nth_error_In _ _ X)) as [L|(_ & P)]; [|exact (P no_part)]. rewrite Ln in L. destruct (proj1 (fin_is _ _) (An _ L)) as (y & Y & Fy & Ky). apply In_nth_error in Y as (n & Y).
  pose proof (ft_cnt F _ _ (read_at _ _ Y)) as Cy. pose proof (nth_lt _ _ _ Y) as Ny. pose proof (firstn_skipn (S n) R) as Sp. apply (f_equal (fun l => length (finals l))) in Sp. rewrite finals_app, length_app, (firstn_at _ _ _ Y), finals_app, length_app in Sp. unfold finals at 2 in Sp. cbn [filter] in Sp. rewrite Fy in Sp. cbn [length] in Sp.
  replace (firstn n E) with (firstn n R) in Cy by (rewrite (ft_rd F), firstn_firstn; f_equal; lia). lia.
Qed.
Theorem front_safe : HSafe O.
Proof.
  pose proof no_part as Np. pose proof all_read as Al.
  assert (Eq : length (br (hq O)) = length (bw (hq O))) by (rewrite len_br_q, len_bw_q; exact Ln). assert (Er : length (br (hr O)) = length (bw (hr O))) by (rewrite len_br_r, len_bw_r; exact Al).
  assert (Cl : forall (f : nat -> st) l k, In k l -> f k = Ended -> exists s, lookup (map (fun k => (k, f k)) l) k = Some s /\ closed s = true) by (intros f l k I Q; exists (f k); rewrite (lookup_at f l k I), Q; auto).
  assert (Iq : forall k, In k (seq 0 N) -> k < length ls /\ In k (reqs ls ip)) by (intros k I; apply in_seq in I; split; [lia|apply reqs_in; left; lia]).
  assert (E1 : forall k, k < length ls -> dn k = true) by (intros k L; destruct (nth_some ls k L) as (s & S); exact (proj2 (ft_ls F k s S))).
  assert (E2 : forall k, k < length ls -> fin_of k E = true) by (intros k L; destruct (proj1 (fin_is _ _) (An k ltac:(lia))) as (x & X & Q); apply fin_is; exists x; split; [exact (in_read x X)|exact Q]).
  split; [exact front_wf|]. split; [intros (C & _); exact (front_quiet C)|]. split; [|split].
  - split; [split; discriminate|]. split; [split; [reflexivity|reflexivity]|]. split; [split; reflexivity|]. destruct (dir_sourced _ seq_q at_q pt_q) as (S1 & T1). destruct (dir_sourced _ seq_r at_r pt_r) as (S2 & T2).
    split; [exact S1|]. split; [exact S2|]. split; [exact T1|]. split; [exact T2|]. split; split.
    + intros y (n & u & Q & ->)%wrote. apply bw_q in Q as (s & S & ->). exact (proj1 (Fq n (nth_lt _ _ _ S))).
    + intros x [(n & u & Q & ->)|(u & Q & ->)]%took; [apply br_q in Q as (s & S & ->); exact (proj2 (Fq n ltac:(pose proof (nth_lt _ _ _ S); lia)))|]. unfold front_look, front_q in Q. cbn [hq bp] in Q. rewrite Np in Q. discriminate Q.
    + intros y (n & u & Q & ->)%wrote. apply bw_r in Q as (x & X & ->). exact (proj1 (proj1 (Fr n) (nth_lt _ _ _ X))).
    + intros x [(n & u & Q & ->)|(u & Q & _)]%took; [apply br_r in Q as (s & S & ->); exact (proj1 (proj2 (Fr n) (nth_lt _ _ _ S)))|discriminate Q].
  - split.
    + intros y (n & u & Q & ->)%wrote _. apply bw_r in Q as (x & X & ->). exact (proj2 (proj1 (Fr n) (nth_lt _ _ _ X))).
    + intros x [(n & u & Q & ->)|(u & Q & _)]%took _; [apply br_r in Q as (s & S & ->); exact (proj2 (proj2 (Fr n) (nth_lt _ _ _ S)))|discriminate Q].
  - unfold HFinished. cbv zeta. rewrite keys_qw, keys_qr. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + intros k I. unfold xone, front_look. cbn [cq hcq]. apply Cl; [exact I|]. cbn beta. rewrite (E1 k (proj1 (Iq k I))). reflexivity.
    + intros k I. unfold xone, front_look. cbn [cr hcr]. apply Cl; [exact I|]. cbn beta. rewrite An by (apply in_seq in I; lia). reflexivity.
    + intros k I. destruct (Iq k I) as (L & J). left. split; [exact J|]. split; intros k' [<-|[]]; unfold xone, front_look; cbn [sq sr hsq hsr]; (apply Cl; [exact J|]); cbn beta; [rewrite (proj2 (Nat.ltb_lt _ _) L)|rewrite (E2 k L)]; reflexivity.
    + intros y Y. left. exact (dir_taken _ seq_q at_q y Eq Y).
    + intros y Y. left. exact (dir_taken _ seq_r at_r y Er Y).
    + intros k Q. unfold xone, front_look in Q. cbn [cr hcr] in Q. apply lookup_is in Q as (_ & Q). destruct (fin_of k R) eqn:Fk; [|discriminate Q]. apply fin_is in Fk as (x & X & Fx & Kx). apply In_nth_error in X as (n & X).
      eexists. split; [apply took; left; exists n; eexists; split; [apply br_r; exists x; split; [exact X|reflexivity]|reflexivity]|]. cbn. split; [congruence|]. rewrite (ft_fin F _ _ X). exact Fx.
    + unfold front_look, front_q. cbn [hq bp]. rewrite Np. reflexivity.
    + reflexivity.
Qed.
End FITS.


(** ** The converse: safe only when all was read and answered *)
Theorem front_only ws dn ls ip E R v : length ls <= length ws -> HSafe (front_look ws dn ls ip E R v) -> ip = None /\ length ls = length ws /\ forall k, k < length ws -> fin_of k R = true.
Proof.
  intros Le (_ & _ & _ & _ & (_ & Cr & Rd & _ & _ & _ & P & _)). assert (Np : ip = None) by (unfold front_look, front_q in P; cbn [hq bp] in P; destruct ip; [discriminate P|reflexivity]).
  assert (Ks : wkeys (rqs (xone (front_look ws dn ls ip E R v))) = seq 0 (length ws)) by apply keys_qw. rewrite Ks in Cr, Rd. split; [exact Np|]. split.
  - destruct (Nat.eq_dec (length ls) (length ws)) as [Q|Q]; [exact Q|]. exfalso. destruct (Rd (length ls) ltac:(apply in_seq; lia)) as [(I & _)|(N & [A|Z])].
    + rewrite keys_qr, Np in I. unfold reqs in I. rewrite app_nil_r, in_seq in I. lia.
    + unfold xone, front_look in A. cbn [cq hcq] in A. apply lookup_is in A as (_ & A). destruct (dn _); discriminate A.
    + destruct Z as (pre & z & prew & y & _ & _ & _ & Bw & Ky & _). assert (I : In y (bw (hr (front_look ws dn ls ip E R v)))) by (rewrite Bw; apply in_or_app; right; left; reflexivity). unfold front_look, look_r in I. cbn [hr bw] in I. apply in_map_iff in I as (z0 & <- & _). discriminate Ky.
  - intros k L. destruct (Cr k ltac:(apply in_seq; lia)) as (s & Q & Cs). unfold xone, front_look in Q. cbn [cr hcr] in Q. apply lookup_is in Q as (_ & ->). destruct (fin_of k R); [reflexivity|discriminate Cs].
Qed.
