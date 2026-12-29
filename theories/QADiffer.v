(** * QA-II-A, QA17 (file QADiffer): rules under which the two ends divide
      the octets in different places

    [QAFrame.never_misframed]: in no execution of HF-X does a server take
    octets that are not one request of the client's.  Here are two rules
    ([QARead.rule]) with which it does.  Both are abstract: a function on
    numbers, of no implementation.

    - [off d f]: HF's own reading, but that where a request of [n] octets
      was read the server goes on [f n] octets further.  With [f n = n]
      it is HF's rule, and the executions are those of HF-X ([off_std]).
      Let [n] be the length of a request that is sent, which is [HFXPairEx.Fine]
      and after which the server may read on ([ReqPersists]).  If
      [f n <> n], and the client sends requests enough that there are
      [f n] octets to take, there is an execution with
      [QAFrame.Misframed] ([off_shown]; [off_took] for any [f]).
    - [cuts]: the origin of [TRCut], which takes [cut j] octets for its
      [j]-th request whatever they are.  [TRCut] was written for SD-TR
      before this and has its own executions and histories, so it checks
      this semantics from outside.  Every one of its executions in which
      the client begins no request on top of octets it did not ask for
      ([Asked]) is an execution here, with the same events
      ([cuts_run]; the generation of a response, which [TRCut] has no
      event for, is added).  In these [Misframed] holds exactly when a
      length is wrong ([framed_cut]) and exactly when the core of SD-TR
      fails ([framed_core]), or the main candidate of SD-2.0, of the
      history with no word of the gateway's own ([framed_core2]); every
      wrong length is met ([cut_shown]).

    What was a theorem of HF-X and fails: [takes_whole] ([cut_shown]);
    that the server has no more entries than there are requests
    ([more_taken]).  No execution of HF-X has these events
    ([not_std]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets Server HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXProxy HFXPairEx
  TRJoint TRSync TRCore TRDown TRDecide TRCut QAFrame QARead.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** HF's reading, with another length *)
Definition off (d : scfg) (f : nat -> nat) : rule := mkRule
  (fun v a m due z => exists z0 u, r_take (std d) v a m due z0 /\ v_in v = u ++ z /\ len u = f (len (v_in v) - len z0))
  (r_head (std d)) (r_pass (std d)).
Theorem off_std d c t b : Run (off d (fun n => n)) c d t b <-> XRun c d t b.
Proof.
  rewrite <- (run_std c d). apply run_same; (split; [|split; intros *; exact (fun H => H)]); intros v a m due z.
  - intros (z0 & u & H & E & L). destruct (reads1_cut _ _ _ _ _ _ _ _ (proj1 H)) as (u0 & E0). assert (z = z0) as ->; [|exact H].
    rewrite E0, length_app in L. pose proof (skipn_cut u z _ eq_refl) as Z. rewrite <- E, E0 in Z. rewrite <- Z. replace (len u) with (len u0) by lia. apply skipn_cut. reflexivity.
  - intros H. destruct (reads1_cut _ _ _ _ _ _ _ _ (proj1 H)) as (u0 & E0). exists z, u0. split; [exact H|]. split; [exact E0|]. rewrite E0, length_app. lia.
Qed.

(** ** Many requests, and answers *)
Section System.
Variables (job : nat -> request) (cut : nat -> nat) (rsp : nat -> response) (rtx : nat -> bytes) (c : ccfg) (d : scfg).
Definition txt i := ser (job i).
Hypothesis Fn : forall i, Fine (job i).
Hypothesis Open_ : forall i, says_close (req_fields (job i)) = false.
Hypothesis Cut : forall j, 0 < cut j.
Hypothesis Rt : forall j, RspOctets rstrict (req_method (job j)) (rtx j) (rsp j) CKeep.
Hypothesis Fi : forall j, interim (rsp_status (rsp j)) = false.
Hypothesis N1 : forall j, rsp_status (rsp j) <> 101.
Hypothesis Pc : c_persist c = true.
Hypothesis Pd : k_persist d = true.
Local Abbreviation size := (size txt).
Local Abbreviation rlen := (rlen rtx).
Local Abbreviation Realizes := (Realizes job txt cut rsp rtx).
Local Abbreviation turn_of := (turn_of job txt cut rsp rtx).
Local Abbreviation Moves := (TRCut.Step txt cut).

(** The rule of [TRCut]'s origin. *)
Definition cuts : rule := mkRule
  (fun v a m due z => let j := len (v_log v) in a = Took (job j) /\ m = Reading /\ due = false /\ exists u, v_in v = u ++ z /\ len u = cut j)
  (fun _ _ => False) (fun _ _ _ => False).
(** The client starts a request only when it has dropped what no request
    asked for: this is HF's client, which is not what is replaced. *)
Definition Free (e : ex) (m : mv) : Prop := m = MWrite -> x_got e = x_sent e -> x_said e = x_got e.
Inductive Asked : ex -> hist -> Prop :=
| As_start : Asked (Ex 0 0 0 0) []
| As_more e h m e' : Asked e h -> Moves e m e' -> Free e m -> Asked e' (h ++ [turn_of e m]).
Lemma asked_real e h : Asked e h -> Realizes e h.
Proof. induction 1; [constructor|econstructor; eassumption]. Qed.

Lemma txt_some i : txt i <> [].
Proof. exact (proj1 (Fn i)). Qed.
Lemma size_some i : 0 < size i.
Proof. unfold size. pose proof (txt_some i). destruct (txt i); [contradiction|cbn; lia]. Qed.
Lemma rtx_some j : rtx j <> [].
Proof. exact (proj1 (Rt j false)). Qed.
Lemma rlen_some j : 0 < rlen j.
Proof. unfold rlen. pose proof (rtx_some j). destruct (rtx j); [contradiction|cbn; lia]. Qed.

Definition X n := concat (map txt (seq 0 n)).
Definition A n := concat (map rtx (seq 0 n)).
Lemma concat_len (f : nat -> bytes) n : len (concat (map f (seq 0 n))) = upto (fun i => len (f i)) n.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app, concat_app, length_app, IH. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma concat_S (f : nat -> bytes) n : concat (map f (seq 0 (S n))) = concat (map f (seq 0 n)) ++ f n.
Proof. rewrite seq_S, map_app, concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma skipn_more {T} n (l m : list T) : n <= len l -> skipn n (l ++ m) = skipn n l ++ m.
Proof. intros L. rewrite skipn_app. replace (n - len l) with 0 by lia. reflexivity. Qed.

Definition ask i := mkQinst i (job i) (txt i) (upto size i).
Definition grab j := mkTaking j (Took (job j)) (upto cut j) (upto cut j + cut j).
Definition said_ev (e : xev) : bool := match e with XsAnswer _ _ _ => false | _ => true end.
Record Here (e : ex) (t : list xev) (k : cconn) (s : sconn) : Prop := {
  h_all : c_all k = A (x_said e); h_in : c_in k = skipn (upto rlen (x_got e)) (A (x_said e)); h_end : c_end k = EOpen;
  h_sent : c_sent k = map job (seq 0 (x_sent e)); h_wait : c_wait k = map job (seq (x_got e) (x_sent e - x_got e));
  h_out : c_out k = X (x_sent e); h_left : c_left k = []; h_mode : c_mode k = MSend;
  g_all : s_all s = X (x_sent e); g_in : s_in s = skipn (upto cut (x_took e)) (X (x_sent e)); g_end : s_end s = EOpen;
  g_log : s_log s = map (fun j => Took (job j)) (seq 0 (x_took e)); g_mode : s_mode s = Reading; g_due : s_due s = false; g_done : s_done s = x_said e;
  g_out : s_out s = A (x_said e); g_left : s_left s = []; g_write : s_write s = WOpen; g_pre : s_pre s = [];
  t_begun : begun t = map ask (seq 0 (x_sent e)); t_takes : takes t = map grab (seq 0 (x_took e));
  l_took : upto cut (x_took e) <= upto size (x_sent e); l_said : x_said e <= x_took e; l_got : x_got e <= x_said e; l_gots : x_got e <= x_sent e }.
Lemma upto_mono f n m : n <= m -> upto f n <= upto f m.
Proof. induction 1; [lia|cbn; lia]. Qed.
Lemma more r t k s e : Run r c d t (k, s) -> XStep c d (k, s) e (xapply e (k, s)) -> asks e = false -> Run r c d (t ++ [e]) (kapply e k, sapply e s).
Proof. intros R S H. exact (Run_step _ _ _ _ _ _ _ R (proj2 (other_same _ _ _ _ _ _ H) S)). Qed.
Lemma begins_same (x : bytes) : Begins x x.
Proof. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma A_len n : len (A n) = upto rlen n. Proof. apply concat_len. Qed.
Lemma X_len n : len (X n) = upto size n. Proof. apply concat_len. Qed.

(** Three events that no rule for reading is asked about. *)
Lemma here_write r a b' cc g t k s : Run r c d t (k, s) -> Here (Ex a b' cc g) t k s -> (g = a -> cc = g) ->
  let l := [XcStart a (job a) (txt a) (upto size a); XcWrite (txt a); XsArrive (txt a)] in exists k' s', Run r c d (t ++ l) (k', s') /\ Here (Ex (S a) b' cc g) (t ++ l) k' s'.
Proof.
  intros R H Fr l. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4]. cbn [x_sent x_took x_said x_got] in *.
  assert (B1 : Begins (c_all k) (s_out s)) by (rewrite H1, G8; apply begins_same).
  pose proof (x_start c d k s (job a) H8 H7 H3 (Fn a) Pc) as S1. rewrite H4, H6, length_map, length_seq, X_len in S1.
  assert (W : c_wait k = [] -> c_in k = []).
  { intros E. rewrite H5 in E. apply (f_equal (@len _)) in E. rewrite length_map, length_seq in E. cbn in E. rewrite H2, (Fr ltac:(lia)). apply skipn_all2. rewrite A_len. lia. }
  specialize (S1 W B1). pose proof (more _ _ _ _ _ R S1 eq_refl) as R1. fold (txt a) in *.
  assert (Md : reads (kapply (XcStart a (job a) (txt a) (upto size a)) k)) by (left; cbn; rewrite Open_; reflexivity).
  pose proof (x_write c d _ (sapply (XcStart a (job a) (txt a) (upto size a)) s) (txt a) [] Md ltac:(cbn; rewrite app_nil_r; reflexivity) B1) as S2. pose proof (more _ _ _ _ _ R1 S2 eq_refl) as R2.
  assert (B2 : Begins (s_all s ++ txt a) (c_out k ++ txt a)) by (rewrite G1, H6; apply begins_same).
  pose proof (x_sarrive c d (kapply (XcWrite (txt a)) (kapply (XcStart a (job a) (txt a) (upto size a)) k)) s (txt a) G3 ltac:(cbn; rewrite G10; discriminate) B2) as S3. pose proof (more _ _ _ _ _ R2 S3 eq_refl) as R3.
  rewrite <- !app_assoc in R3. eexists _, _. split; [exact R3|]. unfold l. cbn [app].
  constructor; cbn [kapply sapply x_sent x_took x_said x_got c_all c_in c_end c_sent c_wait c_out c_left c_mode s_all s_in s_end s_log s_mode s_due s_done s_out s_left s_write s_pre]; try assumption; try lia; try reflexivity.
  - rewrite H4, seq_S, map_app. reflexivity.
  - rewrite H5. replace (S a - g) with (S (a - g)) by lia. rewrite seq_S, map_app. cbn. do 3 f_equal. lia.
  - rewrite H6. unfold X. rewrite concat_S. reflexivity.
  - rewrite skipn_all. reflexivity.
  - rewrite Open_. reflexivity.
  - rewrite G1. unfold X. rewrite concat_S. reflexivity.
  - rewrite G2. unfold X. rewrite concat_S. rewrite skipn_more; [reflexivity|]. fold (X a). rewrite X_len. exact L1.
  - unfold begun in *. rewrite flat_map_app, T1, seq_S, map_app. reflexivity.
  - unfold takes in *. rewrite flat_map_app, T2, app_nil_r. reflexivity.
  - cbn. lia.
Qed.
Lemma here_take a b' cc g t k s : Run cuts c d t (k, s) -> Here (Ex a b' cc g) t k s -> upto cut (S b') <= upto size a ->
  let l := [XsTake b' (Took (job b')) (upto cut b') (upto cut b' + cut b') Reading false] in exists k' s', Run cuts c d (t ++ l) (k', s') /\ Here (Ex a (S b') cc g) (t ++ l) k' s'.
Proof.
  intros R H Le l. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4]. cbn [x_sent x_took x_said x_got upto] in *.
  assert (Ln : len (s_in s) = upto size a - upto cut b') by (rewrite G2, length_skipn, X_len; reflexivity). assert (La : len (s_all s) = upto size a) by (rewrite G1; apply X_len).
  assert (Lg : len (s_log s) = b') by (rewrite G4, length_map, length_seq; reflexivity).
  assert (S1 : QARead.Step cuts c d (k, s) (XsTake b' (Took (job b')) (upto cut b') (upto cut b' + cut b') Reading false) (kapply (XsTake b' (Took (job b')) (upto cut b') (upto cut b' + cut b') Reading false) k, sapply (XsTake b' (Took (job b')) (upto cut b') (upto cut b' + cut b') Reading false) s)).
  { split; [|split; [reflexivity|]].
    - split; [|split; [cbn [fst snd sapply s_all]; rewrite H6, <- G1; apply begins_same|exact (fin_same _ _ _ _)]]. split; [exact G10|]. cbn [Reads fst snd]. split; [discriminate|]. cbn [cuts r_take view v_log v_in]. rewrite Lg. do 3 (split; [reflexivity|]).
      replace (upto cut b' + cut b' - upto cut b') with (cut b') by lia. exists (firstn (cut b') (s_in s)). split; [symmetry; apply firstn_skipn|]. apply firstn_length_le. lia.
    - cbn [xfacts fst snd]. split; [exact (eq_sym Lg)|]. unfold spos. lia. }
  eexists _, _. split; [exact (Run_step _ _ _ _ _ _ _ R S1)|]. unfold l.
  constructor; cbn [kapply sapply x_sent x_took x_said x_got c_all c_in c_end c_sent c_wait c_out c_left c_mode s_all s_in s_end s_log s_mode s_due s_done s_out s_left s_write s_pre]; try assumption; try lia; try reflexivity.
  - rewrite G2, skipn_skipn. f_equal. cbn. lia.
  - rewrite G4, seq_S, map_app. reflexivity.
  - unfold begun in *. rewrite flat_map_app, T1, app_nil_r. reflexivity.
  - unfold takes in *. rewrite flat_map_app, T2, seq_S, map_app. reflexivity.
Qed.
Lemma here_say r a b' cc g t k s : Run r c d t (k, s) -> Here (Ex a b' cc g) t k s -> cc < b' ->
  let l := [XsAnswer cc [mkRinst cc 0 (rsp cc) (rtx cc) (upto rlen cc)] false; XsWrite (rtx cc); XcArrive (rtx cc)] in exists k' s', Run r c d (t ++ l) (k', s') /\ Here (Ex a b' (S cc) g) (t ++ l) k' s'.
Proof.
  intros R H Lt l. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4]. cbn [x_sent x_took x_said x_got] in *.
  assert (B2 : Begins (s_all s) (c_out k)) by (rewrite G1, H6; apply begins_same).
  assert (Nq : nth_error (s_log s) (s_done s) = Some (Took (job cc))).
  { rewrite G4, G7, nth_error_map, (nth_error_nth' _ 0), seq_nth by (rewrite ?length_seq; exact Lt). reflexivity. }
  pose proof (x_answer c d k s (job cc) (rsp cc) (rtx cc) G10 G9 G11 G6 Pd Nq (Rt cc) (Fi cc) (N1 cc) B2) as S1. cbv zeta in S1. rewrite G7, G8, A_len in S1. pose proof (more _ _ _ _ _ R S1 eq_refl) as R1.
  pose proof (x_swrite c d _ (sapply (XsAnswer cc [mkRinst cc 0 (rsp cc) (rtx cc) (upto rlen cc)] false) s) (rtx cc) [] ltac:(cbn; rewrite !app_nil_r; reflexivity) eq_refl B2) as S2. pose proof (more _ _ _ _ _ R1 S2 eq_refl) as R2.
  pose proof (x_arrive c d k _ (rtx cc) H3 ltac:(rewrite H8; discriminate) (ltac:(cbn; rewrite H1, G8; apply begins_same) : Begins (c_all k ++ rtx cc) (s_out (sapply (XsWrite (rtx cc)) (sapply (XsAnswer cc [mkRinst cc 0 (rsp cc) (rtx cc) (upto rlen cc)] false) s))))) as S3. pose proof (more _ _ _ _ _ R2 S3 eq_refl) as R3.
  rewrite <- !app_assoc in R3. eexists _, _. split; [exact R3|]. unfold l. cbn [app].
  constructor; cbn [kapply sapply x_sent x_took x_said x_got c_all c_in c_end c_sent c_wait c_out c_left c_mode s_all s_in s_end s_log s_mode s_due s_done s_out s_left s_write s_pre]; try assumption; try lia; try reflexivity.
  - rewrite H1. unfold A. rewrite concat_S. reflexivity.
  - rewrite H2. unfold A. rewrite concat_S. rewrite skipn_more; [reflexivity|]. fold (A cc). rewrite A_len. exact (upto_mono _ _ _ L3).
  - rewrite G8. unfold A. rewrite concat_S. reflexivity.
  - unfold text_of. cbn. rewrite app_nil_r. apply skipn_all.
  - unfold begun in *. rewrite flat_map_app, T1, app_nil_r. reflexivity.
  - unfold takes in *. rewrite flat_map_app, T2, app_nil_r. reflexivity.
Qed.
Lemma here_read r a b' cc g t k s : Run r c d t (k, s) -> Here (Ex a b' cc g) t k s -> g < cc -> g < a ->
  let l := [XcRead g (rsp g) (upto rlen g) (upto rlen g + rlen g) true MSend] in exists k' s', Run r c d (t ++ l) (k', s') /\ Here (Ex a b' cc (S g)) (t ++ l) k' s'.
Proof.
  intros R H Lt La l. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4]. cbn [x_sent x_took x_said x_got] in *.
  assert (Fl : is_final (job g) (rsp g) = true) by (unfold is_final, interim_up; rewrite Fi, (proj2 (Nat.eqb_neq _ _) (N1 _)); destruct (offers_upgrade (job g)); reflexivity).
  assert (Ew : c_wait k = job g :: map job (seq (S g) (a - S g))) by (rewrite H5; replace (a - g) with (S (a - S g)) by lia; reflexivity).
  assert (Ei : exists z, c_in k = rtx g ++ z).
  { rewrite H2. exists (skipn (upto rlen (S g)) (A cc)). assert (Z : forall n, g < n -> exists y, A n = A g ++ rtx g ++ y).
    { induction n as [|n IH]; intros L; [lia|]. unfold A. rewrite concat_S. destruct (Nat.eq_dec g n) as [->|Ne]; [exists []; rewrite app_nil_r; reflexivity|]. destruct (IH ltac:(lia)) as (y & E). unfold A in E. rewrite E. exists (y ++ rtx n). rewrite <- !app_assoc. reflexivity. }
    destruct (Z _ Lt) as (y & E). rewrite E. cbn [upto]. rewrite <- !A_len, Nat.add_comm, <- skipn_skipn, (skipn_cut (A g)) by reflexivity. unfold rlen, TRCut.rlen. rewrite (skipn_cut (rtx g)) by reflexivity. reflexivity. }
  destruct Ei as (z & Ei). assert (Lk : len (c_in k) <= len (c_all k)) by (rewrite H1, H2, length_skipn; lia).
  assert (Cs : forall z0, ClientSays (c_role c) (c_end k) (req_method (job g)) (rtx g ++ z0) (CRead (rsp g) z0 CKeep)).
  { intros z0. rewrite H3. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (Rt g false) z0)). }
  pose proof (x_read c d k s (job g) _ (rsp g) (rtx g) z (or_introl H8) Ew Ei (rtx_some g) Lk Fl Cs ltac:(rewrite H1, G8; apply begins_same)) as S1. cbv zeta in S1.
  assert (Eo : c_owner k = g) by (unfold c_owner; rewrite H4, H5, !length_map, !length_seq; lia).
  assert (Ek : kpos k = upto rlen g) by (unfold kpos; rewrite H1, H2, length_skipn, A_len; pose proof (upto_mono rlen g cc ltac:(lia)); lia).
  rewrite Eo, Ek in S1. unfold after_final in S1. rewrite Open_, H8 in S1. pose proof (more _ _ _ _ _ R S1 eq_refl) as R1. eexists _, _. split; [exact R1|]. unfold l.
  constructor; cbn [kapply sapply x_sent x_took x_said x_got c_all c_in c_end c_sent c_wait c_out c_left c_mode s_all s_in s_end s_log s_mode s_due s_done s_out s_left s_write s_pre]; try assumption; try lia; try reflexivity.
  - rewrite H2, skipn_skipn. f_equal. cbn. unfold rlen, TRCut.rlen. lia.
  - rewrite Ew. reflexivity.
  - unfold begun in *. rewrite flat_map_app, T1, app_nil_r. reflexivity.
  - unfold takes in *. rewrite flat_map_app, T2, app_nil_r. reflexivity.
Qed.

(** *** Each of [TRCut]'s executions is one here *)
Theorem cuts_run e h : Asked e h -> exists t k s, Run cuts c d t (k, s) /\ filter said_ev t = wire 0 h /\ Here e t k s.
Proof.
  induction 1 as [|e h m e' _ (t & k & s & R & W & H) St Fr].
  - exists [], cfresh, sfresh. split; [apply Run_here|]. split; [reflexivity|]. constructor; try reflexivity; cbn; lia.
  - destruct St as [a b cc g|a b cc g L|a b cc g L|a b cc g L L'].
    + destruct (here_write _ _ _ _ _ _ _ _ R H (fun E => Fr eq_refl E)) as (k' & s' & R' & H'). eexists _, k', s'. split; [exact R'|]. split; [|exact H']. rewrite filter_app, W, wire_app, wire_one. reflexivity.
    + destruct (here_take _ _ _ _ _ _ _ R H L) as (k' & s' & R' & H'). eexists _, k', s'. split; [exact R'|]. split; [|exact H']. rewrite filter_app, W, wire_app, wire_one. reflexivity.
    + destruct (here_say _ _ _ _ _ _ _ _ R H L) as (k' & s' & R' & H'). eexists _, k', s'. split; [exact R'|]. split; [|exact H']. rewrite filter_app, W, wire_app, wire_one. reflexivity.
    + destruct (here_read _ _ _ _ _ _ _ _ R H L L') as (k' & s' & R' & H'). eexists _, k', s'. split; [exact R'|]. split; [|exact H']. rewrite filter_app, W, wire_app, wire_one. reflexivity.
Qed.

(** *** Misframed exactly when a length is wrong *)
Lemma upto_same n : (forall j, j < n -> cut j = size j) -> upto cut n = upto size n.
Proof. induction n as [|n IH]; intros H; [reflexivity|]. cbn. rewrite IH by auto. rewrite H by lia. reflexivity. Qed.
Lemma upto_more n m : n < m -> upto size n < upto size m.
Proof. intros L. pose proof (upto_mono size (S n) m L) as U. cbn in U. pose proof (size_some n). lia. Qed.
Theorem framed_cut e t k s : Here e t k s -> (~ Misframed t <-> forall j, j < x_took e -> cut j = size j).
Proof.
  intros H. pose proof (t_begun _ _ _ _ H) as Tb. pose proof (t_takes _ _ _ _ H) as Tt. pose proof (l_took _ _ _ _ H) as Lt. split.
  - intros N j. induction j as [j IH] using lt_wf_ind. intros L. destruct (Nat.eq_dec (cut j) (size j)) as [E|Ne]; [exact E|]. destruct N. exists (grab j), (job j).
    split; [rewrite Tt; apply in_map, in_seq; lia|]. split; [reflexivity|]. intros y I (S1 & S2). rewrite Tb in I. apply in_map_iff in I as (i & <- & _). cbn in S1, S2. rewrite (upto_same j) in * by (intros; apply IH; lia).
    destruct (Nat.lt_trichotomy i j) as [Z|[->|Z]]; [pose proof (upto_more _ _ Z); lia| |pose proof (upto_more _ _ Z); lia]. unfold size, TRCut.size in Ne. lia.
  - intros E (x & q & I & _ & N). rewrite Tt in I. apply in_map_iff in I as (j & <- & I). apply in_seq in I. rewrite (upto_same _ E) in Lt.
    assert (Lj : j < x_sent e) by (destruct (Nat.lt_ge_cases j (x_sent e)) as [Z|Z]; [exact Z|pose proof (upto_more (x_sent e) (x_took e) ltac:(lia)); lia]).
    apply (N (ask j)); [rewrite Tb; apply in_map, in_seq; lia|]. split; cbn; rewrite (upto_same j) by (intros; apply E; lia); [reflexivity|]. rewrite (E j) by lia. reflexivity.
Qed.
Lemma lenient_rsp j rest : Resp rlenient false (req_method (job j)) (rtx j ++ rest) (rsp j) rest CKeep.
Proof. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (Rt j false) rest)). Qed.
Lemma rsp_final j : is_final (job j) (rsp j) = true.
Proof. unfold is_final, interim_up. rewrite Fi, (proj2 (Nat.eqb_neq _ _) (N1 _)). destruct (offers_upgrade (job j)); reflexivity. Qed.
Theorem framed_core e h t k s : Realizes e h -> Here e t k s -> (Core h <-> ~ Misframed t).
Proof.
  intros R H. rewrite (framed_cut _ _ _ _ H). exact (core_cut job txt cut rsp rtx txt_some Cut rlen_some lenient_rsp rsp_final Open_ e h R).
Qed.
(** The same of SD-2.0's main candidate.  Three things are needed: [h] is
    a history of the system at [e] ([Realizes]); [t], [k], [s] are the
    execution at the same point ([Here]); and [Core2], which is said of a
    tale, is said of [h] with no word of the gateway's own ([told]). *)
Corollary framed_core2 e h t k s : Realizes e h -> Here e t k s -> (Core2 (told h) <-> ~ Misframed t).
Proof.
  intros R H. rewrite (framed_cut _ _ _ _ H). exact (cut_core2 job txt cut rsp rtx txt_some Cut rlen_some lenient_rsp rsp_final Open_ e h R).
Qed.
(** Every wrong length is met, and no execution of HF-X is that one. *)
Lemma asked_take a b : upto cut b <= upto size a -> exists h, Asked (Ex a b 0 0) h.
Proof.
  induction b as [|b IH]; intros L.
  - induction a as [|a IH]; [exists []; constructor|]. destruct (IH (Nat.le_0_l _)) as (h & R). eexists. refine (As_more _ _ _ _ R (S_write _ _ a 0 0 0) _). intros _ _. reflexivity.
  - destruct (IH ltac:(cbn in L; lia)) as (h & R). eexists. refine (As_more _ _ _ _ R (S_take _ _ a b 0 0 L) _). discriminate.
Qed.
Lemma upto_enough n : n <= upto size n.
Proof. induction n as [|n IH]; [lia|]. cbn. pose proof (size_some n). lia. Qed.
Theorem cut_shown j : cut j <> size j -> exists e h t b, Asked e h /\ Run cuts c d t b /\ filter said_ev t = wire 0 h /\ Misframed t /\ ~ Core h /\ ~ exists c' d' b', XRun c' d' t b'.
Proof.
  intros N. destruct (asked_take (upto cut (S j)) (S j) (upto_enough _)) as (h & R). destruct (cuts_run _ _ R) as (t & k & s & Rn & W & H).
  assert (M : Misframed t).
  { pose proof (t_begun _ _ _ _ H) as Tb. pose proof (t_takes _ _ _ _ H) as Tt. cbn [x_sent x_took] in *.
    assert (Fst : exists i, i <= j /\ cut i <> size i /\ forall i', i' < i -> cut i' = size i').
    { clear -N. induction j as [j IH] using lt_wf_ind. destruct (existsb (fun i => negb (cut i =? size i)) (seq 0 j)) eqn:Ex.
      - apply existsb_exists in Ex as (i & I & E). apply in_seq in I. apply negb_true_iff, Nat.eqb_neq in E. destruct (IH i ltac:(lia) E) as (i0 & L & P). exists i0. split; [lia|exact P].
      - exists j. split; [lia|]. split; [exact N|]. intros i L. destruct (Nat.eq_dec (cut i) (size i)) as [E|E]; [exact E|]. enough (X : existsb (fun i => negb (cut i =? size i)) (seq 0 j) = true) by congruence.
        apply existsb_exists. exists i. split; [apply in_seq; lia|]. apply negb_true_iff, Nat.eqb_neq. exact E. }
    destruct Fst as (i & Li & Ni & Lo). exists (grab i), (job i). split; [rewrite Tt; apply in_map, in_seq; lia|]. split; [reflexivity|]. intros y I (S1 & S2). rewrite Tb in I. apply in_map_iff in I as (i' & <- & _). cbn in S1, S2.
    rewrite (upto_same i Lo) in *. destruct (Nat.lt_trichotomy i' i) as [Z|[->|Z]]; [pose proof (upto_more _ _ Z); lia| |pose proof (upto_more _ _ Z); lia]. unfold size, TRCut.size in Ni. lia. }
  exists (Ex (upto cut (S j)) (S j) 0 0), h, t, (k, s). split; [exact R|]. split; [exact Rn|]. split; [exact W|]. split; [exact M|]. split.
  - intros Co. exact (proj1 (framed_core _ _ _ _ _ (asked_real _ _ R) H) Co M).
  - intros (c' & d' & b' & X'). exact (never_misframed _ _ _ _ X' M).
Qed.
(** More entries than requests: one octet too few and the rest is taken
    for another; the server answers it, and nothing asked for it. *)
Theorem more_taken : cut 0 + cut 1 <= size 0 -> exists t b g, Run cuts c d t b /\ len (begun t) = 1 /\ len (takes t) = 2 /\ In g (gens t) /\ ri_group g = 1.
Proof.
  intros L. destruct (asked_take 1 2 L) as (h & R).
  pose proof (As_more _ _ _ _ R (S_say _ _ 1 2 0 0 ltac:(lia)) ltac:(discriminate)) as R1. destruct (cuts_run _ _ R1) as (t & k & s & Rn & _ & H).
  destruct (here_say _ _ _ _ _ _ _ _ Rn H ltac:(lia)) as (k' & s' & R' & H'). eexists _, _, _. split; [exact R'|]. rewrite (t_begun _ _ _ _ H'), (t_takes _ _ _ _ H'), !length_map, !length_seq. do 2 (split; [reflexivity|]).
  split; [unfold gens; rewrite flat_map_app; apply in_or_app; right; left; reflexivity|reflexivity].
Qed.

(** *** HF's reading with another length *)
(** One request taken, of whatever length [f] says; nothing else. *)
Theorem off_took f a : 0 < a -> ReqPersists (k_proxy d) (job 0) -> f (size 0) <= upto size a -> exists t b, Run (off d f) c d t b /\
  begun t = map ask (seq 0 a) /\ takes t = [mkTaking 0 (Took (job 0)) 0 (f (size 0))] /\ gens t = [] /\ forall i q, ~ In (XsHead i q) t.
Proof.
  intros Pa P L.
  assert (Fl : exists t k s, Run (off d f) c d t (k, s) /\ Here (Ex a 0 0 0) t k s /\ gens t = [] /\ forall i q, ~ In (XsHead i q) t).
  { clear L Pa. induction a as [|n (t & k & s & R & H & Ge & Nh)]; [exists [], cfresh, sfresh; split; [apply Run_here|]; split; [constructor; try reflexivity; cbn; lia|split; [reflexivity|intros i q []]]|].
    destruct (here_write _ _ _ _ _ _ _ _ R H (fun _ => eq_refl)) as (k' & s' & R' & H'). eexists _, k', s'. split; [exact R'|]. split; [exact H'|]. unfold gens in *. rewrite flat_map_app, Ge. split; [reflexivity|].
    intros i q I. apply in_app_or in I as [I|I]; [exact (Nh _ _ I)|]. destruct I as [I|[I|[I|[]]]]; discriminate I. }
  destruct Fl as (t & k & s & R & H & Ge & Nh). pose proof (g_in _ _ _ _ H) as Gi. pose proof (g_all _ _ _ _ H) as Ga. pose proof (h_out _ _ _ _ H) as Ho. pose proof (g_log _ _ _ _ H) as Gl. pose proof (g_mode _ _ _ _ H) as Gm. pose proof (g_write _ _ _ _ H) as Gw.
  cbn [x_sent x_took upto skipn seq map] in *. rewrite <- Ga in Gi.
  assert (Ex : exists z, X a = txt 0 ++ z) by (destruct a as [|n]; [lia|]; unfold X; cbn; eauto). destruct Ex as (z & Ex).
  set (n := f (size 0)) in *. set (e := XsTake 0 (Took (job 0)) 0 n Reading false).
  assert (S1 : QARead.Step (off d f) c d (k, s) e (xapply e (k, s))).
  { split; [|split; [reflexivity|]].
    - split; [|split; [cbn [fst snd e sapply s_all]; rewrite Ho, <- Ga; apply begins_same|exact (fin_same _ _ _ _)]]. split; [exact Gw|]. cbn [Reads fst snd e]. split; [discriminate|]. cbn [off r_take view v_in]. rewrite Nat.sub_0_r. exists z, (firstn n (s_in s)).
      split; [|split; [symmetry; apply firstn_skipn|]].
      + cbn [std r_take view v_mode v_in v_end]. rewrite Gm, Gi, Ga, Ex. split.
        * apply (R1_take _ _ _ (job 0) z false Reading _ (proj2 (octets_strict lenient_req _ _ _ (Fn 0)) z)). right. split; [reflexivity|split; [reflexivity|exact P]].
        * apply E_took; [intros Z; destruct (Z P)|discriminate].
      + rewrite firstn_length_le by (rewrite Gi, Ga, X_len; exact L). rewrite Gi, Ga, Ex, length_app. unfold n. f_equal. unfold size, TRCut.size. lia.
    - cbn [xfacts fst snd e]. rewrite Gl. split; [reflexivity|]. unfold spos. rewrite Gi, Ga, X_len. lia. }
  exists (t ++ [e]), (xapply e (k, s)). split; [exact (Run_step _ _ _ _ _ _ _ R S1)|]. unfold gens, takes, begun in *. rewrite !flat_map_app, Ge. pose proof (t_begun _ _ _ _ H) as Tb. pose proof (t_takes _ _ _ _ H) as Tt. unfold takes, begun in Tb, Tt. rewrite Tb, Tt. cbn [x_sent x_took e ev_begun ev_takes ev_gens flat_map app map seq].
  rewrite app_nil_r. do 3 (split; [reflexivity|]). intros i q I. apply in_app_or in I as [I|[I|[]]]; [exact (Nh _ _ I)|discriminate I].
Qed.
Theorem off_shown f a : 0 < a -> ReqPersists (k_proxy d) (job 0) -> f (size 0) <> size 0 -> f (size 0) <= upto size a -> exists t b, Run (off d f) c d t b /\ Misframed t /\ len (begun t) = a /\ len (takes t) = 1.
Proof.
  intros Pa P N L. destruct (off_took f a Pa P L) as (t & b & R & Tb & Tt & _). exists t, b. split; [exact R|]. rewrite Tt, Tb, length_map, length_seq. split; [|auto]. exists (mkTaking 0 (Took (job 0)) 0 (f (size 0))), (job 0).
  rewrite Tt. split; [now left|]. split; [reflexivity|]. intros y I (A1 & A2). rewrite Tb in I. apply in_map_iff in I as (i & <- & _). cbn in A1, A2.
  destruct i as [|i]; [unfold size, TRCut.size in *; cbn in A2; lia|]. pose proof (upto_more 0 (S i) ltac:(lia)) as U. change (upto size 0) with 0 in U. change (0 = upto size (S i)) in A1. lia.
Qed.
End System.

(** ** It is not empty

    One request over and over, one response, and every length but the
    right one. *)
Section One.
Let job (_ : nat) := qa. Let rsp (_ : nat) := ok3_r. Let rtx (_ : nat) := ok3.
Theorem one_cut n : 0 < n -> n <> len ga -> exists t b, Run (cuts job (fun _ => n)) cl2 origin2 t b /\ Misframed t /\ ~ exists c' d' b', XRun c' d' t b'.
Proof.
  intros P N. destruct (cut_shown job (fun _ => n) rsp rtx cl2 origin2 (fun _ => fine_a) (fun _ => eq_refl) (fun _ => P) (fun _ => ok3_text) (fun _ => eq_refl) (fun _ => ltac:(discriminate)) eq_refl eq_refl 0 N) as (e & h & t & b & _ & R & _ & M & _ & X). eauto.
Qed.
Theorem one_more : exists t b g, Run (cuts job (fun _ => 1)) cl2 origin2 t b /\ len (begun t) = 1 /\ len (takes t) = 2 /\ In g (gens t) /\ ri_group g = 1.
Proof.
  refine (more_taken job (fun _ => 1) rsp rtx cl2 origin2 (fun _ => fine_a) (fun _ => eq_refl) (fun _ => ok3_text) (fun _ => eq_refl) (fun _ => ltac:(discriminate)) eq_refl eq_refl _). apply Nat.leb_le. vm_compute. reflexivity.
Qed.
Theorem one_off f : f (len ga) <> len ga -> exists t b, Run (off origin2 f) cl2 origin2 t b /\ Misframed t.
Proof.
  intros N. assert (E : forall a, a <= upto (size (txt job)) a) by (intros a; apply upto_enough; intros; exact fine_a).
  assert (Pq : ReqPersists (k_proxy origin2) (job 0)) by (apply persists_iff; split; [reflexivity|left; vm_compute; lia]).
  destruct (off_shown job (fun _ => 1) rtx cl2 origin2 (fun _ => fine_a) (fun _ => eq_refl) eq_refl f (S (f (len ga))) (Nat.lt_0_succ _) Pq N (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (E _))) as (t & b & R & M & _). eauto.
Qed.
End One.

(** ** Behind and before an intermediary

    [HFXProxy.PRun] takes the client's connection as a parameter
    ([HFXProxy.front]), so one read by another rule can be put there as it
    is: every theorem on [PRun] that is for any front holds of it.  With
    HF's rule it is the HTTP/1.1 connection of HF-X.  The connections to
    the origins are not a parameter there. *)
Definition front_by (r : rule) (c : ccfg) (d : scfg) : front := mkFront (cconn * sconn) xev qview rinst (QARead.Step r c d) shown ev_gens (fun g => (ri_group g, ri_ord g)).
Theorem front_run r c d G cu su t s : PRun (F := front_by r c d) G cu su jfresh t s -> Run r c d (down_ev t) (p_dn s).
Proof. intros R. apply down_proj in R. induction R as [|l b e b' _ IH S]; [constructor|exact (Run_step _ _ _ _ _ _ _ IH S)]. Qed.
Corollary front_std c d G cu su t s : PRun (F := front_by (std d) c d) G cu su jfresh t s -> XRun c d (down_ev t) (p_dn s).
Proof. intros R. exact (run_returns _ _ _ _ (front_run _ _ _ _ _ _ _ _ R)). Qed.
