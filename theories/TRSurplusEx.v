(** * SD-2.0-V: a response that nobody asked for (SD2-44)

    One request; the origin takes one octet for it, and one more for
    another; it answers both.  The client reads the first response as the
    answer to its request.  Of the second it says only that it is there
    and that nothing asked for it ([HFXRun.XcExtra]).  This is an execution
    of HF-X's two connections with [QADiffer.cuts] in the place of the
    origin's reading, and [TRLine] has no history of it.

    - [surplus_run]: it runs.  [surplus_seen]: what the client read is
      read right ([HopB]); that the origin took a request where none
      begins is seen ([BoundaryB]); the surplus octets have their label
      and are read as nothing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFContext HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx QAFrame QARead QADiffer TRLine TRBook TREnds.
From FvHttp Require TRCut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lr := (len ok3).

(** A client that need not close when it gets what it did not ask for. *)
Definition loose : ccfg := mkCcfg RoleUA true Must.
Section Surplus.
Let job (_ : nat) := qa.
Let cut (_ : nat) := 1.
Let rsp (_ : nat) := ok3_r.
Let rtx (_ : nat) := ok3.
Local Abbreviation X := TRCut.Ex.
Local Abbreviation H_ := (Here job cut rtx).
Local Abbreviation R_ := (QARead.Run (cuts job cut) loose origin2).
Definition answer (i : nat) : list xev := [XsAnswer i [mkRinst i 0 ok3_r ok3 (i * lr)] false; XsWrite ok3; XcArrive ok3].
Definition grab_ (i : nat) : xev := XsTake i (Took qa) i (i + 1) Reading false.
Definition surplus : list xev := [XcStart 0 qa (ser qa) 0; XcWrite (ser qa); XsArrive (ser qa); grab_ 0; grab_ 1] ++ answer 0 ++ answer 1 ++ [XcRead 0 ok3_r 0 lr true MSend; XcExtra lr (lr + lr)].
Theorem surplus_run : exists b, R_ surplus b.
Proof.
  assert (S0 : H_ (X 0 0 0 0) [] cfresh sfresh) by (constructor; try reflexivity; cbn; lia).
  destruct (here_write job cut rtx loose origin2 (fun _ => fine_a) (fun _ => eq_refl) eq_refl (cuts job cut) 0 0 0 0 [] _ _ (Run_here _ _ _) S0 (fun _ => eq_refl)) as (k1 & s1 & R1 & H1).
  destruct (here_take job cut rtx loose origin2 _ _ _ _ _ _ _ R1 H1 ltac:(vm_compute; lia)) as (k2 & s2 & R2 & H2).
  destruct (here_take job cut rtx loose origin2 _ _ _ _ _ _ _ R2 H2 ltac:(vm_compute; lia)) as (k3 & s3 & R3 & H3).
  destruct (here_say job cut rsp rtx loose origin2 (fun _ => ok3_text) (fun _ => eq_refl) (fun _ => ltac:(discriminate)) eq_refl _ _ _ _ _ _ _ _ R3 H3 ltac:(lia)) as (k4 & s4 & R4 & H4).
  destruct (here_say job cut rsp rtx loose origin2 (fun _ => ok3_text) (fun _ => eq_refl) (fun _ => ltac:(discriminate)) eq_refl _ _ _ _ _ _ _ _ R4 H4 ltac:(lia)) as (k5 & s5 & R5 & H5).
  destruct (here_read job cut rsp rtx loose origin2 (fun _ => eq_refl) (fun _ => ok3_text) (fun _ => eq_refl) (fun _ => ltac:(discriminate)) _ _ _ _ _ _ _ _ R5 H5 ltac:(lia) ltac:(lia)) as (k6 & s6 & R6 & H6).
  assert (Sx : XStep loose origin2 (k6, s6) (XcExtra lr (lr + lr)) (xapply (XcExtra lr (lr + lr)) (k6, s6))).
  { destruct H6 as [A1 A2 A3 A4 A5 A6 A7 A8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4]. cbn [TRCut.x_sent TRCut.x_took TRCut.x_said TRCut.x_got] in *.
    assert (Ci : c_in k6 = ok3) by (rewrite A2; vm_compute; reflexivity). assert (Ca : len (c_all k6) = lr + lr) by (rewrite A1; vm_compute; reflexivity). split; [|split; [reflexivity|]].
    - split; [|split; [cbn; rewrite A1, G8; apply begins_same|exact (fin_same _ _ _ _)]]. split; [left; exact A8|]. split; [exact A5|]. split; [apply skipn_all2; cbn [fst]; rewrite Ci; lia|]. exists CAdrift. split; [apply U_adrift; intros O; exact O|discriminate].
    - cbn [xfacts fst]. unfold kpos. rewrite Ca, Ci. split; [lia|]. split; [reflexivity|exact A5]. }
  eexists. refine (QADiffer.more _ _ _ _ _ _ (XcExtra lr (lr + lr)) R6 Sx eq_refl).
Qed.
End Surplus.

(** ** The conditions, computed *)
Definition of_reqb (t : list xev) (q i : nat) : bool := match nth_error (begun t) i with Some y => (qi_at y <=? q) && (q <? qi_at y + len (qi_text y)) | None => false end.
Definition hopb (t : list xev) : bool := let bk := bk_back (book_of t) in forallb (fun x => let '(i, a, z) := x in forallb (fun o => match o with Some (b, n) => forallb (fun q => of_reqb t q i) (seq b (Nat.max 1 n)) | None => false end) (firstn (z - a) (skipn a bk)) && (z <=? len bk)) (took_in t).
Lemma of_reqb_iff t q i : of_reqb t q i = true <-> Of_req t q i.
Proof.
  unfold of_reqb, Of_req. destruct (nth_error (begun t) i) as [y|]; [|split; [discriminate|intros (y & E & _); discriminate E]]. rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. split; [intros H; exists y; auto|intros (y0 & [= <-] & H); exact H].
Qed.
Theorem hopb_right t : hopb t = true -> HopB t.
Proof.
  unfold hopb. cbv zeta. rewrite forallb_forall. intros H i a z p I Lp. specialize (H _ I). cbn beta iota in H. apply andb_true_iff in H as [H L]. apply Nat.leb_le in L. rewrite forallb_forall in H. destruct (nth_error (bk_back (book_of t)) p) as [o|] eqn:E; [|apply nth_error_None in E; lia].
  assert (J : In o (firstn (z - a) (skipn a (bk_back (book_of t))))) by (apply (nth_error_In _ (p - a)); rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _)) by lia; rewrite nth_error_skipn; replace (a + (p - a)) with p by lia; exact E).
  specialize (H _ J). destruct o as [[b n]|]; [|discriminate H]. exists b, n. split; [exact E|]. rewrite forallb_forall in H. intros q Lq. apply of_reqb_iff, H, in_seq. exact Lq.
Qed.
Definition boundaryb (t : list xev) : bool := forallb (fun x => let '(a, n, f) := x in existsb (fun y => (qi_at y =? a) && (n <=? len (qi_text y)) && (negb f || (n =? len (qi_text y)))) (begun t)) (bk_got (book_of t)).
Theorem boundaryb_iff t : boundaryb t = true <-> BoundaryB t.
Proof.
  unfold boundaryb, BoundaryB. rewrite forallb_forall. split.
  - intros H a n f I. specialize (H _ I). cbn beta iota in H. apply existsb_exists in H as (y & Y & H). rewrite !andb_true_iff, orb_true_iff, negb_true_iff, !Nat.eqb_eq, Nat.leb_le in H. destruct H as ((H1 & H2) & H3). exists y. repeat split; auto. intros ->. destruct H3 as [H3|H3]; [discriminate H3|exact H3].
  - intros H [[a n] f] I. destruct (H _ _ _ I) as (y & Y & H1 & H2 & H3). apply existsb_exists. exists y. split; [exact Y|]. rewrite !andb_true_iff, orb_true_iff, negb_true_iff, !Nat.eqb_eq, Nat.leb_le. destruct f; auto.
Qed.
Theorem surplus_seen : HopB surplus /\ ~ BoundaryB surplus /\ skips (XcExtra lr (lr + lr)) = true /\ took_in surplus = [(0, 0, lr)] /\ nth_error (bk_back (book_of surplus)) lr = Some (Some (1, 1)).
Proof.
  split; [apply hopb_right; vm_compute; reflexivity|]. split; [intros H; apply boundaryb_iff in H; vm_compute in H; discriminate H|]. repeat split; vm_compute; reflexivity.
Qed.
