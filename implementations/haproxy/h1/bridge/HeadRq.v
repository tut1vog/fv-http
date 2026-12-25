(** * The request line: the label machine against [HapReqLine] *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From FvHttp Require Import Bytes HapReqLine.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach RqRun MachExt MachStage.
From FvH1B Require Import HeadBase.
Import ListNotations.
Local Open Scope Z_scope.

Section RQ.
Variables (X : bytes) (hnum : int) (fl0 : int).
Local Notation x := (o2bs X).
Local Notation Cur := (Cur X).
Local Notation seg := (seg X).
Local Notation R := (hap_reqline X).

Definition At (st : qst) (i : Z) : Prop := R = qrun (S (length X - Z.to_nat i)) st (at_ X i).
Lemma at_0 : At QBefore 0.
Proof. unfold At, hap_reqline, at_. rewrite Nat.sub_0_r. reflexivity. Qed.
Lemma at_step st i c y : At st i -> Cur i c y -> R = match qstep st c with
  | QNext st' => qrun (S (length X - Z.to_nat (i + 1))) st' y | QLine m u v => QDone (rev m, rev u, rev v) y | QInv => QErr end.
Proof.
  intros A C. pose proof (cur_lt _ _ _ _ C) as [L _]. rewrite nb_x in L. destruct C as [H E]. unfold At in A. rewrite E, qrun_cons in A. rewrite A.
  replace (S (length X - Z.to_nat (i + 1)))%nat with (length X - Z.to_nat i)%nat by lia. reflexivity.
Qed.
Lemma at_next st st' i c y : At st i -> Cur i c y -> qstep st c = QNext st' -> At st' (i + 1).
Proof. intros A C E. unfold At. rewrite (at_step _ _ _ _ A C), E, (cur_next _ _ _ _ C). reflexivity. Qed.
Lemma at_swap st st' i c y : At st i -> Cur i c y -> qstep st c = qstep st' c -> At st' i.
Proof.
  intros A C E. unfold At. rewrite (at_step _ _ _ _ A C), E. pose proof (cur_lt _ _ _ _ C) as [L _]. rewrite nb_x in L.
  destruct C as [H Ey]. rewrite Ey, qrun_cons. replace (S (length X - Z.to_nat (i + 1)))%nat with (length X - Z.to_nat i)%nat by lia. reflexivity.
Qed.

Definition segM (l : sls) := seg (mp l) (mp l + ml l).
Definition segU (l : sls) := seg (up l) (up l + ul l).
Definition segV (l : sls) := seg (vp l) (vp l + vl l).
Definition MM (l : sls) (k : Z) (i : Z) : Prop := mp l = k /\ 0 <= k /\ 0 <= ml l /\ mp l + ml l <= i /\ meth l = Some (fmeth (o2bs (segM l))).
Definition UU (l : sls) (k i : Z) : Prop := k <= up l /\ 0 <= ul l /\ up l + ul l <= i.
Definition VV (l : sls) (k i : Z) : Prop := k <= vp l /\ 0 <= vl l /\ vp l + vl l <= i.

Definition RI (L : lbl) (s : rq) : Prop :=
  0 <= pi s /\ (flags s = fl0 \/ flags s = Int.or fl0 (Int.repr 16)) /\ hc s = 0 /\ let l := sl s in let i := pi s in
  match L with
  | RqBefore => i < nb x /\ At QBefore i
  | RqBeforeCr => i < nb x /\ At QBeforeCR i
  | RqMeth => i < nb x /\ mp l = sk s /\ 0 <= sk s <= i /\ At (QMeth (rev (seg (mp l) i))) i
  | RqMethSp => i < nb x /\ MM l (sk s) i /\ At (QMethSp (rev (segM l))) i
  | RqUri => MM l (sk s) i /\ sk s <= up l <= i /\ At (QUri (rev (segM l)) (rev (seg (up l) i))) i
  | RqUri2 => i < nb x /\ MM l (sk s) i /\ sk s <= up l <= i /\ At (QUri (rev (segM l)) (rev (seg (up l) i))) i
  | RqUriSp => i < nb x /\ MM l (sk s) i /\ UU l (sk s) i /\ At (QUriSp (rev (segM l)) (rev (segU l))) i
  | RqVer => i < nb x /\ MM l (sk s) i /\ UU l (sk s) i /\ sk s <= vp l <= i /\ At (QVer (rev (segM l)) (rev (segU l)) (rev (seg (vp l) i))) i
  | RqLineEol => i < nb x /\ vl l = 0
  | Req09Uri | Req09UriE | Req09Ver => i < nb x
  | RqLineEnd => i < nb x /\ (vl l = 0 \/ MM l (sk s) i /\ UU l (sk s) i /\ VV l (sk s) i /\ (forall y, Cur i LF y -> R = QDone (segM l, segU l, segV l) y))
  | HdrFirst => i < nb x /\ MM l (sk s) i /\ UU l (sk s) i /\ VV l (sk s) i /\ R = QDone (segM l, segU l, segV l) (at_ X i)
  | LastLf => i < nb x /\ vl l = 0
  | _ => True
  end.

Ltac sls_cbn := cbn [pi sk sol hc sl flags found fixed st set_st set_pi set_sl set_sol set_flags set_hd sl_m sl_u sl_v sl_meth mp ml up ul vp vl meth] in *.

Ltac triv := cbn [fst snd]; unfold RI; sls_cbn; repeat split; auto; try lia.
Lemma eat_ri L w s : (pi s + 1 < nb x -> RI L (set_pi s (pi s + 1))) -> RI Ood (set_st (set_pi s (pi s + 1)) w) ->
  RI (fst (eat x L w s)) (snd (eat x L w s)).
Proof. intros H K. unfold eat. destruct (pi s + 1 <? nb x) eqn:E; [apply Z.ltb_lt in E; exact (H E)|exact K]. Qed.
Lemma mm_mono l k i j : MM l k i -> i <= j -> MM l k j.
Proof. unfold MM. intuition lia. Qed.
Lemma uu_mono l k i j : UU l k i -> i <= j -> UU l k j.
Proof. unfold UU. intuition lia. Qed.
Lemma vv_mono l k i j : VV l k i -> i <= j -> VV l k j.
Proof. unfold VV. intuition lia. Qed.

(** One octet against each state of the reference; decided. *)
Lemma q_uri_vis c m u : (Byte.signed (o2b c) - 33) mod 256 <=? 93 = true -> (Byte.signed (o2b c) =? 35) = false -> qstep (QUri m u) c = QNext (QUri m (c :: u)).
Proof. destruct c; vm_compute; intros A B; first [reflexivity|discriminate]. Qed.
Lemma q_uri_sp c m u : (Byte.signed (o2b c) - 33) mod 256 <=? 93 = false -> cl1 (o2b c) 8 = true -> qstep (QUri m u) c = QNext (QUriSp m u).
Proof. destruct c; vm_compute; intros A B; first [reflexivity|discriminate]. Qed.
Lemma q_sp_ver c m u : cl1 (o2b c) 4 = false -> qstep (QUriSp m u) c = qstep (QVer m u []) c.
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma q_sp_uri c m : cl1 (o2b c) 4 = false -> qstep (QMethSp m) c = qstep (QUri m []) c.
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma q_bef c : cl1 (o2b c) 32 = true -> qstep QBefore c = qstep (QMeth []) c.
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma q_meth_tok c m : cl1 (o2b c) 32 = true -> islower_z (Byte.unsigned (o2b c)) = false -> qstep (QMeth m) c = QNext (QMeth (c :: m)).
Proof. destruct c; vm_compute; intros A B; first [reflexivity|discriminate]. Qed.
Lemma q_meth_sp c m : cl1 (o2b c) 32 = false -> cl1 (o2b c) 8 = true -> qstep (QMeth m) c = QNext (QMethSp m).
Proof. destruct c; vm_compute; intros A B; first [reflexivity|discriminate]. Qed.
Lemma q_msp c m : cl1 (o2b c) 8 = true -> qstep (QMethSp m) c = QNext (QMethSp m).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma q_usp c m u : cl1 (o2b c) 8 = true -> qstep (QUriSp m u) c = QNext (QUriSp m u).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma q_ver c m u v : cl1 (o2b c) 64 = true -> qstep (QVer m u v) c = QNext (QVer m u (c :: v)).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma q_crlf c : cl1 (o2b c) 16 = true -> c = CR \/ c = LF.
Proof. destruct c; vm_compute; intros A; first [discriminate|auto]. Qed.
Lemma o_eq c k : (Byte.signed (o2b c) =? Byte.signed (o2b k)) = true -> c = k.
Proof.
  intros E. apply Z.eqb_eq in E. rewrite <- (b2o_o2b c), <- (b2o_o2b k). f_equal. rewrite <- (Byte.repr_signed (o2b c)), E. apply Byte.repr_signed.
Qed.
Lemma o_lf c : (Byte.signed (o2b c) =? 10) = true -> c = LF. Proof. exact (o_eq c LF). Qed.
Lemma o_cr c : (Byte.signed (o2b c) =? 13) = true -> c = CR. Proof. exact (o_eq c CR). Qed.


(** The end of a line without a version (HTTP/0.9), and of one with it. *)
Lemma fl_or s : flags s = fl0 \/ flags s = Int.or fl0 (Int.repr 16) -> Int.or (flags s) (Int.repr 16) = Int.or fl0 (Int.repr 16).
Proof. intros [-> | ->]; [reflexivity|]. rewrite Int.or_assoc, Int.or_idem. reflexivity. Qed.

Lemma eol_ri s : 0 <= pi s < nb x -> flags s = fl0 \/ flags s = Int.or fl0 (Int.repr 16) -> hc s = 0 ->
  (vl (sl s) = 0 \/ MM (sl s) (sk s) (pi s) /\ UU (sl s) (sk s) (pi s) /\ VV (sl s) (sk s) (pi s) /\
     At (QVer (rev (segM (sl s))) (rev (segU (sl s))) (rev (segV (sl s)))) (pi s) /\
     (Byte.signed (bat x (pi s)) = 13 \/ Byte.signed (bat x (pi s)) = 10)) ->
  RI (fst (rqline_eol x hnum s)) (snd (rqline_eol x hnum s)).
Proof.
  intros Hp Hf Hc H. destruct (cur_ex X _ Hp) as (c & y & C). unfold rqline_eol. cbv zeta. rewrite Hc, !(cur_sgn _ _ _ _ C).
  rewrite (cur_bat _ _ _ _ C) in H.
  match goal with |- context [set_flags s ?f] => set (f1 := f) end.
  assert (F : f1 = fl0 \/ f1 = Int.or fl0 (Int.repr 16)) by (unfold f1; destruct (_ && _); [right; exact (fl_or s Hf)|exact Hf]). clearbody f1.
  destruct (negb (Int.ltu _ _)); [triv|].
  destruct (Int.eq _ _); [triv|].
  destruct (Byte.signed (o2b c) =? 13) eqn:E13.
  - apply eat_ri; [|triv]. sls_cbn. intros L. unfold RI. sls_cbn. split; [lia|]. split; [exact F|]. split; [exact Hc|]. split; [exact L|].
    destruct H as [H|(M & U & V & A & _)]; [left; exact H|right].
    split; [eapply mm_mono; [exact M|lia]|]. split; [eapply uu_mono; [exact U|lia]|]. split; [eapply vv_mono; [exact V|lia]|].
    intros y' C'. apply o_cr in E13. subst c.
    pose proof (at_step _ _ _ _ (at_next _ _ _ _ _ A C eq_refl) C') as Q. cbn [qstep] in Q. change (byte_eqb LF LF) with true in Q. cbv iota in Q. rewrite !rev_involutive in Q. exact Q.
  - unfold RI. sls_cbn. cbn [fst snd]. sls_cbn. split; [lia|]. split; [exact F|]. split; [exact Hc|]. split; [lia|].
    destruct H as [H|(M & U & V & A & D)]; [left; exact H|right]. repeat (split; [assumption|]). intros y' C'.
    pose proof (at_step _ _ _ _ A C') as Q. cbn in Q. rewrite !rev_involutive in Q. exact Q.
Qed.

Ltac chars C := rewrite ?(cur_cls _ _ _ _ _ C), ?(cur_sgn _ _ _ _ C), ?(cur_bat _ _ _ _ C).
Ltac eatr := apply eat_ri; [intros ?; sls_cbn; unfold RI; sls_cbn; split; [lia|]; split; [assumption|]; split; [first [assumption|reflexivity]|]; split; [lia|]|triv].

Lemma rquri2_ri s : RI RqUri2 s -> RI (fst (rquri2 x s)) (snd (rquri2 x s)).
Proof.
  intros (Hp & Hf & Hc & L & M & Hu & A). destruct s as [st0 i k so hc0 l fl fo fx]. sls_cbn. destruct (cur_ex X i ltac:(lia)) as (c & y & C). unfold rquri2. cbv zeta. sls_cbn. chars C.
  assert (0 <= k) by (destruct M as (? & ? & ? & ? & _); lia).
  destruct (_ <=? 93) eqn:E1.
  - destruct (_ =? 35) eqn:E2; [triv|]. eatr. split; [eapply mm_mono; [exact M|lia]|]. split; [lia|]. erewrite seg_rev; [|lia|exact C].
    exact (at_next _ _ _ _ _ A C (q_uri_vis c _ _ E1 E2)).
  - destruct (cl1 (o2b c) 8) eqn:E2; [|destruct (128 <=? _); [triv|]; destruct (cl1 (o2b c) 16); triv].
    eatr. split; [eapply mm_mono; [exact M|lia]|]. split; [unfold UU; sls_cbn; lia|]. unfold segU, segM. sls_cbn. replace (up l + (i - up l)) with i by lia.
    exact (at_next _ _ _ _ _ A C (q_uri_sp c _ _ E1 E2)).
Qed.

Lemma rstep_ri L s : term L = false -> RI L s -> RI (fst (rstep x hnum RULES L s)) (snd (rstep x hnum RULES L s)).
Proof.
  intros T (Hp & Hf & Hc & H). destruct s as [st0 i k so hc0 l fl fo fx]. sls_cbn. subst hc0.
  destruct L; try discriminate T; cbn [rstep]; cbv zeta; sls_cbn.
  - (* RqBefore *) destruct H as (L & A). destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (cl1 (o2b c) 32) eqn:E1; [|destruct (cl1 (o2b c) 16) eqn:E2; cbn [negb]; [|triv]].
    + unfold RI. cbn [fst snd]. sls_cbn. rewrite seg_nil. repeat split; auto; try lia. exact (at_swap _ _ _ _ _ A C (q_bef c E1)).
    + destruct (Byte.signed (o2b c) =? 10) eqn:E3.
      * apply o_lf in E3. subst c. eatr. exact (at_next _ _ _ _ _ A C eq_refl).
      * destruct (q_crlf c E2) as [-> | ->]; [|discriminate E3]. eatr. exact (at_next _ _ _ _ _ A C eq_refl).
  - (* RqBeforeCr *) destruct H as (L & A). destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (Byte.signed (o2b c) =? 10) eqn:E3; cbn [negb]; [|triv]. apply o_lf in E3. subst c. eatr. exact (at_next _ _ _ _ _ A C eq_refl).
  - (* RqMeth *) destruct H as (L & Hk & Hki & A). destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (cl1 (o2b c) 32) eqn:E1; [|destruct (cl1 (o2b c) 8) eqn:E2; [|destruct (cl1 (o2b c) 16) eqn:E3; [|triv]]].
    + destruct (islower_z _) eqn:El.
      * destruct (harden RULES fo fx (Int.repr 2)) as [[fo' fx'] r] eqn:Hh. destruct (Int.eq r Int.zero) eqn:Er; cbn [negb]; [|triv]. exfalso.
        unfold harden in Hh.
        assert (Z2 : Int.eq (Int.and (Int.or RULES (Int.not fo)) (Int.repr 2)) Int.zero = false).
        { apply Int.eq_false. intros Q. apply (f_equal (fun z => Int.testbit z 1)) in Q. rewrite Int.bits_and, Int.bits_or, Int.bits_zero in Q by (vm_compute; split; congruence).
          change (Int.testbit RULES 1) with true in Q. change (Int.testbit (Int.repr 2) 1) with true in Q. discriminate Q. }
        rewrite Z2 in Hh. change (Int.eq (Int.and RULES (Int.repr 2)) Int.zero) with false in Hh. injection Hh as _ _ <-. discriminate Er.
      * eatr. split; [exact Hk|]. split; [lia|]. erewrite seg_rev; [|lia|exact C]. exact (at_next _ _ _ _ _ A C (q_meth_tok c _ E1 El)).
    + eatr. assert (Es : segM (sl_meth (sl_m l (mp l) (i - mp l)) (fmeth (Mach.sub x k (i - mp l)))) = seg (mp l) i)
        by (unfold segM; sls_cbn; f_equal; lia).
      split; [|rewrite Es; exact (at_next _ _ _ _ _ A C (q_meth_sp c _ E1 E2))].
      unfold MM. rewrite Es. sls_cbn. repeat split; try lia. rewrite sub_seg by lia. rewrite Hk. do 4 f_equal. lia.
    + triv.
  - (* RqMethSp *) destruct H as (L & M & A). destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (cl1 (o2b c) 4) eqn:E1; cbn [negb]; [destruct (cl1 (o2b c) 8) eqn:E2; [|triv]|].
    + eatr. split; [eapply mm_mono; [exact M|lia]|]. exact (at_next _ _ _ _ _ A C (q_msp c _ E2)).
    + unfold RI. cbn [fst snd]. sls_cbn. rewrite seg_nil. split; [lia|]. split; [assumption|]. split; [reflexivity|]. split; [exact M|].
      split; [destruct M as (? & ? & ? & ? & _); lia|]. exact (at_swap _ _ _ _ _ A C (q_sp_uri c _ E1)).
  - (* RqUri *) destruct H as (M & Hu & A). destruct (nb x <=? i) eqn:El; [triv|]. apply Z.leb_gt in El. revert El.
    fold (rquri2 x (mkRq st0 i k so 0 l fl fo fx)). intros El. apply (rquri2_ri (mkRq st0 i k so 0 l fl fo fx)). unfold RI. sls_cbn. repeat (split; [first [lia|assumption|reflexivity]|]). exact A.
  - (* RqUri2 *) apply (rquri2_ri (mkRq st0 i k so 0 l fl fo fx)). exact (conj Hp (conj Hf (conj eq_refl H))).
  - (* RqUriSp *) destruct H as (L & M & U & A). destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (cl1 (o2b c) 4) eqn:E1; cbn [negb]; [destruct (cl1 (o2b c) 8) eqn:E2; [|triv]|].
    + eatr. split; [eapply mm_mono; [exact M|lia]|]. split; [eapply uu_mono; [exact U|lia]|]. exact (at_next _ _ _ _ _ A C (q_usp c _ _ E2)).
    + unfold RI. cbn [fst snd]. sls_cbn. rewrite seg_nil. split; [lia|]. split; [assumption|]. split; [reflexivity|]. split; [lia|]. split; [exact M|]. split; [exact U|].
      split; [destruct M as (? & ? & ? & ? & _); lia|]. exact (at_swap _ _ _ _ _ A C (q_sp_ver c _ _ E1)).
  - (* RqVer *) destruct H as (L & M & U & Hv & A). assert (0 <= k) by (destruct M as (? & ? & ? & ? & _); lia). destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (cl1 (o2b c) 64) eqn:E1; [|destruct (cl1 (o2b c) 16) eqn:E2; [|triv]].
    + eatr. split; [eapply mm_mono; [exact M|lia]|]. split; [eapply uu_mono; [exact U|lia]|]. split; [lia|].
      erewrite seg_rev; [|lia|exact C]. exact (at_next _ _ _ _ _ A C (q_ver c _ _ _ E1)).
    + apply eol_ri; sls_cbn; [lia|assumption|reflexivity|]. right. split; [exact M|]. split; [exact U|]. split; [unfold VV; sls_cbn; lia|].
      split; [unfold segV; sls_cbn; replace (vp l + (i - vp l)) with i by lia; exact A|]. rewrite (cur_bat _ _ _ _ C). destruct (q_crlf c E2) as [-> | ->]; [left|right]; reflexivity.
  - triv.
  - triv.
  - triv.
  - destruct H as (L & V). apply eol_ri; sls_cbn; auto; lia.
  - (* RqLineEnd *) destruct H as (L & H). destruct (vl l =? 0) eqn:Ev; [apply Z.eqb_eq in Ev; triv|]. apply Z.eqb_neq in Ev.
    destruct H as [H|(M & U & V & Q)]; [contradiction|]. destruct (cur_ex X i ltac:(lia)) as (c & y & C). chars C.
    destruct (Byte.signed (o2b c) =? 10) eqn:E3; cbn [negb]; [|triv]. apply o_lf in E3. subst c. eatr.
    split; [eapply mm_mono; [exact M|lia]|]. split; [eapply uu_mono; [exact U|lia]|]. split; [eapply vv_mono; [exact V|lia]|].
    rewrite (cur_next _ _ _ _ C). exact (Q _ C).
  - triv.
Qed.

Theorem mrun_ri n : forall L s, RI L s -> RI (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)).
Proof.
  induction n as [|n IH]; intros L s H; [exact H|]. cbn [mrun]. destruct (term L) eqn:T; [exact H|].
  pose proof (rstep_ri L s T H) as K. destruct (rstep x hnum RULES L s) as [L' s']. exact (IH _ _ K).
Qed.
End RQ.

(** ** The version bit of the flags *)
Definition v11b (v : bytes) : bool :=
  (Z.of_nat (length v) =? 8) && ((49 <? Byte.signed (o2b (nth 5 v Init.Byte.x00))) ||
    ((Byte.signed (o2b (nth 5 v Init.Byte.x00)) =? 49) && (49 <=? Byte.signed (o2b (nth 7 v Init.Byte.x00))))).
Section VB.
Variables (X : bytes) (hnum fl0 : int).
Local Notation x := (o2bs X).
Definition VF (l : sls) : int :=
  if (vl l =? 8) && ((49 <? sgn x (vp l + 5)) || ((sgn x (vp l + 5) =? 49) && (49 <=? sgn x (vp l + 7)))) then Int.or fl0 (Int.repr 16) else fl0.
Definition VI (L : lbl) (s : rq) : Prop :=
  match L with
  | RqLineEnd | HdrFirst | LastLf => flags s = VF (sl s)
  | Ood | Invalid | Full | Unsup | InvalidChar => True
  | _ => flags s = fl0
  end.
Lemma eol_vi s : flags s = fl0 -> VI (fst (rqline_eol x hnum s)) (snd (rqline_eol x hnum s)).
Proof.
  intros H. unfold rqline_eol. cbv zeta. match goal with |- context [set_flags s ?f] => replace f with (VF (sl s)) by (unfold VF; rewrite H; reflexivity) end.
  destruct (negb _); [exact I|]. destruct (Int.eq _ _); [exact I|]. destruct (_ =? 13); [|reflexivity]. unfold eat. destruct (_ <? _); [reflexivity|exact I].
Qed.
Lemma rstep_vi L s : term L = false -> VI L s -> VI (fst (rstep x hnum RULES L s)) (snd (rstep x hnum RULES L s)).
Proof.
  intros T H. destruct L; try discriminate T; cbn [VI] in H; cbn [rstep]; cbv zeta; try exact (eol_vi _ H);
    cbv [rquri2 eat]; cbv zeta; MachExt.cases_if;
    first [apply eol_vi; exact H|cbn [fst snd flags set_pi set_st set_sol set_flags set_hd set_sl VI sl]; first [exact I|exact H]].
Qed.
Lemma mrun_vi n : forall L s, VI L s -> VI (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)).
Proof.
  induction n as [|n IH]; intros L s H; [exact H|]. cbn [mrun]. destruct (term L) eqn:T; [exact H|].
  pose proof (rstep_vi L s T H) as K. destruct (rstep x hnum RULES L s) as [L' s']. exact (IH _ _ K).
Qed.
Lemma nth_seg k a n : 0 <= a -> (Z.of_nat k < n) -> nth k (seg X a (a + n)) Init.Byte.x00 = nth (Z.to_nat a + k) X Init.Byte.x00.
Proof. intros Ha Hk. unfold seg. rewrite nth_firstn, nth_skipn. replace (k <? _)%nat with true; [reflexivity|]. symmetry. apply Nat.ltb_lt. lia. Qed.
Lemma sgn_nth i : sgn x i = Byte.signed (o2b (nth (Z.to_nat i) X Init.Byte.x00)).
Proof. unfold sgn, bat, o2bs. rewrite <- (map_nth o2b). reflexivity. Qed.
Lemma vf_v11 l : 0 <= vp l -> 0 <= vl l -> vp l + vl l <= nb x -> VF l = if v11b (segV X l) then Int.or fl0 (Int.repr 16) else fl0.
Proof.
  intros H1 H2 H3. unfold VF, v11b, segV. rewrite (seg_len X) by lia. replace (vp l + vl l - vp l) with (vl l) by lia.
  destruct (vl l =? 8) eqn:E; [|reflexivity]. apply Z.eqb_eq in E. rewrite !nth_seg by lia. rewrite !sgn_nth.
  replace (Z.to_nat (vp l + 5)) with (Z.to_nat (vp l) + 5)%nat by lia. replace (Z.to_nat (vp l + 7)) with (Z.to_nat (vp l) + 7)%nat by lia. reflexivity.
Qed.
End VB.
