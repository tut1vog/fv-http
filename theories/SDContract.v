(** * SD30: the reader contracts behind the closing-read result

    Review SD-R10: [SDMsg.h1_exec_msg_provfree] assumes [MsgFaithful] and
    [MsgStable] on the reported message end.  This file separates what
    each contract does.

    - [commit_decomp]: for a faithful, stable reader, what the reader
      has in hand at a commitment *starts with the whole next write*:
      [avail s = wbytes w ++ y].  So [MsgFaithful] applies to [avail s]
      directly.
    - [exec_ends_nms], [h1_exec_msg_provfree_nms]: the SD20/SD21 results
      without [MsgStable].  [MsgStable] was used in the proof, but is
      redundant given [faithful_tr] and [accept_stable].
    - [consumption_msgfaithful]: for a reader that never closes on an
      accepted request, the consumption end itself satisfies
      [MsgFaithful]: the contract costs nothing there.
    - [msgfaithful_unsatisfiable]: for a closing reader it can be
      impossible.  A faithful, stable reader whose write class has two
      lengths admits *no* [me] satisfying [MsgFaithful]: the bytes alone
      do not say where the message ended.  The contract is a real
      obligation on the implementation (an instantiation task), not a
      consequence of the execution model. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine CompTrace SDExecution SDCorrespondence SDCarrier SDH1 SDMsg.
Import ListNotations.

Section Contract.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).

  Local Abbreviation sgot s := (s_got A W Q' s).
  Local Abbreviation sfwd s := (s_fwd A W Q' s).
  Local Abbreviation spos s := (s_pos A W Q' s).
  Local Abbreviation av s := (avail A W Q' wbytes s).

  Theorem commit_decomp s q r c :
    Reach A W Q' wbytes P mr s -> s_bclosed _ _ _ s = false -> mr (av s) = MAcc q r c ->
    exists pre w post y, sfwd s = pre ++ w :: post /\ length pre = length (sgot s) /\ P w /\
      av s = wbytes w ++ y /\ spos s = length (carrier wbytes pre) /\ length (wbytes w) <= length (av s) - length r.
  Proof.
    intros Hr B E.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as I.
    destruct (read_next _ _ _ _ wbytes view R P mr Hf Hs s q r c I B E) as (pre & w & post & Ef & Lp & _ & _).
    destruct I as (I0 & _ & I2 & _). specialize (I2 B).
    assert (Pw : P w) by (rewrite Ef in I0; apply Forall_app in I0 as [_ I0]; inversion I0; assumption).
    assert (F : firstn (length (sgot s)) (pre ++ w :: post) = pre)
      by (rewrite <- Lp, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
    assert (Sk : skipn (spos s) (wire A W Q' wbytes s) = wbytes w ++ (carrier wbytes post ++ s_tail _ _ _ s)).
    { unfold wire. rewrite I2, Ef, F. unfold carrier. rewrite flat_map_app, <- app_assoc, skipn_len_app.
      cbn [flat_map]. rewrite <- app_assoc. reflexivity. }
    set (z := skipn (s_dlv _ _ _ s - spos s) (skipn (spos s) (wire A W Q' wbytes s))).
    assert (Ez : av s ++ z = wbytes w ++ (carrier wbytes post ++ s_tail _ _ _ s)).
    { unfold z, avail. rewrite firstn_skipn. exact Sk. }
    pose proof (Hs _ z _ _ _ E) as E'. rewrite Ez in E'.
    destruct Hf as [_ Hw]. destruct (Hw _ _ _ _ _ Pw E') as [_ Hr'].
    pose proof (f_equal (@length A) Ez) as Lz. rewrite !length_app in Lz.
    assert (Lw : length (wbytes w) <= length (av s) - length r).
    { destruct Hr' as [Hr'|(_ & y1 & Hy)].
      - apply (f_equal (@length A)) in Hr'. rewrite !length_app in Hr'. lia.
      - apply (f_equal (@length A)) in Hy. rewrite !length_app in Hy. lia. }
    exists pre, w, post, (skipn (length (wbytes w)) (av s)).
    split; [exact Ef|]. split; [exact Lp|]. split; [exact Pw|]. split; [|split; [rewrite I2, Ef, F; reflexivity|exact Lw]].
    rewrite <- (firstn_skipn (length (wbytes w)) (av s)) at 1. f_equal.
    pose proof (f_equal (firstn (length (wbytes w))) Ez) as Fz.
    rewrite firstn_app, (firstn_app (length (wbytes w)) (wbytes w)), Nat.sub_diag, firstn_O, app_nil_r, firstn_all in Fz.
    replace (length (wbytes w) - length (av s)) with 0 in Fz by lia. rewrite firstn_O, app_nil_r in Fz. exact Fz.
  Qed.

  Variable me : list A -> nat.
  Hypothesis Hmf : MsgFaithful A W Q' wbytes P mr me.

  Lemma commit_msg_end s q r c :
    Reach A W Q' wbytes P mr s -> s_bclosed _ _ _ s = false -> mr (av s) = MAcc q r c ->
    spos s + me (av s) = cum A W wbytes (sfwd s) (S (length (sgot s))) /\
    cum A W wbytes (sfwd s) (S (length (sgot s))) <= spos s + (length (av s) - length r) /\
    S (length (sgot s)) <= length (sfwd s).
  Proof.
    intros Hr B E. destruct (commit_decomp s q r c Hr B E) as (pre & w & post & y & Ef & Lp & Pw & Ea & Ep & Lw).
    assert (M : me (av s) = length (wbytes w)) by (rewrite Ea in *; exact (Hmf w y q r c Pw E)).
    assert (Cum : cum A W wbytes (sfwd s) (S (length (sgot s))) = spos s + length (wbytes w)).
    { unfold cum. rewrite Ef, <- Lp, Ep, firstn_app, firstn_all2 by lia.
      replace (S (length pre) - length pre) with 1 by lia. cbn [firstn]. unfold carrier.
      rewrite flat_map_app, length_app. cbn. rewrite app_nil_r. reflexivity. }
    rewrite Cum, M. split; [reflexivity|]. split; [lia|]. rewrite Ef, length_app, <- Lp. cbn. lia.
  Qed.

  (** [SDMsg.exec_ends] without [MsgStable]. *)
  Theorem exec_ends_nms h : Exec A W Q' wbytes P mr h -> forall s t, h = s :: t ->
    length (recm A W Q' wbytes me h) = length (sgot s) /\ length (recf A W Q' h) = length (sgot s) /\
    forall j, j < length (sgot s) ->
      nth j (recm A W Q' wbytes me h) 0 = cum A W wbytes (sfwd s) (S j) /\
      cum A W wbytes (sfwd s) (S j) <= nth j (recf A W Q' h) 0.
  Proof.
    induction 1 as [|s h e s' X IH St]; intros s0 t E; injection E as E1 E2; subst s0 t.
    - split; [reflexivity|]. split; [reflexivity|]. intros j L. cbn in L. lia.
    - destruct (IH s h eq_refl) as (Lm & Lf & H).
      pose proof (exec_reach _ _ _ _ _ _ s h X) as Hr.
      pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (_ & I1 & _).
      pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
      rewrite recm_cons, recf_cons.
      destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
        cbn [s_got s_fwd s_pos] in *; rewrite ?Nat.eqb_refl.
      + split; [exact Lm|]. split; [exact Lf|]. intros j L.
        rewrite (cum_app _ _ wbytes) by lia. exact (H j L).
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
      + destruct (Nat.eqb_spec (length (sgot s ++ [q])) (length (sgot s))) as [Eq|_];
          [rewrite length_app in Eq; cbn in Eq; lia|].
        destruct (commit_msg_end s q r c Hr B E) as (C1 & C2 & C3).
        rewrite !length_app. cbn [length]. split; [lia|]. split; [lia|].
        intros j L. destruct (Nat.eq_dec j (length (sgot s))) as [->|N].
        * rewrite (app_nth2 (recm _ _ _ _ _ _)), (app_nth2 (recf _ _ _ _)) by lia. rewrite Lm, Lf, Nat.sub_diag. cbn [nth]. split; lia.
        * rewrite (app_nth1 (recm _ _ _ _ _ _)), (app_nth1 (recf _ _ _ _)) by lia. apply H. lia.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
  Qed.

  (** [SDMsg.h1_exec_msg_provfree] without [MsgStable]. *)
  Theorem h1_exec_msg_provfree_nms s t :
    (forall w, P w -> wbytes w <> []) -> Exec A W Q' wbytes P mr (s :: t) ->
    ProvFree P_h1 (ctrace (ends A W wbytes (sfwd s)) (recm A W Q' wbytes me (s :: t))).
  Proof.
    intros Ne X. pose proof (exec_reach _ _ _ _ _ _ s t X) as Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    destruct (exec_ends_nms _ X s t eq_refl) as (Lm & _ & H).
    apply h1_no_desync_provfree; [exact (ends_incr _ _ wbytes P _ Ne F)|].
    intros (j & Lj & N). apply N. rewrite Lm in Lj.
    rewrite (nth_error_nth' _ 0) by lia. rewrite (ends_nth _ _ wbytes) by lia. f_equal. exact (proj1 (H j Lj)).
  Qed.
End Contract.

(** The consumption end of a reader. *)
Definition cons_end {Q' A} (mr : mreader Q' A) (x : list A) : nat :=
  match mr x with MAcc _ r _ => length x - length r | _ => 0 end.

(** A reader that never closes on an accepted request reports its message
    end for free. *)
Theorem consumption_msgfaithful {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop)
  (mr : mreader Q' A) :
  faithful_tr wbytes view R P mr -> (forall x q r c, mr x = MAcc q r c -> c = false) ->
  MsgFaithful A W Q' wbytes P mr (cons_end mr).
Proof.
  intros (_ & Hw) Nc w y q r c Pw E. unfold cons_end. rewrite E.
  destruct (Hw _ _ _ _ _ Pw E) as [_ [->|(Hc & _)]].
  - rewrite length_app. lia.
  - rewrite (Nc _ _ _ _ E) in Hc. discriminate Hc.
Qed.

(** ** A closing reader whose message end cannot be reported *)
Section Ambiguous.
  Local Abbreviation BV := (list nat).
  Definition P34 (w : BV) : Prop := length w = 3 \/ length w = 4.
  Definition mr5c : mreader unit nat := fun x => if 5 <=? length x then MAcc tt (skipn 5 x) true else MMore.

  Lemma mr5c_faithful : faithful_tr idb (fun _ => tt) (fun _ _ => True) P34 mr5c.
  Proof.
    split; [intros q r c E; discriminate E|].
    intros w y q r c Pw E. unfold mr5c, idb in E. destruct (5 <=? length (w ++ y)); [|discriminate].
    injection E as E1 E2 E3. subst q r c. split; [exact I|right]. split; [reflexivity|].
    exists (firstn (5 - length w) y). unfold P34 in Pw.
    destruct Pw as [Pw|Pw]; destruct w as [|a1 [|a2 [|a3 [|a4 [|a5 w]]]]]; cbn in Pw; try discriminate Pw;
      destruct y as [|y1 [|y2 y]]; reflexivity.
  Qed.

  Lemma mr5c_stable : accept_stable mr5c.
  Proof.
    intros x z q r c E. unfold mr5c in *. destruct (Nat.leb_spec 5 (length x)) as [L|L]; [|discriminate].
    injection E as <- <- <-. rewrite length_app.
    destruct (Nat.leb_spec 5 (length x + length z)); [|lia].
    rewrite skipn_app. replace (5 - length x) with 0 by lia. reflexivity.
  Qed.

  (** SD-R10: no message-end report satisfies the contract. *)
  Theorem msgfaithful_unsatisfiable :
    faithful_tr idb (fun _ => tt) (fun _ _ => True) P34 mr5c /\ accept_stable mr5c /\
    ~ exists me, MsgFaithful nat BV unit idb P34 mr5c me.
  Proof.
    split; [exact mr5c_faithful|]. split; [exact mr5c_stable|].
    intros (me & H).
    pose proof (H [1; 2; 3] [4; 5] tt [] true (or_introl eq_refl) eq_refl) as H1.
    pose proof (H [1; 2; 3; 4] [5] tt [] true (or_intror eq_refl) eq_refl) as H2.
    cbn in H1, H2. congruence.
  Qed.
End Ambiguous.
