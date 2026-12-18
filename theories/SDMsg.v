(** * SD18/SD20/SD21: executions, records, message ends

    Review SD-R7: [SDH1.RunRec] was shown sound ([runrec_reach]) but not
    complete, and nothing was said about how many records a state has.
    Open problem O9: on a closing read, the consumed range is not the
    message.  This file separates the questions.

    SD18, coverage of records:
    - [Exec h]: an execution of [CompTrace] as the list of its states
      (newest first); [recf h]: the record it yields, a *function* of the
      execution;
    - [exec_runrec] / [runrec_exec]: [RunRec s es] holds exactly when
      [es] is the record of some execution ending in [s];
    - [reach_runrec] / [reach_exec]: every reachable state has an
      execution and a record (the missing [Reach s -> exists es,
      RunRec s es]);
    - [runrec_last]: the last recorded end is where the receiver stands,
      for any reader;
    - [runrec_unique] / [exec_record_unique]: for a faithful and stable
      reader, the record is a function of the state: every execution
      reaching [s] recovers the same history;
    - [runrec_not_unique]: neither is a given.  A faithful but unstable
      reader reaches one state by two executions with different records.

    SD20, message end versus consumption end:
    - [me : list A -> nat]: where the message the reader takes ends,
      next to where its consumption ends ([length x - length r]);
      [MsgFaithful], [MsgStable] are its two premises;
    - [recm h]: the record of message ends of the same execution;
    - [exec_ends]: every message end is the end of its write, every
      consumption end is at or after it; [exec_discard]: the two differ
      only on the last commitment of a closed receiver (the discarded
      interval).

    SD21, the closing read (O9):
    - [h1_exec_msg_provfree]: with message ends, the SD trace of every
      execution, closing reads included, satisfies [ProvFree P_h1];
    - [closing_read_adequate]: the run of [SDH1.closing_read_inadequate]
      has message record [[3]], consumption record [[5]], discarded
      interval [[3,5)]; the message trace satisfies [ProvFree], the
      consumption trace does not;
    - [consumption_not_msgfaithful]: the consumption end itself is not a
      faithful message end for that reader -- O9 is exactly the
      difference between the two. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine CompTrace SDExecution SDCorrespondence SDCarrier SDH1.
Import ListNotations.

Section Cover.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation Stp := (Step A W Q' wbytes P mr).
  Local Abbreviation sgot s := (s_got A W Q' s).
  Local Abbreviation sfwd s := (s_fwd A W Q' s).
  Local Abbreviation spos s := (s_pos A W Q' s).
  Local Abbreviation sbcl s := (s_bclosed A W Q' s).
  Local Abbreviation RR := (RunRec A W Q' wbytes P mr).

  (** ** Executions and the record they yield *)
  Inductive Exec : list St -> Prop :=
  | XInit : Exec [init A W Q']
  | XStep s h e s' : Exec (s :: h) -> Stp s e s' -> Exec (s' :: s :: h).

  Fixpoint recf (h : list St) : list nat :=
    match h with
    | s' :: ((s :: _) as t) =>
        if Nat.eqb (length (sgot s')) (length (sgot s)) then recf t else recf t ++ [spos s']
    | _ => []
    end.

  Lemma recf_cons s' s h :
    recf (s' :: s :: h) = if Nat.eqb (length (sgot s')) (length (sgot s)) then recf (s :: h) else recf (s :: h) ++ [spos s'].
  Proof. reflexivity. Qed.

  Theorem exec_runrec h : Exec h -> forall s t, h = s :: t -> RR s (recf h).
  Proof.
    induction 1 as [|s h e s' X IH St]; intros s0 t E; injection E as E1 E2; subst.
    - constructor.
    - rewrite recf_cons. eapply RRStep; [eapply IH; reflexivity|exact St].
  Qed.

  Theorem runrec_exec s es : RR s es -> exists h, Exec (s :: h) /\ recf (s :: h) = es.
  Proof.
    induction 1 as [|s e s' es Hr IH St].
    - exists []. split; [constructor|reflexivity].
    - destruct IH as (h & X & E). exists (s :: h). split; [econstructor; eassumption|]. rewrite recf_cons, E. reflexivity.
  Qed.

  (** The missing direction of SD-R7: every reachable state is recorded. *)
  Theorem reach_runrec s : Reach A W Q' wbytes P mr s -> exists es, RR s es.
  Proof.
    induction 1 as [|s e s' _ (es & H) St]; [eexists; constructor|eexists; econstructor; eassumption].
  Qed.

  Corollary reach_exec s : Reach A W Q' wbytes P mr s -> exists h, Exec (s :: h).
  Proof. intros H. destruct (reach_runrec s H) as (es & Hr). destruct (runrec_exec s es Hr) as (h & X & _). exists h. exact X. Qed.

  Corollary exec_reach s h : Exec (s :: h) -> Reach A W Q' wbytes P mr s.
  Proof. intros X. exact (runrec_reach _ _ _ _ _ _ _ _ (exec_runrec _ X s h eq_refl)). Qed.

  Lemma runrec_length s es : RR s es -> length es = length (sgot s).
  Proof.
    induction 1 as [|s e s' es Hr IH St]; [reflexivity|].
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
      cbn [s_got s_pos] in *; rewrite ?Nat.eqb_refl; try exact IH.
    destruct (Nat.eqb_spec (length (sgot s ++ [q])) (length (sgot s))) as [Eq|_]; [rewrite length_app in Eq; cbn in Eq; lia|].
    rewrite !length_app, IH. reflexivity.
  Qed.

  (** The last recorded end is where the receiver stands (any reader). *)
  Theorem runrec_last s es : RR s es -> prev es (length es) = spos s.
  Proof.
    induction 1 as [|s e s' es Hr IH St]; [reflexivity|].
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
      cbn [s_got s_pos] in *; rewrite ?Nat.eqb_refl; try exact IH.
    destruct (Nat.eqb_spec (length (sgot s ++ [q])) (length (sgot s))) as [Eq|_]; [rewrite length_app in Eq; cbn in Eq; lia|].
    rewrite length_app. cbn [length]. replace (length es + 1) with (S (length es)) by lia. cbn [prev].
    rewrite app_nth2, Nat.sub_diag by lia. reflexivity.
  Qed.

  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).

  (** For a faithful, stable reader the record is a function of the state. *)
  Theorem runrec_unique s es1 es2 : RR s es1 -> RR s es2 -> es1 = es2.
  Proof.
    intros H1 H2.
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s es1 H1) as (L1 & C1).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s es2 H2) as (L2 & C2).
    pose proof (runrec_last s es1 H1) as P1. pose proof (runrec_last s es2 H2) as P2.
    apply (nth_ext _ _ 0 0); [congruence|]. intros j Lj.
    destruct (Nat.ltb_spec (S j) (length es1)) as [Lt|Ge].
    - assert (Lj2 : j < length es2) by lia. assert (Lt2 : S j < length es2) by lia.
      rewrite (C1 j Lj (or_introl Lt)), (C2 j Lj2 (or_introl Lt2)). reflexivity.
    - assert (E1 : length es1 = S j) by lia. assert (E2 : length es2 = S j) by lia.
      rewrite E1 in P1. rewrite E2 in P2. cbn [prev] in P1, P2. congruence.
  Qed.

  Corollary exec_record_unique s h1 h2 : Exec (s :: h1) -> Exec (s :: h2) -> recf (s :: h1) = recf (s :: h2).
  Proof. intros X1 X2. exact (runrec_unique s _ _ (exec_runrec _ X1 s h1 eq_refl) (exec_runrec _ X2 s h2 eq_refl)). Qed.

  (** ** SD20: message ends *)
  Variable me : list A -> nat.

  (** On a write of the class followed by anything, the message the reader
      takes ends where the write ends ... *)
  Definition MsgFaithful : Prop :=
    forall w y q r c, P w -> mr (wbytes w ++ y) = MAcc q r c -> me (wbytes w ++ y) = length (wbytes w).

  (** ... and a message end decided on a prefix is not moved by later bytes. *)
  Definition MsgStable : Prop :=
    forall x z q r c, mr x = MAcc q r c -> me (x ++ z) = me x.

  Hypotheses (Hmf : MsgFaithful) (Hms : MsgStable).

  Fixpoint recm (h : list St) : list nat :=
    match h with
    | s' :: ((s :: _) as t) =>
        if Nat.eqb (length (sgot s')) (length (sgot s)) then recm t
        else recm t ++ [spos s + me (avail A W Q' wbytes s)]
    | _ => []
    end.

  Lemma recm_cons s' s h :
    recm (s' :: s :: h) = if Nat.eqb (length (sgot s')) (length (sgot s)) then recm (s :: h)
                          else recm (s :: h) ++ [spos s + me (avail A W Q' wbytes s)].
  Proof. reflexivity. Qed.

  (** At a commitment: the message ends at the end of the next write; the
      consumption ends there or later. *)
  Lemma commit_ends s q r c :
    Reach A W Q' wbytes P mr s -> sbcl s = false -> mr (avail A W Q' wbytes s) = MAcc q r c ->
    spos s + me (avail A W Q' wbytes s) = cum A W wbytes (sfwd s) (S (length (sgot s))) /\
    cum A W wbytes (sfwd s) (S (length (sgot s))) <= spos s + (length (avail A W Q' wbytes s) - length r) /\
    S (length (sgot s)) <= length (sfwd s).
  Proof.
    intros Hr B E.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as I.
    destruct (read_next _ _ _ _ wbytes view R P mr Hf Hs s q r c I B E) as (pre & w & post & Ef & Lp & _ & _).
    destruct I as (I0 & _ & I2 & _). specialize (I2 B).
    assert (Pw : P w) by (rewrite Ef in I0; apply Forall_app in I0 as [_ I0]; inversion I0; assumption).
    assert (F : firstn (length (sgot s)) (pre ++ w :: post) = pre)
      by (rewrite <- Lp, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
    assert (F1 : firstn (S (length (sgot s))) (pre ++ w :: post) = pre ++ [w]).
    { rewrite <- Lp, firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre) with 1 by lia. reflexivity. }
    assert (Sk : skipn (spos s) (wire A W Q' wbytes s) = wbytes w ++ (carrier wbytes post ++ s_tail _ _ _ s)).
    { unfold wire. rewrite I2, Ef, F. unfold carrier. rewrite flat_map_app, <- app_assoc, skipn_len_app.
      cbn [flat_map]. rewrite <- app_assoc. reflexivity. }
    set (z := skipn (s_dlv _ _ _ s - spos s) (skipn (spos s) (wire A W Q' wbytes s))).
    assert (Ez : avail A W Q' wbytes s ++ z = wbytes w ++ (carrier wbytes post ++ s_tail _ _ _ s)).
    { unfold z, avail. rewrite firstn_skipn. exact Sk. }
    pose proof (Hs _ z _ _ _ E) as E'. rewrite Ez in E'.
    pose proof (Hmf w _ _ _ _ Pw E') as M1.
    pose proof (Hms _ z _ _ _ E) as M2. rewrite Ez, M1 in M2.
    destruct Hf as [_ Hw]. destruct (Hw _ _ _ _ _ Pw E') as [_ Hr'].
    pose proof (f_equal (@length A) Ez) as Lz. rewrite !length_app in Lz.
    assert (Cum : cum A W wbytes (sfwd s) (S (length (sgot s))) = spos s + length (wbytes w)).
    { unfold cum. rewrite I2, Ef, F, F1. unfold carrier. rewrite flat_map_app, length_app. cbn. rewrite app_nil_r. reflexivity. }
    rewrite Cum. split; [lia|]. split.
    - destruct Hr' as [Hr'|(_ & y1 & Hy)].
      + apply (f_equal (@length A)) in Hr'. rewrite !length_app in Hr'. lia.
      + apply (f_equal (@length A)) in Hy. rewrite !length_app in Hy. lia.
    - rewrite Ef, length_app, <- Lp. cbn [length]. lia.
  Qed.

  Theorem exec_ends h : Exec h -> forall s t, h = s :: t ->
    length (recm h) = length (sgot s) /\ length (recf h) = length (sgot s) /\
    forall j, j < length (sgot s) ->
      nth j (recm h) 0 = cum A W wbytes (sfwd s) (S j) /\ cum A W wbytes (sfwd s) (S j) <= nth j (recf h) 0.
  Proof.
    induction 1 as [|s h e s' X IH St]; intros s0 t E; injection E as E1 E2; subst.
    - split; [reflexivity|]. split; [reflexivity|]. intros j L. cbn in L. lia.
    - destruct (IH s h eq_refl) as (Lm & Lf & H).
      pose proof (exec_reach s h X) as Hr.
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
        destruct (commit_ends s q r c Hr B E) as (C1 & C2 & C3).
        rewrite !length_app. cbn [length]. split; [lia|]. split; [lia|].
        intros j L. destruct (Nat.eq_dec j (length (sgot s))) as [->|N].
        * rewrite (app_nth2 (recm _)), (app_nth2 (recf _)) by lia. rewrite Lm, Lf, Nat.sub_diag. cbn [nth]. split; lia.
        * rewrite (app_nth1 (recm _)), (app_nth1 (recf _)) by lia. apply H. lia.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
      + split; [exact Lm|]. split; [exact Lf|]. exact H.
  Qed.

  (** The discarded interval [[recm_j, recf_j)] is empty except on the last
      commitment of a closed receiver. *)
  Theorem exec_discard s t : Exec (s :: t) -> forall j, j < length (sgot s) ->
    nth j (recm (s :: t)) 0 <= nth j (recf (s :: t)) 0 /\
    (nth j (recm (s :: t)) 0 < nth j (recf (s :: t)) 0 -> S j = length (sgot s) /\ sbcl s = true).
  Proof.
    intros X j L. destruct (exec_ends _ X s t eq_refl) as (Lm & Lf & H). destruct (H j L) as (E1 & E2).
    split; [lia|]. intros Lt.
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ X s t eq_refl)) as (_ & C).
    destruct (Nat.eq_dec (S j) (length (sgot s))) as [Ej|Nj].
    - split; [exact Ej|]. destruct (sbcl s) eqn:B; [reflexivity|].
      assert (Lj : j < length (recf (s :: t))) by lia.
      rewrite (C j Lj (or_intror eq_refl)) in Lt. lia.
    - exfalso. assert (Lj : j < length (recf (s :: t))) by lia. assert (Lj' : S j < length (recf (s :: t))) by lia.
      rewrite (C j Lj (or_introl Lj')) in Lt. lia.
  Qed.

  (** ** SD21: closing reads are covered by message ends *)
  Theorem h1_exec_msg_provfree s t :
    (forall w, P w -> wbytes w <> []) -> Exec (s :: t) ->
    ProvFree P_h1 (ctrace (ends A W wbytes (sfwd s)) (recm (s :: t))).
  Proof.
    intros Ne X. pose proof (exec_reach s t X) as Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    destruct (exec_ends _ X s t eq_refl) as (Lm & _ & H).
    apply h1_no_desync_provfree; [exact (ends_incr _ _ wbytes P _ Ne F)|].
    intros (j & Lj & N). apply N. rewrite Lm in Lj.
    rewrite (nth_error_nth' _ 0) by lia. rewrite (ends_nth _ _ wbytes) by lia. f_equal. exact (proj1 (H j Lj)).
  Qed.

  (** While the receiver is open the two records coincide. *)
  Theorem exec_open_records s t : Exec (s :: t) -> sbcl s = false -> recm (s :: t) = recf (s :: t).
  Proof.
    intros X B. destruct (exec_ends _ X s t eq_refl) as (Lm & Lf & _).
    apply (nth_ext _ _ 0 0); [congruence|]. intros j L.
    destruct (exec_discard s t X j ltac:(lia)) as (Le & Lt).
    destruct (Nat.eq_dec (nth j (recm (s :: t)) 0) (nth j (recf (s :: t)) 0)) as [Eq|Ne]; [exact Eq|].
    destruct (Lt ltac:(lia)) as (_ & B'). congruence.
  Qed.
End Cover.

(** ** Records are not unique without stability *)
Definition lk (n m : nat) (e : (n <=? m) = true) : n <= m := proj1 (Nat.leb_le n m) e.

Section NotUnique.
  Local Abbreviation BV := (list nat).
  Definition idb (w : BV) : list nat := w.
  Definition P4 (w : BV) : Prop := length w = 4.

  (** Faithful on whole writes; on exactly two bytes it takes a request
      and consumes them -- a decision a longer input would not repeat. *)
  Definition mrx : mreader unit nat :=
    fun x => if Nat.eqb (length x) 2 then MAcc tt [] false else if 4 <=? length x then MAcc tt (skipn 4 x) false else MMore.

  Lemma mrx_faithful : faithful_tr idb (fun _ => tt) (fun _ _ => True) P4 mrx.
  Proof.
    split.
    - intros q r c E. unfold mrx in E. cbn in E. discriminate E.
    - intros w y q r c Pw E. unfold mrx, idb, P4 in *. rewrite length_app, Pw in E.
      destruct (Nat.eqb_spec (4 + length y) 2) as [|_]; [lia|].
      destruct (Nat.leb_spec 4 (4 + length y)) as [_|]; [|lia].
      injection E as E1 E2 E3. subst. split; [exact I|left].
      destruct w as [|a1 [|a2 [|a3 [|a4 [|a5 w]]]]]; cbn in Pw; try discriminate Pw; reflexivity.
  Qed.

  Lemma mrx_not_stable : ~ accept_stable mrx.
  Proof. intros H. specialize (H [1; 2] [3; 4] tt [] false eq_refl). cbn in H. discriminate H. Qed.

  Definition v0 : BV := [1; 2; 3; 4].
  Definition v1 : BV := [5; 6; 7; 8].
  Local Abbreviation S := (St nat BV unit).
  Definition x0 := S [] [] false 0 [] 0 false.
  Definition x1 := S [v0] [] false 0 [] 0 false.
  Definition x2 := S [v0; v1] [] false 0 [] 0 false.
  Definition a3 := S [v0; v1] [] false 4 [] 0 false.
  Definition a4 := S [v0; v1] [] false 4 [tt] 4 false.
  Definition a5 := S [v0; v1] [] false 6 [tt] 4 false.
  Definition b3 := S [v0; v1] [] false 2 [] 0 false.
  Definition b4 := S [v0; v1] [] false 2 [tt] 2 false.
  Definition b5 := S [v0; v1] [] false 6 [tt] 2 false.
  Definition x6 := S [v0; v1] [] false 6 [tt; tt] 6 false.

  Local Abbreviation X := (Exec nat BV unit idb P4 mrx).

  Lemma exec_x2 : X [x2; x1; x0].
  Proof.
    exact (XStep _ _ _ _ _ _ _ _ _ _
             (XStep _ _ _ _ _ _ _ _ _ _ (XInit _ _ _ _ _ _) (SWrite _ _ _ idb P4 mrx x0 v0 eq_refl eq_refl))
             (SWrite _ _ _ idb P4 mrx x1 v1 eq_refl eq_refl)).
  Qed.

  Lemma exec_a : X [x6; a5; a4; a3; x2; x1; x0].
  Proof.
    exact (XStep _ _ _ _ _ _ _ _ _ _
            (XStep _ _ _ _ _ _ _ _ _ _
              (XStep _ _ _ _ _ _ _ _ _ _
                (XStep _ _ _ _ _ _ _ _ _ _ exec_x2 (SDeliver _ _ _ idb P4 mrx x2 4 (lk 0 4 eq_refl) (lk 4 8 eq_refl)))
                (SReadAcc _ _ _ idb P4 mrx a3 tt [] false eq_refl eq_refl))
              (SDeliver _ _ _ idb P4 mrx a4 6 (lk 4 6 eq_refl) (lk 6 8 eq_refl)))
            (SReadAcc _ _ _ idb P4 mrx a5 tt [] false eq_refl eq_refl)).
  Qed.

  Lemma exec_b : X [x6; b5; b4; b3; x2; x1; x0].
  Proof.
    exact (XStep _ _ _ _ _ _ _ _ _ _
            (XStep _ _ _ _ _ _ _ _ _ _
              (XStep _ _ _ _ _ _ _ _ _ _
                (XStep _ _ _ _ _ _ _ _ _ _ exec_x2 (SDeliver _ _ _ idb P4 mrx x2 2 (lk 0 2 eq_refl) (lk 2 8 eq_refl)))
                (SReadAcc _ _ _ idb P4 mrx b3 tt [] false eq_refl eq_refl))
              (SDeliver _ _ _ idb P4 mrx b4 6 (lk 2 6 eq_refl) (lk 6 8 eq_refl)))
            (SReadAcc _ _ _ idb P4 mrx b5 tt [] false eq_refl eq_refl)).
  Qed.

  (** SD-R7, the last two items are not given: one state, two executions,
      two histories -- for a reader that is faithful but not stable. *)
  Theorem runrec_not_unique :
    faithful_tr idb (fun _ => tt) (fun _ _ => True) P4 mrx /\ ~ accept_stable mrx /\
    exists s h1 h2, X (s :: h1) /\ X (s :: h2) /\
      recf _ _ _ (s :: h1) = [4; 6] /\ recf _ _ _ (s :: h2) = [2; 6].
  Proof.
    split; [exact mrx_faithful|]. split; [exact mrx_not_stable|].
    exists x6, [a5; a4; a3; x2; x1; x0], [b5; b4; b3; x2; x1; x0].
    split; [exact exec_a|]. split; [exact exec_b|]. split; reflexivity.
  Qed.
End NotUnique.

(** ** The closing read with message ends *)
Section ClosingMsg.
  Local Abbreviation BV := (list nat).
  Definition me5 : list nat -> nat := fun _ => 3.

  Lemma me5_faithful : MsgFaithful _ _ _ wb5 P3 mr5 me5.
  Proof. intros w y q r c Pw _. unfold me5, wb5, P3 in *. lia. Qed.

  Lemma me5_stable : MsgStable _ _ mr5 me5.
  Proof. intros x z q r c _. reflexivity. Qed.

  (** Where the reader's consumption ends. *)
  Definition ce5 (x : list nat) : nat := match mr5 x with MAcc _ r _ => length x - length r | _ => 0 end.

  Theorem consumption_not_msgfaithful : ~ MsgFaithful _ _ _ wb5 P3 mr5 ce5.
  Proof. intros H. specialize (H [1; 2; 3] [4; 5] tt [] true eq_refl eq_refl). discriminate H. Qed.

  Local Abbreviation S := (St nat BV unit).
  Definition c0 := S [] [] false 0 [] 0 false.
  Definition c1 := S [w0] [] false 0 [] 0 false.
  Definition c2 := S [w0; w1] [] false 0 [] 0 false.
  Definition c3 := S [w0; w1] [] false 6 [] 0 false.
  Definition c4 := S [w0; w1] [] false 6 [tt] 5 true.

  Lemma exec_closing : Exec nat BV unit wb5 P3 mr5 [c4; c3; c2; c1; c0].
  Proof.
    exact (XStep _ _ _ _ _ _ _ _ _ _
            (XStep _ _ _ _ _ _ _ _ _ _
              (XStep _ _ _ _ _ _ _ _ _ _
                (XStep _ _ _ _ _ _ _ _ _ _ (XInit _ _ _ _ _ _) (SWrite _ _ _ wb5 P3 mr5 c0 w0 eq_refl eq_refl))
                (SWrite _ _ _ wb5 P3 mr5 c1 w1 eq_refl eq_refl))
              (SDeliver _ _ _ wb5 P3 mr5 c2 6 (lk 0 6 eq_refl) (lk 6 6 eq_refl)))
            (SReadAcc _ _ _ wb5 P3 mr5 c3 tt [6] true eq_refl eq_refl)).
  Qed.

  Theorem closing_read_adequate :
    Exec nat BV unit wb5 P3 mr5 [c4; c3; c2; c1; c0] /\ s_bclosed _ _ _ c4 = true /\
    ends nat BV wb5 (s_fwd _ _ _ c4) = [3; 6] /\
    recf _ _ _ [c4; c3; c2; c1; c0] = [5] /\ recm _ _ _ wb5 me5 [c4; c3; c2; c1; c0] = [3] /\
    ProvFree P_h1 (ctrace [3; 6] [3]) /\ ~ ProvFree P_h1 (ctrace [3; 6] [5]).
  Proof.
    split; [exact exec_closing|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split.
    - exact (h1_exec_msg_provfree _ _ _ _ wb5 _ _ P3 mr5 mr5_faithful mr5_stable me5 me5_faithful me5_stable c4 _
               (fun w Pw E => ltac:(unfold wb5, P3 in *; rewrite E in Pw; discriminate Pw)) exec_closing).
    - intros (_ & Pu & _). apply provfree_cpure in Pu.
      assert (C : csrc [3; 6] [5] 0 1 KData) by (unfold csrc, overlap; cbn; repeat split; lia).
      discriminate (Pu 0 1 KData ltac:(cbn; lia) C).
  Qed.
End ClosingMsg.
