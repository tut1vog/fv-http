(** * SD94 (file SDObsH1): the HTTP/1.1 observation as an [ObsAdequate] instance

    On a [CompTrace] execution ([SDMsg.Exec]) the units are byte
    offsets on the connection's carrier.  For the [j]-th commit:
    - [h1_tg]: the reader's message units, from the end of the previous
      consumption to the recorded message end ([recf], [recm]: the
      footprint of [SDGenericH1.h1_r]);
    - [recx]: the bytes the reader parsed for it, read off the step
      ([firstn (me av) av], with [av] the receiver's buffer);
    - [h1_avail]: the units of the [j]-th write ([SDGenericH1.h1_w]).
    [exec_recx]: the parsed bytes are the bytes of the [j]-th write.
    [h1_obs_adequate]: under [faithful_tr], [accept_stable] and
    [MsgFaithful], every commit meets [SDObsPos.ObsAdequate], the
    closing one included: the message footprint ends at [recm], which
    is the write's end even when the reader consumed more and closed.
    The consumed range [prev recf j, recf_j) is not adequate for a
    closing commit ([SDH1.closing_read_inadequate]); it is the message
    range, not the consumed range, that is the H1 observation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDExecution SDCorrespondence SDCarrier SDH1 SDMsg
  SDContract SDObsPos.
Import ListNotations.

Lemma nth_error_seq_app {T} (pre m suf : list T) :
  map (fun u => nth_error (pre ++ m ++ suf) u) (seq (length pre) (length m)) = map Some m.
Proof.
  revert pre. induction m as [|a m IH]; intros pre; [reflexivity|]. cbn [length seq map].
  rewrite nth_error_app2, Nat.sub_diag by lia. cbn [app nth_error]. f_equal.
  specialize (IH (pre ++ [a])). rewrite length_app, <- app_assoc in IH. cbn [app length] in IH.
  rewrite Nat.add_1_r in IH. exact IH.
Qed.

Section H1Obs.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).
  Variable me : list A -> nat.
  Hypothesis Hmf : MsgFaithful A W Q' wbytes P mr me.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation sgot s := (s_got A W Q' s).
  Local Abbreviation sfwd s := (s_fwd A W Q' s).
  Local Abbreviation av s := (avail A W Q' wbytes s).

  Fixpoint recx (h : list St) : list (list A) :=
    match h with
    | s' :: ((s :: _) as t) =>
        if Nat.eqb (length (sgot s')) (length (sgot s)) then recx t else recx t ++ [firstn (me (av s)) (av s)]
    | _ => []
    end.

  Lemma recx_cons s' s h :
    recx (s' :: s :: h) = if Nat.eqb (length (sgot s')) (length (sgot s)) then recx (s :: h)
                          else recx (s :: h) ++ [firstn (me (av s)) (av s)].
  Proof. reflexivity. Qed.

  Theorem exec_recx h : Exec A W Q' wbytes P mr h -> forall s t, h = s :: t ->
    length (recx h) = length (sgot s) /\
    forall j w, j < length (sgot s) -> nth_error (sfwd s) j = Some w -> nth_error (recx h) j = Some (wbytes w).
  Proof.
    induction 1 as [|s h e s' X IH St]; intros s0 t E; injection E as E1 E2; subst s0 t.
    - split; [reflexivity|]. intros j w L. cbn in L. lia.
    - destruct (IH s h eq_refl) as (Lx & H).
      pose proof (exec_reach _ _ _ _ _ _ s h X) as Hr.
      pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (_ & I1 & _).
      pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
      rewrite recx_cons.
      destruct St as [s w0 Pw Fc|s w0 k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
        cbn [s_got s_fwd] in *; rewrite ?Nat.eqb_refl.
      + split; [exact Lx|]. intros j w L Ew. apply H; [exact L|]. rewrite nth_error_app1 in Ew by lia. exact Ew.
      + split; [exact Lx|exact H].
      + split; [exact Lx|exact H].
      + destruct (Nat.eqb_spec (length (sgot s ++ [q])) (length (sgot s))) as [Eq|_];
          [rewrite length_app in Eq; cbn in Eq; lia|].
        destruct (commit_decomp _ _ _ _ wbytes view R P mr Hf Hs s q r c Hr B E) as (pre & w & post & y & Ef & Lp & Pw & Ea & _ & _).
        assert (Mw : me (av s) = length (wbytes w)) by (rewrite Ea in E |- *; exact (Hmf w y q r c Pw E)).
        rewrite !length_app. cbn [length]. split; [lia|]. intros j w' L Ew.
        destruct (Nat.eq_dec j (length (sgot s))) as [->|N].
        * rewrite nth_error_app2, Lx, Nat.sub_diag by lia. cbn. rewrite Ef, <- Lp, nth_error_app2, Nat.sub_diag in Ew by lia.
          cbn in Ew. injection Ew as <-. rewrite Mw, Ea, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
        * rewrite nth_error_app1 by lia. apply H; [lia|exact Ew].
      + split; [exact Lx|exact H].
      + split; [exact Lx|exact H].
      + split; [exact Lx|exact H].
  Qed.

  Definition h1_tg (h : list St) (j : nat) : list nat :=
    seq (prev (recf A W Q' h) j) (nth j (recm A W Q' wbytes me h) 0 - prev (recf A W Q' h) j).
  Definition h1_avail (ws : list W) (j : nat) : list nat :=
    seq (cum A W wbytes ws j) (cum A W wbytes ws (S j) - cum A W wbytes ws j).

  Lemma split_nth {T} (l : list T) j w : nth_error l j = Some w -> l = firstn j l ++ w :: skipn (S j) l.
  Proof.
    intros E. rewrite <- (firstn_skipn (S j) l) at 1. rewrite (firstn_S_nth_error _ l j w E), <- app_assoc. reflexivity.
  Qed.

  Theorem h1_obs_adequate s t : Exec A W Q' wbytes P mr (s :: t) ->
    forall j w, j < length (sgot s) -> nth_error (sfwd s) j = Some w ->
      ObsAdequate _ _ (fun u => nth_error (carrier wbytes (sfwd s)) u)
        (h1_tg (s :: t) j) (map Some (nth j (recx (s :: t)) [])) (h1_avail (sfwd s) j).
  Proof.
    intros X j w Lj Ew.
    destruct (exec_ends_nms _ _ _ _ wbytes view R P mr Hf Hs me Hmf _ X s t eq_refl) as (_ & _ & HE).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ _ _ _ _ _ _ X s t eq_refl)) as (Lf & RI).
    destruct (exec_recx _ X s t eq_refl) as (_ & Hx).
    assert (Cs : cum A W wbytes (sfwd s) (S j) = cum A W wbytes (sfwd s) j + length (wbytes w)).
    { unfold cum. rewrite (firstn_S_nth_error _ _ j w Ew). unfold carrier. rewrite flat_map_app, length_app. cbn.
      rewrite app_nil_r. reflexivity. }
    assert (Pv : prev (recf A W Q' (s :: t)) j = cum A W wbytes (sfwd s) j).
    { destruct j as [|k]; [reflexivity|]. cbn [prev]. apply RI; lia. }
    assert (Cov : h1_tg (s :: t) j = h1_avail (sfwd s) j).
    { unfold h1_tg, h1_avail. rewrite Pv, (proj1 (HE j Lj)). reflexivity. }
    split; [|split; [exact Cov|apply seq_NoDup]].
    unfold Participates. rewrite Cov. unfold h1_avail. rewrite (nth_error_nth _ _ _ (Hx j w Lj Ew)), Cs.
    replace (cum A W wbytes (sfwd s) j + length (wbytes w) - cum A W wbytes (sfwd s) j) with (length (wbytes w)) by lia.
    assert (Ec : carrier wbytes (sfwd s) =
                 carrier wbytes (firstn j (sfwd s)) ++ wbytes w ++ carrier wbytes (skipn (S j) (sfwd s))).
    { rewrite (split_nth _ j w Ew) at 1. unfold carrier. rewrite flat_map_app. reflexivity. }
    rewrite Ec. unfold cum. apply nth_error_seq_app.
  Qed.
End H1Obs.
