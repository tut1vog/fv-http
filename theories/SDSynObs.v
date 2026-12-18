(** * SD31: syntax positions observed on executions (open problem O13)

    In [SDSyntax] the head ends [hs] (upstream) and [gs] (downstream) were
    inputs of a configuration.  Here they are read off executions of
    [CompTrace], like the message ends of SD20:

    - the writer side: [hb w] is the length of write [w]'s head; the
      upstream head ends of a run are [hsl (s_fwd s)];
    - the reader side: [ge x] is where the reader says the head of the
      message it takes from [x] ends; [recg h] records it at every
      commitment, next to [recf] (consumption) and [recm] (message).

    Contracts: [WHead] (a head is nonempty and inside its write) and
    [HeadFaithful] (on a write followed by anything, the reader's head end
    is the writer's).

    - [exec_refexact]: for a faithful, stable reader with [MsgFaithful]
      and [HeadFaithful], the configuration of *every* execution is
      well formed, in range, and every message is [RefExact]: the
      reference holds with no truncation.  Hence [exec_headagree]
      ([HeadAgree] is a consequence, not an assumption, on such runs);
    - [head_report_matters]: drop [HeadFaithful] and a run whose message
      trace satisfies [ProvFree P_h1] violates the reference
      ([DataAsStruct]): the head report is information the interval
      semantics does not carry. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine CompTrace SDExecution SDCorrespondence SDLayers SDCarrier SDH1 SDMsg SDObs SDSyntax SDContract SDPoint.
Import ListNotations.

Section SynObs.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation sgot s := (s_got A W Q' s).
  Local Abbreviation sfwd s := (s_fwd A W Q' s).
  Local Abbreviation spos s := (s_pos A W Q' s).
  Local Abbreviation av s := (avail A W Q' wbytes s).
  Local Abbreviation cm := (cum A W wbytes).

  Variables (hb : W -> nat) (ge : list A -> nat).

  Definition hb_at (ws : list W) (k : nat) : nat := match nth_error ws k with Some w => hb w | None => 0 end.
  Definition hsl (ws : list W) : list nat := map (fun k => cm ws k + hb_at ws k) (seq 0 (length ws)).

  Fixpoint recg (h : list St) : list nat :=
    match h with
    | s' :: ((s :: _) as t) =>
        if Nat.eqb (length (sgot s')) (length (sgot s)) then recg t else recg t ++ [spos s + ge (av s)]
    | _ => []
    end.

  Lemma recg_cons s' s h :
    recg (s' :: s :: h) = if Nat.eqb (length (sgot s')) (length (sgot s)) then recg (s :: h) else recg (s :: h) ++ [spos s + ge (av s)].
  Proof. reflexivity. Qed.

  Definition WHead : Prop := forall w, P w -> 0 < hb w /\ hb w <= length (wbytes w).
  Definition HeadFaithful : Prop :=
    forall w y q r c, P w -> mr (wbytes w ++ y) = MAcc q r c -> ge (wbytes w ++ y) = hb w.

  (** *** Offsets of a list of writes *)
  Lemma prev_ends ws i : i < length ws -> prev (ends A W wbytes ws) i = cm ws i.
  Proof.
    intros L. destruct i as [|i]; [reflexivity|]. cbn [prev].
    exact (nth_error_nth _ _ _ (ends_nth _ _ wbytes ws i ltac:(lia))).
  Qed.

  Lemma nth_ends ws i : i < length ws -> nth i (ends A W wbytes ws) 0 = cm ws (S i).
  Proof. intros L. exact (nth_error_nth _ _ _ (ends_nth _ _ wbytes ws i L)). Qed.

  Lemma length_ends ws : length (ends A W wbytes ws) = length ws.
  Proof. unfold ends. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma cum_S ws i w : nth_error ws i = Some w -> cm ws (S i) = cm ws i + length (wbytes w).
  Proof.
    intros E. unfold cum. rewrite (firstn_S_nth_error _ ws i w E). unfold carrier.
    rewrite flat_map_app, length_app. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma cum_mono ws a b : a <= b -> cm ws a <= cm ws b.
  Proof.
    intros L. unfold cum. rewrite <- (firstn_skipn a (firstn b ws)), firstn_firstn.
    replace (Nat.min a b) with a by lia. unfold carrier. rewrite flat_map_app, length_app. lia.
  Qed.

  Lemma nth_hsl ws i : i < length ws -> nth i (hsl ws) 0 = cm ws i + hb_at ws i.
  Proof.
    intros L. apply nth_error_nth. unfold hsl. rewrite nth_error_map, nth_error_seq.
    destruct (Nat.ltb_spec i (length ws)); [reflexivity|lia].
  Qed.

  Lemma hb_at_app ws x k : k < length ws -> hb_at (ws ++ x) k = hb_at ws k.
  Proof. intros L. unfold hb_at. rewrite nth_error_app1 by exact L. reflexivity. Qed.

  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).
  Variable me : list A -> nat.
  Hypotheses (Hmf : MsgFaithful A W Q' wbytes P mr me) (Hhf : HeadFaithful) (Hwh : WHead).

  Lemma commit_head s q r c :
    Reach A W Q' wbytes P mr s -> s_bclosed _ _ _ s = false -> mr (av s) = MAcc q r c ->
    spos s + ge (av s) = cm (sfwd s) (length (sgot s)) + hb_at (sfwd s) (length (sgot s)).
  Proof.
    intros Hr B E. destruct (commit_decomp _ _ _ _ wbytes view R P mr Hf Hs s q r c Hr B E)
      as (pre & w & post & y & Ef & Lp & Pw & Ea & Ep & _).
    assert (G : ge (av s) = hb w) by (rewrite Ea in *; exact (Hhf w y q r c Pw E)).
    assert (Hw : hb_at (sfwd s) (length (sgot s)) = hb w).
    { unfold hb_at. rewrite Ef, <- Lp, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    assert (Cm : cm (sfwd s) (length (sgot s)) = spos s).
    { unfold cum. rewrite Ef, <- Lp, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. symmetry. exact Ep. }
    rewrite G, Hw, Cm. reflexivity.
  Qed.

  Theorem exec_heads h : Exec A W Q' wbytes P mr h -> forall s t, h = s :: t ->
    length (recg h) = length (sgot s) /\
    forall j, j < length (sgot s) -> nth j (recg h) 0 = cm (sfwd s) j + hb_at (sfwd s) j.
  Proof.
    induction 1 as [|s h e s' X IH St]; intros s0 t E; injection E as E1 E2; subst s0 t.
    - split; [reflexivity|]. intros j L. cbn in L. lia.
    - destruct (IH s h eq_refl) as (Lg & H).
      pose proof (exec_reach _ _ _ _ _ _ s h X) as Hr.
      pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (_ & I1 & _).
      pose proof (prefix_by_length _ _ _ I1) as Lgf. rewrite length_map in Lgf.
      rewrite recg_cons.
      destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
        cbn [s_got s_fwd s_pos] in *; rewrite ?Nat.eqb_refl.
      + split; [exact Lg|]. intros j L.
        rewrite (cum_app _ _ wbytes) by lia. rewrite hb_at_app by lia. exact (H j L).
      + split; [exact Lg|exact H].
      + split; [exact Lg|exact H].
      + destruct (Nat.eqb_spec (length (sgot s ++ [q])) (length (sgot s))) as [Eq|_];
          [rewrite length_app in Eq; cbn in Eq; lia|].
        pose proof (commit_head s q r c Hr B E) as C.
        rewrite !length_app. cbn [length]. split; [lia|].
        intros j L. destruct (Nat.eq_dec j (length (sgot s))) as [->|N].
        * rewrite app_nth2 by lia. rewrite Lg, Nat.sub_diag. exact C.
        * rewrite app_nth1 by lia. apply H. lia.
      + split; [exact Lg|exact H].
      + split; [exact Lg|exact H].
      + split; [exact Lg|exact H].
  Qed.

  Local Abbreviation cfg_cs s := (ends A W wbytes (sfwd s)).
  Local Abbreviation cfg_hs s := (hsl (sfwd s)).

  (** O13 on one H1 hop: the reference holds, exactly, on every execution. *)
  Theorem exec_refexact s t : Exec A W Q' wbytes P mr (s :: t) ->
    let cs := cfg_cs s in let hs := cfg_hs s in
    let ce := recf A W Q' (s :: t) in let me' := recm A W Q' wbytes me (s :: t) in let gs := recg (s :: t) in
    UWF cs hs /\ DWF ce me' gs /\ InRange cs me' /\ forall j, j < length me' -> RefExact cs hs ce me' gs j.
  Proof.
    intros X cs hs ce me' gs.
    pose proof (exec_reach _ _ _ _ _ _ s t X) as Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lgf. rewrite length_map in Lgf.
    destruct (exec_ends_nms _ _ _ _ wbytes view R P mr Hf Hs me Hmf _ X s t eq_refl) as (Lm & Lf & HE).
    destruct (exec_heads _ X s t eq_refl) as (Lg & HG).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ _ _ _ _ _ _ X s t eq_refl)) as (_ & RI).
    assert (Ne : forall w, P w -> wbytes w <> []).
    { intros w Pw E. destruct (Hwh w Pw) as (H1 & H2). rewrite E in H2. cbn in H2. lia. }
    assert (Wi : forall i, i < length (sfwd s) -> exists w, nth_error (sfwd s) i = Some w /\ P w /\ hb_at (sfwd s) i = hb w).
    { intros i L. destruct (nth_error (sfwd s) i) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
      exists w. split; [reflexivity|]. split; [rewrite Forall_forall in F; exact (F w (nth_error_In _ _ Ew))|].
      unfold hb_at. rewrite Ew. reflexivity. }
    assert (Pce : forall j, j < length (sgot s) -> prev ce j = cm (sfwd s) j).
    { intros j L. destruct j as [|j]; [reflexivity|]. cbn [prev]. unfold ce.
      apply RI; [lia|left; lia]. }
    split; [|split; [|split]].
    - split; [exact (ends_incr _ _ wbytes P _ Ne F)|]. split; [unfold hs, cs, hsl; rewrite length_ends, length_map, length_seq; reflexivity|].
      intros i L. unfold cs in L. rewrite length_ends in L. destruct (Wi i L) as (w & Ew & Pw & Hb).
      destruct (Hwh w Pw) as (H1 & H2). unfold cs, hs.
      rewrite prev_ends, nth_hsl, nth_ends, (cum_S _ i w Ew), Hb by exact L. lia.
    - split; [unfold ce, me'; lia|]. split; [unfold gs, me'; lia|].
      intros j L. unfold me' in L. rewrite Lm in L. destruct (Wi j ltac:(lia)) as (w & Ew & Pw & Hb).
      destruct (Hwh w Pw) as (H1 & H2). destruct (HE j L) as (E1 & E2).
      unfold ms, gs, me'. rewrite (Pce j L), (HG j L), E1, (cum_S _ j w Ew), Hb.
      split; [lia|]. split; [lia|]. rewrite <- (cum_S _ j w Ew). exact E2.
    - intros j L. unfold me' in L. rewrite Lm in L. split; [unfold cs; rewrite length_ends; lia|].
      unfold me', cs. rewrite (proj1 (HE j L)), length_ends.
      rewrite nth_ends by lia. replace (S (pred (length (sfwd s)))) with (length (sfwd s)) by lia.
      apply cum_mono. lia.
    - intros j L. unfold me' in L. rewrite Lm in L. exists j. split; [unfold cs; rewrite length_ends; lia|].
      unfold ms, cs, hs, gs, me'. rewrite (Pce j L), prev_ends, nth_hsl, (HG j L), nth_ends, (proj1 (HE j L)) by lia.
      split; [reflexivity|]. split; reflexivity.
  Qed.

  Corollary exec_headagree s t : Exec A W Q' wbytes P mr (s :: t) ->
    HeadAgree (cfg_cs s) (cfg_hs s) (recf A W Q' (s :: t)) (recm A W Q' wbytes me (s :: t)) (recg (s :: t)).
  Proof.
    intros X. destruct (exec_refexact s t X) as ((Hc & _) & _ & _ & H).
    apply refok_all_headagree; [exact Hc|]. intros j L. apply refok_split. left. exact (H j L).
  Qed.
End SynObs.

(** ** Without [HeadFaithful] *)
Section HeadReport.
  Local Abbreviation BV := (list nat).
  Definition mr4 : mreader unit nat := fun x => if 4 <=? length x then MAcc tt (skipn 4 x) false else MMore.
  Definition hb2 (w : BV) : nat := 2.
  Definition ge3 (x : list nat) : nat := 3.
  Definition me4 (x : list nat) : nat := 4.

  Lemma mr4_faithful : faithful_tr idb (fun _ => tt) (fun _ _ => True) P4 mr4.
  Proof.
    split; [intros q r c E; discriminate E|].
    intros w y q r c Pw E. unfold mr4, idb, P4 in *. destruct (4 <=? length (w ++ y)); [|discriminate].
    injection E as E1 E2 E3. subst q r c. split; [exact I|left].
    destruct w as [|a1 [|a2 [|a3 [|a4 [|a5 w]]]]]; cbn in Pw; try discriminate Pw; reflexivity.
  Qed.

  Lemma me4_faithful : MsgFaithful nat BV unit idb P4 mr4 me4.
  Proof. intros w y q r c Pw _. unfold me4, idb, P4 in *. lia. Qed.

  Lemma hb2_whead : WHead nat BV idb P4 hb2.
  Proof. intros w Pw. unfold hb2, idb, P4 in *. lia. Qed.

  Lemma ge3_not_headfaithful : ~ HeadFaithful nat BV unit idb P4 mr4 hb2 ge3.
  Proof. intros H. specialize (H [1; 2; 3; 4] [] tt [] false eq_refl eq_refl). discriminate H. Qed.

  Local Abbreviation S := (St nat BV unit).
  Definition e1 := S [v0] [] false 0 [] 0 false.
  Definition e2 := S [v0] [] false 4 [] 0 false.
  Definition e3 := S [v0] [] false 4 [tt] 4 false.

  Lemma exec_e : Exec nat BV unit idb P4 mr4 [e3; e2; e1; x0].
  Proof.
    exact (XStep _ _ _ _ _ _ _ _ _ _
            (XStep _ _ _ _ _ _ _ _ _ _
              (XStep _ _ _ _ _ _ _ _ _ _ (XInit _ _ _ _ _ _) (SWrite _ _ _ idb P4 mr4 x0 v0 eq_refl eq_refl))
              (SDeliver _ _ _ idb P4 mr4 e1 4 (lk 0 4 eq_refl) (lk 4 4 eq_refl)))
            (SReadAcc _ _ _ idb P4 mr4 e2 tt [] false eq_refl eq_refl)).
  Qed.

  Theorem head_report_matters :
    faithful_tr idb (fun _ => tt) (fun _ _ => True) P4 mr4 /\ accept_stable mr4 /\
    MsgFaithful nat BV unit idb P4 mr4 me4 /\ WHead nat BV idb P4 hb2 /\ ~ HeadFaithful nat BV unit idb P4 mr4 hb2 ge3 /\
    Exec nat BV unit idb P4 mr4 [e3; e2; e1; x0] /\
    ends nat BV idb (s_fwd _ _ _ e3) = [4] /\ hsl nat BV idb hb2 (s_fwd _ _ _ e3) = [2] /\
    recf _ _ _ [e3; e2; e1; x0] = [4] /\ recm _ _ _ idb me4 [e3; e2; e1; x0] = [4] /\
    recg nat BV unit idb ge3 [e3; e2; e1; x0] = [3] /\
    ProvFree P_h1 (ctrace [4] [4]) /\ DataAsStruct [4] [2] [4] [4] [3] 0 /\ ~ RefOK [4] [2] [4] [4] [3] 0.
  Proof.
    split; [exact mr4_faithful|].
    split; [intros x z q r c E; unfold mr4 in *; destruct (Nat.leb_spec 4 (length x)) as [L|L]; [|discriminate];
            injection E as <- <- <-; rewrite length_app; destruct (Nat.leb_spec 4 (length x + length z)); [|lia];
            rewrite skipn_app; replace (4 - length x) with 0 by lia; reflexivity|].
    split; [exact me4_faithful|]. split; [exact hb2_whead|]. split; [exact ge3_not_headfaithful|].
    split; [exact exec_e|].
    do 5 (split; [reflexivity|]).
    split; [apply h1_no_desync_provfree; [intros j L; cbn in L; destruct j; [cbn; lia|lia]|];
            intros (j & L & N); destruct j; [apply N; reflexivity|cbn in L; lia]|].
    split; [exists 0; split; [cbn; lia|unfold meet, overlap; cbn; lia]|].
    intros (i & L & _ & G & _). cbn in L. destruct i; [cbn in G; lia|lia].
  Qed.
End HeadReport.
