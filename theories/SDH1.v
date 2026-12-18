(** * SD14: CompTrace runs as SD traces (open problem O1, first part)

    [CompTrace] is the trace semantics of one HTTP/1.1 hop: the front end
    writes, bytes are delivered, the back end reads, commits, rejects,
    closes, in any interleaving; [CompTrace.trace_safe] proves its
    invariant [Inv] at every reachable state for a faithful, stable
    reader.  The SD definition is stated on SD traces.  This file builds
    the observation semantics between the two and proves what transfers.

    - [RunRec s es]: a run of [CompTrace] from [init] to [s], recording
      the receiver's position after each commitment ([es]).  It is an
      execution, not an annotation: the recorded ends are read off the
      steps.
    - [runrec_inv]: on a recorded run of a faithful, stable reader, every
      recorded end is the end of the corresponding write, except possibly
      the last one when the receiver is closed.
    - [h1_run_provfree_open]: if the receiver is still open, the run's SD
      trace ([SDCarrier.ctrace] of the write ends and the recorded ends,
      with *derived* provenance) satisfies [ProvFree P_h1].
    - [h1_run_provfree_closed]: if it closed, the same holds for every
      commitment but the last.
    - [closing_read_inadequate]: the last one is a real gap.  A faithful
      and stable reader may consume bytes past its write and close
      ([faithful_tr] allows it: the extra bytes are discarded); the
      byte-range provenance then counts the next write as a [KData]
      source, and the run's SD trace violates [ProvFree], although
      [CompTrace.Inv] holds.  Consumed ranges over-approximate message
      provenance: the derived provenance is *adequate* for commitments
      that leave the connection open, not for a closing one (SD13). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDExecution SDCorrespondence SDCarrier.
Import ListNotations.

Section Run.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation Stp := (Step A W Q' wbytes P mr).

  (** The end of the [k]-th write on the carrier. *)
  Definition cum (ws : list W) (k : nat) : nat := length (carrier wbytes (firstn k ws)).

  Definition ends (ws : list W) : list nat := map (fun k => cum ws (S k)) (seq 0 (length ws)).

  Inductive RunRec : St -> list nat -> Prop :=
  | RRInit : RunRec (init A W Q') []
  | RRStep s e s' es : RunRec s es -> Stp s e s' ->
      RunRec s' (if Nat.eqb (length (s_got _ _ _ s')) (length (s_got _ _ _ s)) then es else es ++ [s_pos _ _ _ s']).

  Lemma runrec_reach s es : RunRec s es -> Reach A W Q' wbytes P mr s.
  Proof. induction 1; [constructor|econstructor; eassumption]. Qed.

  Definition RecInv (s : St) (es : list nat) : Prop :=
    length es = length (s_got _ _ _ s) /\
    forall j, j < length es -> (S j < length es \/ s_bclosed _ _ _ s = false) -> nth j es 0 = cum (s_fwd _ _ _ s) (S j).

  Lemma cum_app ws x k : k <= length ws -> cum (ws ++ x) k = cum ws k.
  Proof. intros L. unfold cum. rewrite firstn_app. replace (k - length ws) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.

  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).

  Theorem runrec_inv s es : RunRec s es -> RecInv s es.
  Proof.
    induction 1 as [|s e s' es Hr IH St]; [split; [reflexivity|intros j L; cbn in L; lia]|].
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s (runrec_reach s es Hr)) as (_ & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s' (RStep _ _ _ _ _ _ _ _ _ (runrec_reach s es Hr) St))
      as (_ & _ & I2' & _).
    destruct IH as (Le & IH).
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
      cbn [s_got s_fwd s_bclosed s_pos] in *; rewrite ?Nat.eqb_refl.
    - split; [exact Le|]. intros j L C. rewrite (IH j L C). symmetry. apply cum_app. lia.
    - split; [exact Le|]. exact IH.
    - split; [exact Le|]. exact IH.
    - destruct (Nat.eqb_spec (length (s_got _ _ _ s ++ [q])) (length (s_got _ _ _ s))) as [Eq|_];
        [rewrite length_app in Eq; cbn in Eq; lia|].
      unfold RecInv. cbn [s_got s_fwd s_bclosed s_pos]. rewrite !length_app. cbn [length]. split; [lia|].
      intros j L C. destruct (Nat.eq_dec j (length es)) as [->|N].
      + rewrite app_nth2, Nat.sub_diag by lia. cbn.
        destruct C as [C|C]; [lia|]. rewrite (I2' C), length_app, <- Le. cbn [length].
        unfold cum, carrier. replace (length es + 1) with (S (length es)) by lia. reflexivity.
      + rewrite app_nth1 by lia. apply IH; [lia|right; exact B].
    - split; [exact Le|]. intros j L [C|C]; [apply IH; auto|discriminate].
    - split; [exact Le|]. intros j L [C|C]; [apply IH; auto|discriminate].
    - split; [exact Le|]. exact IH.
  Qed.

  (** ** The write ends are strictly increasing *)
  Lemma firstn_S_nth_error (ws : list W) j w : nth_error ws j = Some w -> firstn (S j) ws = firstn j ws ++ [w].
  Proof.
    revert j. induction ws as [|x ws IH]; intros [|j] E; cbn in E; try discriminate.
    - injection E as ->. reflexivity.
    - cbn. f_equal. apply IH, E.
  Qed.

  Lemma ends_nth ws j : j < length ws -> nth_error (ends ws) j = Some (cum ws (S j)).
  Proof. intros L. unfold ends. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length ws)); [reflexivity|lia]. Qed.

  Lemma ends_incr ws : (forall w, P w -> wbytes w <> []) -> Forall P ws -> Incr (ends ws).
  Proof.
    intros Ne F j L. unfold ends in L. rewrite length_map, length_seq in L.
    destruct (nth_error ws j) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
    assert (Pw : P w) by (rewrite Forall_forall in F; exact (F w (nth_error_In _ _ Ew))).
    assert (Prev : prev (ends ws) j = cum ws j).
    { destruct j as [|j]; [reflexivity|]. cbn [prev]. apply nth_error_nth, ends_nth. lia. }
    rewrite Prev, (nth_error_nth _ _ _ (ends_nth ws j L)).
    unfold cum. rewrite (firstn_S_nth_error ws j w Ew). unfold carrier. rewrite flat_map_app, length_app. cbn.
    rewrite app_nil_r. pose proof (Ne w Pw). destruct (wbytes w); [congruence|cbn; lia].
  Qed.

  Lemma recorded_no_desync s es n :
    RunRec s es -> n <= length es -> (forall j, j < n -> S j < length es \/ s_bclosed _ _ _ s = false) ->
    ~ Desync (ends (s_fwd _ _ _ s)) (firstn n es).
  Proof.
    intros Hr Ln C (j & Lj & N). rewrite length_firstn in Lj.
    destruct (runrec_inv s es Hr) as (Le & IH).
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s (runrec_reach s es Hr)) as (_ & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    apply N. rewrite nth_error_firstn. destruct (Nat.ltb_spec j n); [|lia].
    rewrite (nth_error_nth' _ 0) by lia. rewrite ends_nth by lia. f_equal. apply IH; [lia|apply C; lia].
  Qed.

  (** An open receiver: the whole run is smuggling-free. *)
  Theorem h1_run_provfree_open s es :
    (forall w, P w -> wbytes w <> []) -> RunRec s es -> s_bclosed _ _ _ s = false ->
    ProvFree P_h1 (ctrace (ends (s_fwd _ _ _ s)) es).
  Proof.
    intros Ne Hr B.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s (runrec_reach s es Hr)) as (F & _).
    rewrite <- (firstn_all es). apply h1_no_desync_provfree; [exact (ends_incr _ Ne F)|].
    apply (recorded_no_desync s es); [exact Hr|lia|intros; right; exact B].
  Qed.

  (** A closed receiver: every commitment but the last. *)
  Theorem h1_run_provfree_closed s es :
    (forall w, P w -> wbytes w <> []) -> RunRec s es ->
    ProvFree P_h1 (ctrace (ends (s_fwd _ _ _ s)) (firstn (pred (length es)) es)).
  Proof.
    intros Ne Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s (runrec_reach s es Hr)) as (F & _).
    apply h1_no_desync_provfree; [exact (ends_incr _ Ne F)|].
    apply (recorded_no_desync s es); [exact Hr|lia|intros; left; lia].
  Qed.
End Run.

(** ** The closing read: consumed ranges are not message provenance *)
Section Closing.
  Abbreviation BW := (list nat).
  Definition wb5 (w : BW) : list nat := w.
  Definition P3 (w : BW) : Prop := length w = 3.

  (** A reader that, once five bytes are there, takes a request, consumes
      the five bytes and closes. *)
  Definition mr5 : mreader unit nat := fun x => if 5 <=? length x then MAcc tt (skipn 5 x) true else MMore.

  Lemma mr5_faithful : faithful_tr wb5 (fun _ => tt) (fun _ _ => True) P3 mr5.
  Proof.
    split.
    - intros q r c E. discriminate E.
    - intros w y q r c Pw E. unfold mr5 in E. destruct (5 <=? length (wb5 w ++ y)); [|discriminate].
      injection E as <- <- <-. split; [exact I|right]. split; [reflexivity|].
      exists (firstn 2 y). unfold wb5, P3 in *.
      destruct w as [|x1 [|x2 [|x3 [|x4 w]]]]; cbn in Pw; try discriminate.
      destruct y as [|y1 [|y2 y]]; reflexivity.
  Qed.

  Lemma mr5_stable : accept_stable mr5.
  Proof.
    intros x z q r c E. unfold mr5 in *. destruct (Nat.leb_spec 5 (length x)) as [L|L]; [|discriminate].
    injection E as <- <- <-. rewrite length_app.
    destruct (Nat.leb_spec 5 (length x + length z)); [|lia].
    rewrite skipn_app. replace (5 - length x) with 0 by lia. reflexivity.
  Qed.

  Definition w0 : BW := [1; 2; 3].
  Definition w1 : BW := [4; 5; 6].

  Theorem closing_read_inadequate :
    exists s es, RunRec nat BW unit wb5 P3 mr5 s es /\
      Inv nat BW unit unit wb5 (fun _ => tt) (fun _ _ => True) P3 s /\
      es = [5] /\ ends nat BW wb5 (s_fwd _ _ _ s) = [3; 6] /\ s_bclosed _ _ _ s = true /\
      ~ ProvFree P_h1 (ctrace [3; 6] [5]).
  Proof.
    pose proof (RRStep _ _ _ wb5 P3 mr5 _ _ _ _ (RRInit _ _ _ wb5 P3 mr5)
                  (SWrite _ _ _ wb5 P3 mr5 (init _ _ _) w0 eq_refl eq_refl)) as H1. cbn in H1.
    pose proof (RRStep _ _ _ wb5 P3 mr5 _ _ _ _ H1 (SWrite _ _ _ wb5 P3 mr5 (St nat BW unit [w0] [] false 0 [] 0 false) w1 eq_refl eq_refl)) as H2. cbn in H2.
    pose proof (RRStep _ _ _ wb5 P3 mr5 _ _ _ _ H2 (SDeliver _ _ _ wb5 P3 mr5 (St nat BW unit [w0; w1] [] false 0 [] 0 false) 6 ltac:(cbn; lia) ltac:(cbn; lia))) as H3.
    cbn in H3.
    pose proof (RRStep _ _ _ wb5 P3 mr5 _ _ _ _ H3 (SReadAcc _ _ _ wb5 P3 mr5 (St nat BW unit [w0; w1] [] false 6 [] 0 false) tt [6] true eq_refl eq_refl)) as H4.
    cbn in H4.
    eexists. eexists. split; [exact H4|].
    split; [exact (trace_safe _ _ _ _ wb5 _ _ P3 mr5 mr5_faithful mr5_stable _ (runrec_reach _ _ _ _ _ _ _ _ H4))|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros (_ & Pu & _). apply provfree_cpure in Pu.
    assert (C : csrc [3; 6] [5] 0 1 KData) by (unfold csrc, overlap; cbn; repeat split; lia).
    discriminate (Pu 0 1 KData ltac:(cbn; lia) C).
  Qed.
End Closing.
