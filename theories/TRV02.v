(** * SD-TR-II: the v0.2 candidate on main, its completeness, and what its gaps mean (TR12, TR17, TR18)

    [v02_same]: [TRHcc]'s copies are [UV02]'s two hops, so what [TRHcc]
    proves holds of them.

    [v02_exactly] (TR17): for a right gateway v0.2 says Safe if and only if
    the execution is [Settled] and has none of [RTOver]'s four reasons.  So
    [Settled] is strictly weaker than its completeness, and the difference
    is those four and nothing else.

    A gap of v0.2 (TR18) is one of four things ([gap_kinds]):
    - a misdelivery that has begun and is not written to the end;
    - an exchange is still open: waiting may help;
    - right and settled, but another execution looks the same to HCC-X and
      is not: the observation lacks the evidence;
    - right and settled, and so is every execution that looks the same: the
      evidence is there and the judge does not use it.
    [short_of_evidence]: runs of the third kind. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn XOneView XOneH1B XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTGen RTAbort RTAbortObs RTAbortEx RTSettled RTCutEx RTOver RTOverEx TRObs TRMach TRRun TRSettle TRSource TREx TRHcc.
From FvHttp Require RTEx RTRightEx UV02.
Import ListNotations.
Local Abbreviation post := RTRightEx.post.
Local Abbreviation one := RTRightEx.one.
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).
Local Abbreviation QSafe := (UV02.QTSafe J21).
Local Abbreviation QViol := (UV02.QTViol J21).
Local Abbreviation QGap := (UV02.QTGap J21).

Theorem v02_same o : (V2Safe o <-> QSafe o) /\ (V2Viol o <-> QViol o) /\ (V2Gap o <-> QGap o).
Proof. exact (conj (iff_refl _) (conj (iff_refl _) (iff_refl _))). Qed.
Theorem q_safe_sound jobs o : Some_ (FDom jobs) hcc_view o -> QSafe o -> Safe (FDom jobs) ok st hcc_view o.
Proof. exact (v2_safe_sound jobs o). Qed.

Lemma right_finals jobs s : At jobs s -> RightDesk s -> Finals (k_x s).
Proof. intros At_ C i fs b E. exact (answer_final _ _ _ _ (desk_run _ _ At_) (desk_correct _ _ At_ C) _ _ _ E). Qed.
Theorem v02_exactly jobs p s : Walk jobs p s -> RightDesk s -> (QSafe (seen s) <-> Settled s /\ ~ Reason jobs s).
Proof.
  intros W C. pose proof (walk_at _ _ _ W) as A. pose proof (right_finals _ _ A C) as Fi. rewrite <- (proj1 (v02_same _)), (proj1 (v2_same _ _ _ W Fi)). split.
  - intros T. split; [exact (v01_safe_settled _ _ _ W Fi T)|exact (proj2 (proj1 (safe_exactly _ _ A C) T))].
  - intros [St N]. apply (safe_exactly _ _ A C). split; [|exact N]. now apply settled_iff in St.
Qed.
Corollary v02_settled_gap jobs p s : Walk jobs p s -> RightDesk s -> Settled s -> (QGap (seen s) <-> Reason jobs s).
Proof.
  intros W C St. pose proof (walk_at _ _ _ W) as A. pose proof (right_finals _ _ A C) as Fi. rewrite <- (proj2 (proj2 (v02_same _))), (proj2 (proj2 (v2_same _ _ _ W Fi))). apply settled_iff in St as [O _]. rewrite (gap_exactly _ _ A C). split.
  - intros [N|R]; [contradiction|exact R].
  - now right.
Qed.

(** ** What a gap means *)
Theorem gap_kinds jobs e : FDom jobs e -> QGap (hcc_view e) -> {Safe (FDom jobs) ok st hcc_view (hcc_view e)} + {~ Safe (FDom jobs) ok st hcc_view (hcc_view e)} -> {st e} + {~ st e} ->
  (~ ok e /\ forall i n, mispaired (k_t (snd e)) i n -> done_on (gw_seen (x_core (k_x (snd e)))) HFH2State.Remote i = false) \/
  (ok e /\ ~ st e) \/
  (ok e /\ st e /\ Gap (FDom jobs) ok st hcc_view (hcc_view e)) \/
  (ok e /\ st e /\ Safe (FDom jobs) ok st hcc_view (hcc_view e)).
Proof.
  intros D G Sd Td. destruct (ok_dec (fst e)) as [K|K].
  - destruct Td as [T|T]; [|right; left; auto]. right. right. destruct Sd as [S|S]; [right; auto|left]. split; [exact K|]. split; [exact T|]. split; [exists e; exact (actual _ _ e D)|]. split; [exact S|]. intros V. exact (viol_actual _ _ _ _ D V K).
  - left. split; [exact K|]. intros i n M. destruct (done_on _ _ i) eqn:Dn; [|reflexivity]. exfalso. destruct D as [[W _] Fi]. destruct e as [p s]. cbn [fst snd] in *.
    pose proof (proj1 (proj2 (proj2 (v2_same _ _ _ W Fi))) G) as G0. destruct G0 as (_ & N & _). apply N. do 3 right. left. apply (assoc_exactly _ _ _ W). eauto.
Qed.
(** Two executions with one view, one of them settled. *)
Definition same_open jobs ps ls ps' ls' : Prop := exists e f, end_of jobs ps ls = Some (snd e) /\ end_of jobs ps' ls' = Some (snd f) /\ FDom jobs e /\ FDom jobs f /\ hcc_view e = hcc_view f /\ ok e /\ st e /\ ok f /\ ~ st f.
Lemma open_gap jobs ps ls ps' ls' : same_open jobs ps ls ps' ls' -> exists e, end_of jobs ps ls = Some (snd e) /\ FDom jobs e /\ ok e /\ st e /\ Gap (FDom jobs) ok st hcc_view (hcc_view e).
Proof.
  intros (e & f & E & _ & D & D' & Q & K & S & _ & N). exists e. do 4 (split; [assumption|]). split; [exists e; exact (actual _ _ e D)|]. split; [|intros V; exact (viol_actual _ _ _ _ D V K)].
  intros [_ A]. exact (N (proj2 (A f (conj D' (eq_sym Q))))).
Qed.
Lemma same_open_by jobs ps ls ps' ls' : labels jobs ps ls = Some (true, true) -> labels jobs ps' ls' = Some (true, false) -> all_final jobs ps ls = true -> all_final jobs ps' ls' = true -> view_at jobs ps ls = view_at jobs ps' ls' -> same_open jobs ps ls ps' ls'.
Proof.
  intros A B F F' V. destruct (labels_ok _ _ _ _ _ A) as (s & E & p & D & K & S). destruct (labels_ok _ _ _ _ _ B) as (s' & E' & p' & D' & K' & S'). exists (p, s), (p', s'). unfold all_final in F, F'. rewrite E in F. rewrite E' in F'.
  split; [exact E|]. split; [exact E'|]. split; [exact (conj D (final_answers_ok _ F))|]. split; [exact (conj D' (final_answers_ok _ F'))|]. split; [exact (some_same _ _ (eq_trans (eq_sym (view_at_end _ _ _ _ E)) (eq_trans V (view_at_end _ _ _ _ E'))))|].
  split; [now apply K|]. split; [now apply S|]. split; [now apply K'|]. intros Z. apply S' in Z. discriminate Z.
Qed.
(** The first: a request cut off, before and after the gateway hears of the
    reset.  The second: a request read and its stream reset, before and
    after the gateway gives the request up. *)
Theorem short_of_evidence : same_open post cancel_half [] (firstn 5 cancel_half) [] /\ same_open one cancel_unsent [1] cancel_unsent [].
Proof.
  split; [apply same_open_by|apply same_open_by]; first [exact (proj1 old_gaps)|exact (proj1 (proj2 (proj2 old_gaps)))|exact unsent_pending|vm_compute; reflexivity].
Qed.
