(** * ES48 (file ESRetryEmbed): ES-III-B as the retry-free case of the identity model

    [yemb y]: the identity model's state read off a state [y] of a run of
    ES-III-B ([ESClose.YRunH]): the logical requests are the front's
    commits; each enqueued request [j] has exactly one attempt, the
    first forwarding, with logical identity [j] and completion state
    [rst y j]; the back end's [j]-th commit is read from attempt [j].

    [es_y_retry_embed]: on every reachable state of ES-III-B, [yemb y]
    satisfies the identity invariants of ES44 ([RInv]), there is no
    retry, attempt [i] is logical request [i] (the position identity of
    ES-I to ES-III-B), every logical request is committed at most once,
    and what the back end read is, under the reader's relation, the
    logical request's forwarded content ([BoundaryOK], abstract content
    consistency, not SD's boundary integrity).  This is a statement about
    states (every reachable state of ES-III-B satisfies the invariants),
    not about runs; the run-level statement is ES56
    ([ESRetryExec.es_y_rrun]; the converse fails,
    [ESRetryWitness2.w_not_image_y]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompRefine CompTrace ESAbort ESClose ESRetry.
Import ListNotations.

Section Embed.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).

  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).

  Definition yatt (y : yst X) (j : nat) : att := At j AFirst (rst X wb3 y j) (bcl X y).

  Definition yemb (y : yst X) : rs request request :=
    let a := ya X y in
    RS _ _ (got (s1 (xx X a))) (map (yatt y) (seq 0 (xn X a))) (combine (seq 0 (length (got (xb X a)))) (got (xb X a))).

  Lemma nth_yatt y n i : nth_error (map (yatt y) (seq 0 n)) i = if Nat.ltb i n then Some (yatt y i) else None.
  Proof.
    rewrite nth_error_map. destruct (Nat.ltb_spec i n).
    - rewrite nth_error_seq. destruct (Nat.ltb_spec i n); [reflexivity|lia].
    - rewrite (proj2 (nth_error_None (seq 0 n) i)) by (rewrite length_seq; lia). reflexivity.
  Qed.

  Lemma nth_combine {A B} (l1 : list A) (l2 : list B) c :
    nth_error (combine l1 l2) c = match nth_error l1 c, nth_error l2 c with Some u, Some v => Some (u, v) | _, _ => None end.
  Proof.
    revert l2 c. induction l1 as [|u l1 IH]; intros [|v l2] [|c]; cbn; try reflexivity.
    - destruct (nth_error l1 c); reflexivity.
    - apply IH.
  Qed.

  Lemma nth_combine_seq {A} (l : list A) c p : nth_error (combine (seq 0 (length l)) l) c = Some p ->
    fst p = c /\ nth_error l c = Some (snd p).
  Proof.
    rewrite nth_combine, nth_error_seq. destruct (Nat.ltb_spec c (length l)); [|discriminate].
    destruct (nth_error l c); [|discriminate]. intros E. injection E as <-. auto.
  Qed.

  Lemma nth_combine_seq' {A} (l : list A) c v : nth_error l c = Some v -> nth_error (combine (seq 0 (length l)) l) c = Some (c, v).
  Proof.
    intros E. rewrite nth_combine, nth_error_seq, E. destruct (Nat.ltb_spec c (length l)); [reflexivity|].
    apply nth_some_lt in E. lia.
  Qed.

  Lemma map_fst_combine_seq {A} (l : list A) b : map fst (combine (seq b (length l)) l) = seq b (length l).
  Proof. revert b. induction l as [|z l IH]; intros b; cbn; [reflexivity|]. f_equal. apply IH. Qed.

  Theorem es_y_retry_embed y hs : YRunH y hs ->
    let s := yemb y in
    RInv _ _ s /\ LogicalAMO _ _ s /\
    (forall i x, nth_error (ra _ _ s) i = Some x -> a_kind x = AFirst /\ a_lid x = i /\ a_st x = rst X wb3 y i) /\
    BoundaryOK _ _ (fun q c => R3 q (view3 (fwd c))) s.
  Proof.
    intros H s. pose proof (es_yinv X x0 StpX s1 fwd wb3 P3 mr3 y hs H) as YI.
    pose proof (yinv_lg X s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y YI) as Lg.
    pose proof (yinv_qn X s1 fwd wb3 P3 mr3 y YI) as Qn. destruct YI as (_ & _ & Ln & _).
    unfold ESClose.nres in Qn.
    set (a := ya X y) in *.
    assert (At : forall i x, nth_error (ra _ _ s) i = Some x -> i < xn X a /\ x = yatt y i).
    { intros i x E. unfold s, yemb in E. cbn [ra] in E. fold a in E. rewrite nth_yatt in E.
      destruct (Nat.ltb_spec i (xn X a)); [|discriminate E]. injection E as <-. auto. }
    assert (Kc : forall c i q, nth_error (rk _ _ s) c = Some (i, q) -> i = c /\ nth_error (got (xb X a)) c = Some q).
    { intros c i q E. unfold s, yemb in E. cbn [rk] in E. fold a in E. apply nth_combine_seq in E. exact E. }
    assert (Ya : forall i, i < xn X a -> nth_error (ra _ _ s) i = Some (yatt y i)).
    { intros i L. unfold s, yemb. cbn [ra]. fold a. rewrite nth_yatt. destruct (Nat.ltb_spec i (xn X a)); [reflexivity|lia]. }
    assert (Sp := fun j => es_rst_spec X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y hs j H).
    assert (AM : AttemptAMO _ _ s).
    { unfold AttemptAMO, s, yemb. cbn [rk]. rewrite map_fst_combine_seq. apply seq_NoDup. }
    assert (Ix : forall i x, nth_error (ra _ _ s) i = Some x -> a_kind x = AFirst /\ a_lid x = i /\ a_st x = rst X wb3 y i).
    { intros i x E. destruct (At i x E) as (_ & ->). auto. }
    split; [|split; [|split; [exact Ix|]]].
    - split; [|split; [|split; [|split; [|exact AM]]]].
      + intros i x E. destruct (At i x E) as (L & ->). cbn. unfold s, yemb. cbn [rc]. fold a. split; [lia|discriminate].
      + intros i i' x x' E E' El _ _. destruct (Ix i x E) as (_ & Li & _). destruct (Ix i' x' E') as (_ & Li' & _). congruence.
      + intros c i q E. destruct (Kc c i q E) as (-> & Ec). pose proof (nth_some_lt _ _ _ Ec) as Lc.
        exists (yatt y c). split; [apply Ya; lia|]. cbn. apply (proj1 (Sp c)). exact Lc.
      + intros i x E Sx. destruct (At i x E) as (L & ->). cbn in Sx. apply (proj1 (Sp i)) in Sx.
        destruct (nth_error (got (xb X a)) i) as [v|] eqn:Ev; [|apply nth_error_None in Ev; unfold Committed in Sx; fold a in Sx; lia].
        exists i, v. unfold s, yemb. cbn [rk]. fold a. exact (nth_combine_seq' _ i v Ev).
    - intros c c' i i' q q' x x' E E' Ex Ex' El. destruct (Kc c i q E) as (-> & _). destruct (Kc c' i' q' E') as (-> & _).
      destruct (Ix c x Ex) as (_ & L & _). destruct (Ix c' x' Ex') as (_ & L' & _). congruence.
    - intros c i q x E Ex. destruct (Kc c i q E) as (-> & Ec). destruct (Ix c x Ex) as (_ & -> & _).
      destruct (es_rst_impl X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y hs c H) as (_ & _ & Wr & Cm & _).
      fold a in Wr, Cm. destruct (Cm q Ec) as (w & Ew & Rw).
      destruct Wr as (r & Er & Ef).
      { unfold Written. fold a. apply nth_some_lt in Ec. lia. }
      rewrite Ew in Ef. injection Ef as ->. exists r. unfold s, yemb. cbn [rc]. fold a. split; [exact Er|exact Rw].
  Qed.
End Embed.
