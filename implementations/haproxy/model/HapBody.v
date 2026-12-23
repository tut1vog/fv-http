(** * The body stages of one call: finite runs of [HStage]

    One call of a body function of the C code ([h1_parse_chunk],
    [h1_parse_msg_chunks], [h1_parse_msg_data]) can do several stages.
    [BodyRun C q h q'] is what the program side is proved against: a finite
    run of [HStage] with no arrival, with the accounting the callers use:

    - [h] consumes octets from the front of the buffer, in order, and
      nothing else changes the buffer;
    - the payload handed on is the octets of its [EvData] events;
    - the flags, the header section and the trailers are kept;
    - [BInv]: no chunk octet is owed at a size line or at a CRLF, and some
      is in the data of a chunk.

    [BStop] says why a call that did not fail stopped: the next stage waits,
    the stream's buffer is full, the trailers come next, or the body is
    complete.  A full buffer is not a stage: the request does not change
    ([HStage] has no event for it).

    A file of the semantics: no FvHttp, no observation. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState.
Import ListNotations.

Definition b_used (h : list hapev) : octs := flat_map hev_used h.
Definition hev_pay (e : hapev) : octs := match e with EvData d => d | _ => [] end.
Definition b_pay (h : list hapev) : octs := flat_map hev_pay h.

Definition BInv (q : hapreq) : Prop :=
  match q_state q with
  | MSize | MCrlf => q_curr q = 0%N
  | MData => hflag F_CHNK (q_flags q) = true -> q_curr q <> 0%N
  | _ => True
  end.

(** The fields a body stage can change. *)
Definition q_set (q : hapreq) (st : hmst) (curr body : N) (err : option (hmst * nat)) (buf d : octs) : hapreq :=
  HReq st (q_flags q) curr body (q_next q) err buf (q_line q) (q_hdrs q) d (q_tlrs q).

Definition BRest (q q' : hapreq) : Prop :=
  q_flags q' = q_flags q /\ q_next q' = q_next q /\ q_line q' = q_line q /\ q_hdrs q' = q_hdrs q /\ q_tlrs q' = q_tlrs q.

Section Body.
  Variable C : hstages.

  Definition BodyRun (q : hapreq) (h : list hapev) (q' : hapreq) : Prop :=
    HapRun C q h q' /\ flat_map hev_recv h = [] /\ BInv q' /\ q_buf q = b_used h ++ q_buf q' /\
    q_data q' = q_data q ++ b_pay h /\ BRest q q'.

  Lemma br_nil q : BInv q -> BodyRun q [] q.
  Proof. intros I. repeat split; auto; [apply HRun0|cbn; rewrite app_nil_r; reflexivity]. Qed.

  Lemma br_app q h1 q1 h2 q2 : BodyRun q h1 q1 -> BodyRun q1 h2 q2 -> BodyRun q (h1 ++ h2) q2.
  Proof.
    intros (R1 & V1 & I1 & B1 & D1 & F1 & X1 & L1 & H1 & T1) (R2 & V2 & I2 & B2 & D2 & F2 & X2 & L2 & H2 & T2).
    split; [exact (hrun_app _ _ _ _ _ _ R1 R2)|]. split; [rewrite flat_map_app, V1, V2; reflexivity|]. split; [exact I2|].
    unfold b_used, b_pay in *. rewrite !flat_map_app. rewrite <- !app_assoc, B1, B2. split; [reflexivity|].
    rewrite D2, D1, <- app_assoc. split; [reflexivity|]. repeat split; congruence.
  Qed.

  Lemma br_one q e q' : HStage C q e q' -> hev_recv e = [] -> BInv q' -> q_buf q = hev_used e ++ q_buf q' ->
    q_data q' = q_data q ++ hev_pay e -> BRest q q' -> BodyRun q [e] q'.
  Proof.
    intros H V I B D F. split; [exact (HRunS C q [] q e q' (HRun0 C q) H)|]. cbn. rewrite !app_nil_r. auto 6.
  Qed.

  (** ** One stage *)
  Lemma br_size q r n : q_err q = None -> q_state q = MSize -> SizeRet (q_buf q) r n -> (0 < r)%Z ->
    BodyRun q [EvSize (firstn (Z.to_nat r) (q_buf q)) n]
      (q_set q (if (n =? 0)%N then MTlr else MData) n (q_body q + n) None (skipn (Z.to_nat r) (q_buf q)) (q_data q)).
  Proof.
    intros E S R P. apply br_one; try reflexivity.
    - exact (SSize C q r n E S R P).
    - unfold BInv. cbn. destruct (N.eqb_spec n 0); cbn; auto.
    - cbn. symmetry. apply firstn_skipn.
    - cbn. symmetry. apply app_nil_r.
    - repeat split.
  Qed.

  Lemma br_data q k : q_err q = None -> q_state q = MData -> 0 < k -> k <= length (q_buf q) -> (N.of_nat k <= q_curr q)%N ->
    BodyRun q [EvData (firstn k (q_buf q))]
      (q_set q (if (q_curr q - N.of_nat k =? 0)%N then (if hflag F_CHNK (q_flags q) then MCrlf else MDone) else MData)
         (q_curr q - N.of_nat k) (q_body q) None (skipn k (q_buf q)) (q_data q ++ firstn k (q_buf q))).
  Proof.
    intros E S P L K. apply br_one; try reflexivity.
    - exact (SData C q k E S P L K).
    - unfold BInv. cbn. destruct (N.eqb_spec (q_curr q - N.of_nat k) 0) as [Z|Z]; [|intros _; exact Z].
      destruct (hflag F_CHNK (q_flags q)); [exact Z|exact I].
    - cbn. symmetry. apply firstn_skipn.
    - repeat split.
  Qed.

  Lemma br_crlf q r : BInv q -> q_err q = None -> q_state q = MCrlf -> CrlfRet (q_buf q) r -> (0 < r)%Z ->
    BodyRun q [EvCrlf (firstn (Z.to_nat r) (q_buf q))] (q_set q MSize (q_curr q) (q_body q) None (skipn (Z.to_nat r) (q_buf q)) (q_data q)).
  Proof.
    intros I E S R P. apply br_one; try reflexivity.
    - pose proof (SCrlf C q r E S R P) as H. unfold q_eat in H. rewrite E in H. exact H.
    - unfold BInv in *. rewrite S in I. exact I.
    - cbn. symmetry. apply firstn_skipn.
    - cbn. symmetry. apply app_nil_r.
    - repeat split.
  Qed.

  Lemma br_end q : q_err q = None -> q_state q = MData -> q_curr q = 0%N -> hflag F_CHNK (q_flags q) = false ->
    BodyRun q [EvEnd] (q_set q MDone 0 (q_body q) None (q_buf q) (q_data q)).
  Proof.
    intros E S P L. apply br_one; try reflexivity.
    - pose proof (SDataEnd C q E S P L) as H. unfold q_eat in H. rewrite E, P in H. exact H.
    - cbn. symmetry. apply app_nil_r.
    - repeat split.
  Qed.

  (** An error, where the caller records it: at the first octet of the
      element that failed, relative position 0.  [SizeRet] and [CrlfRet]
      allow every negative value (H8k6), this one included. *)
  Lemma br_size_err0 q r n : BInv q -> q_err q = None -> q_state q = MSize -> SizeRet (q_buf q) r n -> (r < 0)%Z ->
    BodyRun q [EvErr MSize 0] (q_set q MSize (q_curr q) (q_body q) (Some (MSize, 0)) (q_buf q) (q_data q)).
  Proof.
    intros I E S R P.
    assert (L : q_buf q <> []) by (intros K; rewrite K in R; cbn in R; lia).
    assert (R' : SizeRet (q_buf q) (- Z.of_nat (length (q_buf q))) n).
    { unfold SizeRet in *. destruct (size_line (q_buf q)); [lia| |lia]. destruct (q_buf q); [congruence|cbn [length]; lia]. }
    assert (P' : (- Z.of_nat (length (q_buf q)) < 0)%Z) by (destruct (q_buf q); [congruence|cbn [length]; lia]).
    pose proof (SSizeErr C q _ n E S R' P') as H.
    replace (length (q_buf q) - Z.to_nat (- - Z.of_nat (length (q_buf q)))) with 0 in H by lia.
    apply br_one; try reflexivity.
    - unfold q_fail in H. rewrite S in H. exact H.
    - unfold BInv in *. rewrite S in I. exact I.
    - cbn. symmetry. apply app_nil_r.
    - repeat split.
  Qed.

  Lemma br_crlf_err0 q r : BInv q -> q_err q = None -> q_state q = MCrlf -> CrlfRet (q_buf q) r -> (r < 0)%Z ->
    BodyRun q [EvErr MCrlf 0] (q_set q MCrlf (q_curr q) (q_body q) (Some (MCrlf, 0)) (q_buf q) (q_data q)).
  Proof.
    intros I E S R P.
    assert (L : q_buf q <> []) by (intros K; rewrite K in R; cbn in R; lia).
    assert (R' : CrlfRet (q_buf q) (- Z.of_nat (length (q_buf q)))).
    { unfold CrlfRet in *. destruct (crlf_scan (q_buf q)); [lia| |lia]. destruct (q_buf q); [congruence|cbn [length]; lia]. }
    assert (P' : (- Z.of_nat (length (q_buf q)) < 0)%Z) by (destruct (q_buf q); [congruence|cbn [length]; lia]).
    pose proof (SCrlfErr C q _ E S R' P') as H.
    replace (length (q_buf q) - Z.to_nat (- - Z.of_nat (length (q_buf q)))) with 0 in H by lia.
    apply br_one; try reflexivity.
    - unfold q_fail in H. rewrite S in H. exact H.
    - unfold BInv in *. rewrite S in I. exact I.
    - cbn. symmetry. apply app_nil_r.
    - repeat split.
  Qed.

  (** Past the header section a request does not go back to it. *)
  Lemma run_past q h q' : HapRun C q h q' -> (forall k, q_state q <> MHdr k) -> forall k, q_state q' <> MHdr k.
  Proof.
    induction 1 as [q|q h q1 e q2 H IH St]; intros N; [exact N|]. specialize (IH N). revert IH.
    destruct St; cbn; intros NH j; try congruence; try discriminate;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; try discriminate; exfalso; eapply NH; eassumption.
  Qed.

  (** ** Why a call stopped *)
  Definition BWait (q : hapreq) : Prop := HStage C q (EvWait (q_state q)) q.
  Definition BFull (q : hapreq) : Prop := q_state q = MData /\ q_curr q <> 0%N /\ q_buf q <> [].
  Definition BStop (q : hapreq) : Prop := BWait q \/ BFull q \/ q_state q = MTlr \/ q_state q = MDone.

  Lemma wait_size q r n : q_err q = None -> q_state q = MSize -> SizeRet (q_buf q) r n -> r = 0%Z -> BStop q.
  Proof. intros E S R P. left. unfold BWait. rewrite S. exact (SSizeWait C q r n E S R P). Qed.
  Lemma wait_crlf q r : q_err q = None -> q_state q = MCrlf -> CrlfRet (q_buf q) r -> r = 0%Z -> BStop q.
  Proof. intros E S R P. left. unfold BWait. rewrite S. exact (SCrlfWait C q r E S R P). Qed.
  Lemma wait_data q : q_err q = None -> q_state q = MData -> q_curr q <> 0%N -> BStop q.
  Proof.
    intros E S P. destruct (q_buf q) as [|a x] eqn:B.
    - left. unfold BWait. rewrite S. exact (SDataWait C q E S P B).
    - right. left. repeat split; auto. rewrite B. discriminate.
  Qed.
  (** With an empty buffer every body stage waits. *)
  Lemma wait_empty q : q_err q = None -> q_buf q = [] -> q_state q = MSize \/ q_state q = MCrlf \/ q_state q = MData /\ q_curr q <> 0%N ->
    BWait q.
  Proof.
    intros E B [S|[S|[S P]]]; unfold BWait; rewrite S.
    - refine (SSizeWait C q 0 0 E S _ eq_refl). rewrite B. reflexivity.
    - refine (SCrlfWait C q 0 E S _ eq_refl). rewrite B. reflexivity.
    - exact (SDataWait C q E S P B).
  Qed.

  Lemma br_used q h q' : BodyRun q h q' -> length (q_buf q) = length (b_used h) + length (q_buf q').
  Proof. intros (_ & _ & _ & B & _). rewrite B, length_app. reflexivity. Qed.
End Body.
