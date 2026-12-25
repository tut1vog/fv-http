(** * IV295: a header section that HAProxy finished fits in its input buffer

    [HeadSpec.HeadReads] speaks of sections of at most [Int.max_signed]
    octets.  HAProxy parses a section only when all of it is in the input
    buffer, so a bound on the buffer's room ([cap], tune.bufsize) gives
    that one: [head_within], for callers whose waiting calls rewrote and
    undid nothing.  No HTTP here and no axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
Import ListNotations.

Section CAP.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (cap : nat).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq).
Local Notation QC := (quiet_stages K Kq C).
Local Notation Run := (DRun K QC (no_undo K) cap).
Local Notation Step := (DStep K QC (no_undo K) cap).
Let QCOK : IncOk K Kok QC := quiet_ok K Kok Kq C OK.

(** At a header call the buffer holds what was received, and the parser's
    state is one that quiet calls lead to. *)
Lemma head_point b tr t w k : Run b tr (LLoop t, w) -> d_st K w = MHdr k -> t = 0 /\ d_buf K w = b ++ d_recvd K tr /\ Quiet K C Kq (d_buf K w) (d_sv K k w).
Proof.
  intros R S. pose proof (loc_run _ _ _ _ _ _ _ R) as Lo. unfold LocOk in Lo. cbn [fst snd] in Lo.
  destruct (run_header K Kok QC (no_undo K) cap QCOK ltac:(discriminate) _ _ _ _ _ R S (or_introl Lo)) as (O & m & P). cbn [offs] in O.
  destruct (quiet_point K Kq C _ _ _ _ P) as (E & Q). rewrite E. auto.
Qed.

Theorem run_cap b tr x : Run b tr x -> length (d_buf K (snd x)) <= cap.
Proof.
  induction 1 as [L|tr x e y R IH St]; [exact L|]. pose proof St as St0.
  destruct St; cbn [snd] in *; cbn [d_buf set_buf set_eos set_stat set_hdr set_req set_body set_tlr]; try exact IH;
    try (rewrite ?length_app, ?length_skipn; lia).
  - (* XFwd *) destruct H5 as [-> | ->]; [|cbn; lia]. rewrite app_nil_r in H4. rewrite H4, length_app in IH. lia.
  - destruct H1 as (_ & -> & _). rewrite firstn_skipn. exact IH.
  - destruct H1 as (_ & -> & _). rewrite firstn_skipn. exact IH.
  - destruct (head_point _ _ _ _ _ R H) as (-> & _ & Q). destruct H1 as (H1 & _). cbn [skipn firstn app] in *.
    destruct (inc_account K Kok C OK _ (quiet_run K C Kq _ _ Q)) as (I & _). cbn [ip_sv ip_buf] in I.
    destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I H1) as (k0 & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (Lb & _). lia.
  - discriminate H.
  - destruct H0 as (q' & _ & L & _). lia.
  - destruct H0 as (q' & _ & L & _). lia.
  - destruct H0 as (q' & _ & L & _). lia.
  - destruct (d_st K w); cbn [d_buf set_sc set_buf]; rewrite length_skipn; lia.
Qed.

(** Past the header section, one call on octets that were in the buffer
    together had finished it. *)
Definition HeadIn (v : octs) : Prop := exists h0 z n st fl len l hs, v = h0 ++ z /\ length h0 <= cap /\ st_head (whole0 K C) h0 (HrDone n st fl len l hs).
Lemma head_in b tr x : Run b tr x -> match d_st K (snd x) with MHdr _ => True | _ => HeadIn (b ++ d_recvd K tr) end.
Proof.
  induction 1 as [L|tr x e y R IH St]; [exact I|].
  assert (Ex : HeadIn (b ++ d_recvd K tr) -> HeadIn (b ++ d_recvd K (tr ++ [e]))).
  { intros (h0 & z & n & st & fl & len & l & hs & E & L & H). exists h0, (z ++ dev_recv K e), n, st, fl, len, l, hs. split; [|auto].
    unfold d_recvd in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, app_assoc, E, <- app_assoc. reflexivity. }
  assert (Same : d_st K (snd y) = d_st K (snd x) -> match d_st K (snd y) with MHdr _ => True | _ => HeadIn (b ++ d_recvd K (tr ++ [e])) end)
    by (intros ->; destruct (d_st K (snd x)); auto).
  assert (Past : (forall k, d_st K (snd x) <> MHdr k) -> match d_st K (snd y) with MHdr _ => True | _ => HeadIn (b ++ d_recvd K (tr ++ [e])) end).
  { intros N. destruct (d_st K (snd x)) as [k| | | | |] eqn:S; [exfalso; exact (N k eq_refl)|..]; destruct (d_st K (snd y)); auto. }
  destruct St; try (apply Same; reflexivity); try (apply Past; cbn [snd]; intros k0; try destruct H as [H|[H|H]]; congruence); try exact I.
  - (* XHead *) destruct (head_point _ _ _ _ _ R H) as (-> & Eb & Q). destruct H1 as (H1 & _). cbn [skipn] in H1.
    assert (X : HeadIn (b ++ d_recvd K (tr ++ [DHead K k (InDone K n st fl len l hs b0)]))).
    { apply Ex. exists (d_buf K w), []. do 6 eexists. split; [rewrite app_nil_r; symmetry; exact Eb|]. split; [exact (run_cap _ _ _ R)|]. exact (quiet_done K Kok C OK Kq QOK _ _ _ _ _ _ _ _ _ Q H1). }
    cbn [snd d_st set_req]. destruct st; first [exact I|exact X].
  - apply Same. cbn [snd]. destruct (d_st K w) eqn:S; cbn [set_sc set_buf d_st]; auto.
Qed.

(** A section [c] at the front of what was received is no longer. *)
Theorem head_within b tr o w c x st fl len l hs : Run b tr (o, w) -> (forall k, d_st K w <> MHdr k) -> b ++ d_recvd K tr = c ++ x ->
  (exists y, st_head (whole0 K C) (c ++ y) (HrDone (length c) st fl len l hs)) -> length c <= cap.
Proof.
  intros R N E (y & H). pose proof (head_in _ _ _ R) as X. cbn [snd] in X.
  assert (X' : HeadIn (b ++ d_recvd K tr)) by (destruct (d_st K w) as [k| | | | |]; [exfalso; exact (N k eq_refl)|exact X..]). clear X.
  destruct X' as (h0 & z & n & st' & fl' & len' & l' & hs' & E' & L & H'). rewrite E in E'.
  pose proof (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) as SO. pose proof (head_bound _ SO _ _ _ _ _ _ _ H') as B.
  destruct (le_lt_dec (length c) (length h0)) as [G|G]; [lia|].
  (* the finished section [firstn n h0] is at the front of [c] *)
  assert (Ec : c = h0 ++ skipn (length h0) c).
  { rewrite <- (firstn_skipn (length h0) c) at 1. f_equal. apply (f_equal (firstn (length h0))) in E'. rewrite !firstn_app, firstn_all, Nat.sub_diag in E'.
    replace (length h0 - length c) with 0 in E' by lia. cbn [firstn] in E'. rewrite !app_nil_r in E'. exact E'. }
  assert (Hn : length (firstn n h0) = n) by (rewrite length_firstn; lia).
  rewrite <- (firstn_skipn n h0) in H'. rewrite <- Hn in H' at 3.
  assert (Ey : c ++ y = firstn n h0 ++ (skipn n h0 ++ skipn (length h0) c ++ y)) by (rewrite Ec at 1; rewrite <- !app_assoc, (app_assoc (firstn n h0)), firstn_skipn; reflexivity).
  rewrite Ey in H. pose proof (head_own _ SO _ _ _ _ _ _ _ _ _ H' H) as Q. injection Q as Q _ _ _ _ _. lia.
Qed.
End CAP.
