(** * IV129: a request whose header section was read in several calls, as a run of [HapState]

    [inc_run]: it is a run of the existing semantics that begins with the
    buffer as it was when the section finished, so what [HapObs] proves of
    [HapRun] holds about that buffer ([inc_done]).  [quiet_req]: when no
    waiting call rewrote anything, it begins with the octets received, and
    then a finished request does not show how they arrived
    ([quiet_result]).  The existing semantics is so a projection of
    HapInc.v, and of narrower scope. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapBody HapBodyObs HapInc.
Import ListNotations.

Section INC.
Variable K : Type.
Local Notation istages := (istages K).
Local Notation IncRun := (IncRun K).
Local Notation IPoint := (IPoint K).
Local Notation is_call := (is_call K).
Local Notation is_parse := (is_parse K).
Local Notation InDone := (InDone K).
Local Notation ip_sv := (ip_sv K).
Local Notation whole := (whole K).

(** A header section that finishes, and the rest of the request by the
    stages of [HapState]: [h] is what was received, [evs] the events after
    the header section, [q] the request. *)
Definition head_req (n : nat) (st : hmst) (fl len : N) (l : hline) (hs : list hfield) (b : octs) : hapreq :=
  HReq st fl len len n None (skipn n b) (Some l) hs [] [].
Inductive IncReq (C : istages) (h : octs) (evs : list hapev) (q : hapreq) : Prop :=
| IReq h0 b s n st fl len l hs b' k : IncRun C (IPoint h0 b s) -> is_call C s b (InDone n st fl len l hs b') ->
    HapRun (whole C k) (head_req n st fl len l hs b') evs q -> h = h0 ++ h_recvd evs -> IncReq C h evs q.

(** The trailer stage does not depend on [k], nor do the steps of a
    request that has left its header section. *)
Lemma stage_whole C k k' q e q' : (forall j, q_state q <> MHdr j) -> HStage (whole C k) q e q' -> HStage (whole C k') q e q'.
Proof.
  intros N H. destruct H; try (exfalso; eapply N; eassumption); cbn [whole st_tlr] in *; econstructor; eassumption.
Qed.
Lemma stage_body C q e q' : (forall j, q_state q <> MHdr j) -> HStage C q e q' -> forall j, q_state q' <> MHdr j.
Proof.
  intros N H j. destruct H; try (exfalso; eapply N; eassumption); cbn [q_state q_eat q_fail]; try discriminate; try apply N.
  - destruct (_ =? 0)%N; [destruct (hflag _ _)|]; discriminate.
  - destruct (_ =? 0)%N; discriminate.
Qed.
Lemma run_whole C k k' q h q' : (forall j, q_state q <> MHdr j) -> HapRun (whole C k) q h q' -> HapRun (whole C k') q h q' /\ forall j, q_state q' <> MHdr j.
Proof.
  intros N H. induction H as [q|q h q1 e q2 H IH St]; [split; [constructor|exact N]|].
  destruct (IH N) as (A & B). split; [eapply HRunS; [exact A|exact (stage_whole C k k' _ _ _ B St)]|exact (stage_body _ _ _ _ B St)].
Qed.

Section OK.
Variables (Kok : K -> Prop) (C : istages).
Hypothesis OK : IncOk K Kok C.

(** IV129: a request whose header section took any number of calls is a run
    of the existing semantics that begins with the buffer as it was when
    the section finished.  So what is proved of [HapRun] holds, about that
    buffer. *)
Theorem inc_run h evs q : IncReq C h evs q -> exists k b s n l hs,
  Kok k /\ IncRun C (IPoint (firstn (length b) h) b s) /\ HapRun (whole C k) (hapreq0 b) (EvHead (firstn n b) l hs :: evs) q /\
  length b + length (h_recvd evs) = length h.
Proof.
  intros [h0 b s n st fl len l hs b' k0 R Hc Hr ->]. destruct (inc_account K Kok C OK _ R) as (I & L & _). cbn [ip_sv ip_buf ip_hist] in *.
  destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I Hc) as (k & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (Lb & Sb).
  exists k, b, s, n, l, hs. split; [exact Hk|].
  split; [rewrite L, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r; exact R|].
  split; [|rewrite length_app; lia].
  assert (St : head_next st fl len) by (eapply (head_state _ (ic_whole _ _ _ OK k Hk)); exists b'; exact Hp).
  change (EvHead (firstn n b) l hs :: evs) with ([EvHead (firstn n b) l hs] ++ evs). eapply hrun_app.
  - eapply (HRunS _ _ []); [constructor|]. eapply SHead with (k := 0); [reflexivity|reflexivity|]. exists b'. exact Hp.
  - cbn [hapreq0 q_buf]. rewrite <- Sb. apply (run_whole C k0 k); [|exact Hr].
    cbn [head_req q_state]. intros j E. subst st. exact St.
Qed.

(** What a finished request is made of, in terms of that buffer. *)
Theorem inc_done h evs q : IncReq C h evs q -> q_state q = MDone -> exists k b c w st len l,
  Kok k /\ length b + length (h_recvd evs) = length h /\ HHead (whole C k) c st (q_flags q) len l (q_hdrs q) /\ q_line q = Some l /\
  b ++ h_recvd evs = c ++ w ++ q_buf q /\ HBody (whole C k) (q_flags q) len st w (q_data q) (q_tlrs q).
Proof.
  intros R D. destruct (inc_run _ _ _ R) as (k & b & s & n & l & hs & Hk & _ & Hr & L).
  destruct (hrun_done _ (ic_whole _ _ _ OK k Hk) _ _ _ Hr D) as (c & w & st & len & l' & H1 & H2 & H3 & H4 & H5).
  exists k, b, c, w, st, len, l'. split; [exact Hk|]. split; [exact L|]. split; [exact H1|]. split; [exact H2|]. split; [exact H4|exact H5].
Qed.

(** IV-F40: the same with what ties that buffer to the input.  [h0] is what
    had been received when the section finished and [b] what the buffer
    held then: [IncRun] says how the calls led from one to the other, and
    [s] is what the last of them saved.  From the saved position on the two
    are equal, so the rest of the request is made of octets as received,
    when the section ends at or after that position; before it only the
    lengths are known to agree. *)
Theorem inc_done_history h evs q : IncReq C h evs q -> q_state q = MDone -> exists k h0 b s c w st len l,
  Kok k /\ h = h0 ++ h_recvd evs /\ IncRun C (IPoint h0 b s) /\ is_inv K C s b /\
  length b = length h0 /\ skipn (sv_next K s) b = skipn (sv_next K s) h0 /\
  (sv_next K s <= length c -> skipn (length c) h = w ++ q_buf q) /\
  HHead (whole C k) c st (q_flags q) len l (q_hdrs q) /\ q_line q = Some l /\
  b ++ h_recvd evs = c ++ w ++ q_buf q /\ HBody (whole C k) (q_flags q) len st w (q_data q) (q_tlrs q).
Proof.
  intros R D. destruct (inc_run _ _ _ R) as (k & b & s & n & l0 & hs & Hk & Hp & Hr & L).
  destruct (hrun_done _ (ic_whole _ _ _ OK k Hk) _ _ _ Hr D) as (c & w & st & len & l & H1 & H2 & H3 & H4 & H5).
  change (h_recvd (EvHead (firstn n b) l0 hs :: evs)) with (h_recvd evs) in H4.
  assert (Eh : h = firstn (length b) h ++ h_recvd evs).
  { destruct R as [h0 b1 s1 n1 st1 fl1 len1 l1 hs1 b1' k1 R1 _ _ ->]. rewrite length_app in L.
    replace (length b) with (length h0) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity. }
  set (h0 := firstn (length b) h) in *. destruct (inc_account K Kok C OK _ Hp) as (I & Lb & _ & Es). cbn [ip_sv ip_buf ip_hist] in *.
  exists k, h0, b, s, c, w, st, len, l. do 6 (split; [assumption|]). split; [|auto].
  intros Hn. assert (Ec : skipn (length c) (b ++ h_recvd evs) = w ++ q_buf q) by (rewrite H4, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  rewrite <- Ec, Eh, !skipn_app, Lb. f_equal.
  replace (length c) with ((length c - sv_next K s) + sv_next K s) by lia. rewrite <- !skipn_skipn, Es. reflexivity.
Qed.

(** ** Runs in which nothing was rewritten *)
Variable Kq : K -> Prop.
Hypothesis QOK : QuietOk K Kok C Kq.
Local Notation Quiet := (Quiet K C Kq).
Local Notation whole0 := (whole0 K C).

Inductive QuietReq (h : octs) (evs : list hapev) (q : hapreq) : Prop :=
| QReq h0 s n st fl len l hs b' : Quiet h0 s -> is_call C s h0 (InDone n st fl len l hs b') ->
    HapRun whole0 (head_req n st fl len l hs b') evs q -> h = h0 ++ h_recvd evs -> QuietReq h evs q.

Theorem quiet_req h evs q : QuietReq h evs q -> exists h0 n l hs,
  h = h0 ++ h_recvd evs /\ HapRun whole0 (hapreq0 h0) (EvHead (firstn n h0) l hs :: evs) q.
Proof.
  intros [h0 s n st fl len l hs b' Q Hc Hr ->]. pose proof (quiet_done K Kok C OK Kq QOK _ _ _ _ _ _ _ _ _ Q Hc) as Hd.
  destruct (inc_account K Kok C OK _ (quiet_run K C Kq _ _ Q)) as (I & _). cbn [ip_sv ip_buf] in I.
  pose proof (qk_done K Kok C Kq QOK _ _ _ _ _ _ _ _ _ I (quiet_keep K Kok C Kq QOK _ _ Q) Hc) as Hp.
  destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ (qk_k0 K Kok C Kq QOK) Hp) as (_ & Sb).
  exists h0, n, l, hs. split; [reflexivity|].
  change (EvHead (firstn n h0) l hs :: evs) with ([EvHead (firstn n h0) l hs] ++ evs). eapply hrun_app.
  - eapply (HRunS _ _ []); [constructor|]. eapply SHead with (k := 0); [reflexivity|reflexivity|exact Hd].
  - cbn [hapreq0 q_buf]. rewrite <- Sb. exact Hr.
Qed.

(** So the way the octets arrive does not show in a finished request, as
    long as no waiting call rewrote anything. *)
Theorem quiet_result h1 e1 q1 h2 e2 q2 z1 z2 : QuietReq h1 e1 q1 -> q_state q1 = MDone -> QuietReq h2 e2 q2 -> q_state q2 = MDone ->
  h1 ++ z1 = h2 ++ z2 ->
  q_line q1 = q_line q2 /\ q_hdrs q1 = q_hdrs q2 /\ q_flags q1 = q_flags q2 /\ q_data q1 = q_data q2 /\ q_tlrs q1 = q_tlrs q2.
Proof.
  intros R1 D1 R2 D2 E. destruct (quiet_req _ _ _ R1) as (b1 & n1 & l1 & hs1 & -> & H1). destruct (quiet_req _ _ _ R2) as (b2 & n2 & l2 & hs2 & -> & H2).
  rewrite <- !app_assoc in E.
  destruct (hrun_result whole0 (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) _ _ _ _ _ _ z1 z2 H1 D1 H2 D2 E) as (_ & A). exact A.
Qed.
End OK.
End INC.
