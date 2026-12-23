(** * IV149: what HAProxy's implementation semantics offers to its users

    One relation per question, in terms of octets and of the request
    parsed; the caller's state, its offset and its calls do not appear.
    - [Reports w r rest]: some run of the caller received [w] and has
      parsed a complete request, [r]; [rest] is what its buffer holds past
      the message, the beginning of the next request.  The observation is
      made when parsing completes, which may be before the call returns.
    - [Returned w r rest]: the same, of a run whose call has returned
      with that state.
    - [Reads T c wb r]: the header section [c] and the body octets [wb]
      give [r] by the stages [T], each called once on all of its input.

    [reports_history] (IV146): what the calls did to the input, as an
    [HPoint], and the request read off the buffer that resulted.  A user
    who needs to know where the position [m] below comes from starts here.
    [reports_buffer]: a complete request is read off a buffer [y]
    that is as long as the input and equal to it from some position on.
    Before that position waiting calls and undone sections may have
    rewritten Connection and Upgrade.  [reports_rest]: when the message
    does not end before that position, [rest] is the end of the input.
    [reports_returned]: a request is reported by some run if and only if
    it is by one that returned.  This compares runs that exist: the one at
    hand can still end without a stream, [HapDemuxSem.end_final].
    [quiet_exact]: for callers in which nothing was rewritten or undone,
    [y] is the input.  [quiet_same] (IV147): two of them on compatible
    inputs give the same request and stop at the same octet.

    Nothing is said of runs that ended otherwise or have not ended:
    [HapDemuxSem.demux_sem], [end_cause].  No theorem says that an input
    is reported, or by which runs. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
Import ListNotations.

Record hreq := HReqd { r_line : hline; r_hdrs : list hfield; r_flags : N; r_data : octs; r_tlrs : list hfield }.

Definition Reads (T : hstages) (c wb : octs) (r : hreq) : Prop :=
  exists st len, HHead T c st (r_flags r) len (r_line r) (r_hdrs r) /\ HBody T (r_flags r) len st wb (r_data r) (r_tlrs r).

Section FINAL.
Variable K : Type.

Definition Reports (C : istages K) (rk : N -> option K) (cap : nat) (w : octs) (r : hreq) (rest : octs) : Prop :=
  exists b tr o s, DRun K C rk cap b tr (o, s) /\ d_stat K s = DBlk /\ w = b ++ d_recvd K tr /\ rest = skipn (offs o) (d_buf K s) /\
    d_line K s = Some (r_line r) /\ d_hdrs K s = r_hdrs r /\ d_flags K s = r_flags r /\ d_data K s = r_data r /\ d_tlrs K s = r_tlrs r.

Definition Returned (C : istages K) (rk : N -> option K) (cap : nat) (w : octs) (r : hreq) (rest : octs) : Prop :=
  exists b tr s, DRun K C rk cap b tr (LOut, s) /\ d_stat K s = DBlk /\ w = b ++ d_recvd K tr /\ rest = d_buf K s /\
    d_line K s = Some (r_line r) /\ d_hdrs K s = r_hdrs r /\ d_flags K s = r_flags r /\ d_data K s = r_data r /\ d_tlrs K s = r_tlrs r.

(** What is left to do after parsing completed is to return. *)
Lemma returns C rk cap b tr o s : DRun K C rk cap b tr (o, s) -> d_stat K s = DBlk -> d_st K s = MDone ->
  exists tr' s', DRun K C rk cap b tr' (LOut, s') /\ d_recvd K tr' = d_recvd K tr /\ d_stat K s' = DBlk /\ d_buf K s' = skipn (offs o) (d_buf K s) /\
    d_line K s' = d_line K s /\ d_hdrs K s' = d_hdrs K s /\ d_flags K s' = d_flags K s /\ d_data K s' = d_data K s /\ d_tlrs K s' = d_tlrs K s.
Proof.
  intros R G D. destruct o as [|t|t c].
  - exists tr, s. repeat split; auto.
  - pose proof (loc_run _ _ _ _ _ _ _ R) as Lo. unfold LocOk in Lo. cbn [fst snd] in Lo. congruence.
  - pose proof (DRunS _ _ _ _ _ _ _ _ _ R (XLeave K C rk cap s t c (fun _ => or_intror D))) as R'. rewrite D in R'.
    do 2 eexists. split; [exact R'|]. split; [|repeat split; exact G].
    unfold d_recvd. rewrite flat_map_app. apply app_nil_r.
Qed.

Variables (Kok Kq : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
Hypothesis OK : IncOk K Kok C.

Section ANY.
Hypothesis UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b.

(** [h0] had been received when the header section finished and [b1] was in
    the buffer; [HPoint] says by which receptions, waiting calls and undone
    sections, and determines [m]: 0 to begin with, everything received when
    a call waits, and at an undo the end of the section if that is later. *)
Theorem reports_history w r rest : Reports C rk cap w r rest -> exists k h0 b1 sv m more c wb,
  Kok k /\ w = h0 ++ more /\ HPoint K C rk h0 b1 sv m /\ b1 ++ more = c ++ wb ++ rest /\ Reads (whole K C k) c wb r.
Proof.
  intros (b & tr & o & s & R & G & -> & -> & L & H & F & D & T).
  destruct (demux_done K Kok C rk cap OK UNDO _ _ _ _ R G) as (k & h0 & b1 & sv & m & more & c & wb & st & len & l & Hk & E & P & _ & Hh & Hl & Eb & Hb).
  exists k, h0, b1, sv, m, more, c, wb. split; [exact Hk|]. split; [exact E|]. split; [exact P|]. split; [exact Eb|].
  exists st, len. rewrite <- F, <- H, <- D, <- T. assert (l = r_line r) as <- by congruence. auto.
Qed.

Theorem reports_buffer w r rest : Reports C rk cap w r rest -> exists k y m c wb,
  Kok k /\ length y = length w /\ m <= length w /\ skipn m y = skipn m w /\ y = c ++ wb ++ rest /\ Reads (whole K C k) c wb r.
Proof.
  intros R. destruct (reports_history _ _ _ R) as (k & h0 & b1 & sv & m & more & c & wb & Hk & -> & P & Eb & Rd).
  destruct (point_account K Kok C rk OK UNDO _ _ _ _ P) as (_ & Lb & Lm & Sm).
  exists k, (b1 ++ more), m, c, wb. rewrite !length_app, !skipn_app, Lb, Sm.
  split; [exact Hk|]. split; [reflexivity|]. split; [lia|]. auto.
Qed.

(** What the caller leaves is the end of what it received, unless the
    message ended inside what was read before. *)
Theorem reports_rest w r rest : Reports C rk cap w r rest -> exists k m c wb, Kok k /\ Reads (whole K C k) c wb r /\
  length w = length (c ++ wb) + length rest /\
  (m <= length (c ++ wb) -> w = firstn (length (c ++ wb)) w ++ rest) /\ (m <= length c -> w = firstn (length c) w ++ wb ++ rest) /\ m <= length w.
Proof.
  intros R. destruct (reports_buffer _ _ _ R) as (k & y & m & c & wb & Hk & Ly & Lm & Sm & Ey & Rd). exists k, m, c, wb.
  assert (Sk : forall j, m <= j -> skipn j w = skipn j y).
  { intros j Hj. replace j with ((j - m) + m) by lia. rewrite <- !skipn_skipn, Sm. reflexivity. }
  split; [exact Hk|]. split; [exact Rd|]. split; [rewrite <- Ly, Ey, app_assoc, length_app; reflexivity|]. split; [|split; [|exact Lm]]; intros Hj.
  - rewrite <- (firstn_skipn (length (c ++ wb)) w) at 1. f_equal. rewrite (Sk _ Hj), Ey, app_assoc, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - rewrite <- (firstn_skipn (length c) w) at 1. f_equal. rewrite (Sk _ Hj), Ey, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem reports_returned w r rest : Reports C rk cap w r rest <-> Returned C rk cap w r rest.
Proof.
  split; [|intros (b & tr & s & X); exists b, tr, LOut, s; exact X].
  intros (b & tr & o & s & R & G & -> & -> & L & H & F & Da & T).
  assert (D : d_st K s = MDone).
  { destruct (demux_sem K Kok C rk cap OK UNDO _ _ _ R) as (x & _ & A). unfold Agrees in A. rewrite G in A.
    destruct x as [b0 s0|k p|q]; [exfalso; destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|destruct A|].
    destruct A as (-> & A). exact (A eq_refl). }
  destruct (returns _ _ _ _ _ _ _ R G D) as (tr' & s' & R' & E & G' & B & L' & H' & F' & D' & T').
  exists b, tr', s'. rewrite E, B, L', H', F', D', T'. repeat split; auto.
Qed.
End ANY.

(** ** Nothing rewritten, nothing undone *)
Hypothesis QOK : QuietOk K Kok C Kq.
Definition QuietReports := Reports (quiet_stages K Kq C) (no_undo K) cap.

Theorem quiet_reports w r rest : QuietReports w r rest -> Reports C rk cap w r rest.
Proof. intros (b & tr & o & s & R & X). exists b, tr, o, s. split; [exact (quiet_drun K Kq C rk cap _ _ _ R)|exact X]. Qed.

Theorem quiet_returned w r rest : QuietReports w r rest <-> Returned (quiet_stages K Kq C) (no_undo K) cap w r rest.
Proof.
  split; [|intros (b & tr & s & X); exists b, tr, LOut, s; exact X].
  intros (b & tr & o & s & R & G & -> & -> & L & H & F & Da & T).
  destruct (demux_quiet K Kok Kq C cap OK _ _ _ _ R G) as (_ & _ & D).
  destruct (returns _ _ _ _ _ _ _ R G D) as (tr' & s' & R' & E & G' & B & L' & H' & F' & D' & T').
  exists b, tr', s'. rewrite E, B, L', H', F', D', T'. repeat split; auto.
Qed.

(** One run of the stages from the whole input. *)
Lemma quiet_once w r rest : QuietReports w r rest -> exists b h q, HapRun (whole0 K C) (hapreq0 b) h q /\ q_state q = MDone /\ w = b ++ h_recvd h /\
  q_buf q = rest /\ q_line q = Some (r_line r) /\ q_hdrs q = r_hdrs r /\ q_flags q = r_flags r /\ q_data q = r_data r /\ q_tlrs q = r_tlrs r.
Proof.
  intros (b & tr & o & s & R & G & -> & -> & X). destruct (demux_quiet K Kok Kq C cap OK _ _ _ _ R G) as (evs & Q & D).
  destruct (quiet_req K Kok C OK Kq QOK _ _ _ Q) as (h0 & n & l & hs & E & Hr). exists h0, (EvHead (firstn n h0) l hs :: evs), (d_view K s (offs o)).
  split; [exact Hr|]. split; [exact D|]. split; [exact E|]. split; [reflexivity|exact X].
Qed.

Theorem quiet_exact w r rest : QuietReports w r rest -> exists c wb, w = c ++ wb ++ rest /\ Reads (whole0 K C) c wb r.
Proof.
  intros R. destruct (quiet_once _ _ _ R) as (b & h & q & Hr & D & -> & <- & L & H & F & Da & T).
  destruct (hrun_done _ (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) _ _ _ Hr D) as (c & wb & st & len & l & Hh & Hl & _ & E & Hb).
  exists c, wb. split; [exact E|]. exists st, len. rewrite <- F, <- H, <- Da, <- T. assert (l = r_line r) as <- by congruence. auto.
Qed.

Theorem quiet_same w1 r1 rest1 w2 r2 rest2 z1 z2 : QuietReports w1 r1 rest1 -> QuietReports w2 r2 rest2 -> w1 ++ z1 = w2 ++ z2 ->
  r1 = r2 /\ rest1 ++ z1 = rest2 ++ z2.
Proof.
  intros R1 R2 E. destruct (quiet_once _ _ _ R1) as (b1 & h1 & q1 & Hr1 & D1 & -> & <- & L1 & H1 & F1 & Da1 & T1).
  destruct (quiet_once _ _ _ R2) as (b2 & h2 & q2 & Hr2 & D2 & -> & <- & L2 & H2 & F2 & Da2 & T2).
  pose proof (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) as SO. rewrite <- !app_assoc in E.
  destruct (hrun_result _ SO _ _ _ _ _ _ z1 z2 Hr1 D1 Hr2 D2 E) as (U & L & H & F & Da & T).
  split.
  - destruct r1, r2. cbn in *. f_equal; congruence.
  - destruct (hrun_done _ SO _ _ _ Hr1 D1) as (c1 & u1 & ? & ? & ? & _ & _ & U1 & E1 & _). destruct (hrun_done _ SO _ _ _ Hr2 D2) as (c2 & u2 & ? & ? & ? & _ & _ & U2 & E2 & _).
    rewrite !app_assoc, E1, E2, !(app_assoc c1), !(app_assoc c2), <- U1, <- U2, U, <- !app_assoc in E. exact (app_inv_head _ _ _ E).
Qed.
End FINAL.
