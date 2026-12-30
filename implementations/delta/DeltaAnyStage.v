(** * IV1040 (file DeltaAnyStage): a header parser that sets the marks

    [DeltaAnyRead.HeadMarks] asks that the header parser set the marks of
    Transfer-Encoding and of Upgrade in the flags word (IV-O444).  The
    instance [HapHFConn.CF] of the earlier runs sets no more than those of
    Connection.  [CM] is [CF] with these three marks as well.

    - [cm_ok], [cm_quiet], [cm_init], [cm_reads], [cm_marks]: it has all
      that [DeltaAnySafe] asks of a parser, so those premises hold together;
    - [lifted]: a run of the client, HAProxy and nginx with [CF], in which
      the client writes octets of which no part has one of the three marks,
      is a run with [CM], with the client free to write what it wants.

    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun H1Ser HapReqLine HapHeaders HapChunked HapReq HapConn HapTrace PCHapStage HFPersist.
From HapFV Require HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapCandFns IVHapCand HeadSpec HapMode HapHtx HapNext.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapForward HapServerWit HapPartial.
From IVDelta Require Import DeltaAnyRead.
Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The parser *)
Definition mark_bits (x : bytes) : N :=
  match hap_reqline x with
  | QDone _ x1 => match hap_headers false ix0 x1 with
      | HDone s _ _ => ((if ix_upg s then 128 else 0) + (if ix_te s then 512 else 0) + (if ix_upghdr s then 262144 else 0))%N
      | _ => 0%N end
  | _ => 0%N
  end.
Definition all_bits (x : bytes) : N := N.lor (conn_bits x) (mark_bits x).
Definition full_head' (x : octs) (r : headret) : Prop :=
  match r with
  | HrDone n st fl len l hs => fl = N.lor (N.land fl 3) (all_bits x) /\ cand_head x (HrDone n st (N.land fl 3) len l hs)
  | _ => cand_head x r
  end.
Definition CM : istages unit :=
  IStages unit (ISave unit 0 0 tt)
    (fun _ x r => match r with
       | InWait _ s y => cand_head x (HrWait 0 (length x)) /\ y = x /\ s = ISave unit 0 (length x) tt
       | InErr _ k n => cand_head x (HrErr k n)
       | InDone _ n st fl len l hs y => full_head' x (HrDone n st fl len l hs) /\ y = x
       end)
    (fun _ x r y => full_head' x r /\ y = x) cand_tlr (fun _ _ => True).

(** What the bits are, for a section that ends. *)
Definition bits_of (v : bytes) (s : ix) : N :=
  N.lor ((if ver11 v then 16 else 0) + (if ix_clo s || ix_te s && negb (ver11 v) then 32 else 0) + (if ix_kal s then 64 else 0))%N
    ((if ix_upg s then 128 else 0) + (if ix_te s then 512 else 0) + (if ix_upghdr s then 262144 else 0))%N.
Lemma bits_are x m u v x1 s fs z : hap_reqline x = QDone (m, u, v) x1 -> hap_headers false ix0 x1 = HDone s fs z -> all_bits x = bits_of v s.
Proof. intros E1 E2. unfold all_bits, conn_bits, mark_bits. rewrite E1, E2. reflexivity. Qed.
Lemma mark_own c x t k z : head_dec (c ++ x) = HdDone t k z -> length c = length (c ++ x) - length z -> forall y, all_bits (c ++ y) = all_bits (c ++ x).
Proof.
  intros H L y. unfold all_bits. rewrite (bits_own c x t k z H L y). f_equal. revert L. unfold head_dec in H. destruct (hap_reqline (c ++ x)) as [[[m u] v] x1| |] eqn:E1; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs x2| |] eqn:E2; try discriminate. intros L.
  assert (Ez : z = x2).
  { revert H. destruct (uri_check _ _ _); [|discriminate]. destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|]. destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
    destruct (is_connect _); [intros H; injection H; auto|]. destruct (ix_te s); [intros H; injection H; auto|]. destruct (ix_clen s); intros H; injection H; auto. }
  subst z. destruct (reqline_own _ _ _ E1) as (c1 & _ & Ex & Y1). destruct (headers_own _ _ _ _ _ _ E2) as (c2 & _ & -> & Y2).
  assert (c = c1 ++ c2) as Ec.
  { rewrite app_assoc in Ex. assert (Lc : length c = length (c1 ++ c2)) by (rewrite L, Ex, length_app; lia).
    apply (f_equal (firstn (length c))) in Ex. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Ex. rewrite Lc, firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Ex. exact Ex. }
  rewrite Ec. unfold mark_bits. rewrite <- !app_assoc, !Y1, !Y2. reflexivity.
Qed.
Lemma cand_marks c x st fl len l hs : cand_head (c ++ x) (HrDone (length c) st fl len l hs) -> forall y, all_bits (c ++ y) = all_bits (c ++ x).
Proof. unfold cand_head. destruct (head_dec (c ++ x)) as [t k z| |] eqn:E; [|contradiction..]. intros (H & _). exact (mark_own _ _ _ _ _ E H). Qed.
Lemma all_cases x : all_bits x = 0%N \/ exists v s, all_bits x = bits_of v s.
Proof.
  unfold all_bits, conn_bits, mark_bits. destruct (hap_reqline x) as [[[m u] v] x1| |]; [|left; reflexivity..]. destruct (hap_headers _ _ _) as [s fs z| |]; [|left; reflexivity..]. right. exists v, s. reflexivity.
Qed.
Lemma low_all f0 x : In f0 [0; 1; 2]%N -> hflag F_CHNK (N.lor f0 (all_bits x)) = hflag F_CHNK f0 /\ hflag F_CLEN (N.lor f0 (all_bits x)) = hflag F_CLEN f0.
Proof.
  intros H. destruct (all_cases x) as [->|(v & s & ->)]; [rewrite N.lor_0_r; auto|]. unfold bits_of. cbn [In] in H.
  destruct H as [<-|[<-|[<-|[]]]]; destruct (ver11 v), (ix_clo s), (ix_te s), (ix_kal s), (ix_upg s), (ix_upghdr s); vm_compute; auto.
Qed.
Lemma cm_whole k : StagesOk (whole unit CM k).
Proof.
  destruct cand_ok as [A1 A2 A3 A4 A5]. constructor; cbn [whole st_head st_tlr CM is_parse is_tlr].
  - intros x n st fl len l hs (y & (_ & H) & _). exact (A1 _ _ _ _ _ _ _ H).
  - intros x n st fl len l hs (y & (E & H) & _). pose proof (low_all _ x (cand_low _ _ _ _ _ _ _ H)) as (L1 & L2). apply A2 in H. rewrite <- E in L1, L2.
    unfold head_next in *. rewrite L1, L2. exact H.
  - intros c x y st fl len l hs r (z & (E & H) & _) (z' & H' & _). destruct r as [k' p|k' p|n st' fl' len' l' hs'].
    + discriminate (A3 _ _ _ _ _ _ _ _ _ H H').
    + discriminate (A3 _ _ _ _ _ _ _ _ _ H H').
    + destruct H' as (E' & H'). pose proof (A3 _ _ _ _ _ _ _ _ _ H H') as X. injection X as -> -> X -> -> ->. rewrite E', E, X, (cand_marks _ _ _ _ _ _ _ H y). reflexivity.
  - exact A4.
  - exact A5.
Qed.
Lemma cm_ok : IncOk unit top CM.
Proof.
  constructor; cbn; auto.
  - intros k _. apply cm_whole.
  - intros k x n st fl len l hs y _ [_ ->]. auto.
  - intros s x s' y _ (_ & -> & ->). auto.
  - intros s x n st fl len l hs y _ [H ->]. exists tt. split; [exact I|]. auto.
Qed.
Lemma cm_quiet : QuietOk unit top CM top. Proof. constructor; cbn; auto; exact I. Qed.
Lemma cm_init : InitOk unit CM kf. Proof. constructor; try reflexivity. intros [] _. reflexivity. Qed.
Lemma cm_reads : HeadReads (whole0 unit CM).
Proof. intros c x st fl len l hs (y & (_ & H) & _). exact (cand_reads c x st _ len l hs H). Qed.
Lemma chnk_te x1 s fs : hap_headers false ix0 x1 = HDone s fs [] -> ix_te s = false -> ix_chnk s = false.
Proof.
  intros E2 T. destruct (hap_fields_back false _ _ ix0 [] s fs [] E2) as (fsH & out & _ & Hi & _).
  destruct (field_values s_transfer_encoding fsH) as [|v l] eqn:F; [exact (index_all_chnk _ _ _ _ Hi F)|]. pose proof (index_all_te false fsH ix0 s out Hi) as X. rewrite F, T in X. discriminate X.
Qed.
Theorem cm_marks : HeadMarks (whole0 unit CM).
Proof.
  intros c x st fl len l hs (y & (E & H) & _) Bc Nc. pose proof (cand_marks _ _ _ _ _ _ _ H []) as Eb. rewrite app_nil_r in Eb. rewrite <- Eb in E.
  destruct (cand_reads c x st _ len l hs H Bc) as (_ & Is). destruct (Is Nc) as (x1 & s & fs & addh & E1 & E2 & _ & _ & _ & _ & Bd). exists x1, s, fs. split; [exact E1|]. split; [exact E2|].
  rewrite (bits_are _ _ _ _ _ _ _ _ E1 E2) in E. pose proof (chnk_te _ _ _ E2) as Ch.
  assert (Kd : exists k, cand_kind k st (N.land fl 3) len) by (unfold cand_head in H; destruct (head_dec _) as [t k z| |]; [|contradiction..]; exists k; apply H). destruct Kd as (k & Kd).
  unfold MarksAre, body_is in *. rewrite E. unfold bits_of.
  destruct (ix_te s) eqn:Te; [destruct Bd as (-> & Ck & Es)|destruct (ix_clen s) as [n|]; [destruct Bd as (Es & _)|pose proof Bd as Es]; pose proof (Ch eq_refl) as Ck]; rewrite Ck; destruct k; destruct Kd as (K1 & -> & _); try congruence;
    destruct (ver11 (hl_v l)), (ix_clo s), (ix_kal s), (ix_upg s), (ix_upghdr s); vm_compute; auto 10.
Qed.

(** ** What HAProxy's parser is given is a part of what the client wrote *)
From IVLife Require Import NgxInit ConnSafe HapLife HapReuse LifeHS HapMany HapSafe HapFeed HapFeedSrc HccFeed HccEarly HccEarlyRun HapFwdObs HapInterim.
Local Abbreviation QF := (quiet_stages unit top CF).
Local Abbreviation QM := (quiet_stages unit top CM).
Local Abbreviation RunF := (DRun unit QF (no_undo unit)).
Section LIFT.
Variable cap : nat.
Lemma buf_done b tr w : RunF cap b tr (LOut, w) -> d_st unit w = MDone -> d_stat unit w = DGo \/ d_stat unit w = DBlk -> exists P, b ++ d_recvd unit tr = P ++ d_buf unit w.
Proof.
  intros R D G. destruct (done_blocks _ _ _ _ _ _ _ R D G) as (tr1 & w1 & R1 & <- & G1 & <- & _).
  destruct (demux_done unit top QF (no_undo unit) cap (quiet_ok unit top top CF cf_ok) ltac:(discriminate) _ _ _ _ R1 G1) as (k & h0 & b1 & s & m & more & c & wb & st & len & l & _ & Eh & P & _ & _ & _ & Eb & _).
  destruct (quiet_point unit top CF _ _ _ _ P) as (-> & _). cbn [offs skipn] in Eb. exists (c ++ wb). unfold octs, bytes in *. rewrite Eh, Eb, <- app_assoc. reflexivity.
Qed.
Lemma buf_in B s l : length B <= cap -> slog unit QF kf cap (begin unit QF false B) s l ->
  exists P b1 tr1, RunF cap b1 tr1 (f_at unit (s_f unit s)) /\ had unit B s = P ++ b1 ++ d_recvd unit tr1.
Proof.
  intros LB. induction 1 as [|s l s' l' _ (P & b1 & tr1 & R & E) S].
  { exists [], B, []. split; [exact (DRun0 unit QF (no_undo unit) cap B LB)|reflexivity]. }
  assert (Q : forall f q q' v y, s = Sst unit f q -> DStep unit QF (no_undo unit) cap (f_at unit f) v y -> exists P b1 tr1, RunF cap b1 tr1 (f_at unit (s_f unit (Sst unit (move unit f v y) q'))) /\ had unit B (Sst unit (move unit f v y) q') = P ++ b1 ++ d_recvd unit tr1).
  { intros f q q' v y -> D. exists P, b1, (tr1 ++ [v]). split; [exact (DRunS _ _ _ _ _ _ _ _ _ R D)|]. unfold had, later_got in *. cbn [s_f move f_kept f_tr] in *. unfold d_recvd in *. rewrite !flat_map_app, !app_assoc in *. rewrite E. reflexivity. }
  destruct S as [f q l v y D _|f p ic l a kp|f p ic l v y h h' z a ch _ D|f p ic l v y h h' z a _ D|f p ic l p'|f p ic l a st t rest why|f p ic l a why r|f q l m c d e c' w' _ _ _ Lo A N A' Lc];
    try (eapply Q; [reflexivity|exact D]); try (exists P, b1, tr1; exact (conj R E)).
  destruct (next_start unit CF kf cf_init cap c _ d e c' w' A N A') as (Dn & G & _ & _ & Ew). cbn [s_f] in *. unfold cur in *. destruct (f_at unit f) as [o w] eqn:Ea. cbn [fst snd] in *. subst o.
  destruct (buf_done _ _ _ R Dn G) as (P1 & E1). exists (P ++ P1), (d_buf unit w ++ d), (if e then [DEos unit] else []). split.
  - cbn [f_at]. rewrite Ew. pose proof (DRun0 unit QF (no_undo unit) cap _ Lc) as R0. destruct e; [|exact R0]. refine (DRunS _ _ _ _ _ [] _ _ _ R0 _). apply XEos. reflexivity.
  - replace (d_recvd unit (if e then [DEos unit] else [])) with (@nil Byte.byte) by (destruct e; reflexivity). rewrite app_nil_r. unfold had, later_got in *. cbn [s_f f_kept f_tr i_steps i_idle] in *. rewrite flat_map_app. cbn [flat_map i_steps i_idle d_recvd]. unfold octs, bytes in *. rewrite !app_nil_r.
    transitivity (((P ++ P1) ++ d_buf unit w) ++ d); [|rewrite <- app_assoc; reflexivity]. rewrite <- (app_assoc P), <- E1, <- E, <- !app_assoc. reflexivity.
Qed.

(** ** A step with [CF] is one with [CM], where the section has no mark *)
Definition no_marks (x : bytes) : Prop := mark_bits x = 0%N.
Lemma whole_run q ev q' : HapRun (whole unit QF tt) q ev q' -> (forall k, q_state q <> MHdr k) -> HapRun (whole unit QM tt) q ev q' /\ forall k, q_state q' <> MHdr k.
Proof.
  induction 1 as [q|q h q1 e q2 _ IH S]; intros N; [split; [constructor|exact N]|]. destruct (IH N) as (R & N1).
  pose proof (proj2 (proj2 (line_const _ _ _ _ N1 (HRunS _ _ _ _ _ _ (HRun0 _ _) S)))) as N2. split; [|exact N2]. refine (HRunS _ _ _ _ _ _ R _).
  destruct S; try (exfalso; eapply N1; eassumption); econstructor; eassumption.
Qed.
Lemma wait_same q : (forall k, q_state q <> MHdr k) -> HStage (whole unit QF tt) q (EvWait (q_state q)) q -> HStage (whole unit QM tt) q (EvWait (q_state q)) q.
Proof.
  intros N S. inversion S; first [match goal with H : MHdr _ = q_state q |- _ => destruct (N _ (eq_sym H)) end|first [apply SDataWait|eapply SSizeWait|eapply SCrlfWait|apply STlrWait]; first [eassumption|symmetry; assumption]].
Qed.
Lemma body_same w t r ev w' : inbody (d_st unit w) -> BodyCall unit QF cap w t r ev w' -> BodyCall unit QM cap w t r ev w'.
Proof.
  intros Ib (q' & (R & Rs) & A & B & D & X). assert (N : forall k, q_state (d_view unit w t) <> MHdr k) by (intros k Q; cbn [d_view q_state] in Q; unfold inbody in Ib; rewrite Q in Ib; destruct Ib as [Y|[Y|Y]]; discriminate Y).
  destruct (whole_run _ _ _ R N) as (R' & N'). exists q'. split; [exact (conj R' Rs)|]. split; [exact A|]. split; [exact B|]. split; [exact D|].
  destruct r as [u|s p|]; [|exact X|].
  - destruct X as (X1 & X2 & X3 & X4). split; [exact X1|]. split; [exact X2|]. split; [|exact X4]. destruct X3 as [[X3|X3]|X3]; [left; left; exact (wait_same q' N' X3)|left; right; exact X3|right; exact X3].
  - destruct X as (X1 & X2 & X3 & X4 & X5 & X6). repeat (split; [assumption|]). exact (wait_same q' N' X6).
Qed.
Lemma call_same sv x r : no_marks x -> is_call unit QF sv x r -> is_call unit QM sv x r.
Proof.
  intros M (H & X). split; [|exact X]. destruct r as [s y|k n|n st fl len l hs y]; [exact H|exact H|]. destruct H as ((E & H) & Y). split; [|exact Y]. split; [|exact H]. unfold all_bits. unfold no_marks in M. rewrite M, N.lor_0_r. exact E.
Qed.
Lemma dstep_same b1 tr1 x v y : RunF cap b1 tr1 x -> no_marks (b1 ++ d_recvd unit tr1) -> DStep unit QF (no_undo unit) cap x v y -> DStep unit QM (no_undo unit) cap x v y.
Proof.
  intros R M S. pose proof (loc_run _ _ _ _ _ _ _ R) as Lo.
  assert (C : forall t w k r, x = (LLoop t, w) -> d_st unit w = MHdr k -> is_call unit QF (d_sv unit k w) (skipn t (d_buf unit w)) r -> is_call unit QM (d_sv unit k w) (skipn t (d_buf unit w)) r).
  { intros t w k r -> D H. destruct (run_header unit top QF (no_undo unit) cap (quiet_ok unit top top CF cf_ok) ltac:(discriminate) _ _ _ _ _ R D (or_introl Lo)) as (O & m & P). cbn [offs] in O. subst t. cbn [skipn] in *.
    destruct (quiet_point unit top CF _ _ _ _ P) as (E & _). apply call_same; [|exact H]. rewrite E. exact M. }
  destruct S; try (econstructor; eassumption); try (econstructor; try eassumption; first [eapply C; [reflexivity|eassumption|eassumption]|eapply body_same; eassumption]).
Qed.
Lemma sstep_same B s l s' l' : length B <= cap -> slog unit QF kf cap (begin unit QF false B) s l -> (forall P x, had unit B s = P ++ x -> no_marks x) -> sstep unit QF kf cap s l s' l' -> sstep unit QM kf cap s l s' l'.
Proof.
  intros LB R M S. destruct (buf_in B s l LB R) as (P & b1 & tr1 & Rn & E). pose proof (M P (b1 ++ d_recvd unit tr1) E) as Mk.
  destruct S; try (econstructor; first [eassumption|eapply dstep_same; eassumption]).
Qed.
End LIFT.
