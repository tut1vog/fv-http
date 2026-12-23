(** * The body stages of a call inside the run of a request (IV119)

    [HapBody.BodyRun] is one call of a body function.  Here it is put after
    the run that led to it, so the theorems of [HapObs] apply to what the C
    code did ([call_extends]); and what the C contract asks of the request
    before the call is derived from that run ([run_ready], [run_fits]),
    but for one premise on the header stage, [HeadFit]: what it leaves fits
    the C fields, and it never leaves both H1_MF_CLEN and H1_MF_CHNK.
    [h1_parse_msg_data] tests H1_MF_CLEN first, so with both a chunked body
    would be read as a counted one.  The header parser refuses such a
    message or clears H1_MF_CLEN (h1.c:1377-1387); [MachObs.mach_fit] is
    this premise for the label machine of the C program. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapBody HapWit.
Import ListNotations.

Definition HeadFit (C : hstages) : Prop :=
  forall x n st fl len l hs, st_head C x (HrDone n st fl len l hs) ->
    (fl < 2 ^ 32)%N /\ (len < 2 ^ 64)%N /\ (hflag F_CHNK fl = true -> hflag F_CLEN fl = false).

(** What a request that is in its body meets, whatever its past. *)
Definition BReady (q : hapreq) : Prop :=
  BInv q /\
  ((hflag F_CLEN (q_flags q) = true /\ hflag F_CHNK (q_flags q) = false /\ q_state q = MData) \/
   (hflag F_CLEN (q_flags q) = false /\ hflag F_CHNK (q_flags q) = true /\ (q_state q = MSize \/ q_state q = MData \/ q_state q = MCrlf))).

Definition in_body (s : hmst) : Prop := s = MSize \/ s = MData \/ s = MCrlf.

Section Calls.
  Variable C : hstages.
  Hypothesis OK : StagesOk C.
  Hypothesis FIT : HeadFit C.

  Lemma stage_ready q e q' : HStage C q e q' -> (in_body (q_state q) -> BReady q) -> in_body (q_state q') -> BReady q'.
  Proof.
    intros St R B. unfold in_body in *.
    destruct St as [q d|q k k' p|q k k' p|q k n st fl len l hs E S H|q k E S P L K|q|q|q r n E S H P|q r n|q r n|q r E S H P|q r|q r|q n ts|q|q p];
      cbn [q_state q_flags q_curr q_eat q_fail] in B |- *; try (destruct B as [B|[B|B]]; discriminate B);
      try (specialize (R B); exact R).
    - pose proof (head_state C OK _ _ _ _ _ _ _ H) as Hn. pose proof (FIT _ _ _ _ _ _ _ H) as (_ & _ & Hx).
      destruct st; cbn in Hn; try contradiction; try (destruct B as [B|[B|B]]; discriminate B); unfold BReady, BInv; cbn.
      + destruct Hn as [F ->]. split; [reflexivity|]. right. auto.
      + destruct Hn as [F G]. split; [rewrite F; discriminate|]. left. auto.
    - assert (RQ : BReady q) by (apply R; auto). destruct RQ as (I & F). unfold BReady, BInv in *. cbn in *. rewrite S in *.
      destruct (N.eqb_spec (q_curr q - N.of_nat k) 0) as [Z|Z].
      + destruct F as [(F1 & F2 & _)|(F1 & F2 & _)]; rewrite F2 in *; [destruct B as [B|[B|B]]; discriminate B|]. split; [exact Z|right; auto].
      + split; [intros _; exact Z|]. destruct F as [(F1 & F2 & _)|(F1 & F2 & _)]; [left|right]; auto.
    - assert (RQ : BReady q) by (apply R; auto). destruct RQ as (I & F). unfold BReady, BInv in *. cbn in *. rewrite S in *.
      destruct F as [(_ & _ & F)|(F1 & F2 & _)]; [discriminate F|].
      destruct (N.eqb_spec n 0) as [Z|Z]; [destruct B as [B|[B|B]]; discriminate B|]. split; [intros _; exact Z|right; auto].
    - assert (RQ : BReady q) by (apply R; auto). destruct RQ as (I & F). unfold BReady, BInv in *. cbn in *. rewrite S in *.
      destruct F as [(_ & _ & F)|(F1 & F2 & _)]; [discriminate F|]. split; [exact I|right; auto].
  Qed.

  (** What the C contract asks of [q] holds after every run. *)
  Theorem run_ready b h q : HapRun C (hapreq0 b) h q -> in_body (q_state q) -> BReady q.
  Proof.
    intros R. remember (hapreq0 b) as q0 eqn:E. induction R as [q|q h q1 e q2 R IH St].
    - subst q. intros [B|[B|B]]; discriminate B.
    - exact (stage_ready _ _ _ St (IH E)).
  Qed.

  Lemma size_ret_bound x r n : SizeRet x r n -> (0 < r)%Z -> (n < 2 ^ 64)%N.
  Proof.
    intros R P. unfold SizeRet in R. destruct (size_line x) as [m z| |] eqn:E; [|lia|lia]. destruct R as [_ ->].
    unfold size_line in E. destruct x as [|c x']; [discriminate E|]. destruct (hc_hexv c); [|discriminate E].
    destruct (digs 0 (c :: x')) as [m' y| |] eqn:D; try discriminate E.
    pose proof (digs_bound _ 0%N m' y ltac:(reflexivity) D) as B.
    destruct (xscan (XTop false) y) as [[|d z']| |]; try discriminate E. destruct (oct_eqb d oLF); [|discriminate E]. injection E as -> _.
    eapply N.lt_trans; [exact B|reflexivity].
  Qed.

  Lemma stage_fits q e q' : HStage C q e q' -> (q_flags q < 2 ^ 32)%N /\ (q_curr q < 2 ^ 64)%N -> (q_flags q' < 2 ^ 32)%N /\ (q_curr q' < 2 ^ 64)%N.
  Proof.
    intros St (F & U). destruct St; cbn [q_flags q_curr q_eat q_fail]; try (split; assumption).
    - match goal with H : st_head C _ _ |- _ => destruct (FIT _ _ _ _ _ _ _ H) as (A & B & _); split; assumption end.
    - split; [exact F|]. eapply N.le_lt_trans; [apply N.le_sub_l|exact U].
    - split; [exact F|]. eapply size_ret_bound; eassumption.
  Qed.

  (** The numbers fit the C fields after every run. *)
  Theorem run_fits b h q : HapRun C (hapreq0 b) h q -> (q_flags q < 2 ^ 32)%N /\ (q_curr q < 2 ^ 64)%N.
  Proof.
    intros R. remember (hapreq0 b) as q0 eqn:E. induction R as [q|q h q1 e q2 R IH St].
    - subst q. split; reflexivity.
    - exact (stage_fits _ _ _ St (IH E)).
  Qed.

  (** A call after a run is a longer run: the account of the octets and the
      invariant of [HapObs] carry over. *)
  Theorem call_extends b h q ev q' : HapRun C (hapreq0 b) h q -> BodyRun C q ev q' ->
    HapRun C (hapreq0 b) (h ++ ev) q' /\ h_recvd (h ++ ev) = h_recvd h /\ h_used (h ++ ev) = h_used h ++ b_used ev /\
    b ++ h_recvd h = h_used h ++ b_used ev ++ q_buf q' /\ RqInv C q' (h_used h ++ b_used ev).
  Proof.
    intros R (B & V & _). pose proof (hrun_app _ _ _ _ _ _ R B) as T.
    assert (Er : h_recvd (h ++ ev) = h_recvd h) by (unfold h_recvd; rewrite flat_map_app, V, app_nil_r; reflexivity).
    assert (Eu : h_used (h ++ ev) = h_used h ++ b_used ev) by (unfold h_used, b_used; apply flat_map_app).
    split; [exact T|]. split; [exact Er|]. split; [exact Eu|]. split.
    - pose proof (hrun_account C b _ _ T) as A. rewrite Er, Eu, <- app_assoc in A. exact A.
    - rewrite <- Eu. exact (hap_run_inv C OK b _ _ T).
  Qed.

  (** The chunked body in several calls: what the calls handed on is the
      payload of the request, in order. *)
  Theorem call_payload b h q ev q' : HapRun C (hapreq0 b) h q -> BodyRun C q ev q' -> q_data q' = q_data q ++ b_pay ev.
  Proof. intros _ (_ & _ & _ & _ & D & _). exact D. Qed.
End Calls.

(** ** The premises hold together *)
Theorem toy_fit : HeadFit toy_stages.
Proof.
  intros x n st fl len l hs H. cbn [st_head toy_stages] in H. unfold toy_head in H.
  toy_cases H; injection H as _ _ -> -> _ _; repeat split; try reflexivity; try discriminate.
  match goal with |- (N.of_nat (oct_nat ?b) < _)%N => pose proof (Byte.to_nat_bounded b) as B; change (oct_nat b) with (Byte.to_nat b) end. apply N.lt_trans with 256%N; [lia|reflexivity].
Qed.

(** One call that ends the size line, reads the data, the CRLF, and stops in
    the next size line: five events, from a state a run reaches. *)
Definition w_q (st : hmst) (curr body : N) (buf d : octs) : hapreq :=
  HReq st F_CHNK curr body 2 None buf (Some (HLine [x43] [x0a] [])) [] d [].

Lemma wit_before : HapRun toy_stages (hapreq0 (w_c1 ++ w_c2 ++ [x63; x0d; x0a; x30])) [EvHead [x43; x0a] (HLine [x43] [x0a] []) []]
  (w_q MSize 0 0 [x33; x0d; x0a; x61; x62; x63; x0d; x0a; x30] []).
Proof.
  eapply hrun_step; [|apply HRun0].
  exact (SHead toy_stages (hapreq0 (w_c1 ++ w_c2 ++ [x63; x0d; x0a; x30])) 0 2 MSize F_CHNK 0 (HLine [x43] [x0a] []) [] eq_refl eq_refl eq_refl).
Qed.

Theorem wit_call : exists ev q', BodyRun toy_stages (w_q MSize 0 0 [x33; x0d; x0a; x61; x62; x63; x0d; x0a; x30] []) ev q' /\
  length ev = 3 /\ length (b_used ev) = 8 /\ b_pay ev = [x61; x62; x63] /\ q_state q' = MSize /\ q_buf q' = [x30] /\ BWait toy_stages q'.
Proof.
  set (q := w_q MSize 0 0 [x33; x0d; x0a; x61; x62; x63; x0d; x0a; x30] []).
  pose proof (br_size toy_stages q 3 3 eq_refl eq_refl (conj eq_refl eq_refl) eq_refl) as R1.
  match type of R1 with BodyRun _ _ _ ?q1 =>
    pose proof (br_data toy_stages q1 3 eq_refl eq_refl ltac:(lia) ltac:(apply Nat.leb_le; reflexivity) ltac:(apply N.leb_le; reflexivity)) as R2 end.
  match type of R2 with BodyRun _ _ _ ?q2 =>
    pose proof (br_crlf toy_stages q2 2 eq_refl eq_refl eq_refl eq_refl eq_refl) as R3 end.
  pose proof (br_app _ _ _ _ _ _ (br_app _ _ _ _ _ _ R1 R2) R3) as R.
  eexists. eexists. split; [exact R|]. repeat (split; [reflexivity|]).
  match goal with |- BWait _ ?z => exact (SSizeWait toy_stages z 0 0 eq_refl eq_refl eq_refl eq_refl) end.
Qed.

(** A call that stops because the stream's buffer is full changes nothing
    in the request and is not a wait: the model has no event for it. *)
Theorem full_no_wait C q : BFull q -> ~ BWait C q.
Proof. intros (S & _ & B) W. unfold BWait in W. rewrite S in W. inversion W; subst; congruence. Qed.
