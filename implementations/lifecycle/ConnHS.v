(** * IV207, IV209: two requests on one connection, against HF, HS and SD-II

    A client writes [ser q1], then [ser q2], then anything; the
    implementation accepts twice, the second time from the state that
    [NgxReuse.Reuse] ([HapReuse.HReuse]) gives.  Then each time it holds that
    request's method, target, version, content and kept fields, it stops
    where that request ends, and in HS there are two commits, each of one
    of the client's writes ([ngx_two], [hap_two]).  A write is a logical
    one, a request each: the division [ws] is given by the environment and
    says nothing of the sends below it (IV-F63).

    [ProcOrigin] now has to tell two commits apart ([two_sources]), which
    with one commit it did not (IV-F58).  As before, a commit is "the
    request was read to its end" and not "an application processed it".

    [reuse_silent]: the reuse of nginx's connection is no step of HS;
    between the two states nothing is written, read or abandoned.  That is
    [Reuse] and the map, and not a theorem about nginx.  HS lets a receiver
    commit again without having answered, and no answer is claimed here.

    nginx: every step of the second request is some steps of HS
    ([LifeHS.ngx_star_at]).  HAProxy: one execution of HS leads from the
    first completed state to the second ([LifeHS.hap_star_at]).
    [hap_two_next] (IV298) has the path in HAProxy's code in place of
    [HReuse]; any number of requests: [HapMany].

    [ngx_two_text], [ngx_two_in_text] (IV389): the same for any two texts
    that the strict grammar reads as the two requests
    ([HFOctets.ReqOctets]); [ngx_two] and [ngx_two_in] are the instances for
    [ser q1], [ser q2].

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser SDCorrespondence INVCore HSExec HSRel HSKeep HSObs.
From FvHttp Require SFOrigin SFDiscard.
From FvHttp Require Import HFOctets.
From HapFV Require HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From FvHapBridge Require Import HeadSpec HapNext.
From IVHF Require NgxHF HapHF.
From IVLife Require NgxLife HapLife HapReuse NgxInit NgxHand NgxBody NgxExit.
From IVLife Require Import ConnSafe LifeHS NgxReuse NgxEntry.
Import ListNotations.

(** ** Commits that are the client's writes, one each *)
Lemma filter_one i a n : filter (fun j => j =? i) (seq a n) = if (a <=? i) && (i <? a + n) then [i] else [].
Proof.
  revert a. induction n as [|n IH]; intros a.
  - rewrite Nat.add_0_r. destruct (Nat.leb_spec a i) as [L|L]; [|reflexivity]. destruct (Nat.ltb_spec i a) as [L'|L']; [lia|reflexivity].
  - cbn [seq filter]. rewrite IH, Nat.add_succ_comm. destruct (Nat.eqb_spec a i) as [->|N].
    + destruct (Nat.leb_spec (S i) i) as [L|_]; [lia|]. rewrite Nat.leb_refl. destruct (Nat.ltb_spec i (i + S n)) as [_|L]; [reflexivity|lia].
    + destruct (Nat.leb_spec (S a) i) as [L|L], (Nat.leb_spec a i) as [L'|L']; try reflexivity; lia.
Qed.

Lemma xlen_mono ws i j : i <= j -> xlen i ws <= xlen j ws.
Proof.
  intros L. unfold xlen. replace (firstn i ws) with (firstn i (firstn j ws)) by (rewrite firstn_firstn; f_equal; lia).
  rewrite <- (firstn_skipn i (firstn j ws)) at 2. unfold xs. rewrite flat_map_app, length_app. lia.
Qed.

Lemma own_source ws i : i < length ws -> xlen i ws < xlen (S i) ws -> ND.ssrc (xc ws) (xlen i ws) (xlen (S i) ws) = [i].
Proof.
  intros L P. unfold ND.ssrc. rewrite (filter_ext_in _ (fun j => j =? i)).
  - rewrite filter_one, xc_length. destruct (Nat.ltb_spec i (0 + length ws)) as [_|Q]; [reflexivity|cbn in Q; lia].
  - intros j Hj. apply in_seq in Hj. rewrite xc_length in Hj. rewrite xc_prev, xc_nth by lia. unfold SFOrigin.ovl.
    destruct (Nat.eqb_spec j i) as [->|N]; [apply Nat.ltb_lt; lia|]. apply Nat.ltb_ge.
    destruct (Nat.lt_ge_cases j i) as [Q|Q]; [pose proof (xlen_mono ws (S j) i Q); lia|pose proof (xlen_mono ws (S i) j ltac:(lia)); lia].
Qed.

Theorem own_writes ws o k : k <= length ws -> (forall i, i < k -> xlen i ws < xlen (S i) ws) ->
  ND.ospans o = map (fun j => (xlen j ws, xlen (S j) ws)) (seq 0 k) -> ND.ProcOrigin ws o.
Proof.
  intros L P E. unfold ND.ProcOrigin. rewrite E.
  assert (Nt : forall j, j < k -> nth j (map (fun j => (xlen j ws, xlen (S j) ws)) (seq 0 k)) (0, 0) = (xlen j ws, xlen (S j) ws)).
  { intros j Lj. rewrite (nth_indep _ (0, 0) ((fun j => (xlen j ws, xlen (S j) ws)) 0)) by (rewrite length_map, length_seq; exact Lj). rewrite (map_nth (fun j => (xlen j ws, xlen (S j) ws))), seq_nth by exact Lj. reflexivity. }
  split; rewrite length_map, length_seq.
  - intros j Lj. exists j. rewrite Nt by exact Lj. apply own_source; [lia|exact (P j Lj)].
  - intros j k' i Lj Lk. rewrite !Nt by assumption. cbn [fst snd]. rewrite !own_source by (try lia; auto). congruence.
Qed.

(** The two commits of [two_state]: different writes. *)
Definition two_state (l1 n l2 : nat) : ost := committed_at l1 [l1] [0] n l2.
Lemma two_sources w1 w2 later n : 0 < length w1 -> 0 < length w2 -> let ws := w1 :: w2 :: later in let h := two_state (length w1) n (length w2) in
  ND.ospans h = [(0, length w1); (length w1, length w1 + length w2)] /\ ND.ProcOrigin ws h /\
  ND.ssrc (xc ws) 0 (length w1) = [0] /\ ND.ssrc (xc ws) (length w1) (length w1 + length w2) = [1].
Proof.
  intros P1 P2 ws h.
  assert (X0 : xlen 0 ws = 0) by reflexivity.
  assert (X1 : xlen 1 ws = length w1) by (unfold xlen, ws; cbn [firstn]; rewrite xs_cons, length_app; change (length (xs [])) with 0; lia).
  assert (X2 : xlen 2 ws = length w1 + length w2) by (unfold xlen, ws; cbn [firstn]; rewrite !xs_cons, !length_app; change (length (xs [])) with 0; lia).
  assert (E : ND.ospans h = [(0, length w1); (length w1, length w1 + length w2)]) by reflexivity.
  split; [exact E|]. split; [|split].
  - apply (own_writes ws h 2); [cbn; lia| |rewrite E; cbn [seq map]; rewrite X0, X1, X2; reflexivity].
    intros i Li. destruct i as [|[|i]]; [rewrite X0, X1; exact P1|rewrite X1, X2; lia|lia].
  - rewrite <- X1. exact (own_source ws 0 ltac:(cbn; lia) ltac:(rewrite X0, X1; exact P1)).
  - rewrite <- X2, <- X1. exact (own_source ws 1 ltac:(cbn; lia) ltac:(rewrite X1, X2; lia)).
Qed.

(** ** nginx *)
Section Ngx.
  Local Open Scope Z_scope.
  (** What a reuse is in HS: nothing. *)
  Theorem reuse_silent b es ss s s' W pos out : c_ph s = PEnd (EAcc W pos out) -> 0 <= pos <= PL.blen W -> Reuse s s' ->
    ngx_hs_at b es ss s = ngx_hs_at (b + Z.to_nat pos) (es ++ [(b + Z.to_nat pos)%nat]) (ss ++ [b]) s'.
  Proof.
    intros E B (W' & pos' & out' & q0 & E' & _ & _ & ->). rewrite E in E'. injection E' as <- <- <-.
    unfold ngx_hs_at. rewrite E. unfold committed_at, reading_at. cbn [start c_ph got c_tr headed existsb andb CL.c_w].
    rewrite length_skipn, length_app. cbn [length]. unfold PL.blen in B. rewrite Nat.add_0_r.
    replace (b + Z.to_nat pos + (length W - Z.to_nat pos))%nat with (b + length W)%nat by lia. reflexivity.
  Qed.

  Theorem ngx_two_text on V Call Disp PCall KR strictd u1 u2 q1 q2 c1 c2 later s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ReqOctets strict u1 q1 c1 -> ReqOctets strict u2 q2 c2 ->
    let ws := u1 :: u2 :: later in NgxHF.Short (xs ws) ->
    Two Q.conf_default V Call Disp PCall KR (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    let h := ngx_hs_at (length u1) [length u1] [0%nat] s2 in
    Z.to_nat p1 = length u1 /\ Z.to_nat p2 = length u2 /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (u2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (enc (xs (u2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
    ND.ospans h = [(0, length u1); (length u1, length u1 + length u2)]%nat /\ ND.ProcOrigin ws h.
  Proof.
    intros CS O1 O2 ws Sh T E1 E2 h. destruct (two_runs _ _ _ _ _ _ _ _ _ _ _ _ T E1) as (R1 & R2 & B1 & _).
    destruct (ngx_first_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O1 Sh R1 E1) as (L1 & (z1 & Ez1) & Ad1 & Co1).
    assert (Er : skipn (Z.to_nat p1) (enc (xs ws)) = enc (xs (u2 :: later))).
    { rewrite L1. unfold ReqLineStep.zs. rewrite skipn_map. f_equal. unfold ws. rewrite xs_cons, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite Er in R2. assert (Sh2 : NgxHF.Short (xs (u2 :: later))) by (unfold NgxHF.Short in *; unfold ws in Sh; rewrite xs_cons, length_app in Sh; lia).
    destruct (ngx_first_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O2 Sh2 R2 E2) as (L2 & (z2 & Ez2) & Ad2 & Co2).
    assert (P2 : (0 < length u2)%nat) by (destruct (NgxLife.accept_parts _ _ _ _ _ _ _ _ _ _ _ R2 E2) as (_ & _ & _ & _ & _ & _ & _ & Pp & _); lia).
    split; [exact L1|]. split; [exact L2|]. split; [exact Co1|]. split; [exact Co2|].
    split; [exact (ngx_reach _ _ _ _ _ _ strictd ws RelRfc _ s1 R1 ltac:(exists z1; rewrite E1; exact Ez1) Ad1)|].
    split.
    - destruct T as (w1 & q0 & s' & F & St1 & Re & St2 & _).
      rewrite (reuse_silent 0 [] [] s1 s' W1 p1 o1 E1 ltac:(lia) Re : ngx_hs s1 = _), L1. cbn [app Nat.add].
      apply (ngx_star_at Q.conf_default V Call Disp PCall KR strictd ws RelRfc); [unfold ws; rewrite xs_cons, length_app; lia|exact St2| |exists z2; rewrite E2; unfold ws; rewrite xs_cons, skipn_app, skipn_all, Nat.sub_diag; exact Ez2|exact Ad2].
      destruct Re as (? & ? & ? & q' & _ & _ & F' & ->). exact (at_start _ _ _ _ _ _ _ q' F').
    - unfold h, ngx_hs_at. rewrite E2, L2. destruct (two_sources u1 u2 later (length W2) ltac:(lia) P2) as (S1 & S2 & _). exact (conj S1 S2).
  Qed.
  Theorem ngx_two on V Call Disp PCall KR strictd q1 q2 later s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q1 = true -> ser_ok q2 = true ->
    let ws := ser q1 :: ser q2 :: later in NgxHF.Short (xs ws) ->
    Two Q.conf_default V Call Disp PCall KR (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] s2 in
    Z.to_nat p1 = length (ser q1) /\ Z.to_nat p2 = length (ser q2) /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (enc (xs (ser q2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
    ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h.
  Proof. intros CS O1 O2. exact (ngx_two_text on V Call Disp PCall KR strictd (ser q1) (ser q2) q1 q2 _ _ later s1 s2 W1 p1 o1 W2 p2 o2 CS (ser_octets q1 O1) (ser_octets q2 O2)). Qed.

  (** IV219: the same with the second request begun inside the buffer,
      behind any octets [K] ([NgxEntry.ReuseIn]).  [s2] is the program's
      state; [s2'] is it without [K], and HS sees that one.  [r2] is what
      the program's own state shows. *)
  Theorem ngx_two_in_text on V Call Disp PCall KR strictd u1 u2 q1 q2 c1 c2 later K s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ReqOctets strict u1 q1 c1 -> ReqOctets strict u2 q2 c2 ->
    let ws := u1 :: u2 :: later in NgxHF.Short (xs ws) ->
    TwoIn Q.conf_default V Call Disp PCall KR K (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    Z.to_nat p1 = length u1 /\ Z.to_nat p2 = (length K + length u2)%nat /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (u2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (K ++ enc (xs (u2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    exists s2', srel K s2 s2' /\ let h := ngx_hs_at (length u1) [length u1] [0%nat] s2' in
      OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
      ND.ospans h = [(0, length u1); (length u1, length u1 + length u2)]%nat /\ ND.ProcOrigin ws h.
  Proof.
    intros CS O1 O2 ws Sh T0 E1 E2. destruct (two_in _ _ _ _ _ _ _ _ _ _ _ _ _ T0 E2) as (s2' & T & R).
    pose proof (sr_ph _ _ _ R) as P. rewrite E2 in P. destruct (c_ph s2') as [| | | | | | |e] eqn:E2'; try contradiction P. cbn [prel] in P.
    destruct e as [| | | | | | |W2' p2' o2'|]; try discriminate P. injection P as EW Ep Eo. subst o2'.
    destruct (ngx_two_text _ _ _ _ _ _ strictd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O1 O2 Sh T E1 E2') as (L1 & L2 & A1 & (r2 & A2 & Co2) & X1 & X2 & X3 & X4).
    destruct (two_runs _ _ _ _ _ _ _ _ _ _ _ _ T E1) as (_ & R2 & _).
    assert (Er : skipn (Z.to_nat p1) (enc (xs ws)) = enc (xs (u2 :: later))).
    { rewrite L1. unfold ReqLineStep.zs. rewrite skipn_map. f_equal. unfold ws. rewrite xs_cons, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite Er in R2. destruct (NgxLife.accept_parts _ _ _ _ _ _ _ _ _ _ _ R2 E2') as (_ & _ & _ & _ & _ & _ & _ & Pp & _).
    split; [exact L1|]. split; [subst p2; unfold PL.blen; lia|]. split; [exact A1|]. split; [|exists s2'; auto].
    exists r2. split; [|exact Co2]. refine (shows_same K _ _ _ _ _ _ _ _ _ _ R2 R _ A2).
    apply Forall_forall. intros x I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence.
  Qed.
  Theorem ngx_two_in on V Call Disp PCall KR strictd q1 q2 later K s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q1 = true -> ser_ok q2 = true ->
    let ws := ser q1 :: ser q2 :: later in NgxHF.Short (xs ws) ->
    TwoIn Q.conf_default V Call Disp PCall KR K (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    Z.to_nat p1 = length (ser q1) /\ Z.to_nat p2 = (length K + length (ser q2))%nat /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (K ++ enc (xs (ser q2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    exists s2', srel K s2 s2' /\ let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] s2' in
      OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
      ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h.
  Proof. intros CS O1 O2. exact (ngx_two_in_text on V Call Disp PCall KR strictd (ser q1) (ser q2) q1 q2 _ _ later K s1 s2 W1 p1 o1 W2 p2 o2 CS (ser_octets q1 O1) (ser_octets q2 O2)). Qed.

  (** IV229: the same, with the fields of both requests as
      [ngx_http_create_request] returns them: [IR] is that function's
      relation, [IRm] its contract ([NgxInit]). *)
  Theorem ngx_two_init (IR : NgxInit.SI.req_init -> Prop) (IRm : forall i, IR i -> i = NgxInit.SI.new_request) on V Call Disp PCall KR strictd q1 q2 later K s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q1 = true -> ser_ok q2 = true ->
    let ws := ser q1 :: ser q2 :: later in NgxHF.Short (xs ws) ->
    NgxInit.TwoInit IR Q.conf_default V Call Disp PCall KR K (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    Z.to_nat p1 = length (ser q1) /\ Z.to_nat p2 = (length K + length (ser q2))%nat /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (K ++ enc (xs (ser q2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    exists s2', srel K s2 s2' /\ let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] s2' in
      OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
      ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h.
  Proof. intros CS O1 O2 ws Sh T0 E1 E2. exact (ngx_two_in _ _ _ _ _ _ strictd _ _ _ K _ _ _ _ _ _ _ _ CS O1 O2 Sh (NgxInit.two_init IR IRm _ _ _ _ _ _ _ _ _ _ T0) E1 E2). Qed.

  (** IV239: the same, with the step between the two requests as
      [ngx_http_set_keepalive] makes it: [HR] is that function's relation,
      [HRm] its contract ([NgxHand]). *)
  Theorem ngx_two_hand (IR : NgxInit.SI.req_init -> Prop) (IRm : forall i, IR i -> i = NgxInit.SI.new_request)
      (HR : NgxHand.SH.handoff -> Prop) (HRm : forall h, HR h -> NgxHand.SH.handed h) on V Call Disp PCall KR strictd q1 q2 later K s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q1 = true -> ser_ok q2 = true ->
    let ws := ser q1 :: ser q2 :: later in NgxHF.Short (xs ws) ->
    NgxHand.TwoHand IR HR Q.conf_default V Call Disp PCall KR K (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    Z.to_nat p1 = length (ser q1) /\ Z.to_nat p2 = (length K + length (ser q2))%nat /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (K ++ enc (xs (ser q2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    exists s2', srel K s2 s2' /\ let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] s2' in
      OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
      ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h.
  Proof. intros CS O1 O2 ws Sh T0 E1 E2. exact (ngx_two_in _ _ _ _ _ _ strictd _ _ _ K _ _ _ _ _ _ _ _ CS O1 O2 Sh (NgxHand.two_hand IR IRm HR HRm _ _ _ _ _ _ _ _ _ _ T0) E1 E2). Qed.

  (** IV249: the same, with the first request followed from its empty line
      on: [NgxHand.Left] is no premise here.  [BR], [CR] are the relations of
      the calls that end a body, [BRm], [CRm] their contracts ([NgxBody]). *)
  Theorem ngx_two_body (IR : NgxInit.SI.req_init -> Prop) (IRm : forall i, IR i -> i = NgxInit.SI.new_request)
      (BR : NgxBody.SE.kept -> Prop) (BRm : forall x, BR x -> NgxBody.SE.kept_ok x) (CR : NgxBody.SE.copied -> Prop) (CRm : forall x, CR x -> NgxBody.SE.copied_ok x) on V Call Disp PCall KR strictd q1 q2 later K s1 s2 W1 p1 o1 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q1 = true -> ser_ok q2 = true ->
    let ws := ser q1 :: ser q2 :: later in NgxHF.Short (xs ws) ->
    NgxBody.TwoBody IR BR CR Q.conf_default V Call Disp PCall KR K (enc (xs ws)) s1 s2 -> c_ph s1 = PEnd (EAcc W1 p1 o1) -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    Z.to_nat p1 = length (ser q1) /\ Z.to_nat p2 = (length K + length (ser q2))%nat /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (K ++ enc (xs (ser q2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    exists s2', srel K s2 s2' /\ let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] s2' in
      OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
      ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h.
  Proof. intros CS O1 O2 ws Sh T0 E1 E2. exact (ngx_two_hand IR IRm NgxHand.SH.handed (fun _ H => H) _ _ _ _ _ _ strictd _ _ _ K _ _ _ _ _ _ _ _ CS O1 O2 Sh (NgxBody.two_body IR IRm BR BRm CR CRm _ _ _ _ _ _ _ _ _ _ T0) E1 E2). Qed.

  (** IV258: the same, with the end of the first request read off the C
      record of the buffer: [NgxExit.ExitAt] says where the header ends and
      that memory and model agree behind it.  There is then a
      run that ends it without another read; where its body ends and what
      follows are conclusions. *)
  Theorem ngx_two_exit (IR : NgxInit.SI.req_init -> Prop) (IRm : forall i, IR i -> i = NgxInit.SI.new_request)
      (BR : NgxBody.SE.kept -> Prop) (BRm : forall x, BR x -> NgxBody.SE.kept_ok x) (BRi : forall x, BR x -> NgxBody.SE.kept_in x)
      on V Call Disp PCall KR strictd q1 q2 later x s0 s2 W2 p2 o2 :
    Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q1 = true -> ser_ok q2 = true ->
    let ws := ser q1 :: ser q2 :: later in NgxHF.Short (xs ws) ->
    NgxExit.TwoExit Q.conf_default V Call Disp PCall KR BR IR x (enc (xs ws)) s0 s2 -> c_ph s2 = PEnd (EAcc W2 p2 o2) ->
    let K := firstn (NgxHand.SH.hd_used (NgxBody.SE.kp_hand x)) (NgxHand.SH.hd_before (NgxBody.SE.kp_hand x)) in
    exists s1 W1 p1 o1, CStar Q.conf_default V Call Disp PCall KR s0 s1 /\ c_ph s1 = PEnd (EAcc W1 p1 o1) /\
    Z.to_nat p1 = length (ser q1) /\ Z.to_nat p2 = (length K + length (ser q2))%nat /\
    (exists r1, Agrees (enc (xs ws)) s1 (RsAcc r1 o1 (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r1 o1)) /\
    (exists r2, Agrees (K ++ enc (xs (ser q2 :: later))) s2 (RsAcc r2 o2 (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 o2)) /\
    exists s2', srel K s2 s2' /\ let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] s2' in
      OReach strictd ws RelRfc (ngx_hs s1) /\ ND.OStar strictd ws RelRfc (ngx_hs s1) h /\
      ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h.
  Proof.
    intros CS O1 O2 ws Sh T0 E2 K.
    destruct (NgxExit.two_exit _ _ _ _ _ _ BR BRm BRi IR (fun _ => False) x _ s0 s2 T0) as (s1 & Sb & T1).
    assert (E1 : exists W1 p1 o1, c_ph s1 = PEnd (EAcc W1 p1 o1)).
    { destruct T1 as (w1 & i1 & qq & s & s' & W1 & p1 & o1 & z1 & z2 & _ & _ & _ & E1 & _). exists W1, p1, o1. exact E1. }
    destruct E1 as (W1 & p1 & o1 & E1). exists s1, W1, p1, o1. split; [exact Sb|]. split; [exact E1|].
    exact (ngx_two_body IR IRm BR BRm (fun _ => False) (fun _ (H : False) => match H with end) _ _ _ _ _ _ strictd _ _ _ K _ _ _ _ _ _ _ _ CS O1 O2 Sh T1 E1 E2).
  Qed.
End Ngx.

(** ** HAProxy *)
Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal HapReuse.

(** Both runs rewrote and undid nothing; each received its request whole.
    [HReuse]: [w1] is complete and its call has returned, and the second
    run starts on the octets of its buffer.  [cap], [cap2]: HAProxy's room
    in the buffer is smaller before the first request. *)
Theorem hap_two K Kok Kq C cap cap2 strictd q1 q2 later y1 y2 b tr1 w1 x' tr2 o2 w2 :
  IncOk K Kok C -> QuietOk K Kok C Kq -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> (Z.of_nat cap2 <= 2147483647)%Z ->
  ser_ok q1 = true -> ser_ok q2 = true -> req_method q1 <> m_connect -> req_method q2 <> m_connect ->
  field_values s_transfer_encoding (req_fields q1) = [] -> field_values s_transfer_encoding (req_fields q2) = [] ->
  let ws := ser q1 :: ser q2 :: later in
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap b tr1 (LOut, w1) -> HReuse K (quiet_stages K Kq C) (LOut, w1) x' ->
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap2 (d_buf K w1) tr2 (o2, w2) -> d_stat K w2 = DBlk ->
  b ++ d_recvd K tr1 = ser q1 ++ y1 -> d_buf K w1 ++ d_recvd K tr2 = ser q2 ++ y2 ->
  (exists z, xs ws = b ++ d_recvd K tr1 ++ d_recvd K tr2 ++ z) ->
  let h1 := hap_hs K (length (b ++ d_recvd K tr1)) (LOut, w1) in
  let h2 := hap_hs_at K (length (ser q1)) [length (ser q1)] [0] (length (d_buf K w1 ++ d_recvd K tr2)) (o2, w2) in
  d_buf K w1 = y1 /\ left K (o2, w2) = y2 /\
  (exists l, d_line K w1 = Some l /\ HapHF.HapCorresponds q1 (HapHF.hap_request (HReqd l (d_hdrs K w1) (d_flags K w1) (d_data K w1) (d_tlrs K w1)))) /\
  (exists l, d_line K w2 = Some l /\ HapHF.HapCorresponds q2 (HapHF.hap_request (HReqd l (d_hdrs K w2) (d_flags K w2) (d_data K w2) (d_tlrs K w2)))) /\
  OReach strictd ws RelRfc h1 /\ ND.OStar strictd ws RelRfc h1 h2 /\
  ND.ospans h2 = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))] /\ ND.ProcOrigin ws h2.
Proof.
  intros OK QOK HR Hc1 Hc2 O1 O2 Nc1 Nc2 N1 N2 ws R1 (w & Ew & G1 & _ & _) R2 G2 E1 E2 (z & Ez) h1 h2. injection Ew as <-.
  destruct (hap_first _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc1 O1 Nc1 N1 R1 G1 E1) as (L1 & P1 & Ad1 & Co1).
  destruct (hap_first _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc2 O2 Nc2 N2 R2 G2 E2) as (L2 & P2 & Ad2 & Co2).
  assert (B1 : d_buf K w1 = y1) by exact L1.
  assert (Sk : skipn (length (ser q1)) (xs ws) = (d_buf K w1 ++ d_recvd K tr2) ++ z).
  { rewrite Ez, app_assoc, E1, <- !app_assoc, skipn_app, skipn_all, Nat.sub_diag, B1. reflexivity. }
  split; [exact B1|]. split; [exact L2|]. split; [exact Co1|]. split; [exact Co2|]. split; [|split].
  - apply (hap_reach K Kok (quiet_stages K Kq C) (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) strictd ws RelRfc b tr1 LOut w1 R1 (or_intror G1)); [|exact (fun _ => Ad1)].
    exists (d_recvd K tr2 ++ z). rewrite Ez, <- !app_assoc. reflexivity.
  - assert (Eh : h1 = reading_at (length (ser q1)) [length (ser q1)] [0] (length (d_buf K w1)) 0).
    { unfold h1, hap_hs, hap_hs_at. cbn [snd]. rewrite G1, L1, E1, length_app, B1. replace (length (ser q1) + length y1 - length y1) with (length (ser q1)) by lia. reflexivity. }
    rewrite Eh. apply (hap_star_at K Kok (quiet_stages K Kq C) (no_undo K) cap2 (quiet_ok K Kok Kq C OK) ltac:(discriminate) strictd ws RelRfc); [unfold ws; rewrite xs_cons, length_app; lia|exact R2|right; exact G2|exists z; exact Sk|exact (fun _ => Ad2)].
  - unfold h2, hap_hs_at. cbn [snd]. rewrite G2, L2, E2, length_app. replace (length (ser q2) + length y2 - length y2) with (length (ser q2)) by lia.
    destruct (two_sources (ser q1) (ser q2) later (length (ser q2) + length y2) P1 P2) as (S1 & S2 & _). exact (conj S1 S2).
Qed.

(** IV-F62: what the second run had in its buffer need not be assumed to be
    [ser q2].  It follows from three things: the octets of the connection
    are the client's, in order ([ws]); the first run left what it did not
    use ([hap_first]) and [HReuse] hands it on; and each run received its
    request whole, which is now only a bound on lengths. *)
Theorem hap_two_stream K Kok Kq C cap cap2 strictd q1 q2 later b tr1 w1 x' tr2 o2 w2 :
  IncOk K Kok C -> QuietOk K Kok C Kq -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> (Z.of_nat cap2 <= 2147483647)%Z ->
  ser_ok q1 = true -> ser_ok q2 = true -> req_method q1 <> m_connect -> req_method q2 <> m_connect ->
  field_values s_transfer_encoding (req_fields q1) = [] -> field_values s_transfer_encoding (req_fields q2) = [] ->
  let ws := ser q1 :: ser q2 :: later in
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap b tr1 (LOut, w1) -> HReuse K (quiet_stages K Kq C) (LOut, w1) x' ->
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap2 (d_buf K w1) tr2 (o2, w2) -> d_stat K w2 = DBlk ->
  (exists z, xs ws = b ++ d_recvd K tr1 ++ d_recvd K tr2 ++ z) ->
  length (ser q1) <= length (b ++ d_recvd K tr1) -> length (ser q2) <= length (d_buf K w1 ++ d_recvd K tr2) ->
  exists y1 y2, b ++ d_recvd K tr1 = ser q1 ++ y1 /\ d_buf K w1 = y1 /\ d_buf K w1 ++ d_recvd K tr2 = ser q2 ++ y2 /\ left K (o2, w2) = y2 /\
  (exists l, d_line K w1 = Some l /\ HapHF.HapCorresponds q1 (HapHF.hap_request (HReqd l (d_hdrs K w1) (d_flags K w1) (d_data K w1) (d_tlrs K w1)))) /\
  (exists l, d_line K w2 = Some l /\ HapHF.HapCorresponds q2 (HapHF.hap_request (HReqd l (d_hdrs K w2) (d_flags K w2) (d_data K w2) (d_tlrs K w2)))) /\
  let h1 := hap_hs K (length (b ++ d_recvd K tr1)) (LOut, w1) in
  let h2 := hap_hs_at K (length (ser q1)) [length (ser q1)] [0] (length (d_buf K w1 ++ d_recvd K tr2)) (o2, w2) in
  OReach strictd ws RelRfc h1 /\ ND.OStar strictd ws RelRfc h1 h2 /\
  ND.ospans h2 = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))] /\ ND.ProcOrigin ws h2.
Proof.
  intros OK QOK HR Hc1 Hc2 O1 O2 Nc1 Nc2 N1 N2 ws R1 HRe R2 G2 (z & Ez) L1 L2. pose proof HRe as (w & Ew & G1 & _ & _). injection Ew as <-.
  assert (Pre : forall (p u v t : bytes), p ++ u = v ++ t -> length p <= length v -> v = p ++ skipn (length p) v).
  { intros p u v t E L. rewrite <- (firstn_skipn (length p) v) at 1. f_equal. apply (f_equal (firstn (length p))) in E.
    rewrite !firstn_app, firstn_all, Nat.sub_diag in E. replace (length p - length v) with 0 in E by lia. cbn [firstn] in E. rewrite !app_nil_r in E. symmetry. exact E. }
  assert (E1 : b ++ d_recvd K tr1 = ser q1 ++ skipn (length (ser q1)) (b ++ d_recvd K tr1)).
  { apply (Pre _ (xs (ser q2 :: later)) _ (d_recvd K tr2 ++ z)); [rewrite <- app_assoc, <- Ez; reflexivity|exact L1]. }
  destruct (hap_first _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc1 O1 Nc1 N1 R1 G1 E1) as (B1 & _). change (d_buf K w1 = skipn (length (ser q1)) (b ++ d_recvd K tr1)) in B1.
  assert (E2 : d_buf K w1 ++ d_recvd K tr2 = ser q2 ++ skipn (length (ser q2)) (d_buf K w1 ++ d_recvd K tr2)).
  { apply (Pre _ (xs later) _ z); [|exact L2]. rewrite app_assoc, E1, <- B1, <- !app_assoc in Ez. unfold ws in Ez. rewrite xs_cons in Ez.
    apply app_inv_head in Ez. rewrite xs_cons in Ez. rewrite Ez, app_assoc. reflexivity. }
  destruct (hap_two _ _ _ _ _ _ strictd _ _ later _ _ _ _ _ _ _ _ _ OK QOK HR Hc1 Hc2 O1 O2 Nc1 Nc2 N1 N2 R1 HRe R2 G2 E1 E2 ltac:(exists z; exact Ez)) as (_ & X2 & X3 & X4 & X5).
  do 2 eexists. split; [exact E1|]. split; [exact B1|]. split; [exact E2|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. exact X5.
Qed.

(** IV-F62, IV298: [HReuse] is not a premise here.  [At] reads the state
    [w1] off the C structures when the first stream is detached and [w']
    off those of the new one; [Next] is the path between them in the code:
    the stream is destroyed and the connection kept, [d] arrives, a new
    stream is made.  The second run goes on from [w'].

    That each request was received whole is not asked: it follows from its
    being complete ([LifeHS.hap_whole], IV302).

    What is left to assume of the C code is in [HapNext]: that the three
    functions do to these fields what is written there. *)
Theorem hap_two_next K Kok Kq C kf cap cap2 strictd q1 q2 later b tr1 w1 c d e c' w' tr2 o2 w2 :
  IncOk K Kok C -> QuietOk K Kok C Kq -> InitOk K C kf -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> (Z.of_nat cap2 <= 2147483647)%Z ->
  ser_ok q1 = true -> ser_ok q2 = true -> req_method q1 <> m_connect -> req_method q2 <> m_connect ->
  field_values s_transfer_encoding (req_fields q1) = [] -> field_values s_transfer_encoding (req_fields q2) = [] ->
  let ws := ser q1 :: ser q2 :: later in
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap b tr1 (LOut, w1) -> At K kf c w1 -> Next cap c d e c' -> At K kf c' w' ->
  length (d_buf K w1 ++ d) <= cap2 -> DStar K (quiet_stages K Kq C) (no_undo K) cap2 (LOut, w') tr2 (o2, w2) -> d_stat K w2 = DBlk ->
  (exists z, xs ws = b ++ d_recvd K tr1 ++ d ++ d_recvd K tr2 ++ z) ->
  b ++ d_recvd K tr1 = ser q1 ++ d_buf K w1 /\ d_buf K w1 ++ d ++ d_recvd K tr2 = ser q2 ++ left K (o2, w2) /\
  (exists l, d_line K w1 = Some l /\ HapHF.HapCorresponds q1 (HapHF.hap_request (HReqd l (d_hdrs K w1) (d_flags K w1) (d_data K w1) (d_tlrs K w1)))) /\
  (exists l, d_line K w2 = Some l /\ HapHF.HapCorresponds q2 (HapHF.hap_request (HReqd l (d_hdrs K w2) (d_flags K w2) (d_data K w2) (d_tlrs K w2)))) /\
  let h2 := hap_hs_at K (length (ser q1)) [length (ser q1)] [0] (length (d_buf K w1 ++ d ++ d_recvd K tr2)) (o2, w2) in
  (exists h1, OReach strictd ws RelRfc h1 /\ ND.OStar strictd ws RelRfc h1 h2) /\
  ND.ospans h2 = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))] /\ ND.ProcOrigin ws h2.
Proof.
  intros OK QOK IO HR Hc1 Hc2 O1 O2 Nc1 Nc2 N1 N2 ws R1 A N A' Lc S2 G2 (z & Ez).
  assert (IO' : InitOk K (quiet_stages K Kq C) kf) by (destruct IO; constructor; assumption).
  destruct (reuse_derived _ _ _ _ _ _ _ _ _ _ _ _ _ IO' R1 A N A') as (tr & v1 & x' & Rv & Vv & Bv & (F1 & F2 & F3 & F4 & F5) & HRe & _).
  destruct (next_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _ IO' A N A' Lc S2) as (tr' & R2 & V2). rewrite <- Bv in R2.
  assert (Ez1 : (b ++ d_recvd K tr) ++ (d_recvd K tr2 ++ z) = ser q1 ++ xs (ser q2 :: later)) by (rewrite Vv, <- !app_assoc, <- Ez; reflexivity).
  pose proof HRe as (w0 & Ew0 & G1 & _ & _). injection Ew0 as <-.
  destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc1 O1 Nc1 N1 Rv G1 Ez1) as (L1 & Ey). change (left K (LOut, v1)) with (d_buf K v1) in L1, Ey.
  rewrite app_assoc, <- V2 in Ey. symmetry in Ey. destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc2 O2 Nc2 N2 R2 G2 Ey) as (L2 & _).
  destruct (hap_two_stream _ _ _ _ _ _ strictd _ _ later _ _ _ _ _ _ _ OK QOK HR Hc1 Hc2 O1 O2 Nc1 Nc2 N1 N2 Rv HRe R2 G2) as (y1 & y2 & E1 & B1 & E2 & El & Co1 & Co2 & X).
  { exists z. rewrite Vv, V2, <- app_assoc. exact Ez. }
  { rewrite L1, length_app. lia. }
  { rewrite L2, length_app. lia. }
  rewrite Vv in E1. rewrite Bv in B1. subst y1. rewrite Bv, V2, <- app_assoc in E2, X. rewrite F1, F2, F3, F4, F5 in Co1. subst y2.
  split; [rewrite !app_assoc in E1; exact (app_inv_tail _ _ _ E1)|]. split; [exact E2|]. split; [exact Co1|]. split; [exact Co2|].
  cbv zeta in X. destruct X as (X1 & X2 & X3 & X4). split; [eexists; split; [exact X1|exact X2]|]. split; [exact X3|exact X4].
Qed.
