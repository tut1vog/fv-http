(** * IV311 to IV326: a HAProxy connection as a run of HF's server

    [HapMany.Conn] is what one HAProxy connection did with any number of
    requests; [HFServerConn.SRun] is what a server of HF may do.  Here the
    first is followed by the second.

    - [ConnM] (IV311-IV313): a connection with the evidence for the mode at
      every reuse: the writes of [H1S_F_WANT_KAL] along the stream's run
      ([HapStream.Stream]), and that the flag in the stream is what they
      made of it.  Nothing says that the flag was still set: that is
      [HapNext.keeps].  [mode_histories]: each reuse then has a
      [HapMode.History], and with it the request's own flags and those of
      each response allowed another request;
    - [kept_reqs_persist] (IV317-IV320): every request that another one
      followed persists (RFC 9112 §9.3), in the reading of HF.  It is a
      conclusion.  Of the last request nothing is said: it may close;
    - [hf_step], [hf_star] (IV321): every step of the caller is an arrival,
      the peer's end, or nothing;
    - [hap_server] (IV321-IV326): there is a run of HF's server that takes
      exactly the client's requests; [Follows]: after each request it is
      behind the same octet as HAProxy's buffer, with the same octets left,
      and also at the end;
    - [hap_conform]: that, what HAProxy holds of each request
      ([HapMany.Holds]), and the execution of HS, of one connection.

    The configuration [d] of HF's server is arbitrary: the requests are
    HTTP/1.1 ([H1Ser.ser_ok]), where §9.3 does not tell a proxy from
    another server.  For HTTP/1.0 it does ([HapHFConn.old_client]).

    HF's run answers nothing: that HAProxy had answered each request before
    it went on is in [keeps], but what it wrote is not.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Mono H1Ser SDCorrespondence INVCore HSExec HSRel HSKeep HSObs.
From FvHttp Require Import HFContext HFOctets HFServerRead HFPersist HFSeq HFServerConn.
From FvHttp Require HapFull.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream.
From IVHF Require Import HapHF HapHFConn.
From IVLife Require Import HapLife HapReuse LifeHS ConnHS HapMany.
Import ListNotations.

(** ** The connection, with its modes (IV311-IV313) *)
Section MODE.
Variables (K : Type) (C : istages K) (rk : N -> option K) (kf : K -> N) (cap2 : nat).

(** As [HapMany.Conn].  The list has for each request that was kept behind
    also the writes of the mode during its stream. *)
Inductive ConnM (cap : nat) (x : dloc * dst K) : list (dst K * list mstep) -> octs -> dloc * dst K -> Prop :=
| MLast tr y : DStar K C rk cap x tr y -> ConnM cap x [] (d_recvd K tr) y
| MKeep tr w m c s d e c' w' l r y : Stream K C rk cap x tr (LOut, w) m -> At K kf c w -> c_h1s c = Some s -> s_kal s = is_kal (mode m) ->
    Next cap c d e c' -> At K kf c' w' -> length (d_buf K w ++ d) <= cap2 -> ConnM cap2 (LOut, w') l r y -> ConnM cap x ((w, m) :: l) (d_recvd K tr ++ d ++ r) y.

Lemma stream_star cap x tr y l : Stream K C rk cap x tr y l -> DStar K C rk cap x tr y.
Proof. induction 1; [constructor|econstructor; eassumption..|assumption]. Qed.
Theorem connm_conn cap x l r y : ConnM cap x l r y -> Conn K C rk kf cap2 cap x (map fst l) r y.
Proof. induction 1 as [|? ? ? ? ? ? ? ? ? ? ? ? ? ? S A Es _ N A' L _ IH]; [constructor; assumption|]. cbn [map fst]. eapply CKeep; eauto using stream_star. Qed.

Hypothesis IO : InitOk K C kf.
Lemma begin_new e B : past K (LOut, begin K C e B) = false.
Proof. destruct e; reflexivity. Qed.
Lemma next_begin cap c w d e c' w' : At K kf c w -> Next cap c d e c' -> At K kf c' w' -> w' = begin K C e (d_buf K w ++ d) /\ d_st K w = MDone /\ d_eos K w = false.
Proof. intros A N A'. destruct (next_start K C kf IO cap c w d e c' w' A N A') as (D & _ & E & _ & W). auto. Qed.

(** IV313.  Each reuse has its history, and what follows from it. *)
Theorem mode_histories cap x l r y : ConnM cap x l r y -> past K x = false ->
  Forall (fun wm => exists c s, At K kf c (fst wm) /\ c_h1s c = Some s /\ keeps c s = true /\ History s (snd wm) /\
    req_keeps (d_flags K (fst wm)) = true /\ forall p, In (PRes p) (snd wm) -> res_keeps p = true) l.
Proof.
  induction 1 as [|cap x tr w m c s d e c' w' l r y S A Es Hk N A' _ _ IH]; intros Px; constructor.
  - destruct (next_begin _ _ _ _ _ _ _ A N A') as (_ & D & _). pose proof (tracked K C rk cap kf _ _ _ _ _ _ _ S Px A Es D Hk) as H.
    destruct (goes_on K kf cap c w d e c' s m A N Es H) as (_ & _ & _ & _ & Rk & Rs). destruct (next_c _ _ _ _ _ N) as (s1 & old & Es1 & Ke & _). rewrite Es in Es1. injection Es1 as <-.
    exists c, s. cbn [fst snd]. do 5 (split; [assumption|]). intros p Hp. apply in_split in Hp as (a & b & E). exact (proj1 (Rs a p b E)).
  - destruct (next_begin _ _ _ _ _ _ _ A N A') as (-> & _). exact (IH (begin_new _ _)).
Qed.
End MODE.

(** ** HF's server (IV321) *)
Definition ends (e : bool) : ending := if e then EFin else EOpen.
(** [log]: taken so far; [base]: their octets; [x]: arrived and not taken. *)
Definition reads (log : list entry) (base x : bytes) (e : ending) : sconn := mkSconn (base ++ x) x e log Reading false 0 [] [] [] WOpen [].
(** Behind the requests [qs], with [x] left. *)
Definition behind (qs : list request) (x : bytes) : sconn := reads (map Took qs) (xs (map ser qs)) x EOpen.

Section HFRUN.
Variables (K : Type) (C : istages K) (rk : N -> option K) (cap : nat) (d : scfg).
Local Abbreviation Step := (DStep K C rk cap).

Lemma hf_arrive log base x y : SRun d (reads log base x EOpen) (reads log base (x ++ y) EOpen).
Proof. refine (SR_step _ _ _ _ (SR_here _ _) _). unfold reads. rewrite app_assoc. exact (W_arrive d (mkSconn (base ++ x) x EOpen log Reading false 0 [] [] [] WOpen []) y eq_refl ltac:(discriminate)). Qed.
Lemma hf_end log base x e : SRun d (reads log base x EOpen) (reads log base x (ends e)).
Proof. destruct e; [|apply SR_here]. refine (SR_step _ _ _ _ (SR_here _ _) _). exact (W_end d (mkSconn (base ++ x) x EOpen log Reading false 0 [] [] [] WOpen []) EFin eq_refl ltac:(discriminate)). Qed.

(** HF takes a request in one step, so until then its input holds all that
    was received for it, [B] and what came during the stream. *)
Lemma hf_step log base x a e z : Step a e z -> SRun d (reads log base x (ends (d_eos K (snd a)))) (reads log base (x ++ dev_recv K e) (ends (d_eos K (snd z)))).
Proof.
  assert (Bd : forall w t r ev w', BodyCall K C cap w t r ev w' -> d_eos K w' = d_eos K w) by (intros w t r ev w' (q' & _ & _ & _ & (? & -> & _) & _); reflexivity).
  intros S. destruct S; cbn [snd dev_recv]; try (match goal with H : BodyCall _ _ _ _ _ _ _ _ |- _ => pose proof (Bd _ _ _ _ _ H) as Eb end); cbn [set_buf set_eos set_stat set_body set_tlr set_sc set_hdr set_req d_eos];
    try (rewrite app_nil_r; try rewrite Eb; apply SR_here).
  - rewrite H0. apply hf_arrive.
  - rewrite app_nil_r, H. apply hf_end.
  - rewrite H0. apply hf_arrive.
  - rewrite app_nil_r. destruct (d_st K w); apply SR_here.
Qed.
Lemma hf_star log base x a tr z : DStar K C rk cap a tr z -> SRun d (reads log base x (ends (d_eos K (snd a)))) (reads log base (x ++ d_recvd K tr) (ends (d_eos K (snd z)))).
Proof.
  induction 1 as [|tr y e z _ IH St]; [cbn; rewrite app_nil_r; apply SR_here|]. refine (srun_trans _ _ _ _ IH _).
  replace (x ++ d_recvd K (tr ++ [e])) with ((x ++ d_recvd K tr) ++ dev_recv K e) by (unfold d_recvd; rewrite flat_map_app; cbn; rewrite app_nil_r, app_assoc; reflexivity). exact (hf_step _ _ _ _ _ _ St).
Qed.

(** The end of a request. *)
Definition took (log : list entry) (base : bytes) (q : request) (y : bytes) (e : ending) : sconn :=
  let on := persistent 1 (req_fields q) in mkSconn (base ++ ser q ++ y) y e (log ++ [Took q]) (if on then Reading else Halted) (negb on) 0 [] [] [] WOpen [].
Lemma ser_persists px q : ser_ok q = true -> ReqPersists px q <-> persistent 1 (req_fields q) = true.
Proof.
  intros O. unfold ReqPersists. assert (V : snd (req_version q) = 1%nat) by (unfold ser_ok in O; repeat (apply andb_true_iff in O as [O ?]); apply Nat.eqb_eq; assumption).
  rewrite V, persists_iff. intuition.
Qed.
Lemma hf_took log base q y e : ser_ok q = true -> SStep d (reads log base (ser q ++ y) e) (took log base q y e).
Proof.
  intros O. unfold reads, took. cbv zeta. set (s0 := mkSconn (base ++ ser q ++ y) (ser q ++ y) e log Reading false 0 [] [] [] WOpen []).
  assert (Rd : Req lenient_req (ser q ++ y) q y (negb (persistent 1 (req_fields q)))) by (exact (Req_mono strict lenient_req (profile_le_strict lenient_req) _ _ _ _ (ser_roundtrip q y O))).
  refine (W_take d s0 (Took q) (if persistent 1 (req_fields q) then Reading else Halted) y (negb (persistent 1 (req_fields q))) eq_refl _ _); subst s0; cbn [s_mode s_in s_end].
  - apply (R1_take _ _ _ q y _ _ _ Rd). destruct (persistent 1 (req_fields q)) eqn:P; [right; split; [reflexivity|]|left; reflexivity].
    split; [reflexivity|apply (ser_persists _ q O); exact P].
  - apply E_took; [rewrite (ser_persists _ q O)|]; destruct (persistent 1 (req_fields q)); cbn [negb]; congruence.
Qed.
End HFRUN.

(** ** Against the client's requests *)
Section CLIENT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HF : HeadFlags (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).

(** One request that is complete: where it ends, and what HAProxy's
    condition says of it. *)
Lemma one_request cap B tr o w q z y : (Z.of_nat cap <= 2147483647)%Z -> Plain q -> DRun K Q (no_undo K) cap B tr (o, w) -> d_stat K w = DBlk -> (B ++ d_recvd K tr) ++ z = ser q ++ y ->
  B ++ d_recvd K tr = ser q ++ left K (o, w) /\ y = left K (o, w) ++ z /\ (req_keeps (d_flags K w) = true -> persistent 1 (req_fields q) = true).
Proof.
  intros Hc (O & Nc & NT) R G E. destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc O Nc NT R G E) as (E1 & E2). split; [exact E1|]. split; [exact E2|]. intros Kp.
  destruct (d_line K w) as [l|] eqn:Dl.
  - assert (X : Completes K Kq C cap (B ++ d_recvd K tr) (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w)) (left K (o, w))).
    { exists B, tr, o, w. split; [exact R|]. split; [exact G|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Dl|]. repeat split. }
    pose proof (ser_roundtrip q y O) as Rd. rewrite <- E in Rd. apply (ser_persists false q O).
    exact (kept_persists K Kok Kq C cap OK QOK HR HF Hc _ _ _ _ _ _ _ _ X Rd Nc Kp).
  - exfalso. destruct (demux_done K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ R G) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & X & _). congruence.
Qed.

(** One that was kept behind: the stream was detached in the state [w]. *)
Lemma one_kept cap B e tr w c d e' c' w' q z y : (Z.of_nat cap <= 2147483647)%Z -> Plain q -> length B <= cap -> DStar K Q (no_undo K) cap (LOut, begin K Q e B) tr (LOut, w) ->
  At K kf c w -> Next cap c d e' c' -> At K kf c' w' -> (B ++ d_recvd K tr) ++ z = ser q ++ y ->
  B ++ d_recvd K tr = ser q ++ d_buf K w /\ y = d_buf K w ++ z /\ (req_keeps (d_flags K w) = true -> persistent 1 (req_fields q) = true).
Proof.
  intros Hc Pl LB S A N A' E. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
  destruct (next_start K Q kf IO' cap c w d e' c' w' A N A') as (D & G & _).
  destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). destruct (done_blocks _ _ _ _ _ _ _ R D G) as (tr1 & w1 & R1 & V1 & G1 & B1 & _ & (_ & _ & F1 & _)).
  assert (Vr : d_recvd K tr1 = d_recvd K tr) by congruence. rewrite <- Vr in E |- *. rewrite <- B1, <- F1. exact (one_request _ _ _ _ _ _ _ _ Hc Pl R1 G1 E).
Qed.

(** IV322 to IV326.  [qs]: the client's requests; [l]: the states in which
    all but the last were detached; [h]: HF's state at the end. *)
Record Follows (d : scfg) (qs : list request) (l : list (dst K)) (got : octs) (y : dloc * dst K) (h : sconn) : Prop := {
  fo_log : s_log h = map Took qs;
  fo_all : s_all h = got;
  fo_place : got = xs (map ser qs) ++ s_in h;
  fo_left : s_in h = left K y;
  fo_end : s_end h = ends (d_eos K (snd y));
  fo_mode : forall q, nth_error qs (length l) = Some q -> s_mode h = if persistent 1 (req_fields q) then Reading else Halted;
  (* after each request that another one followed *)
  fo_kept : forall i w, nth_error l i = Some w -> SRun d sfresh (behind (firstn (S i) qs) (d_buf K w)) /\ SRun d (behind (firstn (S i) qs) (d_buf K w)) h;
  fo_quiet : s_said h = [] /\ s_out h = [] /\ s_write h = WOpen
}.

Lemma xs_map_snoc done q : xs (map ser (done ++ [q])) = xs (map ser done) ++ ser q.
Proof. rewrite map_app, (xs_app). cbn [map]. rewrite xs_cons. change (xs []) with (@nil byte). rewrite app_nil_r. reflexivity. Qed.

Lemma follow cap2 (Hc2 : (Z.of_nat cap2 <= 2147483647)%Z) d cap x l r y : ConnM K Q (no_undo K) kf cap2 cap x l r y -> (Z.of_nat cap <= 2147483647)%Z ->
  forall e B o w done qs later z, x = (LOut, begin K Q e B) -> length B <= cap -> y = (o, w) -> d_stat K w = DBlk -> length qs = S (length l) -> Forall Plain qs ->
  (B ++ r) ++ z = xs (map ser qs) ++ later ->
  Forall (fun q => persistent 1 (req_fields q) = true) (firstn (length l) qs) /\
  exists h, SRun d (reads (map Took done) (xs (map ser done)) B (ends e)) h /\
    s_log h = map Took (done ++ qs) /\ s_all h = xs (map ser done) ++ B ++ r /\ B ++ r = xs (map ser qs) ++ s_in h /\ s_in h = left K (o, w) /\ s_end h = ends (d_eos K w) /\
    (forall q, nth_error qs (length l) = Some q -> s_mode h = if persistent 1 (req_fields q) then Reading else Halted) /\
    (forall i wm, nth_error l i = Some wm -> SRun d (reads (map Took done) (xs (map ser done)) B (ends e)) (behind (done ++ firstn (S i) qs) (d_buf K (fst wm))) /\
       SRun d (behind (done ++ firstn (S i) qs) (d_buf K (fst wm))) h) /\
    s_said h = [] /\ s_out h = [] /\ s_write h = WOpen.
Proof.
  assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
  intros Cn. induction Cn as [cap x tr y S|cap x tr w1 m c s d0 e' c' w' l r y S A Es Hk N A' Lc _ IH]; intros Hc e B o w done qs later z -> LB -> G Lq Pq Ez;
    (destruct qs as [|q qs]; [discriminate Lq|]); injection Lq as Lq; inversion_clear Pq as [|? ? Pl Pq']; cbn [map] in Ez; rewrite xs_cons, <- (app_assoc (ser q)) in Ez.
  - destruct qs; [|discriminate Lq]. cbn [length firstn]. split; [constructor|]. cbn [map] in Ez. change (xs []) with (@nil byte) in Ez. cbn [app] in Ez.
    destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). rewrite <- V in Ez.
    destruct (one_request _ _ _ _ _ _ _ _ Hc Pl R G Ez) as (E1 & _ & _). rewrite V in E1.
    pose proof (hf_star K Q (no_undo K) cap d (map Took done) (xs (map ser done)) B _ _ _ S) as H1. replace (d_eos K (snd (LOut, begin K Q e B))) with e in H1 by (destruct e; reflexivity). cbn [snd] in H1. rewrite E1 in H1.
    exists (took (map Took done) (xs (map ser done)) q (left K (o, w)) (ends (d_eos K w))).
    split; [exact (SR_step _ _ _ _ H1 (hf_took d _ _ q _ _ (proj1 Pl)))|]. unfold took. cbn [s_log s_all s_in s_end s_mode s_said s_out s_write].
    split; [rewrite map_app; reflexivity|]. split; [rewrite E1; reflexivity|]. split; [cbn [map]; rewrite xs_cons, app_nil_r; exact E1|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros q' E'; injection E' as <-; reflexivity|]. split; [intros i wm F; destruct i; discriminate F|auto].
  - assert (Ez' : (B ++ d_recvd K tr) ++ ((d0 ++ r) ++ z) = ser q ++ xs (map ser qs) ++ later) by (rewrite <- Ez, <- !app_assoc; reflexivity).
    pose proof (stream_star _ _ _ _ _ _ _ _ S) as S'.
    destruct (one_kept _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Pl LB S' A N A' Ez') as (E1 & E2 & Pe).
    destruct (next_begin K Q kf IO' _ _ _ _ _ _ _ A N A') as (Ew & Dn & Eo).
    pose proof (tracked K Q (no_undo K) cap kf _ _ _ _ _ _ _ S (begin_new K Q e B) A Es Dn Hk) as Hi. destruct (goes_on K kf cap c w1 d0 e' c' s m A N Es Hi) as (_ & _ & _ & _ & Rk & _).
    specialize (Pe Rk).
    pose proof (hf_star K Q (no_undo K) cap d (map Took done) (xs (map ser done)) B _ _ _ S') as H1. replace (d_eos K (snd (LOut, begin K Q e B))) with e in H1 by (destruct e; reflexivity). cbn [snd] in H1. rewrite E1, Eo in H1.
    pose proof (SR_step _ _ _ _ H1 (hf_took d _ _ q (d_buf K w1) EOpen (proj1 Pl))) as H2.
    assert (Et : took (map Took done) (xs (map ser done)) q (d_buf K w1) EOpen = behind (done ++ [q]) (d_buf K w1)).
    { unfold took, behind, reads. rewrite Pe, xs_map_snoc, map_app, <- app_assoc. reflexivity. }
    change (ends false) with EOpen in H2. rewrite Et in H2.
    assert (Ez2 : ((d_buf K w1 ++ d0) ++ r) ++ z = xs (map ser qs) ++ later) by (rewrite E2, <- !app_assoc; reflexivity).
    destruct (IH Hc2 e' (d_buf K w1 ++ d0) o w (done ++ [q]) qs later z ltac:(rewrite Ew; reflexivity) Lc eq_refl G Lq Pq' Ez2) as (Fp & h & H3 & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
    assert (H4 : SRun d (behind (done ++ [q]) (d_buf K w1)) h).
    { refine (srun_trans _ _ _ _ (hf_arrive d _ _ _ d0) (srun_trans _ _ _ _ (hf_end d _ _ _ e') H3)). }
    split; [cbn [length firstn]; constructor; assumption|]. exists h. split; [exact (srun_trans _ _ _ _ H2 H4)|]. rewrite <- app_assoc in L1. split; [exact L1|].
    split; [rewrite L2, xs_map_snoc, <- app_assoc; f_equal; rewrite (app_assoc B), E1, <- !app_assoc; reflexivity|].
    split; [cbn [map]; rewrite xs_cons, (app_assoc B), E1, <- !app_assoc; f_equal; rewrite <- L3, <- app_assoc; reflexivity|]. split; [exact L4|]. split; [exact L5|]. split; [exact L6|]. split; [|exact L8].
    intros [|i] wm F; cbn [nth_error] in F.
    + injection F as <-. cbn [fst firstn]. split; [exact H2|exact H4].
    + destruct (L7 i wm F) as (M1 & M2). rewrite <- app_assoc in M1, M2. cbn [app] in M1, M2. split; [|exact M2].
      refine (srun_trans _ _ _ _ H2 (srun_trans _ _ _ _ (hf_arrive d _ _ _ d0) (srun_trans _ _ _ _ (hf_end d _ _ _ e') M1))).
Qed.

Variables (cap cap2 : nat) (qs : list request) (later : list bytes) (B : octs) (l : list (dst K * list mstep)) (r : octs) (o : dloc) (w : dst K).
Hypotheses (Hc : (Z.of_nat cap <= 2147483647)%Z) (Hc2 : (Z.of_nat cap2 <= 2147483647)%Z) (Pq : Forall Plain qs) (Lq : length qs = S (length l)).
Hypotheses (LB : length B <= cap) (Cn : ConnM K Q (no_undo K) kf cap2 cap (LOut, begin K Q false B) l r (o, w)) (G : d_stat K w = DBlk).
Hypothesis On : exists z, xs (map ser qs ++ later) = (B ++ r) ++ z.

(** IV317 to IV320.  [px]: whether the recipient is a proxy. *)
Theorem kept_reqs_persist px : Forall (ReqPersists px) (firstn (length l) qs).
Proof.
  destruct On as (z & Ez). rewrite xs_app in Ez.
  destruct (follow cap2 Hc2 (mkScfg px true no_limits Lax (fun _ => False)) _ _ _ _ _ Cn Hc false B o w [] qs (xs later) z eq_refl LB eq_refl G Lq Pq (eq_sym Ez)) as (F & _).
  assert (Fq : Forall Plain (firstn (length l) qs)) by (apply Forall_forall; intros q Hq; rewrite Forall_forall in Pq; apply Pq; rewrite <- (firstn_skipn (length l) qs); apply in_or_app; auto).
  rewrite Forall_forall in *. intros q Hq. apply (ser_persists px q (proj1 (Fq q Hq))). exact (F q Hq).
Qed.

(** IV321 to IV326. *)
Theorem hap_server d : exists h, SRun d sfresh h /\ Follows d qs (map fst l) (B ++ r) (o, w) h.
Proof.
  destruct On as (z & Ez). rewrite xs_app in Ez.
  destruct (follow cap2 Hc2 d _ _ _ _ _ Cn Hc false B o w [] qs (xs later) z eq_refl LB eq_refl G Lq Pq (eq_sym Ez)) as (_ & h & H & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
  assert (H0 : SRun d sfresh (reads (map Took []) (xs (map ser [])) B (ends false))) by exact (hf_arrive d [] [] [] B).
  exists h. split; [exact (srun_trans _ _ _ _ H0 H)|]. constructor; auto; rewrite ?length_map; auto.
  intros i w0 E. rewrite nth_error_map in E. destruct (nth_error l i) as [wm|] eqn:El; [|discriminate E]. injection E as <-. destruct (L7 i wm El) as (M1 & M2). split; [exact (srun_trans _ _ _ _ H0 M1)|exact M2].
Qed.

(** IV330: HF and HS of one connection. *)
Theorem hap_conform strictd d : let ws := map ser qs ++ later in
  Forall (ReqPersists (k_proxy d)) (firstn (length l) qs) /\ Forall2 (Holds K) qs (map fst l ++ [w]) /\
  (exists h, SRun d sfresh h /\ Follows d qs (map fst l) (B ++ r) (o, w) h) /\
  exists b es ss n, let h := hap_hs_at K b es ss n (o, w) in OReach strictd ws RelRfc h /\ ND.ospans h = spans ws 0 (length qs) /\ ND.ProcOrigin ws h.
Proof.
  intros ws. split; [exact (kept_reqs_persist _)|].
  destruct (hap_conn K Kok Kq C kf cap cap2 strictd qs later B (map fst l) r o w OK QOK IO HR Hc Hc2 Pq ltac:(rewrite length_map; exact Lq) LB (connm_conn _ _ _ _ _ _ _ _ _ _ Cn) G On) as (_ & Co & HS).
  split; [exact Co|]. split; [exact (hap_server d)|exact HS].
Qed.
End CLIENT.
