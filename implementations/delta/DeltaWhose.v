(** * IV-XII-A, IV948 (file DeltaWhose): one response stays one response,
      and what its record says of it is so

    HAProxy's events are kept beside its state ([RespEvents], [HapInterim]):
    an event that was written to the client names the event it was read as.
    [HccWhose] says at one state which request, which message and which
    response of nginx that is.  Here, for a run:

    - [events_on]: the events only grow, so the place of an event in the
      list is a name for it that no later step changes;
    - [whose_stays]: the message that it answers is the same at every later
      state;
    - [Carried]: where a response in the channel of a stream really comes
      from.  Said without the record: it was read from the connection to
      nginx by a step that put it into this stream object, as the [m]-th
      event, and the object has had it since;
    - [origin_right]: the record of a final response has a witness.  There is
      a step from a reachable state that appends just this event to what is
      written; it takes the response out of the channel of the stream object
      at hand, and what is in there is carried from the event that the record
      names.  The events up to there are the beginning of the record at hand;
      that the step is one of a given run is not stated (IV-O430);
    - [origin_only]: in one state, what is in an object is carried from no
      other event;
    - [apart_stay]: two responses are told apart by their places, whatever
      they contain.

    So for the final responses that HAProxy hands on, the origin that is
    declared is an actual one, by steps of the program and the objects it goes
    through, at reachable states.  Two of the same content are not mixed up.  For a 1xx
    [HccWhose.whose] gives the source by its order in the stream's queue.
    Nothing here is about HF-X.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From IVDelta Require Import DeltaTexts.

Lemma prefix_refl {A : Type} (l : list A) : exists t, l = l ++ t. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma prefix_trans {A : Type} (a b c : list A) : (exists t, b = a ++ t) -> (exists t, c = b ++ t) -> exists t, c = a ++ t.
Proof. intros (t & ->) (u & ->). exists (t ++ u). symmetry. apply app_assoc. Qed.

Section CARRIED.
Variables (K : Type) (Sg : HapInc.istages K) (kf : K -> N) (cap : nat) (x : HapDemux.dst K).
Local Abbreviation Slog := (slog K Sg kf cap x).
Local Abbreviation Sstep := (sstep K Sg kf cap).
Local Abbreviation chan s a := (match p_heap (p_of K s) a with Some o => so_ch o | None => None end).
Theorem log_on s l s' l' : Sstep s l s' l' -> (exists t, l_R l' = l_R l ++ t) /\ exists t, l_W l' = l_W l ++ t.
Proof. intros S. destruct S; cbn [base_l read_l write_l l_R l_W]; split; first [apply prefix_refl|eauto]. Qed.

(** The response [c] in the channel of object [a] is the one that was read
    as event [m]. *)
Inductive Carried (a m : nat) (c : HapRelay.resp * bytes) : sst K -> lst -> Prop :=
| CA_read s l s' l' z : Slog s l -> Sstep s l s' l' -> p_bcur (p_of K s) = Some a -> m = length (l_R l) -> l_R l' = l_R l ++ [Ev (now_up (p_of K s)) true (p_pos (p_of K s), z)] ->
    p_pos (p_of K s) < z -> chan s' a = Some c -> Carried a m c s' l'
| CA_keep s l s' l' : Carried a m c s l -> Sstep s l s' l' -> chan s a = Some c -> chan s' a = Some c -> (p_bcur (p_of K s) = Some a -> finals (l_R l') = finals (l_R l)) -> Carried a m c s' l'.

Lemma finals_same l t : finals (l ++ t) = finals l -> finals t = [].
Proof. rewrite finals_app. intros E. rewrite <- (app_nil_r (finals l)) in E at 2. exact (app_inv_head _ _ _ E). Qed.
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out so_ch so_req] in *.
(** What a step does to a channel, and to the record of it. *)
Lemma channel_step s l s' l' a c : Sstep s l s' l' -> chan s' a = Some c ->
  (p_bcur (p_of K s) = Some a /\ l_fin l' a = Some (length (l_R l)) /\ exists z, l_R l' = l_R l ++ [Ev (now_up (p_of K s)) true (p_pos (p_of K s), z)] /\ p_pos (p_of K s) < z) \/
  (chan s a = Some c /\ l_fin l' a = l_fin l a /\ (p_bcur (p_of K s) = Some a -> finals (l_R l') = finals (l_R l))).
Proof.
  intros S H. destruct S as [f q l v y S E|f p ic l a0 kp G W Fc Fe Ha Md|f p ic l v y h h' z a0 ch G S Eh Eh' D Nz W Fc Ha|f p ic l v y h h' z a0 G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a0 st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a0 why r Fa A Fs Ic|f q l m c0 d e c' w' G Fc Rc Lo A1 N1 A2 Le];
    unfold p_of in *; cbn [s_f s_q q_p] in *; try (right; split; [exact H|]; split; [reflexivity|]; reflexivity).
  - right. unfold p', with_stream, base_l in *. flat. cbn [l_fin l_R]. rewrite Nat.eqb_refl, app_nil_r. destruct (Nat.eq_dec a a0) as [->|Q]; [rewrite upd_at in H; discriminate H|]. rewrite upd_off in H by exact Q. rewrite upd_off by exact Q.
    split; [exact H|]. split; [|reflexivity]. destruct (p_heap p a) as [o|]; [|discriminate H]. rewrite H. reflexivity.
  - right. unfold with_heap in H. flat. split; [|split; reflexivity]. destruct (Nat.eq_dec a a0) as [->|Q]; [rewrite upd_at in H; rewrite Ha; exact H|rewrite upd_off in H by exact Q; exact H].
  - unfold base_l. cbn [l_fin l_R]. assert (Kp : p_pos p' = p_pos p -> chan (Sst K f (Q p ic)) a = Some c -> (chan (Sst K f (Q p ic)) a = Some c /\ match p_heap p' a with Some o => match so_ch o with Some _ => if p_pos p' =? p_pos p then l_fin l a else match p_bcur p with Some b => if b =? a then Some (length (l_R l)) else l_fin l a | None => l_fin l a end | None => None end | None => None end = l_fin l a /\ (p_bcur p = Some a -> finals (l_R l ++ (if p_pos p' =? p_pos p then [] else [Ev (now_up p) true (p_pos p, p_pos p')])) = finals (l_R l)))).
    { intros Ep Hc. split; [exact Hc|]. rewrite Ep, Nat.eqb_refl, app_nil_r. split; [|reflexivity]. destruct (p_heap p' a) as [o|]; [|discriminate H]. rewrite H. reflexivity. }
    unfold p_of in Kp. cbn [s_q q_p] in Kp. destruct S; flat; try (right; apply Kp; [reflexivity|exact H]).
    + right. apply Kp; [reflexivity|]. destruct (Nat.eq_dec a a0) as [->|Q]; [rewrite upd_at in H; discriminate H|rewrite upd_off in H by exact Q; exact H].
    + destruct (Nat.eq_dec a a0) as [->|Q].
      * left. split; [reflexivity|]. rewrite upd_at in *. flat. assert (Ln : (pos + length t =? pos) = false) by (apply Nat.eqb_neq; destruct t; [congruence|cbn; lia]). rewrite Ln, Nat.eqb_refl. split; [reflexivity|]. exists (pos + length t). split; [reflexivity|]. destruct t; [congruence|cbn; lia].
      * right. rewrite upd_off in * by exact Q. split; [exact H|]. split; [|congruence]. destruct (hp a) as [o'|]; [|discriminate H]. rewrite H. destruct (_ =? _); [reflexivity|]. rewrite (proj2 (Nat.eqb_neq a0 a)) by congruence. reflexivity.
    + right. apply Kp; [reflexivity|]. destruct (Nat.eq_dec a a0) as [->|Q]; [rewrite upd_at in H; discriminate H|rewrite upd_off in H by exact Q; exact H].
    + right. apply Kp; [reflexivity|]. destruct (Nat.eq_dec a a0) as [->|Q]; [rewrite upd_at in H; discriminate H|rewrite upd_off in H by exact Q; exact H].
  - right. split; [exact H|]. split; [reflexivity|]. intros _. cbn [read_l l_R]. rewrite finals_app. cbn. apply app_nil_r.
Qed.
(** The record of a channel and what is carried there are one thing. *)
Theorem record_carried s l a c : Slog s l -> chan s a = Some c -> exists m, l_fin l a = Some m /\ Carried a m c s l.
Proof.
  intros R. revert a c. induction R as [|s l s' l' R IH S]; intros a c H; [discriminate H|]. destruct (channel_step _ _ _ _ _ _ S H) as [(B & F & z & E & L)|(H0 & F & N)].
  - eexists. split; [exact F|]. exact (CA_read _ _ _ _ _ _ _ _ R S B eq_refl E L H).
  - destruct (IH a c H0) as (m & Fm & Cm). exists m. split; [congruence|]. exact (CA_keep _ _ _ _ _ _ _ Cm S H0 H N).
Qed.
Lemma carried_chan a m c s l : Carried a m c s l -> Slog s l /\ chan s a = Some c.
Proof. induction 1 as [s l s' l' z R S B E1 E2 L H|s l s' l' _ (R & _) S H0 H N]; (split; [exact (SLS _ _ _ _ _ _ _ _ _ R S)|exact H]). Qed.
Lemma carried_record a m c s l : Carried a m c s l -> l_fin l a = Some m.
Proof.
  induction 1 as [s l s' l' z R S B E1 E2 L H|s l s' l' Ca IH S H0 H N].
  - destruct (channel_step _ _ _ _ _ _ S H) as [(_ & F & _)|(_ & _ & Q)]; [congruence|]. specialize (Q B). rewrite E2 in Q. apply finals_same in Q. discriminate Q.
  - destruct (channel_step _ _ _ _ _ _ S H) as [(B & _ & z & E & _)|(_ & F & _)]; [|congruence]. specialize (N B). rewrite E in N. apply finals_same in N. discriminate N.
Qed.
Theorem origin_only a m m' c c' s l : Carried a m c s l -> Carried a m' c' s l -> m = m' /\ c = c'.
Proof. intros A B. pose proof (carried_record _ _ _ _ _ A). pose proof (carried_record _ _ _ _ _ B). destruct (carried_chan _ _ _ _ _ A), (carried_chan _ _ _ _ _ B). split; congruence. Qed.

(** What a write of a final response is: a step from a reachable state that
    appends this event, and nothing else, to the events that are written. *)
Definition Written (n : nat) (y : ev) (o : option nat) (s : sst K) (l : lst) : Prop := exists s0 l0 a, Slog s0 l0 /\ n = length (l_W l0) /\ l_W l = l_W l0 ++ [(y, o)] /\ p_fcur (p_of K s0) = Some a /\
  Sstep s0 l0 s l /\ p_out (p_of K s) = p_out (p_of K s0) ++ at_place (p_out (p_of K s)) (ev_at y) /\
  match o with
  | Some m => exists r why, Carried a m (r, why) s0 l0 /\ at_place (p_out (p_of K s)) (ev_at y) = hap_text (p_keep (p_of K s0)) why r
  | None => chan s0 a = None end.
(** For each final response in the record there is such a write, and what
    it wrote is the beginning of the record.  That the write is one of the
    steps of a given run to [s] is not said: [Slog] keeps no steps. *)
Theorem origin_right s l : Slog s l -> forall n y o, nth_error (l_W l) n = Some (y, o) -> ev_fin y = true -> exists s1 l1, Written n y o s1 l1 /\ exists t, l_W l = l_W l1 ++ t.
Proof.
  induction 1 as [|s l s' l' R IH S]; intros n y o N F; [destruct n; discriminate N|].
  assert (Old : nth_error (l_W l) n = Some (y, o) -> exists s1 l1, Written n y o s1 l1 /\ exists t, l_W l' = l_W l1 ++ t).
  { intros N'. destruct (IH n y o N' F) as (s1 & l1 & W & P). exists s1, l1. split; [exact W|]. exact (prefix_trans _ _ _ P (proj2 (log_on _ _ _ _ S))). }
  pose proof S as S0. destruct S as [f q l v z S E|f p ic l a0 kp G W Fc Fe Ha Md|f p ic l v z h h' z0 a0 ch G S Eh Eh' D Nz W Fc Ha|f p ic l v z h h' z0 a0 G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a0 st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a0 why r Fa A Fs Ic|f q l m c0 d e c' w' G Fc Rc Lo A1 N1 A2 Le]; cbn [read_l write_l l_W] in *; try (exact (Old N)).
  - apply Old. unfold base_l, p', with_stream in N. cbn [l_W p_out] in N. rewrite Nat.eqb_refl, app_nil_r in N. exact N.
  - unfold base_l in N. cbn [l_W] in N. destruct (Nat.eqb_spec (length (p_out p')) (length (p_out p))) as [Q|Q]; [rewrite app_nil_r in N; exact (Old N)|]. destruct (nth_snoc _ _ _ _ N) as [N'|(-> & Ey)]; [exact (Old N')|]. injection Ey as -> ->.
    exists (Sst K f (HapInterim.Q p' (live p' ic))), (base_l p p' l). split; [|apply prefix_refl].
    assert (X : exists a o t, p_fcur p = Some a /\ p_heap p a = Some o /\ p_out p' = p_out p ++ t /\ (so_ch o = None \/ exists r why, so_ch o = Some (r, why) /\ t = hap_text (p_keep p) why r)).
    { destruct S; flat; try (destruct (Q eq_refl)); [exists a, (Strm_obj rq (Some (r, why))), (hap_text kp why r)|exists a, (Strm_obj rq None), t]; flat; (split; [reflexivity|]); (split; [assumption|]); (split; [reflexivity|]); [right; eauto|left; reflexivity]. }
    destruct X as (a & ob & t & Fa & Ho & Eo & Cc). exists (Sst K f (HapInterim.Q p ic)), l, a. split; [exact R|]. split; [reflexivity|]. split; [unfold base_l; cbn [l_W]; rewrite (proj2 (Nat.eqb_neq _ _) Q); reflexivity|]. split; [exact Fa|]. split; [exact S0|]. unfold p_of. cbn [s_q q_p ev_at]. rewrite Eo.
    assert (At : at_place (p_out p ++ t) (length (p_out p), length (p_out p ++ t)) = t) by (rewrite length_app; apply at_new). rewrite At. split; [reflexivity|]. rewrite Fa.
    destruct Cc as [Cc|(r & why & Cc & ->)].
    + assert (Z : l_fin l a = None); [|rewrite Z, Ho; exact Cc].
      destruct (nlog_any K Sg kf cap x (Sst K f (HapInterim.Q p ic)) l) as (Nl & _). destruct (Nl R) as (nn & Rn). destruct (owned _ _ _ _ _ _ _ _ Rn) as (_ & _ & T). pose proof (ts_ch _ _ _ T a ob Ho) as Ch. unfold Chan in Ch. rewrite Cc in Ch. destruct (l_fin l a); [destruct Ch|reflexivity].
    + destruct (record_carried _ _ a (r, why) R ltac:(unfold p_of; cbn [s_q q_p]; rewrite Ho; exact Cc)) as (m & -> & Cm). exists r, why. split; [exact Cm|reflexivity].
  - destruct (nth_snoc _ _ _ _ N) as [N'|(_ & Ey)]; [exact (Old N')|]. injection Ey as -> _. discriminate F.
Qed.
End CARRIED.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Variable rp : RProfile.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs us cx).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp).
Local Abbreviation g_ t := (gof K (t_e K t)).
Local Abbreviation wrote t := (l_W (h_l K (t_e K t))).
Local Abbreviation reads t := (l_R (h_l K (t_e K t))).
Local Abbreviation att t := (t_n K t).

Lemma events_step t t' : TStep t t' -> (exists a, reads t' = reads t ++ a) /\ (exists a, wrote t' = wrote t ++ a).
Proof.
  intros S. destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e]; try (split; apply prefix_refl). destruct S; cbn [h_l]; try (split; apply prefix_refl). eapply log_on; eassumption.
Qed.
Theorem events_on t t' : wait_on t t' -> (exists a, reads t' = reads t ++ a) /\ (exists a, wrote t' = wrote t ++ a).
Proof. intros W. induction W as [|t1 t2 W (A1 & A2) S E2]; [split; apply prefix_refl|]. destruct (events_step _ _ S) as (B1 & B2). split; eapply prefix_trans; eassumption. Qed.

(** The client's request [i], the message [k] to nginx and nginx's event [m]
    that the [p]-th thing written to the client belongs to: at every later
    state the same ones. *)
Local Abbreviation Fwd t := (HccWhose.Forwarded K qs (g_ t) (att t)).
Theorem whose_stays t t' p x m k : TRun t -> Env2 t -> wait_on t t' -> nth_error (wrote t) p = Some (x, Some m) -> Fwd t (ev_no x) k ->
  nth_error (wrote t') p = Some (x, Some m) /\ Fwd t' (ev_no x) k /\ HccWhose.GeneratedFor K K0 qs (g_ t') m k /\ HccWhose.DeliveredFor K (g_ t') x m (ev_no x).
Proof.
  intros R E W Ep (A & Fx). destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp _ _ R E W) as (R' & E'). destruct (events_on _ _ W) as (_ & (b & Eb)). assert (Ep' : nth_error (wrote t') p = Some (x, Some m)) by (rewrite Eb; exact (nth_old _ _ _ _ Ep)).
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t' R')) as (Od & _). pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t' R') as Nl.
  destruct (whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs us (g_ t') (att t') p x m Od Nl (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E')) Ep') as (k' & F' & G' & D').
  destruct (texts_on K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t t' R E W) as ((a & Ea) & _). unfold alog in Ea.
  assert (k' = k) as ->. { destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & So & _). destruct F' as (A' & _). apply (proj1 (NoDup_nth_error _) (sorted_nodup _ So)); [exact (nth_lt _ _ _ A')|]. rewrite A', Ea. symmetry. exact (nth_old _ _ _ _ A). }
  auto.
Qed.
(** Two of them are apart by their places, and stay so. *)
Theorem apart_stay t t' p p' x x' m m' : TRun t -> wait_on t t' -> Env2 t -> nth_error (wrote t) p = Some (x, Some m) -> nth_error (wrote t) p' = Some (x', Some m') -> p < p' ->
  m < m' /\ nth_error (wrote t') p = Some (x, Some m) /\ nth_error (wrote t') p' = Some (x', Some m').
Proof.
  intros R W E Ep Ep' L. destruct (events_on _ _ W) as (_ & (b & Eb)). rewrite Eb. split; [|split; apply nth_old; assumption].
  exact (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) Ep Ep' L).
Qed.
End GEN.
