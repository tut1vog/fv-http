(** * IV133 to IV139: the runs of the caller are runs of one request

    [HapDemux.DRun] is the caller in HAProxy's own state.  [RSem] is what a
    request is, in terms of the octets received and the stage calls only:
    no offset, no deletion, no congestion.  [demux_sem]: whatever the
    caller did, some [r] with [RSem] describes it ([Agrees]).

    [RSem] is wider than [HapIncObs.IncReq]: between two header calls the
    parser can also be put back to its start on a buffer that the undone
    parse rewrote ([PUndo], h1_postparse_req_hdrs, output_full).  The two
    are not the same because a wait and an undo differ: after an undo the
    next call is a first call, with the flags of Connection kept.  Runs
    without an undo are those of [IncRun] ([inc_point], [point_inc]).

    [RSem] goes no further back to the octets received than what is
    proved: [point_account] gives the position from which the buffer is the
    input. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux.
Import ListNotations.

(** ** A body call exists *)
Section BODY.
Variable T : hstages.

Definition stopped (q : hapreq) : Prop := BStop T q \/ q_state q = MData /\ q_curr q = 0%N /\ q_buf q = [].

Lemma body_ex : forall n q, length (q_buf q) <= n -> q_err q = None -> BInv q -> inbody (q_state q) ->
  exists ev q', BodyRun T q ev q' /\ ((exists s p, q_err q' = Some (s, p)) \/ q_err q' = None /\ BStop T q').
Proof.
  induction n as [|n IH]; intros q L E I B.
  - assert (Eb : q_buf q = []) by (destruct (q_buf q); [reflexivity|cbn in L; lia]).
    destruct B as [S|[S|S]].
    + exists [], q. split; [apply br_nil; exact I|right]. split; [exact E|]. left. apply wait_empty; auto.
    + destruct (N.eq_dec (q_curr q) 0) as [Z|Z].
      * eexists _, _. split; [apply br_end; try assumption; unfold BInv in I; rewrite S in I; destruct (hflag F_CHNK (q_flags q)); [exfalso; exact (I eq_refl Z)|reflexivity]|].
        right. split; [reflexivity|]. right. right. right. reflexivity.
      * exists [], q. split; [apply br_nil; exact I|right]. split; [exact E|]. apply wait_data; assumption.
    + exists [], q. split; [apply br_nil; exact I|right]. split; [exact E|]. left. apply wait_empty; auto.
  - assert (Next : forall ev q1, BodyRun T q ev q1 -> length (q_buf q1) <= n -> q_err q1 = None -> inbody (q_state q1) \/ q_state q1 = MTlr \/ q_state q1 = MDone ->
      exists ev q', BodyRun T q ev q' /\ ((exists s p, q_err q' = Some (s, p)) \/ q_err q' = None /\ BStop T q')).
    { intros ev q1 R L1 E1 [B1|B1].
      - destruct (IH q1 L1 E1 (proj1 (proj2 (proj2 R))) B1) as (ev2 & q2 & R2 & D). exists (ev ++ ev2), q2. split; [exact (br_app _ _ _ _ _ _ R R2)|exact D].
      - exists ev, q1. split; [exact R|]. right. split; [exact E1|]. right. right. exact B1. }
    destruct B as [S|[S|S]].
    + destruct (size_ret_ex (q_buf q)) as (r & m & R). destruct (Z.lt_trichotomy r 0) as [N|[N|N]].
      * eexists _, _. split; [eapply br_size_err0; eassumption|]. left. do 2 eexists. reflexivity.
      * exists [], q. split; [apply br_nil; exact I|right]. split; [exact E|]. eapply wait_size; eassumption.
      * pose proof (br_size T q r m E S R N) as Q. apply (Next _ _ Q); cbn [q_set q_buf q_err q_state]; [|reflexivity|destruct (m =? 0)%N; [auto|left; right; left; reflexivity]].
        rewrite length_skipn. lia.
    + destruct (N.eq_dec (q_curr q) 0) as [Z|Z].
      * eexists _, _. split; [apply br_end; try assumption; unfold BInv in I; rewrite S in I; destruct (hflag F_CHNK (q_flags q)); [exfalso; exact (I eq_refl Z)|reflexivity]|].
        right. split; [reflexivity|]. right. right. right. reflexivity.
      * destruct (q_buf q) as [|a y] eqn:Eb.
        { exists [], q. split; [apply br_nil; exact I|right]. split; [exact E|]. apply wait_data; assumption. }
        set (k := Nat.min (length (q_buf q)) (N.to_nat (q_curr q))).
        assert (K1 : 0 < k) by (unfold k; rewrite Eb; cbn [length]; lia).
        pose proof (br_data T q k E S K1 ltac:(unfold k; lia) ltac:(unfold k; lia)) as Q.
        apply (Next _ _ Q); cbn [q_set q_buf q_err q_state]; [rewrite length_skipn, Eb; cbn [length] in *; lia|reflexivity|].
        destruct (_ =? 0)%N; [destruct (hflag _ _)|]; unfold inbody; auto.
    + destruct (crlf_ret_ex (q_buf q)) as (r & R). destruct (Z.lt_trichotomy r 0) as [N|[N|N]].
      * eexists _, _. split; [eapply br_crlf_err0; eassumption|]. left. do 2 eexists. reflexivity.
      * exists [], q. split; [apply br_nil; exact I|right]. split; [exact E|]. eapply wait_crlf; eassumption.
      * pose proof (br_crlf T q r I E S R N) as Q. apply (Next _ _ Q); cbn [q_set q_buf q_err q_state]; [|reflexivity|left; left; reflexivity].
        rewrite length_skipn. lia.
Qed.
End BODY.

Section SEM.
Variable K : Type.
Variables (Kok : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
Hypothesis OK : IncOk K Kok C.
(** The flags an undone parse leaves are ones a request can begin with. *)
Hypothesis UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b.
Local Notation kz := (sv_keep K (is_first K C)).
Hypothesis KZ : Kok kz.
Hypothesis FIT : forall k, Kok k -> HeadFit (whole K C k).
Local Notation is_call := (is_call K C).
Local Notation T := (whole K C kz).

(** ** What a request is *)

(** Between two header calls: [h] received, [b] in the buffer, [s] saved.
    [m]: from there on the buffer is as received. *)
Inductive HPoint : octs -> octs -> isave K -> nat -> Prop :=
| PBegin b : HPoint b b (is_first K C) 0
| PRecv h b s m d : HPoint h b s m -> HPoint (h ++ d) (b ++ d) s m
| PWait h b s m s' b' : HPoint h b s m -> is_call s b (InWait K s' b') -> HPoint h b' s' (length b)
| PUndo h b s m n st fl len l hs b' k : rk fl = Some k -> HPoint h b s m -> is_call s b (InDone K n st fl len l hs b') ->
    HPoint h b' (ISave K 0 0 k) (Nat.max m n).

(** Past the header section: the call that finished it, then a run of the
    body and trailer stages. *)
Inductive QAt (h : octs) (q : hapreq) : Prop :=
| QA h0 b s m n st fl len l hs b' evs : HPoint h0 b s m -> is_call s b (InDone K n st fl len l hs b') ->
    HapRun T (head_req n st fl len l hs b') evs q -> h = h0 ++ h_recvd evs -> QAt h q.

Inductive rres :=
| RHead (b : octs) (s : isave K)       (* the header section has not ended *)
| RHeadErr (k p : nat)                 (* it was refused *)
| RReq (q : hapreq).                   (* it has ended: the request, in whatever state *)

Inductive RSem (h : octs) : rres -> Prop :=
| RSHead b s m : HPoint h b s m -> RSem h (RHead b s)
| RSErr b s m k p : HPoint h b s m -> is_call s b (InErr K k p) -> RSem h (RHeadErr k p)
| RSReq q : QAt h q -> RSem h (RReq q).

Theorem point_account h b s m : HPoint h b s m ->
  is_inv K C s b /\ length b = length h /\ m <= length h /\ skipn m b = skipn m h.
Proof.
  induction 1 as [b|h b s m d _ (I & L & M & E)|h b s m s' b' _ (I & L & M & E) Hc|h b s m n st fl len l hs b' k0 Hu _ (I & L & M & E) Hc].
  - split; [exact (ic_first _ _ _ OK b)|]. split; [reflexivity|]. split; [lia|reflexivity].
  - split; [exact (ic_recv _ _ _ OK _ _ d I)|]. rewrite !length_app, !skipn_app, E, L. split; [reflexivity|]. split; [lia|reflexivity].
  - destruct (ic_wait _ _ _ OK _ _ _ _ I Hc) as (I' & L' & _). split; [exact I'|]. split; [lia|]. split; [lia|]. rewrite !skipn_all2; [reflexivity|lia..].
  - destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I Hc) as (k & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (Lb & Sb).
    assert (Hh : st_head (whole K C k) b (HrDone n st fl len l hs)) by (exists b'; exact Hp).
    pose proof (head_bound _ (ic_whole _ _ _ OK k Hk) _ _ _ _ _ _ _ Hh) as Hn.
    split; [exact (UNDO _ _ _ Hu)|]. split; [lia|]. split; [lia|].
    assert (Sk : forall (y : octs) j, j <= Nat.max m n -> skipn (Nat.max m n) y = skipn (Nat.max m n - j) (skipn j y)).
    { intros y j Hj. rewrite skipn_skipn. f_equal. lia. }
    rewrite (Sk b' n ltac:(lia)), Sb, <- (Sk b n ltac:(lia)), (Sk b m ltac:(lia)), E, <- (Sk h m ltac:(lia)). reflexivity.
Qed.

(** Without an undo these are the points of [HapInc]. *)
Lemma inc_point p : IncRun K C p -> exists m, HPoint (ip_hist K p) (ip_buf K p) (ip_sv K p) m.
Proof.
  induction 1 as [b|h b s d _ (m & IH)|h b s s' b' _ (m & IH) Hc]; cbn [ip_hist ip_buf ip_sv] in *; eexists; [constructor|constructor; exact IH|econstructor; eassumption].
Qed.

Lemma point_inc h b s m : (forall fl, rk fl = None) -> HPoint h b s m -> IncRun K C (IPoint K h b s).
Proof. intros N. induction 1 as [b|h b s m d _ IH|h b s m s' b' _ IH Hc|h b s m n st fl len l hs b' k Hu]; [constructor|constructor; exact IH|econstructor; eassumption|rewrite N in Hu; discriminate Hu]. Qed.

(** ** The request goes on *)
Lemma qat_app h q evs q' : QAt h q -> HapRun T q evs q' -> QAt (h ++ h_recvd evs) q'.
Proof.
  intros [h0 b s m n st fl len l hs b' ev0 P Hc R ->] H. econstructor; [exact P|exact Hc|exact (hrun_app _ _ _ _ _ _ R H)|].
  unfold h_recvd. rewrite flat_map_app, app_assoc. reflexivity.
Qed.
Lemma qat_step h q e q' : QAt h q -> HStage T q e q' -> QAt (h ++ hev_recv e) q'.
Proof.
  intros Q H. pose proof (qat_app h q [e] q' Q (HRunS T q [] q e q' (HRun0 T q) H)) as R. cbn in R. rewrite app_nil_r in R. exact R.
Qed.
Lemma qat_body h q ev q' : QAt h q -> BodyRun T q ev q' -> QAt h q'.
Proof.
  intros Q (R & V & _). pose proof (qat_app _ _ _ _ Q R) as H. unfold h_recvd in H. rewrite V, app_nil_r in H. exact H.
Qed.

(** Such a request is a run of [HapState] from the buffer as it was when
    the header section finished. *)
Theorem qat_run h q : QAt h q -> exists k h0 b s m n l hs evs,
  Kok k /\ HPoint h0 b s m /\ h = h0 ++ h_recvd evs /\ 0 < n <= length b /\ HapRun (whole K C k) (hapreq0 b) (EvHead (firstn n b) l hs :: evs) q /\ (forall j, q_state q <> MHdr j).
Proof.
  intros [h0 b s m n st fl len l hs b' evs P Hc R ->]. destruct (point_account _ _ _ _ P) as (I & _).
  destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I Hc) as (k & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (Lb & Sb).
  assert (Hh : st_head (whole K C k) b (HrDone n st fl len l hs)) by (exists b'; exact Hp).
  pose proof (head_bound _ (ic_whole _ _ _ OK k Hk) _ _ _ _ _ _ _ Hh) as Hn.
  assert (St : head_next st fl len) by (eapply (head_state _ (ic_whole _ _ _ OK k Hk)); exists b'; exact Hp).
  assert (N : forall j, st <> MHdr j) by (intros j E; subst st; exact St).
  destruct (run_whole K C kz k (head_req n st fl len l hs b') evs q N R) as (R' & N').
  exists k, h0, b, s, m, n, l, hs, evs. split; [exact Hk|]. split; [exact P|]. split; [reflexivity|]. split; [exact Hn|]. split; [|exact N'].
  change (EvHead (firstn n b) l hs :: evs) with ([EvHead (firstn n b) l hs] ++ evs). eapply hrun_app; [|exact R'].
  unfold head_req. rewrite Sb. eapply (HRunS _ _ []); [constructor|]. eapply SHead with (k := 0); [reflexivity|reflexivity|]. exists b'. exact Hp.
Qed.

Lemma qat_ready h q : QAt h q -> in_body (q_state q) -> BReady q.
Proof.
  intros Q B. destruct (qat_run h q Q) as (k & h0 & b & s & m & n & l & hs & evs & Hk & _ & _ & _ & R & _).
  exact (run_ready _ (ic_whole _ _ _ OK k Hk) (FIT k Hk) _ _ _ R B).
Qed.

(** A finished request: its parts, in the buffer, and the octets received. *)
Theorem qat_done h q : QAt h q -> q_state q = MDone -> exists k h0 b s m more c w st len l,
  Kok k /\ h = h0 ++ more /\ HPoint h0 b s m /\ (m <= length c -> skipn (length c) h = w ++ q_buf q) /\
  HHead (whole K C k) c st (q_flags q) len l (q_hdrs q) /\ q_line q = Some l /\ b ++ more = c ++ w ++ q_buf q /\
  HBody (whole K C k) (q_flags q) len st w (q_data q) (q_tlrs q).
Proof.
  intros Q D. destruct (qat_run h q Q) as (k & h0 & b & s & m & n & l0 & hs & evs & Hk & P & -> & _ & R & _).
  destruct (hrun_done _ (ic_whole _ _ _ OK k Hk) _ _ _ R D) as (c & w & st & len & l & H1 & H2 & _ & H4 & H5).
  change (h_recvd (EvHead (firstn n b) l0 hs :: evs)) with (h_recvd evs) in H4.
  exists k, h0, b, s, m, (h_recvd evs), c, w, st, len, l. do 3 (split; [assumption || reflexivity|]). split; [|auto].
  intros Hm. destruct (point_account _ _ _ _ P) as (_ & L & _ & E).
  assert (Ec : skipn (length c) (b ++ h_recvd evs) = w ++ q_buf q) by (rewrite H4, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  rewrite <- Ec, !skipn_app, L. f_equal. replace (length c) with ((length c - m) + m) by lia. rewrite <- !skipn_skipn, E. reflexivity.
Qed.

(** ** The caller *)
Local Notation dst := (dst K).
Local Notation DStep := (DStep K C rk cap).
Local Notation DRun := (DRun K C rk cap).
Local Notation d_recvd := (d_recvd K).
Local Notation d_view := (d_view K).

Definition offs (o : dloc) : nat := match o with LOut => 0 | LLoop t | LLeave t _ => t end.

(** How the caller's state is described by a result.  Of a refused request
    only what was handed on before the failed call is not stated: the
    start line and the fields are. *)
Definition Agrees (x : dloc * dst) (r : rres) : Prop :=
  let '(o, w) := x in
  match d_stat K w with
  | DRefuse s p =>
      match r with
      | RHeadErr k j => s = MHdr k /\ p = j /\ d_line K w = None
      | RReq q => q_err q = Some (s, p) /\ q_line q = d_line K w /\ q_hdrs q = d_hdrs K w
      | RHead _ _ => False
      end
  | DLimit =>
      match r with
      | RHead _ _ => d_line K w = None /\ d_hdrs K w = [] /\ d_data K w = [] /\ d_tlrs K w = []
      | RReq q => q_err q = None /\ q_state q = d_st K w /\ (q_state q = MSize \/ q_state q = MTlr) /\ q_line q = d_line K w /\ q_hdrs q = d_hdrs K w /\ q_data q = d_data K w
      | RHeadErr _ _ => False
      end
  | st =>
      match r with
      | RHead b s => offs o = 0 /\ b = d_buf K w /\ d_st K w = MHdr (sv_st K s) /\ sv_next K s = d_next K w /\ sv_keep K s = d_keep K w /\
          d_line K w = None /\ d_hdrs K w = [] /\ d_data K w = [] /\ d_tlrs K w = [] /\ st <> DBlk
      | RReq q => q = d_view w (offs o) /\ (st = DBlk -> q_state q = MDone)
      | RHeadErr _ _ => False
      end
  end.

Lemma view_ext w w' t t' : d_view w t = d_view w' t' -> forall q, q = d_view w t -> q = d_view w' t'.
Proof. intros <- q H. exact H. Qed.

(** In a call nothing has ended yet, but for a complete request. *)
Definition LocOk (x : dloc * dst) : Prop :=
  match fst x with LOut => True | LLoop _ => d_stat K (snd x) = DGo | LLeave _ _ => d_stat K (snd x) = DGo \/ d_stat K (snd x) = DBlk end.
Lemma body_stat w t rb ev w' : BodyCall K C cap w t rb ev w' -> d_stat K w' = d_stat K w.
Proof. intros (q' & _ & _ & _ & (d & -> & _) & _). reflexivity. Qed.
Lemma loc_step x e y : LocOk x -> DStep x e y -> LocOk y.
Proof.
  unfold LocOk. intros L St. destruct St; cbn [fst snd d_stat set_stat set_hdr set_req set_tlr set_buf] in *; auto.
  rewrite (body_stat _ _ _ _ _ H0). destruct (d_st K w'); auto.
Qed.
Lemma loc_run b tr x : DRun b tr x -> LocOk x.
Proof. induction 1 as [L|tr x e y R IH St]; [exact I|exact (loc_step _ _ _ IH St)]. Qed.

(** What a step does to the description. *)
Lemma agree_step h x e y r : LocOk x -> RSem h r -> Agrees x r -> DStep x e y -> exists r', RSem (h ++ dev_recv K e) r' /\ Agrees y r'.
Proof.
  intros Lo R A St.
  assert (Same : dev_recv K e = [] -> Agrees y r -> exists r', RSem (h ++ dev_recv K e) r' /\ Agrees y r').
  { intros -> Q. exists r. rewrite app_nil_r. auto. }
  (* the header state gives the point *)
  assert (Hd : forall o w k, x = (o, w) -> d_st K w = MHdr k -> d_stat K w = DGo -> exists m,
     HPoint h (d_buf K w) (d_sv K k w) m /\ offs o = 0 /\ d_line K w = None /\ d_hdrs K w = [] /\ d_data K w = [] /\ d_tlrs K w = []).
  { intros o w k -> S G. unfold Agrees in A. rewrite G in A. destruct r as [b s|k' p|q]; [|destruct A|].
    - destruct A as (O & -> & S' & N & Kp & L1 & L2 & L3 & L4 & _). rewrite S' in S. injection S as <-.
      inversion R as [b s0 m P| |]; subst. exists m. split; [|auto]. unfold d_sv. rewrite <- N, <- Kp. destruct s; exact P.
    - exfalso. destruct A as (-> & _). inversion R as [| |q Q]; subst. destruct (qat_run _ _ Q) as (? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & N). exact (N k S). }
  assert (Bd : forall o w, x = (o, w) -> (forall k, d_st K w <> MHdr k) -> d_stat K w = DGo -> QAt h (d_view w (offs o))).
  { intros o w -> S G. unfold Agrees in A. rewrite G in A. destruct r as [b s|k' p|q]; [|destruct A|].
    - exfalso. destruct A as (_ & _ & S' & _). exact (S _ S').
    - destruct A as (-> & _). inversion R; assumption. }
  (* a body call *)
  assert (Body : forall w t rb ev w', x = (LLoop t, w) -> inbody (d_st K w) -> d_stat K w = DGo -> BodyCall K C cap w t rb ev w' -> exists q', QAt h q' /\
     d_stat K w' = DGo /\ d_line K w' = q_line q' /\ d_hdrs K w' = q_hdrs q' /\ d_st K w' = q_state q' /\ (q_err q' = None -> d_data K w' = q_data q' /\ q' = d_view w' (t + length (b_used ev))) /\
     match rb with RdOk u => q_err q' = None /\ u = length (b_used ev) | RdErr s p => q_err q' = Some (s, p) | RdLimit => q_err q' = None /\ q_state q' = MSize end).
  { intros w t rb ev w' -> B G (q' & Br & Lb & Sb & (d & Ew & Hd') & X). exists q'.
    assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; rewrite Q in B; destruct B as [B|[B|B]]; discriminate B).
    split; [exact (qat_body _ _ _ _ (Bd _ _ eq_refl N G) Br)|]. pose proof Br as (_ & _ & _ & _ & Dq & Fq & Nq & Lq & Hq & Tq).
    rewrite Ew. cbn [d_stat d_line d_hdrs d_st d_data set_body]. cbn [d_view q_line q_hdrs q_flags q_next q_tlrs q_data] in Lq, Hq, Fq, Nq, Tq, Dq.
    split; [exact G|]. split; [congruence|]. split; [congruence|]. split; [reflexivity|].
    split; [|destruct rb; [destruct X as (X1 & X2 & _); auto|exact X|destruct X as (X1 & _ & _ & _ & X2 & _); auto]].
    intros E0. rewrite (Hd' E0), Dq. split; [reflexivity|].
    unfold HapDemux.d_view. cbn [d_st d_flags d_curr d_body d_next d_buf d_line d_hdrs d_data d_tlrs set_body]. rewrite Sb, <- Fq, <- Nq, <- Lq, <- Hq, <- Tq, <- Dq, <- E0. destruct q'; reflexivity. }
  destruct St; unfold LocOk in Lo; cbn [fst snd] in Lo.
  - (* XRecv *) destruct H as [G|G].
    + unfold Agrees in A. rewrite G in A. destruct r as [b s|k' p|q]; [|destruct A|].
      * destruct A as (O & -> & A). inversion R as [b s0 m P| |]; subst. eexists. split; [eapply RSHead; apply PRecv; exact P|].
        unfold Agrees. cbn [d_stat set_buf d_buf d_st d_next d_keep d_line d_hdrs d_data d_tlrs]. rewrite G. auto.
      * destruct A as (-> & _). inversion R as [| |q Q]; subst. eexists. split; [apply RSReq; exact (qat_step _ _ _ _ Q (SRecv T (d_view w 0) d eq_refl))|].
        unfold Agrees. cbn [d_stat set_buf]. rewrite G. split; [reflexivity|discriminate].
    + unfold Agrees in A. rewrite G in A. destruct r as [b s|k' p|q]; [destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|destruct A|].
      destruct A as (-> & A). inversion R as [| |q Q]; subst. eexists. split; [apply RSReq; exact (qat_step _ _ _ _ Q (SRecv T (d_view w 0) d eq_refl))|].
      unfold Agrees. cbn [d_stat set_buf]. rewrite G. split; [reflexivity|]. intros _. exact (A eq_refl).
  - (* XEos *) apply Same; [reflexivity|exact A].
  - (* XReset *) apply Same; [reflexivity|]. unfold Agrees in *. rewrite H in A. cbn [d_stat set_stat]. destruct r as [b s|k' p|q]; [|destruct A|].
    + destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). repeat (split; [assumption|]). discriminate.
    + split; [exact (proj1 A)|discriminate].
  - (* XFwd *) assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; congruence).
    pose proof (Bd _ _ eq_refl N H) as Q. cbn [offs] in Q. pose proof (qat_step _ _ _ _ Q (SRecv T (d_view w 0) d eq_refl)) as Q1. cbn [hev_recv] in Q1.
    match type of Q1 with QAt _ ?q1 => assert (L : length x <= length (q_buf q1)) by (cbn [q_buf d_view skipn]; rewrite H4, length_app; lia);
      pose proof (SData T q1 (length x) eq_refl H2 ltac:(destruct x; [congruence|cbn [length]; lia]) L H6) as S1 end.
    pose proof (qat_step _ _ _ _ Q1 S1) as Q2. cbn [hev_recv] in Q2. rewrite app_nil_r in Q2.
    eexists. split; [apply RSReq; exact Q2|]. unfold Agrees. cbn [d_stat set_body]. rewrite H. split; [|discriminate].
    unfold HapDemux.d_view. cbn [offs d_st d_flags d_curr d_body d_next d_buf d_line d_hdrs d_data d_tlrs set_body q_state q_flags q_curr q_body q_next q_buf q_line q_hdrs q_data q_tlrs skipn].
    rewrite H4, skipn_app, skipn_all, Nat.sub_diag, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
  - apply Same; [reflexivity|exact A].
  - apply Same; [reflexivity|exact A].
  - apply Same; [reflexivity|exact A].
  - (* XHeadWait *) destruct (Hd _ _ _ eq_refl H Lo) as (m & P & O & L1 & L2 & L3 & L4). cbn [offs] in O. subst t. cbn [skipn] in H1.
    rewrite app_nil_r. eexists. split; [eapply RSHead; eapply PWait; [exact P|exact H1]|]. unfold Agrees. cbn [d_stat set_hdr]. rewrite Lo.
    cbn. repeat (split; [assumption || reflexivity|]). discriminate.
  - (* XHeadLimit *) destruct (Hd _ _ _ eq_refl H Lo) as (m & P & O & L1 & L2 & L3 & L4). subst t. cbn [skipn] in H1.
    rewrite app_nil_r. eexists. split; [eapply RSHead; eapply PWait; [exact P|exact H1]|]. cbn. auto.
  - (* XHeadErr *) destruct (Hd _ _ _ eq_refl H Lo) as (m & P & O & L1 & L2 & L3 & L4). cbn [offs] in O. subst t. cbn [skipn] in H1.
    rewrite app_nil_r. eexists. split; [eapply RSErr; [exact P|exact H1]|]. cbn. auto.
  - (* XHead *) destruct (Hd _ _ _ eq_refl H Lo) as (m & P & O & L1 & L2 & L3 & L4). cbn [offs] in O. subst t. cbn [skipn] in H1.
    eexists. split; [apply RSReq; eapply (QA _ _ _ _ _ _ _ _ _ _ _ _ _ [] P H1); [constructor|reflexivity]|].
    unfold Agrees. cbn [d_stat set_req]. rewrite Lo. split; [reflexivity|discriminate].
  - (* XHeadUndo *) destruct (Hd _ _ _ eq_refl H0 Lo) as (m & P & O & L1 & L2 & L3 & L4). cbn [offs] in O. subst t. cbn [skipn] in H2.
    rewrite app_nil_r. eexists. split; [eapply RSHead; eapply PUndo; [exact H|exact P|exact H2]|]. unfold Agrees. cbn [d_stat set_hdr]. rewrite Lo.
    cbn. repeat (split; [assumption || reflexivity|]). discriminate.
  - (* XHeadBig *) destruct (Hd _ _ _ eq_refl H Lo) as (m & P & O & L1 & L2 & L3 & L4).
    rewrite app_nil_r. eexists. split; [eapply RSHead; exact P|]. cbn. auto.
  - (* XBody *) destruct (Body _ _ _ _ _ eq_refl H Lo H0) as (q' & Q & G & _ & _ & _ & D & E0 & ->). destruct (D E0) as (_ & Ev).
    rewrite app_nil_r. eexists. split; [apply RSReq; exact Q|]. unfold Agrees. rewrite G. split; [|discriminate]. rewrite Ev at 1. destruct (d_st K w'); reflexivity.
  - (* XBodyErr *) destruct (Body _ _ _ _ _ eq_refl H Lo H0) as (q' & Q & G & Ll & Lh & _ & _ & E0).
    rewrite app_nil_r. eexists. split; [apply RSReq; exact Q|]. cbn. auto.
  - (* XBodyLimit *) destruct (Body _ _ _ _ _ eq_refl H Lo H0) as (q' & Q & G & Ll & Lh & Ls & D & E0 & Es). destruct (D E0) as (Dd & _).
    rewrite app_nil_r. eexists. split; [apply RSReq; exact Q|]. cbn. auto 9.
  - apply Same; [reflexivity|exact A].
  - apply Same; [reflexivity|exact A].
  - apply Same; [reflexivity|exact A].
  - (* XTlrLimit *) assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; congruence).
    pose proof (Bd _ _ eq_refl N Lo) as Q. rewrite app_nil_r. eexists. split; [apply RSReq; exact Q|]. cbn. auto 9.
  - (* XTlrErr *) assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; congruence).
    pose proof (Bd _ _ eq_refl N Lo) as Q. eexists. split; [apply RSReq; exact (qat_step _ _ _ _ Q (STlrErr T (d_view w t) p eq_refl H H1))|].
    cbn. rewrite H. auto.
  - (* XTlr *) assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; congruence).
    pose proof (Bd _ _ eq_refl N Lo) as Q. eexists. split; [apply RSReq; exact (qat_step _ _ _ _ Q (STlr T (d_view w t) n ts eq_refl H H1))|].
    unfold Agrees. cbn [d_stat set_tlr]. rewrite Lo. split; [|discriminate]. unfold HapDemux.d_view. cbn. rewrite skipn_skipn, (Nat.add_comm n t). reflexivity.
  - (* XTlrBig *) assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; congruence).
    pose proof (Bd _ _ eq_refl N Lo) as Q. rewrite app_nil_r. eexists. split; [apply RSReq; exact Q|]. cbn. auto 9.
  - (* XDone *) assert (N : forall k, d_st K w <> MHdr k) by (intros k Q; congruence).
    pose proof (Bd _ _ eq_refl N Lo) as Q. rewrite app_nil_r. eexists. split; [apply RSReq; exact Q|]. cbn. auto.
  - (* XLeave *) apply Same; [reflexivity|].
    assert (V : d_view (let w1 := set_buf K w (skipn t (d_buf K w)) in match d_st K w with MHdr _ => w1 | _ => set_sc K w1 end) 0 = d_view w t) by (cbv zeta; destruct (d_st K w); reflexivity).
    assert (V2 : d_stat K (let w1 := set_buf K w (skipn t (d_buf K w)) in match d_st K w with MHdr _ => w1 | _ => set_sc K w1 end) = d_stat K w) by (cbv zeta; destruct (d_st K w); reflexivity).
    unfold Agrees in *. rewrite V2. cbn [offs] in *. destruct Lo as [G|G]; rewrite G in *; (destruct r as [b s|k' p|q]; [|exact A|rewrite V; exact A]);
      destruct A as (O & Eb & Es & A); subst t; rewrite Es; cbn; auto.
  - (* XLeaveCut *) apply Same; [reflexivity|]. unfold Agrees in *. cbn [offs d_stat set_stat] in *.
    destruct Lo as [G|G]; rewrite G in A; (destruct r as [b s|k' p|q]; [destruct A as (O & Eb & Es & A1 & A2 & A3 & A4 & A5 & A6 & A7); subst t; cbn; repeat (split; [assumption || reflexivity|]); discriminate|exact A|split; [exact (proj1 A)|discriminate]]).
  - (* XNoStream *) apply Same; [reflexivity|]. unfold Agrees in *. cbn [offs d_stat set_stat] in *.
    destruct Lo as [G|G]; rewrite G in A; (destruct r as [b s|k' p|q]; [exfalso; destruct A as (_ & _ & Es & _); exact (H _ Es)|exact A|split; [exact (proj1 A)|discriminate]]).
Qed.

Theorem demux_sem b tr x : DRun b tr x -> exists r, RSem (b ++ d_recvd tr) r /\ Agrees x r.
Proof.
  induction 1 as [L|tr x e y R IH St].
  - cbn. rewrite app_nil_r. exists (RHead b (is_first K C)). split; [eapply RSHead; constructor|]. cbn. repeat (split; [reflexivity|]). discriminate.
  - destruct IH as (r & Rs & A). destruct (agree_step _ _ _ _ _ (loc_run _ _ _ R) Rs A St) as (r' & Rs' & A'). exists r'. split; [|exact A'].
    unfold HapDemux.d_recvd in *. rewrite flat_map_app, app_assoc. cbn [flat_map]. rewrite app_nil_r. exact Rs'.
Qed.

(** ** A call comes back *)

(** What a header call that finished leaves. *)
Lemma done_next h b s m n st fl len l hs b' : HPoint h b s m -> is_call s b (InDone K n st fl len l hs b') -> head_next st fl len.
Proof.
  intros P Hc. destruct (point_account _ _ _ _ P) as (I & _). destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I Hc) as (k & Hk & Hp).
  eapply (head_state _ (ic_whole _ _ _ OK k Hk)). exists b'. exact Hp.
Qed.

Definition srank (s : hmst) : nat := match s with MHdr _ => 5 | MSize | MData | MCrlf => 4 | MTlr => 3 | MDone => 2 end.
Definition rank (x : dloc * dst) : nat := match fst x with LOut => 0 | LLeave _ _ => 1 | LLoop _ => srank (d_st K (snd x)) end.

(** What a reachable header state is. *)
Lemma run_header b tr o w k : DRun b tr (o, w) -> d_st K w = MHdr k -> (d_stat K w = DGo \/ d_stat K w = DBlk) ->
  offs o = 0 /\ exists m, HPoint (b ++ d_recvd tr) (d_buf K w) (d_sv K k w) m.
Proof.
  intros R S G. destruct (demux_sem _ _ _ R) as (r & Rs & A). unfold Agrees in A.
  assert (A' : match r with
      | RHead b0 s => offs o = 0 /\ b0 = d_buf K w /\ d_st K w = MHdr (sv_st K s) /\ sv_next K s = d_next K w /\ sv_keep K s = d_keep K w
      | RReq q => q = d_view w (offs o) | RHeadErr _ _ => False end) by (destruct G as [G|G]; rewrite G in A; destruct r; tauto).
  destruct r as [b0 s|k' p|q]; [|destruct A'|].
  - destruct A' as (O & -> & S' & N & Kp). split; [exact O|]. rewrite S' in S. injection S as <-. inversion Rs as [b1 s0 m P| |]; subst.
    exists m. unfold d_sv. rewrite <- N, <- Kp. destruct s; exact P.
  - exfalso. subst q. inversion Rs as [| |q Q]; subst. destruct (qat_run _ _ Q) as (? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & N). exact (N k S).
Qed.

(** The offset stays in the buffer, so what a return deletes is there. *)
Theorem offs_in b tr o w : DRun b tr (o, w) -> offs o <= length (d_buf K w).
Proof.
  intros R. remember (o, w) as x eqn:E. revert o w E. induction R as [L|tr x e y R IH St]; intros o w E; [injection E as <- <-; cbn; lia|].
  pose proof (loc_run _ _ _ R) as Lo. pose proof (fun o0 w0 => IH o0 w0) as IH'.
  destruct St; unfold LocOk in Lo; cbn [fst snd] in Lo; injection E as <- <-; cbn [offs]; try lia;
    pose proof (IH' _ _ eq_refl) as Lt; cbn [offs] in Lt; cbn [d_buf set_hdr set_req set_tlr set_stat]; try exact Lt.
  - destruct (run_header _ _ _ _ _ R H (or_introl Lo)) as (Ot & m & P). cbn [offs] in Ot. subst t. lia.
  - destruct (run_header _ _ _ _ _ R H (or_introl Lo)) as (Ot & m & P). cbn [offs] in Ot. subst t. cbn [skipn] in H1.
    destruct (point_account _ _ _ _ P) as (I & _). destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I H1) as (k0 & Hk & Hp).
    destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (Lb & _). assert (Hh : st_head (whole K C k0) (d_buf K w0) (HrDone n st fl len l hs)) by (exists b0; exact Hp).
    pose proof (head_bound _ (ic_whole _ _ _ OK k0 Hk) _ _ _ _ _ _ _ Hh). cbn [firstn app]. lia.
  - destruct (run_header _ _ _ _ _ R H0 (or_introl Lo)) as (Ot & m & P). cbn [offs] in Ot. subst t. lia.
  - destruct H0 as (q' & (_ & _ & _ & A & _) & Lb & _ & _ & (_ & -> & _)). apply (f_equal (@length byte)) in A.
    cbn [q_buf d_view] in A. rewrite length_skipn, length_app in A. destruct (d_st K w'); cbn [offs]; lia.
  - pose proof (tlr_bound _ (ic_whole _ _ _ OK _ KZ) _ _ _ H1) as B. rewrite length_skipn in B. lia.
Qed.

(** Every step of a call brings it closer to its return: no more than five
    steps, whatever the stages answer. *)
Theorem call_decr b tr x e y : DRun b tr x -> fst x <> LOut -> DStep x e y -> rank y < rank x.
Proof.
  intros R O St. pose proof (loc_run _ _ _ R) as Lo.
  destruct St; unfold LocOk in Lo; cbn [fst snd] in Lo, O; try congruence; unfold rank; cbn [fst snd d_st set_req set_tlr]; try rewrite H; try (cbn; lia).
  - destruct (run_header _ _ _ _ _ R H (or_introl Lo)) as (Ot & m & P). cbn [offs] in Ot. subst t. pose proof (done_next _ _ _ _ _ _ _ _ _ _ _ P H1) as N.
    destruct st; cbn in *; try lia; contradiction.
  - rewrite H0. cbn. lia.
  - destruct H as [S|[S|S]]; rewrite S; destruct (d_st K w'); cbn; lia.
  - destruct H as [S|[S|S]]; rewrite S; cbn; lia.
  - destruct H as [S|[S|S]]; rewrite S; cbn; lia.
Qed.

(** And there is always such a step, which is neither the environment's nor
    an abstract exit, when the stages answer.  It says that a normal step
    exists, not that the abstract exits are closed: see [step_ground]. *)
Hypothesis TOT : forall s b, is_inv K C s b -> exists r, is_call s b r.
Hypothesis TLR : forall x, exists r, is_tlr K C x r.

Theorem call_next b tr x : DRun b tr x -> fst x <> LOut -> exists e y, DStep x e y /\ dev_env K e = false /\ e <> DNoStream K /\ (forall c, e <> DRoom K c).
Proof.
  intros R O. pose proof (loc_run _ _ _ R) as Lo. destruct x as [[|t|t c] w]; [exfalso; apply O; reflexivity| |]; unfold LocOk in Lo; cbn [fst snd] in Lo.
  - assert (Full : {isfull cap (d_buf K w)} + {~ isfull cap (d_buf K w)}) by apply le_dec.
    assert (Bod : inbody (d_st K w) -> exists e y, DStep (LLoop t, w) e y /\ dev_env K e = false /\ e <> DNoStream K /\ (forall c, e <> DRoom K c)).
    { intros B. destruct (demux_sem _ _ _ R) as (r & Rs & A). unfold Agrees in A. rewrite Lo in A.
      destruct r as [b0 s|k' p|q]; [exfalso; destruct A as (_ & _ & S' & _); rewrite S' in B; destruct B as [B|[B|B]]; discriminate B|destruct A|].
      destruct A as (-> & _). inversion Rs as [| |q Q]; subst. cbn [offs] in Q.
      destruct (qat_ready _ _ Q B) as (Bi & _).
      destruct (body_ex T _ (d_view w t) (le_n _) eq_refl Bi B) as (ev & q' & Br & E).
      set (w1 := set_body K w (q_state q') (q_curr q') (q_body q') (d_data K w ++ b_pay ev) (d_buf K w)).
      assert (Sk : skipn (t + length (b_used ev)) (d_buf K w) = q_buf q').
      { destruct Br as (_ & _ & _ & Eb & _). cbn [q_buf HapDemux.d_view] in Eb. rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
      assert (Bc : forall rb, match rb with
          | RdOk u => q_err q' = None /\ u = length (b_used ev) /\ (BStop T q' \/ q_state q' = MData /\ q_curr q' = 0%N /\ q_buf q' = []) /\ ~ (u = 0 /\ t = 0 /\ isfull cap (d_buf K w) /\ q_state q' = MSize)
          | RdErr s p => q_err q' = Some (s, p)
          | RdLimit => q_err q' = None /\ t = 0 /\ isfull cap (d_buf K w) /\ b_used ev = [] /\ q_state q' = MSize /\ BWait T q'
          end -> BodyCall K C cap w t rb ev w1).
      { intros rb X. exists q'. split; [exact Br|]. split; [reflexivity|]. split; [exact Sk|]. split; [|exact X]. eexists. split; [reflexivity|]. reflexivity. }
      destruct E as [(s & p & E)|(E & St)].
      - do 2 eexists. split; [eapply XBodyErr; [exact B|exact (Bc (RdErr s p) E)]|split; [reflexivity|split; discriminate]].
      - assert (Cs : {length (b_used ev) = 0 /\ t = 0 /\ isfull cap (d_buf K w) /\ q_state q' = MSize} + {~ (length (b_used ev) = 0 /\ t = 0 /\ isfull cap (d_buf K w) /\ q_state q' = MSize)}).
        { destruct (Nat.eq_dec (length (b_used ev)) 0), (Nat.eq_dec t 0), Full; try (right; intros (? & ? & ? & _); contradiction).
          destruct (q_state q') eqn:Z; (left; auto; fail) || (right; intros (_ & _ & _ & Q'); discriminate Q'). }
        destruct Cs as [(U & T0 & F & Z)|Cs].
        + do 2 eexists. split; [eapply XBodyLimit; [exact B|]|split; [reflexivity|split; discriminate]].
          apply (Bc RdLimit). split; [exact E|]. split; [exact T0|]. split; [exact F|]. split; [destruct (b_used ev); [reflexivity|discriminate U]|]. split; [exact Z|].
          destruct St as [W|[(X & _)|[X|X]]]; [exact W|congruence..].
        + do 2 eexists. split; [eapply XBody; [exact B|apply (Bc (RdOk (length (b_used ev)))); auto]|split; [reflexivity|split; discriminate]]. }
    destruct (d_st K w) as [k| | | | |] eqn:S.
    + destruct (run_header _ _ _ _ _ R S (or_introl Lo)) as (Ot & m & P). cbn [offs] in Ot. subst t.
      destruct (d_buf K w) as [|a y] eqn:B; [do 2 eexists; split; [eapply XHeadIdle; eassumption|split; [reflexivity|split; discriminate]]|].
      destruct (TOT _ _ (proj1 (point_account _ _ _ _ P))) as (r & Hr). rewrite <- B in Hr, Full. change (d_buf K w) with (skipn 0 (d_buf K w)) in Hr.
      assert (Ne : d_buf K w <> []) by congruence. destruct r as [s b0|j p|n st fl len l hs b0].
      * destruct Full as [F|F].
        { do 2 eexists. split; [eapply XHeadLimit; [exact S|exact Ne|exact Hr|reflexivity|exact F]|split; [reflexivity|split; discriminate]]. }
        { do 2 eexists. split; [eapply XHeadWait; [exact S|exact Ne|exact Hr|intros (_ & F'); exact (F F')]|split; [reflexivity|split; discriminate]]. }
      * do 2 eexists. split; [eapply XHeadErr; [exact S|exact Ne|exact Hr]|split; [reflexivity|split; discriminate]].
      * do 2 eexists. split; [eapply XHead; [exact S|exact Ne|exact Hr]|split; [reflexivity|split; discriminate]].
    + apply Bod. left. reflexivity.
    + apply Bod. right. left. reflexivity.
    + apply Bod. right. right. reflexivity.
    + destruct (skipn t (d_buf K w)) as [|a y] eqn:B; [do 2 eexists; split; [eapply XTlrIdle; eassumption|split; [reflexivity|split; discriminate]]|].
      assert (Ne : skipn t (d_buf K w) <> []) by congruence. destruct (TLR (skipn t (d_buf K w))) as (r & Hr). destruct r as [|p|n ts].
      * destruct Full as [F|F]; [destruct (Nat.eq_dec t 0) as [T0|T0]|].
        { do 2 eexists. split; [eapply XTlrLimit; [exact S|exact Ne|exact Hr|exact T0|exact F]|split; [reflexivity|split; discriminate]]. }
        { do 2 eexists. split; [eapply XTlrWait; [exact S|exact Ne|exact Hr|intros (F' & _); exact (T0 F')]|split; [reflexivity|split; discriminate]]. }
        { do 2 eexists. split; [eapply XTlrWait; [exact S|exact Ne|exact Hr|intros (_ & F'); exact (F F')]|split; [reflexivity|split; discriminate]]. }
      * do 2 eexists. split; [eapply XTlrErr; [exact S|exact Ne|exact Hr]|split; [reflexivity|split; discriminate]].
      * do 2 eexists. split; [eapply XTlr; [exact S|exact Ne|exact Hr]|split; [reflexivity|split; discriminate]].
    + do 2 eexists. split; [apply XDone; exact S|split; [reflexivity|split; discriminate]].
  - assert (D : {d_st K w = MDone} + {d_st K w <> MDone}) by (destruct (d_st K w); (left; reflexivity) || (right; discriminate)).
    destruct (d_eos K w) eqn:E, c, D as [D|D];
      try (do 2 eexists; split; [apply XLeave; intros Q; first [left; reflexivity|right; exact D|exfalso; congruence]|split; [reflexivity|split; discriminate]]).
    do 2 eexists. split; [apply XLeaveCut; assumption|split; [reflexivity|split; discriminate]].
Qed.

(** ** What a step of a call rests on (IV-F42)

    For every step at the head of the loop or on the return.  An answer of
    a stage, an empty input, the end of the message: read off the state.
    [DRoom] and [DNoStream] are the abstract exits; of these only the stage
    is known and, for [RmUndo] and the two [Big], that it had finished its
    section. *)
Definition Finished (w : dst) (t : nat) : Prop :=
  exists k n st fl len l hs b, d_st K w = MHdr k /\ is_call (d_sv K k w) (skipn t (d_buf K w)) (InDone K n st fl len l hs b).
Definition Ground (x : dloc * dst) (e : dev K) : Prop :=
  let w := snd x in let t := offs (fst x) in
  match e with
  | DIdle _ => (exists k, d_st K w = MHdr k) /\ d_buf K w = [] \/ d_st K w = MTlr /\ skipn t (d_buf K w) = []
  | DHead _ k r => d_st K w = MHdr k /\ is_call (d_sv K k w) (skipn t (d_buf K w)) r
  | DBody _ rb ev => inbody (d_st K w) /\ exists w', BodyCall K C cap w t rb ev w'
  | DTlr _ r => d_st K w = MTlr /\ is_tlr K C (skipn t (d_buf K w)) r
  | DDone _ => d_st K w = MDone
  | DReturn _ => exists c, fst x = LLeave t c
  | DRoom _ RmHead => exists k, d_st K w = MHdr k
  | DRoom _ RmUndo | DRoom _ RmHeadBig => Finished w t
  | DRoom _ RmTlr => d_st K w = MTlr /\ skipn t (d_buf K w) <> []
  | DRoom _ RmTlrBig => d_st K w = MTlr /\ exists n ts, is_tlr K C (skipn t (d_buf K w)) (TrDone n ts)
  | DNoStream _ => (forall k, d_st K w <> MHdr k) /\ d_sc K w = false
  | _ => False
  end.
Theorem step_ground x e y : fst x <> LOut -> DStep x e y -> Ground x e.
Proof.
  intros O St. destruct St; cbn [fst] in O; try congruence; unfold Ground, Finished; cbn [fst snd offs]; eauto 12.
Qed.

(** ** IV138: why it ended *)
Theorem end_cause x e y : d_stat K (snd x) = DGo -> DStep x e y ->
  match d_stat K (snd y) with
  | DGo => True
  | DBlk => e = DDone K /\ d_st K (snd x) = MDone
  | DRefuse s p => (exists k j, e = DHead K k (InErr K j p) /\ s = MHdr j) \/ (exists ev, e = DBody K (RdErr s p) ev) \/ e = DTlr K (TrErr p) /\ s = MTlr
  | DLimit => e = DRoom K RmHeadBig \/ e = DRoom K RmTlrBig \/ fst x = LLoop 0 /\ isfull cap (d_buf K (snd x))
  | DCut => e = DReset K \/ e = DReturn K /\ d_eos K (snd x) = true /\ d_st K (snd x) <> MDone
  | DOther => e = DNoStream K
  end.
Proof.
  intros G St. destruct St; cbn [fst snd d_stat set_buf set_stat set_eos set_sc set_hdr set_req set_body set_tlr] in *; try rewrite G; try exact I; auto.
  all: try (left; eauto; fail).
  all: try (match goal with H : ?t0 = 0 |- _ => right; rewrite H; auto end; fail).
  all: try (destruct (d_st K w); cbn [d_stat set_sc set_buf]; rewrite G; exact I).
  all: match goal with H : BodyCall _ _ _ _ _ ?rb _ _ |- _ => rename H into Bc end.
  - rewrite (body_stat _ _ _ _ _ Bc), G. exact I.
  - right. left. eauto.
  - right. destruct Bc as (q2 & _ & _ & _ & _ & _ & T0 & F & _). rewrite T0. auto.
Qed.

(** An end is final, but for one: when the call that read a whole request
    returns, the stream can still not be created. *)
Theorem end_final b tr x e y : DRun b tr x -> d_stat K (snd x) <> DGo -> DStep x e y ->
  d_stat K (snd y) = d_stat K (snd x) \/ d_stat K (snd x) = DBlk /\ e = DNoStream K /\ d_stat K (snd y) = DOther.
Proof.
  intros R G St. pose proof (loc_run _ _ _ R) as Lo.
  assert (Dn : d_stat K (snd x) = DBlk -> d_st K (snd x) = MDone).
  { intros D. destruct (demux_sem _ _ _ R) as (r & Rs & A). destruct x as [o w]. cbn [snd] in *. unfold Agrees in A. rewrite D in A.
    destruct r as [b0 s|k' p|q]; [exfalso; destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|destruct A|].
    destruct A as (-> & A). exact (A eq_refl). }
  destruct St; unfold LocOk in Lo; cbn [fst snd d_stat set_buf set_stat set_eos set_body] in *; try congruence; auto.
  - left. destruct (d_st K w); reflexivity.
  - exfalso. destruct Lo as [Lo|Lo]; [congruence|exact (H0 (Dn Lo))].
  - right. destruct Lo as [Lo|Lo]; [congruence|auto].
Qed.

(** The message that the caller reports complete: what it handed on is a
    header section, a body and trailers of the buffer [b1] that the last
    header call read, and past [m] that buffer is the input. *)
Theorem demux_done b tr o w : DRun b tr (o, w) -> d_stat K w = DBlk -> exists k h0 b1 s m more c wb st len l,
  Kok k /\ b ++ d_recvd tr = h0 ++ more /\ HPoint h0 b1 s m /\
  (m <= length c -> skipn (length c) (b ++ d_recvd tr) = wb ++ skipn (offs o) (d_buf K w)) /\
  HHead (whole K C k) c st (d_flags K w) len l (d_hdrs K w) /\ d_line K w = Some l /\
  b1 ++ more = c ++ wb ++ skipn (offs o) (d_buf K w) /\ HBody (whole K C k) (d_flags K w) len st wb (d_data K w) (d_tlrs K w).
Proof.
  intros R G. destruct (demux_sem _ _ _ R) as (r & Rs & A). unfold Agrees in A. rewrite G in A.
  destruct r as [b0 s|k' p|q]; [exfalso; destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|destruct A|].
  destruct A as (-> & D). inversion Rs as [| |q Q]; subst. exact (qat_done _ _ Q (D eq_refl)).
Qed.
End SEM.

(** ** Callers whose header calls rewrote nothing *)
Section QUIET.
Variable K : Type.
Variables (Kok Kq : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
Hypothesis OK : IncOk K Kok C.
Hypothesis QOK : QuietOk K Kok C Kq.

(** The same stages, of which a header call that waits is only taken when
    it left the buffer as it was and saved nothing a later parse reads. *)
Definition quiet_stages : istages K :=
  IStages K (is_first K C) (fun s b r => is_call K C s b r /\ match r with InWait _ s' b' => b' = b /\ Kq (sv_keep K s') | _ => True end)
    (is_parse K C) (is_tlr K C) (is_inv K C).
Definition no_undo (_ : N) : option K := None.

Lemma quiet_ok : IncOk K Kok quiet_stages.
Proof.
  destruct OK as [A1 A2 A3 A4 A5 A6]. split; [exact A1|exact A2|exact A3|exact A4|exact (fun s b s' b' I H => A5 s b s' b' I (proj1 H))|].
  exact (fun s b n st fl len l hs b' I H => A6 s b n st fl len l hs b' I (proj1 H)).
Qed.

(** Such a caller is a caller. *)
Lemma quiet_step x e y : DStep K quiet_stages no_undo cap x e y -> DStep K C rk cap x e y.
Proof.
  destruct 1; try (econstructor; eassumption);
    try (match goal with H : is_call _ quiet_stages _ _ _ |- _ => apply proj1 in H; cbn [is_call quiet_stages] in H end; econstructor; eassumption).
  discriminate H.
Qed.
Lemma quiet_drun b tr x : DRun K quiet_stages no_undo cap b tr x -> DRun K C rk cap b tr x.
Proof. induction 1 as [L|tr x e y R IH St]; [exact (DRun0 K C rk cap b L)|econstructor; [exact IH|apply quiet_step; exact St]]. Qed.

Lemma quiet_point h b s m : HPoint K quiet_stages no_undo h b s m -> b = h /\ Quiet K C Kq h s.
Proof.
  induction 1 as [b|h b s m d _ (-> & Q)|h b s m s' b' _ (-> & Q) (Hc & -> & Hq)|h b s m n st fl len l hs b' k Hu]; [split; [reflexivity|exact (QBegin K C Kq b)]| | |discriminate Hu].
  - split; [reflexivity|constructor; exact Q].
  - split; [reflexivity|]. eapply QWait; [exact Q|exact Hc|exact Hq].
Qed.

(** A complete request is then a run of the one-call semantics from the
    octets received, and does not show how they arrived. *)
Theorem demux_quiet b tr o w : DRun K quiet_stages no_undo cap b tr (o, w) -> d_stat K w = DBlk ->
  exists evs, QuietReq K C Kq (b ++ d_recvd K tr) evs (d_view K w (offs o)) /\ d_st K w = MDone.
Proof.
  intros R G. destruct (demux_sem K Kok quiet_stages no_undo cap quiet_ok ltac:(discriminate) b tr (o, w) R) as (r & Rs & A).
  unfold Agrees in A. rewrite G in A. destruct r as [b0 s|k' p|q]; [exfalso; destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|destruct A|].
  destruct A as (-> & D). inversion Rs as [| |q Q]; subst. destruct Q as [h0 b1 s m n st fl len l hs b' evs P (Hc & _) Hr E].
  destruct (quiet_point _ _ _ _ P) as (-> & Q). exists evs. split; [|exact (D eq_refl)]. econstructor; eassumption.
Qed.

Theorem demux_same b1 tr1 o1 w1 b2 tr2 o2 w2 z1 z2 :
  DRun K quiet_stages no_undo cap b1 tr1 (o1, w1) -> d_stat K w1 = DBlk -> DRun K quiet_stages no_undo cap b2 tr2 (o2, w2) -> d_stat K w2 = DBlk ->
  (b1 ++ d_recvd K tr1) ++ z1 = (b2 ++ d_recvd K tr2) ++ z2 ->
  d_line K w1 = d_line K w2 /\ d_hdrs K w1 = d_hdrs K w2 /\ d_flags K w1 = d_flags K w2 /\ d_data K w1 = d_data K w2 /\ d_tlrs K w1 = d_tlrs K w2.
Proof.
  intros R1 G1 R2 G2 E. destruct (demux_quiet _ _ _ _ R1 G1) as (e1 & Q1 & D1), (demux_quiet _ _ _ _ R2 G2) as (e2 & Q2 & D2).
  exact (quiet_result K Kok C OK Kq QOK _ _ _ _ _ _ z1 z2 Q1 D1 Q2 D2 E).
Qed.
End QUIET.

