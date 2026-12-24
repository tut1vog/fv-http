(** * IV192, IV194-IV198: the life of one request in HAProxy's caller

    The events are those of [HapFV.HapDemux] and nothing is added.

    Three counts that are easy to take for one another:
    - received: [b ++ d_recvd tr];
    - used: the octets that a stage of this request took, in order
      ([hev_used]: the header section, size lines, data, CRLFs, trailers);
    - deleted: the octets that left the input buffer ([del]).

    Results:
    - [step_deletes] (IV192): only a call that returns, and payload that
      is handed on without a call, take octets out of the buffer;
      [deleted]: received is deleted plus in the buffer, at every point;
    - [owned] (IV197): while the request goes on or is complete, every
      octet received has been used by a stage of the request or is still
      to be used, and the used ones come first; [deleted_used]: between
      two calls the deleted octets are as many as the used ones;
      [owned_history], [past_content], [deleted_history] (IV-F59): the same
      with the history of the calls that waited or were undone, and by
      content for what stays; [deleted_quiet]: with no rewriting the
      octets used are the first ones received, content for content;
    - [refuse_keeps] (IV196): a call that refuses deletes nothing.  What
      its earlier stages used is still in the buffer: afterwards the
      buffer is not what is left to process
      ([LifeWit.refused_buffer]);
    - [complete_keeps] (IV196): once the request is complete its caller
      deletes at most what it had used, and what arrives stays;
    - [peer_end_keeps]: the peer's close and a failed connection change
      no octet;
    - [complete_first] (IV195): the request is complete at a step inside a
      call, before that call returns.

    No event of this semantics is a close by HAProxy, an answer, or
    reading octets to throw them away.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
Import ListNotations.

Section LIFE.
Variable K : Type.
Variables (Kok : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
Hypothesis OK : IncOk K Kok C.
Hypothesis UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b.
Hypothesis KZ : Kok (sv_keep K (is_first K C)).
Local Notation dst := (dst K).
Local Notation DStep := (DStep K C rk cap).
Local Notation DRun := (DRun K C rk cap).
Local Notation dev := (dev K).

(** What a step takes out of the input buffer. *)
Definition del (x : dloc * dst) (e : dev) : nat :=
  match e, fst x with
  | DReturn _, LLeave t _ | DNoStream _, LLeave t _ => t
  | DFwd _ _ x, _ => length x
  | _, _ => 0
  end.

Theorem step_deletes b tr x e y : DRun b tr x -> DStep x e y ->
  length (d_buf K (snd x)) + length (dev_recv K e) = del x e + length (d_buf K (snd y)).
Proof.
  intros R St. pose proof (loc_run _ _ _ _ _ _ _ R) as Lo.
  assert (Hd : forall t w k, x = (LLoop t, w) -> d_st K w = MHdr k -> t = 0 /\ is_inv K C (d_sv K k w) (d_buf K w)).
  { intros t w k -> S. unfold LocOk in Lo. cbn [fst snd] in Lo. destruct (run_header K Kok C rk cap OK UNDO _ _ _ _ _ R S (or_introl Lo)) as (Ot & m & P). split; [exact Ot|].
    exact (proj1 (point_account K Kok C rk OK UNDO _ _ _ _ P)). }
  assert (Of : offs (fst x) <= length (d_buf K (snd x))) by (destruct x as [o w]; exact (offs_in K Kok C rk cap OK UNDO KZ _ _ _ _ R)).
  destruct St; cbn [fst snd offs] in *; cbn [del dev_recv fst d_buf set_buf set_eos set_stat set_hdr set_req set_body set_tlr length]; rewrite ?length_app, ?Nat.add_0_r; try reflexivity.
  - (* XFwd *) rewrite <- !length_app. rewrite H4. reflexivity.
  - destruct (Hd _ _ _ eq_refl H) as (-> & I). cbn [skipn firstn length] in *. destruct (ic_wait _ _ _ OK _ _ _ _ I H1) as (_ & L & _). lia.
  - destruct (Hd _ _ _ eq_refl H) as (-> & I). cbn [skipn firstn length] in *. destruct (ic_wait _ _ _ OK _ _ _ _ I H1) as (_ & L & _). lia.
  - destruct (Hd _ _ _ eq_refl H) as (-> & I). cbn [skipn firstn length] in *. destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I H1) as (k0 & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (L & _). lia.
  - destruct (Hd _ _ _ eq_refl H0) as (-> & I). cbn [skipn firstn length] in *. destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I H2) as (k0 & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (L & _). lia.
  - destruct H0 as (q' & _ & L & _). lia.
  - destruct H0 as (q' & _ & L & _). lia.
  - destruct H0 as (q' & _ & L & _). lia.
  - (* XLeave *) destruct (d_st K w); cbn [set_sc d_buf set_buf]; rewrite length_skipn; lia.
  - rewrite length_skipn. lia.
  - rewrite length_skipn. lia.
Qed.

(** The deletions of a run, step by step. *)
Inductive Del (b : octs) : list dev -> dloc * dst -> nat -> Prop :=
| Del0 : length b <= cap -> Del b [] (LOut, set_buf K (dst0 K C) b) 0
| DelS tr x e y n : Del b tr x n -> DStep x e y -> Del b (tr ++ [e]) y (n + del x e).
Lemma del_run b tr x n : Del b tr x n -> DRun b tr x.
Proof. induction 1; [constructor; assumption|econstructor; eassumption]. Qed.
Lemma run_del b tr x : DRun b tr x -> exists n, Del b tr x n.
Proof. induction 1 as [L|tr x e y R (n & IH) St]; [exists 0; constructor; exact L|eexists; econstructor; eassumption]. Qed.

Theorem deleted b tr x n : Del b tr x n -> length (b ++ d_recvd K tr) = n + length (d_buf K (snd x)).
Proof.
  induction 1 as [L|tr x e y n R IH St]; [cbn; rewrite app_nil_r; reflexivity|].
  pose proof (step_deletes _ _ _ _ _ (del_run _ _ _ _ R) St) as E. unfold d_recvd in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, app_assoc, length_app. lia.
Qed.

(** ** Whose octets they are (IV197) *)

(** [y]: the input, with what waiting calls and undone sections rewrote in
    its first [m] octets.  [evs]: the stages of this request, in order. *)
Theorem owned b tr o w : DRun b tr (o, w) -> d_stat K w = DGo \/ d_stat K w = DBlk ->
  exists y m, length y = length (b ++ d_recvd K tr) /\ m <= length y /\ skipn m y = skipn m (b ++ d_recvd K tr) /\
    match d_st K w with
    | MHdr _ => offs o = 0 /\ y = d_buf K w
    | _ => exists k h0 evs q, Kok k /\ HapRun (whole K C k) (hapreq0 h0) evs q /\ y = h_used evs ++ skipn (offs o) (d_buf K w) /\ h_used evs <> [] /\
        d_line K w = q_line q /\ d_hdrs K w = q_hdrs q /\ d_data K w = q_data q
    end.
Proof.
  intros R G. destruct (demux_sem K Kok C rk cap OK UNDO _ _ _ R) as (r & Rs & A).
  assert (A' : match r with
      | RHead _ b0 s => offs o = 0 /\ b0 = d_buf K w /\ d_st K w = MHdr (sv_st K s)
      | RReq _ q => q = d_view K w (offs o) | RHeadErr _ _ _ => False end) by (unfold Agrees in A; destruct G as [G|G]; rewrite G in A; destruct r; tauto).
  clear A. destruct r as [b0 s|k' p|q]; [|destruct A'|].
  - destruct A' as (O & -> & S). rewrite S. inversion Rs as [b1 s0 m P| |]; subst. destruct (point_account K Kok C rk OK UNDO _ _ _ _ P) as (_ & L & M & E).
    exists (d_buf K w), m. split; [exact L|]. split; [lia|]. split; [exact E|]. auto.
  - subst q. inversion Rs as [| |q Q]; subst. destruct (qat_run K Kok C rk OK UNDO _ _ Q) as (k & h0 & b1 & s & m & n & l & hs & evs0 & Hk & P & Eh & Hn & Hr & N).
    destruct (point_account K Kok C rk OK UNDO _ _ _ _ P) as (_ & L & M & E). pose proof (hrun_account _ _ _ _ Hr) as Ac.
    change (h_recvd (EvHead (firstn n b1) l hs :: evs0)) with (h_recvd evs0) in Ac. rewrite Eh.
    exists (b1 ++ h_recvd evs0), m. rewrite !length_app, !skipn_app, L, E. split; [reflexivity|]. split; [lia|]. split; [reflexivity|].
    assert (X : exists k h0 evs q, Kok k /\ HapRun (whole K C k) (hapreq0 h0) evs q /\ b1 ++ h_recvd evs0 = h_used evs ++ skipn (offs o) (d_buf K w) /\ h_used evs <> [] /\
        d_line K w = q_line q /\ d_hdrs K w = q_hdrs q /\ d_data K w = q_data q).
    { exists k, b1, (EvHead (firstn n b1) l hs :: evs0), (d_view K w (offs o)). split; [exact Hk|]. split; [exact Hr|]. split; [exact Ac|]. split; [|auto].
      unfold h_used. cbn [flat_map hev_used]. intros Z. apply app_eq_nil in Z as [Z _]. apply (f_equal (@length _)) in Z. rewrite length_firstn in Z. cbn [length] in Z. lia. }
    destruct (d_st K w) eqn:S; [exfalso; exact (N _ S)|exact X..].
Qed.

(** The same with where the rewriting comes from (IV-F59).  In [owned], [m]
    is only some position; here it is the one of an [HPoint], the history
    of the calls that waited and of the sections that were undone:
    [h0] was received up to the call that ended the header section, [b0]
    was then in the buffer, and [m] bounds what those calls rewrote. *)
Definition Past (v : octs) (w : dst) (t : nat) (evs : list hapev) (b0 : octs) (m : nat) : Prop :=
  exists k h0 s n l hs evs0, Kok k /\ HPoint K C rk h0 b0 s m /\ v = h0 ++ h_recvd evs0 /\ 0 < n <= length b0 /\
    evs = EvHead (firstn n b0) l hs :: evs0 /\ HapRun (whole K C k) (hapreq0 b0) evs (d_view K w t).

Theorem owned_history b tr o w : DRun b tr (o, w) -> d_stat K w = DGo \/ d_stat K w = DBlk ->
  let v := b ++ d_recvd K tr in
  match d_st K w with
  | MHdr j => offs o = 0 /\ exists s m, HPoint K C rk v (d_buf K w) s m /\ sv_st K s = j
  | _ => exists evs b0 m, Past v w (offs o) evs b0 m
  end.
Proof.
  intros R G v. destruct (demux_sem K Kok C rk cap OK UNDO _ _ _ R) as (r & Rs & A). fold v in Rs.
  assert (A' : match r with
      | RHead _ b0 s => offs o = 0 /\ b0 = d_buf K w /\ d_st K w = MHdr (sv_st K s)
      | RReq _ q => q = d_view K w (offs o) | RHeadErr _ _ _ => False end) by (unfold Agrees in A; destruct G as [G|G]; rewrite G in A; destruct r; tauto).
  clear A. destruct r as [b0 s|k' p|q]; [|destruct A'|].
  - destruct A' as (O & -> & S). rewrite S. inversion Rs as [b1 s0 m P| |]; subst. split; [exact O|]. exists s, m. split; [exact P|reflexivity].
  - subst q. inversion Rs as [| |q Q]; subst. destruct (qat_run K Kok C rk OK UNDO _ _ Q) as (k & h0 & b1 & s & m & n & l & hs & evs0 & Hk & P & Eh & Hn & Hr & N).
    assert (X : exists evs b0 m, Past v w (offs o) evs b0 m) by (exists (EvHead (firstn n b1) l hs :: evs0), b1, m, k, h0, s, n, l, hs, evs0; auto 8).
    destruct (d_st K w) eqn:S; [exfalso; exact (N _ S)|exact X..].
Qed.

(** What follows from such a history, content for content.  The input [v],
    with its first octets as the header calls left them ([b0]), is what
    the stages used and then what they did not.  From the octet [m] on, or
    from the last used one if that is later, it is the input itself. *)
Theorem past_content v w t evs b0 m : Past v w t evs b0 m ->
  exists d, length v = length b0 + length d /\ skipn m (b0 ++ d) = skipn m v /\ b0 ++ d = h_used evs ++ skipn t (d_buf K w) /\ 0 < length (h_used evs) /\
    (m <= length (h_used evs) -> skipn t (d_buf K w) = skipn (length (h_used evs)) v).
Proof.
  intros (k & h0 & s & n & l & hs & evs0 & Hk & P & Eh & Hn & Ee & Hr). destruct (point_account K Kok C rk OK UNDO _ _ _ _ P) as (_ & L & M & E).
  pose proof (hrun_account _ _ _ _ Hr) as Ac. exists (h_recvd evs0). subst evs. change (h_recvd (EvHead (firstn n b0) l hs :: evs0)) with (h_recvd evs0) in Ac. cbn [q_buf d_view] in Ac.
  assert (Sk : skipn m (b0 ++ h_recvd evs0) = skipn m v) by (rewrite Eh, !skipn_app, L, E; reflexivity).
  split; [rewrite Eh, length_app, L; reflexivity|]. split; [exact Sk|]. split; [exact Ac|]. split.
  - unfold h_used. cbn [flat_map hev_used]. rewrite length_app, length_firstn. lia.
  - intros Hm. set (u := h_used _) in *. transitivity (skipn (length u) (b0 ++ h_recvd evs0)).
    + rewrite Ac, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
    + replace (length u) with ((length u - m) + m) by lia. rewrite <- !skipn_skipn, Sk. reflexivity.
Qed.

(** Between two calls and past the header section: the octets deleted so
    far are as many as those the stages of this request used.  This is a
    count.  It does not say that they are the same octets: before the
    offset of a call the semantics says nothing of what the buffer holds
    ([HapDemux.BodyCall]).  [deleted_history] says what stays. *)
Theorem deleted_used b tr w n : Del b tr (LOut, w) n -> d_stat K w = DGo \/ d_stat K w = DBlk -> (forall j, d_st K w <> MHdr j) ->
  exists k h0 evs q, Kok k /\ HapRun (whole K C k) (hapreq0 h0) evs q /\ n = length (h_used evs) /\ 0 < n /\ d_line K w = q_line q /\ d_hdrs K w = q_hdrs q /\ d_data K w = q_data q.
Proof.
  intros D G N. pose proof (deleted _ _ _ _ D) as L. cbn [snd] in L. destruct (owned _ _ _ _ (del_run _ _ _ _ D) G) as (y & m & Ly & _ & _ & X).
  assert (X' : exists k h0 evs q, Kok k /\ HapRun (whole K C k) (hapreq0 h0) evs q /\ y = h_used evs ++ skipn 0 (d_buf K w) /\ h_used evs <> [] /\
        d_line K w = q_line q /\ d_hdrs K w = q_hdrs q /\ d_data K w = q_data q) by (destruct (d_st K w); [exfalso; exact (N _ eq_refl)|exact X..]).
  destruct X' as (k & h0 & evs & q & Hk & Hr & Ey & Ne & F). exists k, h0, evs, q. split; [exact Hk|]. split; [exact Hr|].
  cbn [skipn] in Ey. rewrite Ey, length_app in Ly. split; [lia|]. split; [|exact F]. destruct (h_used evs); [congruence|cbn [length] in *; lia].
Qed.

(** The octets that stay, by content: the history, the count of what is
    gone, and what is in the buffer. *)
Theorem deleted_history b tr w n : Del b tr (LOut, w) n -> d_stat K w = DGo \/ d_stat K w = DBlk -> (forall j, d_st K w <> MHdr j) ->
  let v := b ++ d_recvd K tr in exists evs b0 m, Past v w 0 evs b0 m /\ n = length (h_used evs) /\ (m <= n -> d_buf K w = skipn n v).
Proof.
  intros D G N v. pose proof (owned_history _ _ _ _ (del_run _ _ _ _ D) G) as X. cbv zeta in X. fold v in X. cbn [offs] in X.
  assert (X' : exists evs b0 m, Past v w 0 evs b0 m) by (destruct (d_st K w); [exfalso; exact (N _ eq_refl)|exact X..]).
  destruct X' as (evs & b0 & m & P). exists evs, b0, m. split; [exact P|]. destruct (past_content _ _ _ _ _ _ P) as (d & Lv & _ & Eq & _ & Hm).
  pose proof (deleted _ _ _ _ D) as L. cbn [snd] in L. fold v in L. cbn [skipn] in Eq, Hm. apply (f_equal (@length _)) in Eq. rewrite !length_app in Eq.
  assert (n = length (h_used evs)) as -> by lia. split; [reflexivity|exact Hm].
Qed.

(** ** Endings (IV196) *)

(** A call that refuses leaves the buffer as long as it was. *)
Theorem refuse_keeps x e y s p : DStep x e y -> d_stat K (snd x) = DGo -> d_stat K (snd y) = DRefuse s p ->
  del x e = 0 /\ fst y = LOut /\ length (d_buf K (snd y)) = length (d_buf K (snd x)) /\ d_line K (snd y) = d_line K (snd x) /\ d_hdrs K (snd y) = d_hdrs K (snd x).
Proof.
  intros St G D. destruct St; cbn [fst snd] in *; cbn [d_stat set_buf set_eos set_stat set_hdr set_req set_body set_tlr] in D; try congruence; try discriminate D; try (cbn; auto; fail).
  - rewrite (body_stat _ _ _ _ _ _ _ _ H0) in D. congruence.
  - destruct H0 as (q' & _ & L & _ & (d & E & _) & _). cbn [del d_buf set_stat d_line d_hdrs]. rewrite L, E. cbn. auto.
  - destruct (d_st K w); cbn in D; congruence.
Qed.

(** The environment's endings. *)
Theorem peer_end_keeps x e y : DStep x e y -> e = DEos K \/ e = DReset K ->
  d_buf K (snd y) = d_buf K (snd x) /\ d_st K (snd y) = d_st K (snd x) /\ d_data K (snd y) = d_data K (snd x).
Proof. intros St [-> | ->]; inversion St; subst; cbn; auto. Qed.

(** After the request is complete: the call returns, or gives up the
    stream, and deletes what it had used; between calls only octets and
    the peer's close come in, and none goes. *)
Theorem complete_keeps b tr o w e y : DRun b tr (o, w) -> d_stat K w = DBlk -> DStep (o, w) e y ->
  (o = LOut /\ del (o, w) e = 0 /\ exists d, d_buf K (snd y) = d_buf K w ++ d /\ d = dev_recv K e) \/
  (exists t c, o = LLeave t c /\ del (o, w) e = t /\ (e = DReturn K \/ e = DNoStream K) /\ d_buf K (snd y) = skipn t (d_buf K w)).
Proof.
  intros R G St. pose proof (loc_run _ _ _ _ _ _ _ R) as Lo. unfold LocOk in Lo. inversion St; subst; cbn [fst snd] in *; try congruence.
  - left. split; [reflexivity|]. split; [reflexivity|]. eexists. split; reflexivity.
  - left. split; [reflexivity|]. split; [reflexivity|]. exists []. rewrite app_nil_r. split; reflexivity.
  - right. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. cbv zeta. destruct (d_st K w); reflexivity.
  - right. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. reflexivity.
  - right. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [right; reflexivity|]. reflexivity.
Qed.

(** ** Complete, handed on, returned (IV195) *)

(** The request becomes complete inside a call, which has yet to return;
    the step hands nothing on and does not create the stream. *)
Theorem complete_first x e y : DStep x e y -> d_stat K (snd x) = DGo -> d_stat K (snd y) = DBlk ->
  e = DDone K /\ (exists t, fst x = LLoop t /\ fst y = LLeave t false) /\ d_st K (snd x) = MDone /\ d_sc K (snd y) = d_sc K (snd x) /\ d_buf K (snd y) = d_buf K (snd x).
Proof.
  intros St G D. destruct St; cbn [fst snd] in *; cbn [d_stat set_buf set_eos set_stat set_hdr set_req set_body set_tlr] in D; try congruence; try discriminate D.
  - rewrite (body_stat _ _ _ _ _ _ _ _ H0) in D. congruence.
  - split; [reflexivity|]. split; [eexists; split; reflexivity|]. auto.
  - destruct (d_st K w); cbn in D; congruence.
Qed.

(** The stream is created when a call returns with the header section read,
    whatever is left of the body; nothing else creates it. *)
Theorem stream_created x e y : DStep x e y -> d_sc K (snd x) = false -> d_sc K (snd y) = true ->
  e = DReturn K /\ (exists t c, fst x = LLeave t c) /\ forall k, d_st K (snd x) <> MHdr k.
Proof.
  intros St G D. destruct St; cbn [fst snd] in *; cbn [d_sc set_buf set_eos set_stat set_hdr set_req set_body set_tlr] in D; try congruence.
  - destruct H0 as (q' & _ & _ & _ & (d & E & _) & _). rewrite E in D. cbn in D. congruence.
  - destruct H0 as (q' & _ & _ & _ & (d & E & _) & _). rewrite E in D. cbn in D. congruence.
  - destruct H0 as (q' & _ & _ & _ & (d & E & _) & _). rewrite E in D. cbn in D. congruence.
  - split; [reflexivity|]. split; [do 2 eexists; reflexivity|]. intros k S. rewrite S in D. cbn in D. congruence.
Qed.
End LIFE.

(** Where no waiting call rewrote anything and no section was undone, the
    attribution is of the received octets themselves: the first [n] of
    them are those the stages used, in order, and the buffer holds the
    rest. *)
Theorem deleted_quiet K Kok C Kq cap b tr w n : IncOk K Kok C -> Kok (sv_keep K (is_first K C)) ->
  Del K (quiet_stages K Kq C) (no_undo K) cap b tr (LOut, w) n -> d_stat K w = DGo \/ d_stat K w = DBlk -> (forall j, d_st K w <> MHdr j) ->
  let v := b ++ d_recvd K tr in exists k h0 evs, Kok k /\ v = h0 ++ h_recvd evs /\ HapRun (whole K C k) (hapreq0 h0) evs (d_view K w 0) /\ firstn n v = h_used evs /\ d_buf K w = skipn n v.
Proof.
  intros OK KZ D G N v. pose proof (quiet_ok K Kok Kq C OK) as OK'.
  destruct (deleted_history K Kok (quiet_stages K Kq C) (no_undo K) cap OK' ltac:(discriminate) KZ _ _ _ _ D G N) as (evs & b0 & m & P & En & _). fold v in P.
  destruct (past_content K Kok (quiet_stages K Kq C) (no_undo K) OK' ltac:(discriminate) _ _ _ _ _ _ P) as (d & Lv & _ & Eq & _). cbn [skipn] in Eq.
  destruct P as (k & h0 & s & n0 & l & hs & evs0 & Hk & Hp & Ev & Hn & Ee & Hr). destruct (quiet_point K Kq C _ _ _ _ Hp) as (-> & _).
  assert (Er : h_recvd evs = h_recvd evs0) by (rewrite Ee; reflexivity). pose proof (hrun_account _ _ _ _ Hr) as Ac. cbn [q_buf d_view skipn] in Ac. rewrite Er, <- Ev in Ac.
  exists k, h0, evs. split; [exact Hk|]. split; [rewrite Er; exact Ev|]. split; [exact Hr|]. rewrite Ac, En. split.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r.
  - rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

