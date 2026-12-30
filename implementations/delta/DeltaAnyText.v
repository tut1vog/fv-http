(** * IV1028 (file DeltaAnyText): every message that HAProxy writes to nginx
      is one request, whatever the client wrote

    [HapWire.wire_texts] has this for a client that writes well-formed
    requests.  Here the client writes any octets.  [texts_any]: at each
    moment there is a list of texts, one for each message that HAProxy put
    on the server connection; each text is exactly one request of the strict
    grammar ([ReqOctets strict]), with no octet left; and what stands on the
    connection is a front part of these texts, one behind the other.  Text
    number [k] is made from what HAProxy itself had read as request number
    [n_att n] at [k].

    So no octet of the client can come to stand as a message of its own on
    the server connection: where a message begins and ends there is fixed by
    HAProxy's own length, not by the client's octets.

    For a message whose body is still arriving the text has zeros where the
    rest is to come ([pad_now]); its length is that of the message.

    Premises, beside the contracts of the parser: [Fits], the target and the
    Host value of a request that is written on are of the RFC's grammar
    ([DeltaAnyRead.Fit]); [Settled], the stream was not made in the middle
    of the call that finds a body of length zero.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr RespEvents HapInterim HapPartial HapFeed HapFeedOut HapFeedSrc HapNums HapWire.
From IVLife Require HapRelay.
From FvHttp Require HapReq.
From IVDelta Require Import DeltaAnyRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** [D] hands on what is of the domain and is not refused. *)
Lemma fwd_dom r h : D r = DFwd h -> head_dom r = true.
Proof. unfold D. rewrite dom_split. destruct (head_dom r); [reflexivity|]. cbn. discriminate. Qed.
(** A request that is read stays so. *)
Lemma past_step K Sg cap x v y : DStep K Sg (no_undo K) cap x v y -> (forall k, d_st K (snd x) <> MHdr k) -> forall k, d_st K (snd y) <> MHdr k.
Proof.
  intros S N. destruct S; cbn [snd] in *; try exact N; try (exfalso; eapply N; eassumption); cbn [set_buf set_eos set_stat set_sc set_body set_tlr set_req set_hdr d_st]; try exact N; try discriminate.
  - intros k. destruct (_ =? 0)%N; [destruct (hflag _ _)|]; discriminate.
  - destruct H0 as (q' & (Br & _) & _ & _ & (d & -> & _) & _). exact (proj2 (flags_const _ (d_view K w t) _ _ N Br)).
  - destruct H0 as (q' & (Br & _) & _ & _ & (d & -> & _) & _). exact (proj2 (flags_const _ (d_view K w t) _ _ N Br)).
  - destruct H0 as (q' & (Br & _) & _ & _ & (d & -> & _) & _). exact (proj2 (flags_const _ (d_view K w t) _ _ N Br)).
  - intros k. pose proof (N k) as Nk. destruct (d_st K w) eqn:E; cbn [set_sc set_buf d_st]; rewrite ?E; try discriminate; congruence.
Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (B : octs) (s : sst K) (l : lst).
Hypotheses (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation log := (b_log (p_back (p_of K s))).

(** A stream is made only when the header section is behind. *)
Lemma got_past x s0 l0 : slog K Q kf cap x s0 l0 -> p_got (p_of K s0) = S (nreq K (s_f K s0)) -> forall k, d_st K (cur K (s_f K s0)) <> MHdr k.
Proof.
  induction 1 as [|s1 l1 s2 l2 R1 IH St]; [discriminate|]. unfold p_of, nreq in *. destruct St; cbn [s_f s_q q_p f_kept move with_heap took gave p_got] in *.
  - intros G. exact (past_step _ _ _ _ _ _ H (IH G)).
  - intros _ k. unfold cur in *. destruct H4 as [E|E]; rewrite E; discriminate.
  - intros G. exact (past_step _ _ _ _ _ _ H0 (IH G)).
  - intros G. exact (past_step _ _ _ _ _ _ H0 (IH G)).
  - pose proof (none_step K Q _ _ H) as E. cbn [p_got] in E. intros G. apply IH. congruence.
  - exact IH.
  - exact IH.
  - intros G. pose proof (got_is K Q kf cap _ _ _ R1) as Gi. unfold p_of, nreq in Gi. cbn [s_f s_q q_p] in Gi. rewrite length_app in G. cbn [length] in G. lia.
Qed.

Definition Fits : Prop := forall w0 h, In w0 (seen K f) -> so_far K w0 = Some h -> Fit K w0.
Definition Settled : Prop := p_got (p_of K s) = S (nreq K f) -> d_st K w = MData -> so_far K w <> None -> d_curr K w <> 0%N.
Hypotheses (Ft : Fits) (Sl : Settled).

Definition pad_now : bytes := d_data K w ++ repeat Byte.x00 (N.to_nat (d_curr K w)).

(** What a message is of what HAProxy had read. *)
Record Of_any (w0 : dst K) (p : phi) (h : htx) (o : bytes) (a : request) : Prop := mkOfAny {
  oa_line : exists lin, d_line K w0 = Some lin /\ req_method a = hl_m lin /\ req_target a = hl_u lin;
  oa_fields : filter kept (req_fields a) = map trimf (map lower_hdr (filter kept (d_hdrs K w0)));
  oa_octets : exists c, ReqOctets strict o a c; oa_method : HapRelay.meth_of h = req_method a; oa_plain : bytes_eqb (req_method a) s_CONNECT = false }.
Lemma any_whole w0 lin d p h : In w0 (seen K f) -> (forall k, d_st K w0 <> MHdr k) -> d_line K w0 = Some lin -> (exists h0, so_far K w0 = Some h0) -> D (HRec lin (d_hdrs K w0) (d_flags K w0) (d_body K w0) d) = DFwd h -> exists a, Of_any w0 p h (text (p, h)) a.
Proof.
  intros I N El (h0 & Sf) Dc. pose proof (fwd_dom _ _ Dc) as Hd. change (head_dom (rec_now K w0 lin) = true) in Hd.
  pose proof (seen_any K Kok Kq C kf OK QOK IO cap B s l LB R w0 I) as Bh. pose proof (read_any K C HR HM cap Hcap w0 lin Bh N El Hd) as Ra.
  destruct (good_any K w0 lin Ra Hd d) as (G & _). pose proof (sound_any K w0 lin Ra Hd (Ft w0 h0 I Sf) d) as Sn.
  destruct (w_request p _ _ G Sn Dc) as (Oa & o & HW & _ & Rd). exists (fwd_request p (HRec lin (d_hdrs K w0) (d_flags K w0) (d_body K w0) d)). split.
  - exists lin. split; [exact El|]. split; reflexivity.
  - unfold fwd_request. cbn [req_fields]. rewrite kept_trimf, fwd_kept. reflexivity.
  - unfold text. cbn [fst snd]. rewrite HW. eexists. exact (octets_all _ _ _ Rd).
  - rewrite (d_shape _ _ Dc). reflexivity.
  - cbn [fwd_request req_method hr_line]. unfold head_dom in Hd. cbn [rec_now hr_line] in Hd. rewrite !andb_true_iff, !negb_true_iff in Hd. destruct Hd as ((_ & Hd) & _). rewrite <- (is_connect_find (hl_m lin)). exact Hd.
Qed.

(** ** The run with whole messages beside it *)
Definition GoodE (e : exec K) : Prop := forall w0 lin h, In w0 (ends K e) -> d_st K w0 = MDone -> d_line K w0 = Some lin -> D (rec_now K w0 lin) = DFwd h -> Good (rec_now K w0 lin).
Lemma good_seen w0 lin h d : In w0 (seen K f) -> (forall k, d_st K w0 <> MHdr k) -> d_line K w0 = Some lin -> D (HRec lin (d_hdrs K w0) (d_flags K w0) (d_body K w0) d) = DFwd h -> Good (HRec lin (d_hdrs K w0) (d_flags K w0) (d_body K w0) d).
Proof.
  intros I N El Dc. pose proof (fwd_dom _ _ Dc) as Hd. change (head_dom (rec_now K w0 lin) = true) in Hd.
  pose proof (seen_any K Kok Kq C kf OK QOK IO cap B s l LB R w0 I) as Bh. pose proof (read_any K C HR HM cap Hcap w0 lin Bh N El Hd) as Ra.
  exact (proj1 (good_any K w0 lin Ra Hd d)).
Qed.
Lemma good_now : GoodE (to_exec K f).
Proof. intros w0 lin h I Sd El Dc. apply (good_seen w0 lin h _ I); [congruence|exact El|exact Dc]. Qed.
Lemma good_ahead x : (forall k, d_st K w <> MHdr k) -> GoodE (ahead K f x).
Proof.
  intros N w0 lin h I Sd El Dc. apply in_app_or in I as [I|[<-|[]]]; [apply (good_seen w0 lin h _ ltac:(apply in_or_app; auto)); [congruence|exact El|exact Dc]|].
  cbn [ahead x_end snd] in *. apply (good_seen w lin h (d_data K w ++ x) ltac:(apply in_or_app; right; left; reflexivity) N El Dc).
Qed.
Lemma same_long hs (a b : list (phi * htx)) : b = a -> Forall2 (Longer hs) a b.
Proof. intros ->. induction a as [|g a IH]; constructor; [split; auto|exact IH]. Qed.

Lemma beside_any : exists e q ls hs, qlog K e q ls /\ b_put (p_back (q_p q)) = b_put (p_back (p_of K s)) /\ Forall2 (Longer hs) log (b_log (p_back (q_p q))) /\ GoodE e /\
  (d_st K w = MData -> p_got (p_of K s) = S (nreq K f) -> so_far K w <> None -> exists lin, d_line K w = Some lin /\ hs = shape (front_of (rec_now K w lin)) pad_now true /\ D (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) pad_now) = DFwd hs).
Proof.
  assert (Pr : (p_got (p_of K s) = nreq K f \/ rec_of K w <> None) -> (d_st K w = MData -> p_got (p_of K s) <> S (nreq K f)) -> exists e q ls hs, qlog K e q ls /\ b_put (p_back (q_p q)) = b_put (p_back (p_of K s)) /\ Forall2 (Longer hs) log (b_log (p_back (q_p q))) /\ GoodE e /\
    (d_st K w = MData -> p_got (p_of K s) = S (nreq K f) -> so_far K w <> None -> exists lin, d_line K w = Some lin /\ hs = shape (front_of (rec_now K w lin)) pad_now true /\ D (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) pad_now) = DFwd hs)).
  { intros P N. destruct (projection K Q kf cap _ s l R P) as (q & ls & Q1 & [_ _ (_ & _ & _ & B4 & B5 & _ & B7) _] & _). exists (to_exec K f), q, ls, (Htx [] true). split; [exact Q1|]. split; [exact B4|]. split; [exact (same_long _ _ _ B7)|]. split; [exact good_now|]. intros X Y. destruct (N X Y). }
  destruct (got_is K Q kf cap _ _ _ R) as [G|G]; [apply Pr; [auto|intros _; lia]|].
  pose proof (got_past _ _ _ R G) as N. assert (I : In w (seen K f)) by (apply in_or_app; right; left; reflexivity).
  pose proof (seen_any K Kok Kq C kf OK QOK IO cap B s l LB R w I) as Bh. pose proof Bh as Bh0. destruct Bh as [(k & X)|(_ & [Sh Sc])]; [destruct (N _ X)|]. destruct Sh as (_ & _ & _ & _ & lin & _ & _ & El & _).
  destruct (so_far K w) as [h|] eqn:Sf.
  - destruct (so_some K w h Sf) as (lin0 & El0 & Cs). rewrite El in El0. injection El0 as <-. destruct Cs as [(Sd & Hh & Nc)|(Sd & Dh)].
    + (* the body is arriving *)
      destruct (Sc Nc) as [(_ & Ct)|(X & _)]; [|congruence]. assert (Nz : d_curr K w <> 0%N) by (apply (Sl G Sd); congruence).
      assert (Hd : head_dom (rec_now K w lin) = true). { unfold so_far in Sf. rewrite El, Sd in Sf. destruct (head_dom (rec_now K w lin)); [reflexivity|discriminate Sf]. }
      assert (Cm : Coming K w). { split; [exact Sd|]. split; [|lia]. destruct (hflag F_CLEN (d_flags K w)) eqn:Fc; [reflexivity|]. exfalso.
        pose proof (read_any K C HR HM cap Hcap w lin Bh0 N El Hd) as Ra. pose proof (no_len K w lin Ra Hd Fc) as Z. congruence. }
      assert (Ln : (N.of_nat (length (d_data K w ++ repeat Byte.x00 (N.to_nat (d_curr K w)))) = d_body K w)%N) by (rewrite length_app, repeat_length; lia).
      destruct (pad_whole K w lin h _ Sf El Cm Ln) as (HD & U). destruct (whole_run K Q kf cap _ s l R _ _ _ (ahead_ext K s h lin _ Sf El Cm Ln G)) as (q & ls & h1 & hs1 & att & Q1 & _ & Q3 & _ & Q5).
      destruct (Q5 G _ Sf) as (-> & ->). destruct Q3 as [_ _ _ _ [(_ & _ & _ & B4 & _) Lg _] _ _]. do 3 eexists. exists (shape (front_of (rec_now K w lin)) pad_now true). split; [exact Q1|]. split; [exact B4|]. split; [|split; [apply good_ahead; exact N|]].
      * destruct att; [|exact (same_long _ _ _ Lg)]. destruct Lg as (l1 & p1 & -> & ->). apply Forall2_app; [exact (same_long _ _ _ eq_refl)|]. constructor; [|constructor]. split; [reflexivity|]. right. split; [rewrite Hh; reflexivity|reflexivity].
      * intros _ _ _. exists lin. split; [exact El|]. split; [reflexivity|exact HD].
    + apply Pr; [right; unfold rec_of; rewrite Sd, El; discriminate|congruence].
  - (* the request gets no stream *)
    assert (Nd : forall h, D (rec_now K w lin) <> DFwd h).
    { intros h Dc. pose proof (fwd_dom _ _ Dc) as Hd. assert (Nc : hflag F_CHNK (d_flags K w) = false) by (unfold head_dom in Hd; cbn [rec_now hr_flags] in Hd; rewrite !andb_true_iff, !negb_true_iff in Hd; tauto).
      unfold so_far in Sf. rewrite El in Sf. destruct (Sc Nc) as [(Sd & _)|(Sd & _)]; rewrite Sd in Sf; [|rewrite Dc in Sf; discriminate Sf]. rewrite Hd in Sf. cbn [andb] in Sf. destruct (refused (rec_now K w lin)) eqn:Rf; [|discriminate Sf].
      unfold D in Dc. rewrite dom_split, Hd, Rf in Dc. destruct (body_whole_b _); discriminate Dc. }
    assert (X : Ext K s (ahead K f []) (Htx [] true) []).
    { exists [pad K w []]. split; [reflexivity|]. right. split; [exact G|]. exists (pad K w []), [], (rec_now K (pad K w []) lin). split; [reflexivity|]. split; [unfold rec_of; cbn [pad set_body d_st d_line]; rewrite El; reflexivity|]. rewrite Sf. split; [|reflexivity].
      unfold rec_now. cbn [pad set_body d_hdrs d_flags d_body d_data]. rewrite app_nil_r. exact Nd. }
    destruct (whole_run K Q kf cap _ s l R _ _ _ X) as (q & ls & h1 & hs1 & att & Q1 & _ & Q3 & _). pose proof (upto_nil _ _ (pr_up _ _ _ _ _ _ Q3)) as ->. destruct (rel_alike _ _ _ _ Q3) as [_ _ (_ & _ & _ & B4 & _ & _ & B7) _].
    do 3 eexists. exists (Htx [] true). split; [exact Q1|]. split; [exact B4|]. split; [exact (same_long _ _ _ B7)|]. split; [apply good_ahead; exact N|]. intros _ _ Y. destruct (Y eq_refl).
Qed.
Lemma log_text e q ls : GoodE e -> qlog K e q ls -> HapBackConn.Inv (p_back (q_p q)) /\ Forall Has_text (b_log (p_back (q_p q))) /\ exists ns, Forall2 (fun n x => Decided K e n (snd x)) ns (b_log (p_back (q_p q))).
Proof.
  intros G Q1. destruct (owner _ _ _ _ Q1) as (ns & N1 & _). assert (T : Forall Has_text (b_log (p_back (q_p q)))).
  { induction N1 as [|n [p h] ns lg (w0 & c & En & Rc & Dc) _ IH]; constructor; [|exact IH]. cbn [snd] in Dc. unfold rec_of in Rc. destruct (d_st K w0) eqn:Sd; try discriminate Rc. destruct (d_line K w0) as [lin|] eqn:El; [|discriminate Rc]. injection Rc as <-.
    unfold Has_text. cbn [fst snd]. eexists. exact (text_is p _ _ (G w0 lin h (nth_error_In _ _ En) Sd El Dc) Dc). }
  destruct (back_run _ _ _ _ Q1) as (es & Br). split; [exact (HapBackConn.inv _ _ Br T)|]. split; [exact T|]. eauto.
Qed.

(** ** The lemma *)
Theorem texts_any n : nlog K Q kf cap (begin K Q false B) s l n -> exists aa, let os := map (whole_text pad_now) log in Forall2 (fun o a => exists c, ReqOctets strict o a c) os aa /\
  (exists y, concat os = b_put (p_back (p_of K s)) ++ y) /\
  forall k g, nth_error log k = Some g -> exists i w0 o a, nth_error (n_att n) k = Some i /\ nth_error (seen K f) i = Some w0 /\ nth_error os k = Some o /\ nth_error aa k = Some a /\ Of_any w0 (fst g) (snd g) o a.
Proof.
  intros Nl. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & _ & Fw). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pt & _). destruct beside_any as (e & q & ls & hs & Q1 & Bp & Lo & Ge & Cu).
  destruct (log_text e q ls Ge Q1) as ([_ _ _ _ (done & tl & part & E1 & E2 & Tl)] & T & ns & N1). set (lw := b_log (p_back (q_p q))) in *.
  assert (Each : forall k g', nth_error lw k = Some g' -> exists a g i w0, nth_error log k = Some g /\ nth_error (n_att n) k = Some i /\ nth_error (seen K f) i = Some w0 /\ Of_any w0 (fst g) (snd g) (text g') a /\ text g' = whole_text pad_now g).
  { intros k [p' h'] E'. assert (Lk : k < length log) by (rewrite (Forall2_length Lo); exact (nth_lt _ _ _ E')). destruct (nth_some _ _ Lk) as ([p h] & Eg). destruct (forall2_fwd _ _ _ Lo k _ Eg) as (g0 & Eg0 & Ep & Eh). rewrite E' in Eg0. injection Eg0 as <-. cbn [fst snd] in *. subst p'.
    destruct (Fw k _ Eg) as (i & Ei & Li & w0 & Ew & So). cbn [snd] in So. destruct (so_some K w0 h So) as (lin & El & Cs).
    assert (Hi : i < p_got (p_of K s)) by (pose proof (pt_low _ _ _ _ _ _ Pt) as X; rewrite Forall_forall in X; exact (X i (nth_error_In _ _ Ei))).
    assert (Iw : In w0 (seen K f)) by exact (nth_error_In _ _ Ew).
    destruct Cs as [(Sd & Hh & Nc)|(Sd & Dh)].
    - (* the body is arriving *)
      assert (i = nreq K f) as ->. { destruct (Nat.lt_ge_cases i (nreq K f)) as [L|L]; [|rewrite seen_len in Li; lia]. exfalso. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
        unfold seen in Ew. rewrite nth_error_app1 in Ew by (rewrite length_map; exact L). pose proof (nth_error_In _ _ Ew) as I. apply in_map_iff in I as (i0 & <- & I). destruct (kept_at K Kq C kf cap _ _ _ _ _ X i0 I) as (c & c' & d0 & e0 & w' & A & N & A').
        assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). pose proof (proj1 (next_start K Q kf IO' cap c _ d0 e0 c' w' A N A')). congruence. }
      rewrite seen_last in Ew. injection Ew as <-. assert (Gt : p_got (p_of K s) = S (nreq K f)) by (destruct (pt_got _ _ _ _ _ _ Pt) as [G|G]; [lia|exact G]).
      destruct (Cu Sd Gt ltac:(congruence)) as (lin0 & El0 & Eq & HD). rewrite El in El0. injection El0 as <-.
      assert (Eh' : h' = hs). { destruct Eh as [->|(_ & ->)]; [|reflexivity]. exfalso. destruct (forall2_at _ _ _ N1 k _ E') as (m & _ & w1 & c1 & _ & _ & Dc). cbn [snd] in Dc. destruct (d_message _ _ Dc) as (_ & _ & X & _). rewrite Hh in X. discriminate X. }
      subst h'. destruct (any_whole w lin _ p hs Iw ltac:(congruence) El (ex_intro _ h So) HD) as (a & [O1 O2 O3 O4 O5]). exists a, (p, h), (nreq K f), w. split; [exact Eg|]. split; [exact Ei|]. split; [apply seen_last|]. cbn [fst snd]. split.
      + split; try assumption. rewrite <- O4, Eq, Hh. reflexivity.
      + unfold whole_text. rewrite Hh. cbn [fst snd shape hx_eom]. change (Htx (?a ++ BEoh :: dat ?b) false) with (shape a b false). rewrite (front_shape _ _ _ (proj1 (front_headed _))), Eq. reflexivity.
    - (* a whole request *)
      assert (h' = h) as -> by (destruct Eh as [->|(X & _)]; [reflexivity|destruct (d_message _ _ Dh) as (_ & _ & Y & _); congruence]).
      destruct (any_whole w0 lin _ p h Iw ltac:(congruence) El (ex_intro _ h So) Dh) as (a & O). exists a, (p, h), i, w0. split; [exact Eg|]. split; [exact Ei|]. split; [exact Ew|]. split; [exact O|]. unfold whole_text. cbn [snd]. destruct (d_message _ _ Dh) as (_ & _ & -> & _). reflexivity. }
  destruct (forall2_make (fun k g' a => exists g i w0, nth_error log k = Some g /\ nth_error (n_att n) k = Some i /\ nth_error (seen K f) i = Some w0 /\ Of_any w0 (fst g) (snd g) (text g') a /\ text g' = whole_text pad_now g) lw 0 Each) as (aa & La & Ha).
  assert (Em : map (whole_text pad_now) log = map text lw).
  { apply (nth_ext _ _ [] []); [rewrite !length_map; exact (Forall2_length Lo)|]. intros k Lk. rewrite length_map in Lk. destruct (nth_some _ _ Lk) as (g & Eg). destruct (forall2_fwd _ _ _ Lo k g Eg) as (g' & Eg' & _). destruct (Each k g' Eg') as (a & g1 & _ & _ & Eg1 & _ & _ & _ & Tx). rewrite Eg in Eg1. injection Eg1 as <-.
    rewrite (nth_error_nth _ _ [] (map_nth_error (whole_text pad_now) _ _ Eg)), (nth_error_nth _ _ [] (map_nth_error text _ _ Eg')). symmetry. exact Tx. }
  exists aa. cbv zeta. rewrite Em. split; [|split].
  - apply forall2_nth; [rewrite length_map; exact La|]. intros k o Eo. rewrite nth_error_map in Eo. destruct (nth_error lw k) as [g'|] eqn:Eg'; [|discriminate Eo]. injection Eo as <-.
    destruct (Ha k g' Eg') as (a & Ea & g1 & i & w0 & _ & _ & _ & O & _). exists a. split; [exact Ea|exact (oa_octets _ _ _ _ _ O)].
  - rewrite <- Bp, E1, E2, map_app, concat_app. unfold HapBackConn.Tail in Tl. destruct (b_cur (p_back (q_p q))) as [st|].
    + destruct Tl as (-> & -> & Wt). apply Forall_forall with (x := (s_p st, s_h st)) in T; [|rewrite E1; apply in_or_app; right; left; reflexivity]. pose proof (has_text _ T) as Tx. cbn [fst snd] in Tx. destruct (written_prefix _ _ _ _ _ Tx Wt) as (r1 & E3). exists r1. cbn [map concat]. rewrite app_nil_r, E3, app_assoc. reflexivity.
    + destruct Tl as [(-> & ->)|(_ & x & r1 & -> & E3)]; [exists []; rewrite !app_nil_r; reflexivity|]. exists r1. cbn [map concat]. rewrite app_nil_r, E3, app_assoc. reflexivity.
  - intros k g Eg. destruct (forall2_fwd _ _ _ Lo k g Eg) as (g' & Eg' & _). destruct (Ha k g' Eg') as (a & Ea & g1 & i & w0 & Eg1 & Ei & Eq & O & Tx). cbn [Nat.add] in *. rewrite Eg in Eg1. injection Eg1 as <-. exists i, w0, (text g'), a. split; [exact Ei|]. split; [exact Eq|]. split; [exact (map_nth_error _ _ _ Eg')|]. split; [exact Ea|exact O].
Qed.
End ANY.
