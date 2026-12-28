(** * IV833, IV836: the messages on the server connection as whole texts,
      with a request that is still arriving

    HAProxy has put octets on the server connection for messages that were
    made from requests of the client; the last of these requests may still be
    arriving.  [wire_texts]: there is a list of whole request texts, one for
    each message, of which these octets are a front part.  Text number [k]
    is a request [a] that corresponds ([FwdCorr]) to the client's request
    number [n_att n] at [k] ([HapNums]), and the method of the message is
    that of [a].

    For a request whose body is arriving the text is that of the message
    with the body that the client's request has.  That it is there is not
    said: only that what was put is a front part of it.  The client request
    is one of [qs], of which the client has written a front part.

    [HapFeedSrc.feed_source] needs that both connections point to the stream
    of the request at hand.  Here the server connection may also have been
    given up, in the middle of a message, or not taken yet.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr RespEvents HapInterim HapPartial HapFeed HapFeedOut HapFeedSrc HapNums.
From IVLife Require HapRelay.
From FvHttp Require HapReq.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A front part of the longer message: the message itself, or the one with
    the rest of the body. *)
Definition Longer (hs : htx) (g g' : phi * htx) : Prop := fst g' = fst g /\ (snd g' = snd g \/ hx_eom (snd g) = false /\ snd g' = hs).

(** The text of a message, with the body [b] if its own is not at the end. *)
Fixpoint front_part (l : list hblk) : list hblk := match l with BEoh :: _ => [] | x :: t => x :: front_part t | [] => [] end.
Definition whole_text (b : bytes) (g : phi * htx) : bytes := if hx_eom (snd g) then text g else text (fst g, shape (front_part (hx_blks (snd g))) b true).
Lemma front_shape pre d e : Forall head_blk pre -> front_part (hx_blks (shape pre d e)) = pre.
Proof. unfold shape. cbn [hx_blks]. induction 1 as [|x l H _ IH]; [reflexivity|]. destruct x; try destruct H; cbn [app front_part]; rewrite IH; reflexivity. Qed.

Section SRC.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : octs) (s : sst K) (l : lst) (z v : bytes).
Hypotheses (Pq : Forall Plain qs) (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation log := (b_log (p_back (p_of K s))).
Hypotheses (Wr : had K B s ++ z = xs (map ser qs) ++ v) (Lq : nreq K f < length qs).
Hypotheses (Fl : FlagsSeen K qs s) (Live : d_stat K w = DGo \/ d_stat K w = DBlk).

Definition body_now : bytes := match nth_error qs (nreq K f) with Some q => req_body q | None => [] end.
(** The request at hand has no stream yet; or it is complete; or its body is
    arriving. *)
Definition At_hand : Prop := p_got (p_of K s) = nreq K f \/ d_st K w = MDone \/ d_st K w = MData /\ so_far K w <> None /\ d_curr K w <> 0%N.

(** What a message is of the client's request [q]. *)
Record Of_q (q : request) (p : phi) (h : htx) (o : bytes) (a : request) : Prop := mkOf_q {
  oq_corr : FwdCorr q a; oq_octets : exists c, ReqOctets strict o a c; oq_method : HapRelay.meth_of h = req_method a; oq_plain : bytes_eqb (req_method a) s_CONNECT = false }.
Lemma of_whole q w0 lin d p h : In q qs -> Held K q w0 lin -> FlagsOf q (d_flags K w0) -> d = req_body q -> D (HRec lin (d_hdrs K w0) (d_flags K w0) (d_body K w0) d) = DFwd h -> exists a, Of_q q p h (text (p, h)) a.
Proof.
  intros I H Fq -> Dc. rewrite Forall_forall in Pq. destruct (Pq q I) as (Ok & Nc & NT). destruct (held_good _ _ _ _ Ok H Fq (req_body q)) as (G & Sn & Kp).
  destruct (w_request p _ _ G Sn Dc) as (Oa & o & HW & _ & Rd). pose proof (corr_rec p q (HRec lin (d_hdrs K w0) (d_flags K w0) (d_body K w0) (req_body q)) Ok (he_m _ _ _ _ H) (he_u _ _ _ _ H) eq_refl Kp) as Co. eexists. split.
  - exact Co.
  - unfold text. cbn [fst snd]. rewrite HW. eexists. exact (octets_all _ _ _ Rd).
  - rewrite (d_shape _ _ Dc). cbn. unfold HapRelay.meth_of. cbn. reflexivity.
  - rewrite (fc_method _ _ Co). destruct (bytes_eqb (req_method q) s_CONNECT) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. destruct (Nc E).
Qed.
(** The requests before the one at hand, and the one at hand. *)
Lemma seen_held i w0 : nth_error (seen K f) i = Some w0 -> d_st K w0 = MDone -> exists q lin, nth_error qs i = Some q /\ Held K q w0 lin /\ d_data K w0 = req_body q /\ FlagsOf q (d_flags K w0).
Proof.
  intros En Sd. assert (X : exists q lin, nth_error qs i = Some q /\ Held K q w0 lin /\ d_data K w0 = req_body q); [|destruct X as (q & lin & Eq & H & Dt); exists q, lin; split; [exact Eq|]; split; [exact H|]; split; [exact Dt|]; exact (Fl i w0 q En Eq (or_intror Sd))].
  destruct (Nat.lt_ge_cases i (nreq K f)) as [L|L].
  - unfold seen in En. rewrite nth_error_app1 in En by (rewrite length_map; exact L). destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
    destruct (front_reads K Kok Kq C kf OK QOK IO HR cap Hcap _ _ _ _ _ X false B qs v z eq_refl LB Lq Pq Wr) as (F2 & _). destruct (forall2_at _ _ _ F2 _ _ En) as (q & Eq & lin & H & Dt). rewrite nth_error_firstn in Eq. destruct (i <? _); [|discriminate Eq]. eauto.
  - assert (i = nreq K f) as -> by (pose proof (nth_lt _ _ _ En) as X; rewrite seen_len in X; lia). rewrite seen_last in En. injection En as <-.
    destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Live (or_intror Sd)) as (q & lin & c & Eq & H & _ & Dt & _). exists q, lin. auto.
Qed.
Lemma kept_done i w0 : nth_error (seen K f) i = Some w0 -> i < nreq K f -> d_st K w0 = MDone.
Proof.
  intros En L. unfold seen in En. rewrite nth_error_app1 in En by (rewrite length_map; exact L). destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
  pose proof (nth_error_In _ _ En) as I. apply in_map_iff in I as (i0 & <- & I). destruct (kept_at K Kq C kf cap _ _ _ _ _ X i0 I) as (c & c' & d0 & e & w' & A & N & A'). assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). exact (proj1 (next_start K Q kf IO' cap c _ d0 e c' w' A N A')).
Qed.

(** The same run with whole messages: the octets are the same, and each
    message is the same or has the rest of the body. *)
Lemma beside_whole : At_hand -> exists e q ls hs, qlog K e q ls /\ b_put (p_back (q_p q)) = b_put (p_back (p_of K s)) /\ b_sent (p_back (q_p q)) = b_sent (p_back (p_of K s)) /\ Forall2 (Longer hs) log (b_log (p_back (q_p q))) /\
  (forall w0 lin, In w0 (ends K e) -> Read_on K w0 -> d_line K w0 = Some lin -> Good (rec_now K w0 lin)) /\
  (d_st K w = MData -> p_got (p_of K s) = S (nreq K f) -> exists q0 lin rest, nth_error qs (nreq K f) = Some q0 /\ Held K q0 w lin /\ req_body q0 = d_data K w ++ rest /\ rest <> [] /\ D (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) (req_body q0)) = DFwd hs).
Proof.
  pose proof (goods K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Fl Live) as Gd. intros A.
  assert (Same : forall lg lg' : list (phi * htx), lg' = lg -> forall hs, Forall2 (Longer hs) lg lg') by (intros lg lg' -> hs; induction lg as [|g lg IH]; constructor; [split; auto|exact IH]).
  assert (Pr : (p_got (p_of K s) = nreq K f \/ rec_of K w <> None) -> (d_st K w = MData -> p_got (p_of K s) <> S (nreq K f)) -> exists e q ls hs, qlog K e q ls /\ b_put (p_back (q_p q)) = b_put (p_back (p_of K s)) /\ b_sent (p_back (q_p q)) = b_sent (p_back (p_of K s)) /\ Forall2 (Longer hs) log (b_log (p_back (q_p q))) /\
    (forall w0 lin, In w0 (ends K e) -> Read_on K w0 -> d_line K w0 = Some lin -> Good (rec_now K w0 lin)) /\
    (d_st K w = MData -> p_got (p_of K s) = S (nreq K f) -> exists q0 lin rest, nth_error qs (nreq K f) = Some q0 /\ Held K q0 w lin /\ req_body q0 = d_data K w ++ rest /\ rest <> [] /\ D (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) (req_body q0)) = DFwd hs)).
  { intros P N. destruct (projection K Q kf cap _ s l R P) as (q & ls & Q1 & [_ _ (_ & _ & _ & B4 & B5 & _ & B7) _] & _). exists (to_exec K f), q, ls, (Htx [] true). split; [exact Q1|]. split; [exact B4|]. split; [exact B5|]. split; [exact (Same _ _ B7 _)|]. split; [exact Gd|]. intros X Y. destruct (N X Y). }
  destruct A as [A|[A|(Sd & Sf & Cn)]].
  - apply Pr; [auto|]. intros _ X. rewrite A in X. lia.
  - apply Pr; [|congruence]. right. destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Live (or_intror A)) as (q & lin & c & _ & H & _). unfold rec_of. rewrite A, (he_line _ _ _ _ H). discriminate.
  - destruct (got_is _ _ _ _ _ _ _ R) as [G|G]; [apply Pr; [auto|intros _ X; rewrite G in X; lia]|]. clear Pr. destruct (so_far K w) as [h|] eqn:Eh; [|congruence]. clear Sf.
    destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Live (or_introl Sd)) as (q & lin & c & Eq & H & Es & _ & Ln & _). specialize (Ln Sd). pose proof Pq as Pq1. rewrite Forall_forall in Pq1. destruct (Pq1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT).
    assert (Fq : FlagsOf q (d_flags K w)) by (apply (Fl (nreq K f) w q); [exact (seen_last K f)|exact Eq|left; exact Sd]).
    destruct (held_good _ _ _ _ Ok H Fq (req_body q)) as (G1 & Sn & Kp). destruct (he_data _ _ _ _ H) as (rest & Er). assert (Lr : length rest = N.to_nat (d_curr K w)) by (rewrite Er, length_app in Ln; lia).
    assert (Ck : hflag F_CHNK (d_flags K w) = false) by (destruct Fq as (_ & s' & out & Hi & _ & Fk & _); rewrite Fk, (index_all_chnk _ _ _ _ Hi NT); reflexivity).
    pose proof (he_len _ _ _ _ H Ck) as Bd. assert (Cl : hflag F_CLEN (d_flags K w) = true).
    { destruct (hflag F_CLEN (d_flags K w)) eqn:Cl; [reflexivity|]. exfalso. pose proof (g_len _ G1) as Gl. cbn [hr_flags hr_hdrs] in Gl. rewrite Cl in Gl.
      destruct (ser_parts q Ok) as (_ & _ & _ & _ & Co & _). unfold cl_ok in Co. assert (Z : field_values s_content_length (req_fields q) = []); [|rewrite Z in Co; rewrite Er in Co; destruct (d_data K w), rest; try discriminate Co; cbn in Lr; lia].
      rewrite <- (kept_values s_content_length), <- Kp, kept_values; [exact Gl| |]; intros f0 E0; unfold kept; rewrite <- has_us_lower, E0; reflexivity. }
    assert (Cm : Coming K w) by (split; [exact Sd|split; [exact Cl|rewrite Bd, Er, length_app; lia]]). assert (Nr : rest <> []) by (intros ->; cbn in Lr; lia).
    assert (Lb : (N.of_nat (length (d_data K w ++ rest)) = d_body K w)%N) by (rewrite <- Er; symmetry; exact Bd).
    destruct (whole_run _ _ _ _ _ _ _ R _ _ _ (ahead_ext K s h lin rest Eh (he_line _ _ _ _ H) Cm Lb G)) as (qw & ls & h1 & hs1 & att & Q1 & _ & Q3 & _ & Q5). destruct (Q5 G _ Eh) as (-> & ->). clear Q5.
    pose proof Q3 as [U _ _ _ [(_ & _ & _ & B4 & B5 & _) Lg _] _ _]. destruct (pad_whole K w lin h rest Eh (he_line _ _ _ _ H) Cm Lb) as (HD & _).
    eexists _, qw, ls, (shape (front_of (rec_now K w lin)) (d_data K w ++ rest) true). split; [exact Q1|]. split; [exact B4|]. split; [exact B5|]. split; [|split; [exact (goods_ahead K s Gd Cm rest)|]].
    + destruct att; [|exact (Same _ _ Lg _)]. destruct Lg as (l1 & p1 & -> & ->). apply Forall2_app; [exact (Same _ _ eq_refl _)|]. constructor; [|constructor]. split; [reflexivity|right]. cbn [snd]. split; [|reflexivity].
      destruct (upto_same _ _ _ U) as (_ & _ & X & _). rewrite X. destruct rest; [congruence|reflexivity].
    + intros _ _. exists q, lin, rest. split; [exact Eq|]. split; [exact H|]. split; [exact Er|]. split; [exact Nr|]. unfold rec_now, pad in HD. cbn [set_body d_hdrs d_flags d_body d_data] in HD. rewrite Er. exact HD.
Qed.
Lemma forall2_fwd {A T : Type} (P : A -> T -> Prop) l1 l2 : Forall2 P l1 l2 -> forall n x, nth_error l1 n = Some x -> exists y, nth_error l2 n = Some y /\ P x y.
Proof. induction 1 as [|x y l1 l2 H _ IH]; intros [|n] u E; try discriminate E; [injection E as <-; exists y; auto|exact (IH n u E)]. Qed.
Lemma forall2_make {A T : Type} (P : nat -> A -> T -> Prop) (l1 : list A) : forall k, (forall n x, nth_error l1 n = Some x -> exists y, P (k + n) x y) -> exists l2, length l2 = length l1 /\ forall n x, nth_error l1 n = Some x -> exists y, nth_error l2 n = Some y /\ P (k + n) x y.
Proof.
  induction l1 as [|x l1 IH]; intros k H; [exists []; split; [reflexivity|intros [|n] x E; discriminate E]|]. destruct (H 0 x eq_refl) as (y & Py). destruct (IH (S k)) as (l2 & Ln & H2).
  { intros n u E. destruct (H (S n) u E) as (v0 & Pv). exists v0. rewrite <- Nat.add_succ_comm in Pv. exact Pv. }
  exists (y :: l2). split; [cbn; congruence|]. intros [|n] u E; [injection E as <-; exists y; auto|]. destruct (H2 n u E) as (v0 & Ev & Pv). exists v0. split; [exact Ev|]. rewrite <- Nat.add_succ_comm. exact Pv.
Qed.

Lemma forall2_nth {A T : Type} (P : A -> T -> Prop) (l1 : list A) : forall (l2 : list T), length l2 = length l1 -> (forall n x, nth_error l1 n = Some x -> exists y, nth_error l2 n = Some y /\ P x y) -> Forall2 P l1 l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] L H; try discriminate L; constructor; [destruct (H 0 x eq_refl) as (y0 & E & X); injection E as <-; exact X|]. apply IH; [cbn in L; congruence|]. intros n u E. exact (H (S n) u E).
Qed.
(** IV833, IV836 *)
Theorem wire_texts n : nlog K Q kf cap (begin K Q false B) s l n -> At_hand -> exists aa, let os := map (whole_text body_now) log in Forall2 (fun o a => exists c, ReqOctets strict o a c) os aa /\
  (exists y, concat os = b_put (p_back (p_of K s)) ++ y) /\
  forall k g, nth_error log k = Some g -> exists i q o a, nth_error (n_att n) k = Some i /\ nth_error qs i = Some q /\ nth_error os k = Some o /\ nth_error aa k = Some a /\ Of_q q (fst g) (snd g) o a.
Proof.
  intros Nl A. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & _ & Fw). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pt & _). destruct (beside_whole A) as (e & q & ls & hs & Q1 & Bp & _ & Lo & Ge & Cu).
  destruct (whole_log K e q ls Ge Q1) as ([_ _ _ _ (done & tl & part & E1 & E2 & Tl)] & T & ns & N1 & _). set (lw := b_log (p_back (q_p q))) in *.
  assert (Each : forall k g', nth_error lw k = Some g' -> exists a g i q0, nth_error log k = Some g /\ nth_error (n_att n) k = Some i /\ nth_error qs i = Some q0 /\ Of_q q0 (fst g) (snd g) (text g') a /\ text g' = whole_text body_now g).
  { intros k [p' h'] E'. assert (Lk : k < length log) by (rewrite (Forall2_length Lo); exact (nth_lt _ _ _ E')). destruct (nth_some _ _ Lk) as ([p h] & Eg). destruct (forall2_fwd _ _ _ Lo k _ Eg) as (g0 & Eg0 & Ep & Eh). rewrite E' in Eg0. injection Eg0 as <-. cbn [fst snd] in *. subst p'.
    destruct (Fw k _ Eg) as (i & Ei & Li & w0 & Ew & So). cbn [snd] in So. destruct (so_some K w0 h So) as (lin & El & Cs).
    assert (Hi : i < p_got (p_of K s)) by (pose proof (pt_low _ _ _ _ _ _ Pt) as X; rewrite Forall_forall in X; exact (X i (nth_error_In _ _ Ei))).
    destruct Cs as [(Sd & Hh & _)|(Sd & Dh)].
    - (* the body is arriving *)
      assert (i = nreq K f) as -> by (destruct (Nat.lt_ge_cases i (nreq K f)) as [L|L]; [pose proof (kept_done i w0 Ew L); congruence|rewrite seen_len in Li; lia]). rewrite seen_last in Ew. injection Ew as <-.
      assert (Gt : p_got (p_of K s) = S (nreq K f)) by (destruct (pt_got _ _ _ _ _ _ Pt) as [G|G]; [lia|exact G]). destruct (Cu Sd Gt) as (q0 & lin0 & rest & Eq & H & Er & Nr & HD). rewrite (he_line _ _ _ _ H) in El. injection El as <-.
      assert (Fq : FlagsOf q0 (d_flags K w)) by (apply (Fl (nreq K f) w q0); [exact (seen_last K f)|exact Eq|left; exact Sd]).
      assert (Eh' : h' = hs). { destruct Eh as [->|(_ & ->)]; [|reflexivity]. exfalso. destruct (forall2_at _ _ _ N1 k _ E') as (m & _ & w1 & c1 & _ & _ & Dc). cbn [snd] in Dc. destruct (d_message _ _ Dc) as (_ & _ & X & _). rewrite Hh in X. discriminate X. }
      subst h'. destruct (of_whole q0 w lin0 _ p hs (nth_error_In _ _ Eq) H Fq eq_refl HD) as (a & [O1 O2 O3 O4]). exists a, (p, h), (nreq K f), q0. split; [exact Eg|]. split; [exact Ei|]. split; [exact Eq|]. cbn [fst snd]. split; [|unfold whole_text; rewrite Hh; cbn [fst snd shape hx_eom]; change (Htx (?a ++ BEoh :: dat ?b) false) with (shape a b false); rewrite (front_shape _ _ _ (proj1 (front_headed _))); unfold body_now; rewrite Eq, (d_shape _ _ HD); reflexivity].
      split; try assumption. rewrite <- O3, (d_shape _ _ HD), Hh. reflexivity.
    - (* a whole request *)
      assert (h' = h) as -> by (destruct Eh as [->|(X & _)]; [reflexivity|destruct (d_message _ _ Dh) as (_ & _ & Y & _); congruence]).
      destruct (seen_held i w0 Ew Sd) as (q0 & lin0 & Eq & H & Dt & Fq). rewrite (he_line _ _ _ _ H) in El. injection El as <-. unfold rec_now in Dh.
      destruct (of_whole q0 w0 lin0 _ p h (nth_error_In _ _ Eq) H Fq Dt Dh) as (a & O). exists a, (p, h), i, q0. split; [exact Eg|]. split; [exact Ei|]. split; [exact Eq|]. split; [exact O|]. unfold whole_text. cbn [snd]. destruct (d_message _ _ Dh) as (_ & _ & -> & _). reflexivity. }
  destruct (forall2_make (fun k g' a => exists g i q0, nth_error log k = Some g /\ nth_error (n_att n) k = Some i /\ nth_error qs i = Some q0 /\ Of_q q0 (fst g) (snd g) (text g') a /\ text g' = whole_text body_now g) lw 0 Each) as (aa & La & Ha).
  assert (Em : map (whole_text body_now) log = map text lw).
  { apply (nth_ext _ _ [] []); [rewrite !length_map; exact (Forall2_length Lo)|]. intros k Lk. rewrite length_map in Lk. destruct (nth_some _ _ Lk) as (g & Eg). destruct (forall2_fwd _ _ _ Lo k g Eg) as (g' & Eg' & _). destruct (Each k g' Eg') as (a & g1 & _ & _ & Eg1 & _ & _ & _ & Tx). rewrite Eg in Eg1. injection Eg1 as <-.
    rewrite (nth_error_nth _ _ [] (map_nth_error (whole_text body_now) _ _ Eg)), (nth_error_nth _ _ [] (map_nth_error text _ _ Eg')). symmetry. exact Tx. }
  exists aa. cbv zeta. rewrite Em. split; [|split].
  - apply forall2_nth; [rewrite length_map; exact La|]. intros k o Eo. rewrite nth_error_map in Eo. destruct (nth_error lw k) as [g'|] eqn:Eg'; [|discriminate Eo]. injection Eo as <-.
    destruct (Ha k g' Eg') as (a & Ea & g1 & i & q0 & _ & _ & _ & O & _). exists a. split; [exact Ea|exact (oq_octets _ _ _ _ _ O)].
  - rewrite <- Bp, E1, E2, map_app, concat_app. unfold Tail in Tl. destruct (b_cur (p_back (q_p q))) as [st|].
    + destruct Tl as (-> & -> & Wt). apply Forall_forall with (x := (s_p st, s_h st)) in T; [|rewrite E1; apply in_or_app; right; left; reflexivity]. pose proof (has_text _ T) as Tx. cbn [fst snd] in Tx. destruct (written_prefix _ _ _ _ _ Tx Wt) as (r1 & E3). exists r1. cbn [map concat]. rewrite app_nil_r, E3, app_assoc. reflexivity.
    + destruct Tl as [(-> & ->)|(_ & x & r1 & -> & E3)]; [exists []; rewrite !app_nil_r; reflexivity|]. exists r1. cbn [map concat]. rewrite app_nil_r, E3, app_assoc. reflexivity.
  - intros k g Eg. destruct (forall2_fwd _ _ _ Lo k g Eg) as (g' & Eg' & _). destruct (Ha k g' Eg') as (a & Ea & g1 & i & q0 & Eg1 & Ei & Eq & O & Tx). cbn [Nat.add] in *. rewrite Eg in Eg1. injection Eg1 as <-. exists i, q0, (text g'), a. split; [exact Ei|]. split; [exact Eq|]. split; [exact (map_nth_error _ _ _ Eg')|]. split; [exact Ea|exact O].
Qed.
End SRC.
