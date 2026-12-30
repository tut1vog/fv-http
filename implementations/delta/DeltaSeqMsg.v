(** * IV1064 (file DeltaSeqMsg): a request whose body is to come

    What is known of a request by length from the state of the client
    connection alone, before its body is there: whatever the [N] octets are
    that are to come, the message is written as a header section, the octets
    that came, and those; and this is one request ([ready_now]).  So of the
    text on the server connection everything but the content is decided when
    the stream is made, and more of the body changes nothing of it
    ([ready_more]).

    [const_step], [far_step]: a step of the demultiplexer behind the header
    section leaves the request as it is.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapFeed HapFeedOut HapFeedSrc HapWire.
From FvHttp Require HapReq.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** One request of the strict grammar, with the method [m], no CONNECT. *)
Definition Okm (m u : bytes) : Prop := exists a c, ReqOctets strict u a c /\ req_method a = m /\ m <> s_CONNECT.
Definition Okt (u : bytes) : Prop := exists m, Okm m u.
(** The message of [pre] and [d], with any [N] octets behind: its text is
    [H], [d] and these octets. *)
Definition Msg (p : phi) (pre : list hblk) (d : bytes) (N : nat) (H : bytes) : Prop :=
  forall z, length z = N -> W p (shape pre (d ++ z) true) = Some (H ++ d ++ z) /\ Okm (HapProxy.meth_of (shape pre [] true)) (H ++ d ++ z).
Definition Ready (h : htx) (N : nat) : Prop := exists pre d, HapFeed.Headed pre /\ h = shape pre d (N =? 0) /\ forall p, exists H, Msg p pre d N H.
Lemma msg_more p pre d x N H : Msg p pre d (length x + N) H -> Msg p pre (d ++ x) N H.
Proof. intros M z L. rewrite <- !app_assoc. apply M. rewrite length_app. lia. Qed.
Lemma shape_same pre d e pre' d' e' : HapFeed.Headed pre -> HapFeed.Headed pre' -> shape pre d e = shape pre' d' e' -> pre = pre' /\ d = d' /\ e = e'.
Proof. intros (F & _) (F' & _) E. injection E as E ->. destruct (head_cut _ _ _ _ F F' E) as (-> & D). rewrite (dat_same _ _ D). auto. Qed.
Lemma zero_nat N : (N =? 0) = is_nil (repeat x00 N). Proof. destruct N; reflexivity. Qed.
Lemma nil_len (z : bytes) : is_nil z = (length z =? 0). Proof. destruct z; reflexivity. Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Behind := (Behind K C cap).
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).

Definition Past (w : dst K) : Prop := forall k, d_st K w <> MHdr k.
Definition need (w : dst K) : nat := match d_st K w with MDone => 0 | _ => N.to_nat (d_curr K w) end.
(** The chunked request at hand. *)
Definition Chk_at (w : dst K) : Prop := Past w /\ exists l, d_line K w = Some l /\ chunk_dom (rec_now K w l) = true.
(** What the rest needs of a request that is written on. *)
Definition Stands (w : dst K) : Prop := (so_far K w <> None \/ Chk_at w -> Fit K w) /\ (d_st K w = MData -> so_far K w <> None -> d_curr K w <> 0%N).

Lemma far_dom w h : so_far K w = Some h -> exists l, d_line K w = Some l /\ head_dom (rec_now K w l) = true /\ (d_st K w = MData \/ d_st K w = MDone).
Proof.
  intros E. pose proof E as E0. unfold so_far in E0. destruct (so_some K w h E) as (l & El & A). exists l. split; [exact El|]. rewrite El in E0.
  destruct A as [(S & _)|(S & D')]; rewrite S in E0; (split; [|auto]); [|exact (fwd_dom _ _ D')]. destruct (head_dom (rec_now K w l)); [reflexivity|discriminate E0].
Qed.
Lemma far_past w h : so_far K w = Some h -> Past w.
Proof. intros E k. destruct (far_dom _ _ E) as (_ & _ & _ & [S|S]); rewrite S; discriminate. Qed.
Lemma dom_count r : head_dom r = true -> hflag F_CHNK (hr_flags r) = false.
Proof. unfold head_dom. rewrite !andb_true_iff, !negb_true_iff. tauto. Qed.
Lemma chk_far w : Chk_at w -> so_far K w = None.
Proof. intros (_ & l & El & Dm). destruct (so_far K w) as [h|] eqn:E; [|reflexivity]. destruct (far_dom _ _ E) as (l' & El' & Dm' & _). rewrite El in El'. injection El' as <-. rewrite (chunk_not_before _ Dm) in Dm'. discriminate Dm'. Qed.
Lemma far_len w h : so_far K w = Some h -> is_chk h = false.
Proof.
  intros E. destruct (far_dom _ _ E) as (l & El & Dm & _). pose proof (dom_count _ Dm) as F. destruct (so_some K w h E) as (l' & El' & A). rewrite El in El'. injection El' as <-.
  destruct A as [(_ & -> & _)|(_ & D')]; [|rewrite (d_shape _ _ D')]; cbn; exact F.
Qed.
Lemma chk_is r : hflag F_CHNK (hr_flags r) = true -> is_chk (chk_msg r) = true. Proof. intros F. exact F. Qed.

(** The text, whatever is to come. *)
Theorem ready_now w h : Behind w -> so_far K w = Some h -> Fit K w -> (d_st K w = MData -> d_curr K w <> 0%N) -> Ready h (need w).
Proof.
  intros Bh Sf Ft Nz. destruct (far_dom _ _ Sf) as (l & El & Hd & St). pose proof (far_past _ _ Sf) as Ps. pose proof (read_any K C HR HM cap Hcap w l Bh Ps El Hd) as Ra.
  pose proof (dom_count _ Hd) as Fl. cbn [rec_now hr_flags] in Fl. destruct Bh as [(k & X)|(_ & [_ Ct])]; [destruct (Ps _ X)|]. specialize (Ct Fl).
  assert (Go : forall z, length z = need w -> D (HRec l (d_hdrs K w) (d_flags K w) (d_body K w) (d_data K w ++ z)) = DFwd (shape (front_of (rec_now K w l)) (d_data K w ++ z) true)).
  { intros z L. unfold need in L. destruct (so_some K w h Sf) as (l' & El' & A). rewrite El in El'. injection El' as <-. destruct A as [(S & Eh & _)|(S & Dh)]; rewrite S in L.
    - destruct Ct as [(_ & Ct)|(X & _)]; [|congruence]. unfold so_far in Sf. rewrite El, S in Sf. destruct (head_dom (rec_now K w l) && negb (refused (rec_now K w l))) eqn:Hx; [|discriminate Sf]. apply andb_true_iff in Hx as (_ & H2). apply negb_true_iff in H2.
      unfold D. rewrite dom_split. change (head_dom (HRec _ _ _ _ _)) with (head_dom (rec_now K w l)). rewrite Hd. change (refused (HRec _ _ _ _ _)) with (refused (rec_now K w l)). rewrite H2.
      unfold body_whole_b. cbn [hr_flags hr_len hr_data]. rewrite length_app. replace (d_body K w =? N.of_nat (length (d_data K w) + length z))%N with true by (symmetry; apply N.eqb_eq; lia). destruct (hflag F_CLEN (d_flags K w)) eqn:Cl; [reflexivity|].
      exfalso. pose proof (no_len K w l Ra Hd) Cl as X. congruence.
    - destruct z; [|discriminate L]. rewrite app_nil_r. change (HRec _ _ _ _ _) with (rec_now K w l). rewrite Dh, (d_shape _ _ Dh). reflexivity. }
  exists (front_of (rec_now K w l)), (d_data K w). split; [apply front_headed|]. split.
  - destruct (so_some K w h Sf) as (l' & El' & A). rewrite El in El'. injection El' as <-. unfold need. destruct A as [(S & Eh & _)|(S & Dh)]; rewrite S.
    + rewrite Eh. specialize (Nz S). destruct (Nat.eqb_spec (N.to_nat (d_curr K w)) 0); [lia|reflexivity].
    + rewrite (d_shape _ _ Dh). reflexivity.
  - intros p. exists (head_text p (rec_now K w l)). intros z L. destruct (good_any K w l Ra Hd (d_data K w ++ z)) as (G & _). pose proof (sound_any K w l Ra Hd Ft (d_data K w ++ z)) as Sn.
    pose proof (text_is p _ _ G (Go z L)) as Tx. destruct (w_request p _ _ G Sn (Go z L)) as (_ & o & HW & _ & Rd). rewrite Tx in HW. injection HW as <-.
    split; [exact Tx|]. do 2 eexists. split; [exact (octets_all _ _ _ Rd)|]. split; [reflexivity|]. intros X. change (hl_m l = s_CONNECT) in X. unfold head_dom in Hd. rewrite HapReq.is_connect_find in Hd. cbn [rec_now hr_line] in Hd. rewrite X in Hd. rewrite !andb_true_iff in Hd. destruct Hd as ((_ & Hd) & _). discriminate Hd.
Qed.

(** ** The demultiplexer behind the header section *)
Record Kept (w w' : dst K) : Prop := mkKept {
  ke_past : Past w'; ke_line : d_line K w' = d_line K w; ke_hdrs : d_hdrs K w' = d_hdrs K w; ke_flags : d_flags K w' = d_flags K w;
  ke_body : hflag F_CHNK (d_flags K w) = false -> d_body K w' = d_body K w }.
Lemma kept_refl w : Past w -> Kept w w. Proof. intros P. split; auto. Qed.
Lemma kept_body w t r ev w' : Past w -> inbody (d_st K w) -> Behind w -> BodyCall K Q cap w t r ev w' -> Kept w w'.
Proof.
  intros P Ib Bh (q' & (Br & _) & _ & _ & (d & E & _) & _). destruct (line_const _ (d_view K w t) _ _ P Br) as (L1 & L2 & L3). destruct (flags_const _ (d_view K w t) _ _ P Br) as (F1 & _). cbn [d_view q_line q_hdrs q_flags] in *.
  rewrite E. split; cbn [set_body d_line d_hdrs d_flags d_body d_st]; auto. intros F. destruct Bh as [(k & X)|(_ & [_ Ct])]; [destruct (P _ X)|]. specialize (Ct F).
  destruct (by_count _ _ _ _ Br eq_refl F) as (_ & _ & X & _); [destruct Ct as [Y|Y]; [left|right]; exact Y|]. exact X.
Qed.
Theorem const_step x v y : Ds x v y -> Past (snd x) -> Behind (snd x) -> Kept (snd x) (snd y).
Proof.
  intros S P Bh. pose proof (past_step _ _ _ _ _ _ S P) as P'. destruct S; cbn [snd] in *; try exact (kept_refl _ P); try (exfalso; eapply P; eassumption); try (split; auto; reflexivity).
  - eapply kept_body; eassumption.
  - destruct (kept_body _ _ _ _ _ P H Bh H0) as [A1 A2 A3 A4 A5]. split; auto.
  - destruct (kept_body _ _ _ _ _ P H Bh H0) as [A1 A2 A3 A4 A5]. split; auto.
  - destruct (d_st K w); split; auto; reflexivity.
Qed.
Lemma chk_step x v y : Ds x v y -> Behind (snd x) -> Chk_at (snd x) -> Chk_at (snd y).
Proof.
  intros S Bh (P & l & El & Dm). destruct (const_step _ _ _ S P Bh) as [A1 A2 _ A4 _]. split; [exact A1|]. exists l. split; [congruence|]. unfold chunk_dom, rec_now in *. cbn [hr_flags hr_line] in *. rewrite A4. exact Dm.
Qed.
Lemma count_need w h : Behind w -> so_far K w = Some h -> (N.of_nat (length (d_data K w) + need w) = d_body K w)%N /\ exists pre, HapFeed.Headed pre /\ h = shape pre (d_data K w) (match d_st K w with MDone => true | _ => false end).
Proof.
  intros Bh Sf. destruct (far_dom _ _ Sf) as (l & El & Hd & St). pose proof (dom_count _ Hd) as Fl. pose proof (far_past _ _ Sf) as Ps. destruct Bh as [(k & X)|(_ & [_ Ct])]; [destruct (Ps _ X)|]. specialize (Ct Fl).
  split; [unfold need; destruct Ct as [(S & Q')|(S & Q')]; rewrite S; lia|]. exists (front_of (rec_now K w l)). split; [apply front_headed|]. destruct (so_some K w h Sf) as (l' & El' & A). rewrite El in El'. injection El' as <-.
  destruct A as [(S & -> & _)|(S & Dh)]; rewrite S; [reflexivity|]. exact (d_shape _ _ Dh).
Qed.
(** The message as far as it is there does not change: nor does what is to come. *)
Lemma far_step x v y h : Ds x v y -> Behind (snd x) -> Behind (snd y) -> so_far K (snd x) = Some h -> so_far K (snd y) = Some h -> need (snd y) = need (snd x).
Proof.
  intros S B1 B2 E1 E2. destruct (count_need _ _ B1 E1) as (N1 & pre1 & F1 & S1). destruct (count_need _ _ B2 E2) as (N2 & pre2 & F2 & S2). rewrite S1 in S2. destruct (shape_same _ _ _ _ _ _ F1 F2 S2) as (_ & D' & _).
  destruct (far_dom _ _ E1) as (l & El & Hd & _). pose proof (ke_body _ _ (const_step _ _ _ S (far_past _ _ E1) B1) (dom_count _ Hd)) as Eb. rewrite D' in N1. lia.
Qed.
(** And more of the body: as many octets less to come. *)
Theorem ready_more x v y h h' z : Ds x v y -> Behind (snd x) -> Behind (snd y) -> Stands (snd y) -> so_far K (snd x) = Some h -> so_far K (snd y) = Some h' -> d_data K (snd y) = d_data K (snd x) ++ z -> z <> [] ->
  need (snd x) = length z + need (snd y) /\ exists pre d, HapFeed.Headed pre /\ h = shape pre d false /\ h' = shape pre (d ++ z) (need (snd y) =? 0).
Proof.
  intros S B1 B2 (_ & Nz) E1 E2 Ed N. destruct (count_need _ _ B1 E1) as (N1 & _). destruct (count_need _ _ B2 E2) as (N2 & pre2 & F2 & S2).
  destruct (far_dom _ _ E1) as (l & El & Hd & _). pose proof (ke_body _ _ (const_step _ _ _ S (far_past _ _ E1) B1) (dom_count _ Hd)) as Eb. rewrite Ed, length_app in N2. split; [lia|].
  destruct (body_step K Q cap x v y h h' z S E1 E2 Ed N) as (pre & d & e & F & A1 & A2). exists pre, d. split; [exact F|]. split; [exact A1|]. rewrite A2 in S2. destruct (shape_same _ _ _ _ _ _ F F2 S2) as (_ & _ & ->). rewrite A2. f_equal.
  unfold need. destruct (far_dom _ _ E2) as (_ & _ & _ & [X|X]); rewrite X; [|reflexivity]. specialize (Nz X). destruct (Nat.eqb_spec (N.to_nat (d_curr K (snd y))) 0); [|reflexivity]. exfalso. apply Nz; [congruence|lia].
Qed.
End ANY.
