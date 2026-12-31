(** * IV1109 (file DeltaCarryRow): what HAProxy holds and writes on, by the
      client's own request

    [DeltaCarry] ties each message on the server connection to what HAProxy
    had read.  Here the client's octets are a [Row] of requests of the strict
    grammar, each by length or in chunks, and then anything, and what HAProxy
    had read is tied to the client's request with that number:

    - [shown_run]: past the header section, the method and the target are the
      client's; the content is a front part of the client's; a request that is
      whole says all that the client's says ([DeltaClientRow.Holds_all]).
      So also after HAProxy gave up on the request.  One case is apart: when
      HAProxy refused the chunked body itself ([Broke]), the model of the call
      does not say what the message then holds ([HapDemux.BodyCall]);
    - [named_row]: so [DeltaCarry]'s two predicates hold, with [View] and
      [Cview] for them;
    - [tale_row]: each message on the server connection is told by them.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets HapReq HapReqLine HapHeaders HapFwd HapFull.
From HapFV Require Import HapOct HapState HapBody HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapFeed HapFeedOut HapFeedSrc HapWire HapFwdObs.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaMixHap DeltaSeqCut DeltaClientChunk DeltaClientRow DeltaMeth DeltaMethRow DeltaCarry.
From IVLife Require Import HapFeed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma head_line T p c x st fl len l hs w q y cl : HeadReads T -> st_head T (c ++ x) (HrDone (length c) st fl len l hs) -> (Z.of_nat (length c) <= 2147483647)%Z ->
  Req p (c ++ w) q y cl -> hl_m l = req_method q /\ hl_u l = req_target q.
Proof.
  intros R H B HR. destruct (proj1 (head_at _ _ _ _ _ _ _ _ R H B) w) as (x1 & E1). apply hap_reqline_refines in E1.
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead _ _ _ _ _ _]; subst.
  destruct (hap_rl_agree _ _ _ _ _ _ _ _ _ E1 Hhead) as (Em & _). cbn [req_method req_target]. split; congruence.
Qed.

(** ** What stands for the client's request in what HAProxy holds *)
(** The fields, for the names that HAProxy only copies, and for Host. *)
Definition Kept_n (n : bytes) : Prop := keep_hap n = true \/ n = s_host.
Definition Flds (q : request) (r : hrec) : Prop := forall n, Kept_n n -> field_values n (hr_hdrs r) = field_values n (req_fields q).
Definition Line_is (q : request) (r : hrec) : Prop := hl_m (hr_line r) = req_method q /\ hl_u (hr_line r) = req_target q.
Definition with_more (r : hrec) (z : bytes) : hrec := HRec (hr_line r) (hr_hdrs r) (hr_flags r) (hr_len r) (hr_data r ++ z).
(** By length: [N] octets of the body are to come. *)
Definition View (q : request) (h : htx) : Prop := exists r N b, Line_is q r /\ req_body q = hr_data r ++ b /\ h = shape (front_of r) (hr_data r) (N =? 0) /\
  (forall z, length z = N -> Good (with_more r z) /\ Sound (with_more r z) /\ D (with_more r z) = DFwd (shape (front_of r) (hr_data r ++ z) true)) /\
  (N = 0 -> b = [] /\ Flds q r).
(** In chunks; [Bad]: HAProxy refused the body. *)
Definition Cview (Bad : Prop) (q : request) (r : hrec) (d : bytes) (t : list field) (s : xst) : Prop :=
  Line_is q r /\ (Bad \/ exists b, req_body q = d ++ b) /\ (s = XDone -> req_body q = d /\ Kept_tlr q t /\ Flds q r).

Lemma run_err_state CC q h q' : HapRun CC q h q' -> q_err q = None -> forall s p, q_err q' = Some (s, p) -> q_state q' = s.
Proof.
  intros R E. destruct R as [q|q h q1 e q2 R St]; intros s p X; [congruence|]. destruct St; cbn in *; unfold q_eat, q_fail in *; cbn in *; try congruence.
Qed.
Lemma pay_used h : length (b_pay h) <= length (b_used h).
Proof. unfold b_pay, b_used. induction h as [|e h IH]; [reflexivity|]. cbn [flat_map]. rewrite !length_app. destruct e; cbn; lia. Qed.

Section ROW.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)) (HT : TlrReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Local Abbreviation seq := (seq_run K Kq C kf cap B).
Local Abbreviation cur c := (snd (c_at c)).
Variables (row : bytes) (us : list bytes) (qs : list request).
Hypothesis RW : Row row us qs.
Local Abbreviation Got := (Row_got K row).

Lemma live_line x q l : seq x -> Got x -> Live K (cur (h_c (hx_b K x))) -> Past K (cur (h_c (hx_b K x))) -> nth_error qs (c_n (h_c (hx_b K x))) = Some q -> d_line K (cur (h_c (hx_b K x))) = Some l ->
  hl_m l = req_method q /\ hl_u l = req_target q.
Proof.
  intros R O G N Eq El. set (c := h_c (hx_b K x)) in *. pose proof (Forall2_length (rw_msgs _ _ _ RW)) as Ln2.
  assert (Ln : c_n c < length us) by (rewrite Ln2; apply nth_error_Some; congruence). destruct (nth_error us (c_n c)) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia].
  destruct (row_run K Kok Kq C kf OK QOK IO HR HT cap Hcap B LB row us qs RW x R O ltac:(fold c; lia)) as [(B1 & tr1 & R1 & Eh) _ _]. fold c in R1, Eh.
  destruct O as (z & Ez). fold c in Ez. destruct (c_at c) as [o w] eqn:Ec. cbn [snd] in *.
  destruct (now_used K Kok Kq C OK QOK cap _ _ _ _ R1 G N) as (y & Ey & I). destruct (inv_head _ _ _ I N) as (c0 & d & st & len & l0 & -> & Hh & El0). cbn [q_line q_flags q_hdrs d_view] in *. assert (l0 = l) as -> by congruence.
  rewrite <- app_assoc in Ey. pose proof (head_within K Kok Kq C cap OK QOK _ _ _ _ _ _ _ _ _ _ _ R1 N Ey Hh) as Lc.
  destruct (msg_at _ _ _ RW _ _ _ Eu Eq) as ((cl & (_ & Oc)) & _ & _). destruct (rw_all _ _ _ RW) as (rest & Er). rewrite Eh, Ey, Er, (concat_cut _ _ _ Eu), <- !app_assoc in Ez. apply app_inv_head in Ez.
  specialize (Oc (concat (skipn (S (c_n c)) us) ++ rest)). rewrite <- Ez in Oc. destruct Hh as (a & Hh).
  exact (head_line _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh ltac:(clear - Lc Hcap; unfold octs, bytes in *; lia) Oc).
Qed.
Lemma past_line w : Behind K C cap w -> Past K w -> exists l, d_line K w = Some l.
Proof. intros [(k & X)|(_ & [(_ & _ & _ & _ & l & _ & _ & El & _) _])] P; [destruct (P _ X)|eauto]. Qed.

(** HAProxy refused the message behind its header section. *)
Definition Broke (w : dst K) : Prop := exists s p, d_stat K w = HapDemux.DRefuse s p /\ forall k, s <> MHdr k.
Record Shown (q : request) (w : dst K) : Prop := mkShown {
  sh_line : exists l, d_line K w = Some l /\ hl_m l = req_method q /\ hl_u l = req_target q;
  sh_body : Broke w \/ exists b, req_body q = d_data K w ++ b;
  sh_whole : d_st K w = MDone -> Holds_all K q w;
  sh_bad : Broke w -> hflag F_CHNK (d_flags K w) = true /\ d_st K w <> MDone }.
Lemma live_sound w : Live K w -> ~ Broke w.
Proof. intros [L|L] (s & p & E & _); congruence. Qed.
Lemma live_shown x q : seq x -> Got x -> Live K (cur (h_c (hx_b K x))) -> Past K (cur (h_c (hx_b K x))) -> nth_error qs (c_n (h_c (hx_b K x))) = Some q -> Shown q (cur (h_c (hx_b K x))).
Proof.
  intros R O G N Eq. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & I). pose proof (inv_behind K Kok Kq C kf OK QOK IO cap B LB _ _ _ _ I) as Bh.
  destruct (past_line _ Bh N) as (l & El). pose proof (Forall2_length (rw_msgs _ _ _ RW)) as Ln2.
  assert (Eu : exists u, nth_error us (c_n (h_c (hx_b K x))) = Some u) by (destruct (nth_error us _) as [u|] eqn:Eu; [eauto|]; apply nth_error_None in Eu; assert (c_n (h_c (hx_b K x)) < length qs) by (apply nth_error_Some; congruence); unfold bytes in *; lia).
  destruct Eu as (u & Eu). split.
  - exists l. split; [exact El|]. exact (live_line x q l R O G N Eq El).
  - right. destruct (row_part K Kok Kq C kf OK QOK IO HR HT cap Hcap B LB row us qs RW x u q R O Eu Eq G N) as (_ & _ & _ & H). exact H.
  - intros D. exact (proj2 (row_says K Kok Kq C kf OK QOK IO HR HT cap Hcap B LB row us qs RW x u q R O Eu Eq D)).
  - intros Br. destruct (live_sound _ G Br).
Qed.
(** A step after which HAProxy reads no more. *)
Lemma live_dec w : Live K w \/ ~ Live K w.
Proof. unfold Live. destruct (d_stat K w); (left; tauto) || (right; intros [X|X]; discriminate X). Qed.
Lemma shown_same q w w' : d_line K w' = d_line K w -> d_hdrs K w' = d_hdrs K w -> d_flags K w' = d_flags K w -> d_data K w' = d_data K w -> d_tlrs K w' = d_tlrs K w -> d_st K w' = d_st K w ->
  (Broke w <-> Broke w') -> Shown q w -> Shown q w'.
Proof.
  intros E1 E2 E3 E4 E5 E6 E7 [A1 A2 A3 A4]. split; rewrite ?E1, ?E3, ?E4, ?E6; [exact A1|tauto| |tauto].
  intros D. destruct (A3 D) as (l & El & S). exists l. split; [congruence|]. unfold req_of in *. rewrite E2, E3, E4, E5. exact S.
Qed.
Lemma broke_stat w w' : d_stat K w' = d_stat K w -> Broke w <-> Broke w'.
Proof. intros E. unfold Broke. rewrite E. tauto. Qed.
Lemma broke_not w s : (forall a p, s <> HapDemux.DRefuse a p) -> ~ Broke (set_stat K w s).
Proof. intros N (a & p & E & I). cbn in E. exact (N _ _ E). Qed.
Lemma shown_dead q x v y : Ds x v y -> LocOk K x -> Behind K C cap (snd x) -> Past K (snd x) -> ~ Live K (snd y) -> Shown q (snd x) -> Shown q (snd y).
Proof.
  intros S Lo Bh P N Sh. destruct S; cbn [snd fst] in *; unfold LocOk in Lo; cbn [snd fst] in Lo; try (exfalso; eapply P; eassumption);
    try (exfalso; apply N; unfold Live; cbn [set_buf set_eos set_body set_tlr set_sc d_stat]; rewrite ?Lo; tauto).
  1: refine (shown_same q _ _ _ _ _ _ _ _ _ Sh); reflexivity.
  all: try (refine (shown_same q _ _ _ _ _ _ _ _ _ Sh); try reflexivity;
    (split; intros Br; exfalso; [refine (live_sound _ _ Br); unfold Live; tauto|refine (broke_not _ _ _ Br); discriminate]); fail).
  - exfalso. apply N. unfold Live. rewrite (body_stat _ _ _ _ _ _ _ _ H0). auto.
  - destruct (kept_body K Kq C cap _ _ _ _ _ P H Bh H0) as [A1 A2 A3 A4 _]. pose proof H0 as (q' & (Br & _) & _ & _ & (d & E & _) & Er).
    assert (Nd : d_st K w' <> MDone) by (rewrite E; cbn [set_body d_st]; refine (err_state _ _ _ _ Br eq_refl _); congruence).
    pose proof (run_err_state _ _ _ _ Br eq_refl _ _ Er) as Is. rewrite E in A1. cbn [set_body d_st] in A1.
    assert (Bk : Broke (set_stat K w' (HapDemux.DRefuse s p))) by (exists s, p; split; [reflexivity|rewrite <- Is; exact A1]).
    split; cbn [set_stat d_line d_flags d_data d_st]; rewrite ?A2, ?A4; [exact (sh_line _ _ Sh)|left; exact Bk|intros X; destruct (Nd X)|intros _; split; [|exact Nd]].
    destruct (hflag F_CHNK (d_flags K w)) eqn:F; [reflexivity|]. exfalso. destruct Bh as [(k & X)|(_ & [_ Ct])]; [destruct (P _ X)|]. specialize (Ct F).
    destruct (by_count _ _ _ _ Br eq_refl F) as (X & _); [destruct Ct as [Y|Y]; [left|right]; exact Y|congruence].
  - destruct (kept_body K Kq C cap _ _ _ _ _ P H Bh H0) as [_ A2 A3 A4 _]. pose proof H0 as (q' & _ & _ & _ & (d & E & Ed) & En & _ & _ & U & Ms & _).
    assert (Pz : b_pay ev = []) by (pose proof (pay_used ev) as X; rewrite U in X; destruct (b_pay ev); [reflexivity|cbn in X; lia]). specialize (Ed En). rewrite Pz, app_nil_r in Ed.
    split; cbn [set_stat d_line d_flags d_data d_st]; rewrite ?A2, ?A4; [exact (sh_line _ _ Sh)|right|rewrite E; cbn [set_body d_st]; congruence|intros X; exfalso; refine (broke_not _ _ _ X); discriminate].
    destruct (sh_body _ _ Sh) as [X|X]; [exfalso; refine (live_sound _ _ X); left; exact Lo|]. rewrite E. cbn [set_body d_data]. rewrite Ed. exact X.
  - (* the trailers *) destruct (sh_body _ _ Sh) as [X|X]; [exfalso; refine (live_sound _ _ X); left; exact Lo|]. split; cbn [set_stat d_line d_flags d_data d_st]; [exact (sh_line _ _ Sh)|right; exact X|congruence|intros _; split; [|congruence]].
    destruct (hflag F_CHNK (d_flags K w)) eqn:F; [reflexivity|]. exfalso. destruct Bh as [(k & Y)|(_ & [_ Ct])]; [destruct (P _ Y)|]. destruct (Ct F) as [(Y & _)|(Y & _)]; congruence.
  - exfalso. apply N. unfold Live. destruct (d_st K w); exact Lo.
Qed.
Definition Seen (x : hx K) : Prop := forall q, nth_error qs (c_n (h_c (hx_b K x))) = Some q -> Past K (cur (h_c (hx_b K x))) -> Shown q (cur (h_c (hx_b K x))).
Theorem shown_run x : seq x -> Got x -> Seen x.
Proof.
  intros R. induction R as [|x x' R IH S St]; intros G; [intros q _ N; exfalso; eapply N; reflexivity|].
  specialize (IH (got_back K Kq C kf cap row _ _ S G)). destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & I). pose proof (inv_behind K Kok Kq C kf OK QOK IO cap B LB _ _ _ _ I) as Bh.
  pose proof (SRS _ _ _ _ _ _ _ _ R S St) as R'. pose proof (loc_seq K Kq C kf cap B x R) as Lo.
  assert (Bs : forall s s', hstep K Q kf cap s s' -> h_c s = h_c (hx_b K x) -> h_c s' = h_c (hx_b K x') -> Seen x').
  { intros s s' S0 E E'. assert (Fd : forall c v y, h_c (hx_b K x) = c -> Ds (c_at c) v y -> feed K c v y = h_c (hx_b K x') -> Seen x').
    { intros c v y Ec Sd Ey q Eq N. destruct (live_dec (cur (h_c (hx_b K x')))) as [G'|G']; [exact (live_shown x' q R' G G' N Eq)|].
      rewrite <- Ey in *. cbn [feed c_at c_n] in *. rewrite Ec in *. destruct (past_dec K (cur c)) as [Ps|(k & Ps)]; [|destruct (G' (past_live K Kq C cap _ _ _ _ Sd Ps N Lo))].
      refine (shown_dead q _ _ _ Sd Lo Bh Ps G' _). unfold Seen in IH. rewrite Ec in IH. exact (IH q Eq Ps). }
    destruct S0; cbn [h_c] in E, E'; try (unfold Seen in *; rewrite <- E', E; exact IH); try (eapply Fd; [symmetry; exact E|eassumption|exact E']).
    intros q _ N. exfalso. rewrite <- E' in N. cbn [c_at snd] in N. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap _ _ _ _ _ _ H2 H3 H4) as (_ & _ & _ & _ & ->). destruct e; eapply N; reflexivity. }
  destruct S; cbn [hx_b] in *; try (eapply Bs; [eassumption|reflexivity|reflexivity]); exact IH.
Qed.

(** ** The two predicates *)
(** In some state [x] of the program that can be reached on octets of the
    row, HAProxy had refused request [i] behind its header section.  [x] need
    not be a state of the run that a theorem speaks of. *)
Definition Bad_body (i : nat) : Prop := exists x, seq x /\ Got x /\ c_n (h_c (hx_b K x)) = i /\ Broke (cur (h_c (hx_b K x))).
Definition P_row (i : nat) (h : htx) : Prop := forall q, nth_error qs i = Some q -> View q h.
Definition Pc_row (i : nat) (r : hrec) (d : bytes) (t : list field) (s : xst) : Prop := forall q, nth_error qs i = Some q -> Cview (Bad_body i) q r d t s.
Lemma view_now q w h : Shown q w -> Behind K C cap w -> Stands K w -> so_far K w = Some h -> View q h.
Proof.
  intros [(l & El & Lm & Lu) Bo Wh Bd] Bh (Ft & Nz) Sf. destruct (far_dom K _ _ Sf) as (l' & El' & Hd & St). assert (l' = l) as -> by congruence. clear El'. pose proof (far_past K _ _ Sf) as Ps. assert (Sn : so_far K w <> None) by (rewrite Sf; discriminate). specialize (Ft (or_introl Sn)).
  pose proof (read_any K C HR HM cap Hcap w l Bh Ps El Hd) as Ra. pose proof (dom_count _ Hd) as Fl. cbn [rec_now hr_flags] in Fl.
  destruct Bo as [Bk|(b & Eb)]; [exfalso; destruct (Bd Bk) as (X & _); exact (eq_true_false_abs _ X Fl)|]. destruct Bh as [(k & X)|(_ & [_ Ct])]; [destruct (Ps _ X)|]. specialize (Ct Fl).
  assert (Sh : h = shape (front_of (rec_now K w l)) (d_data K w) (need K w =? 0)).
  { destruct (so_some K w h Sf) as (l' & El' & A). rewrite El in El'. injection El' as <-. unfold need. destruct A as [(S & Eh & _)|(S & Dh)]; rewrite S.
    - rewrite Eh. specialize (Nz S Sn). destruct (Nat.eqb_spec (N.to_nat (d_curr K w)) 0); [lia|reflexivity].
    - rewrite (d_shape _ _ Dh). reflexivity. }
  exists (rec_now K w l), (need K w), b. split; [split; assumption|]. split; [exact Eb|]. split; [exact Sh|]. split.
  - intros z L. destruct (good_any K w l Ra Hd (d_data K w ++ z)) as (G & _). split; [exact G|]. split; [exact (sound_any K w l Ra Hd Ft (d_data K w ++ z))|].
    unfold with_more. cbn [rec_now hr_line hr_hdrs hr_flags hr_len hr_data]. destruct (so_some K w h Sf) as (l' & El' & A). rewrite El in El'. injection El' as <-. unfold need in L. destruct A as [(S & Eh & _)|(S & Dh)]; rewrite S in L.
    + destruct Ct as [(_ & Ct)|(X & _)]; [|congruence]. unfold so_far in Sf. rewrite El, S in Sf. destruct (head_dom (rec_now K w l) && negb (refused (rec_now K w l))) eqn:Hx; [|discriminate Sf]. apply andb_true_iff in Hx as (_ & H2). apply negb_true_iff in H2.
      unfold D. rewrite dom_split. change (head_dom (HRec _ _ _ _ _)) with (head_dom (rec_now K w l)). rewrite Hd. change (refused (HRec _ _ _ _ _)) with (refused (rec_now K w l)). rewrite H2.
      unfold body_whole_b. cbn [hr_flags hr_len hr_data]. rewrite length_app. replace (d_body K w =? N.of_nat (length (d_data K w) + length z))%N with true by (symmetry; apply N.eqb_eq; lia). destruct (hflag F_CLEN (d_flags K w)) eqn:Cl; [reflexivity|].
      exfalso. pose proof (no_len K w l Ra Hd) Cl as X. congruence.
    + destruct z; [|discriminate L]. rewrite app_nil_r. change (HRec _ _ _ _ _) with (rec_now K w l). rewrite Dh, (d_shape _ _ Dh). reflexivity.
  - intros N0. assert (Dn : d_st K w = MDone) by (destruct St as [S|S]; [exfalso; specialize (Nz S Sn); unfold need in N0; rewrite S in N0; lia|exact S]).
    destruct (Wh Dn) as (l' & El' & Sy). assert (l' = l) as -> by congruence. split; [|intros n [Kn| ->]; [exact (sa_fields _ _ Sy n Kn)|exact (sa_host _ _ Sy)]]. pose proof (sa_body _ _ Sy) as X. cbn [hap_request req_of r_data req_body] in X. rewrite <- X in Eb. rewrite <- (app_nil_r (d_data K w)) in Eb at 1. apply app_inv_head in Eb. symmetry. exact Eb.
Qed.
Lemma cview_now i q w r d t s : (Broke w -> Bad_body i) -> Shown q w -> Same_head K r w -> Given K w d t s -> Cview (Bad_body i) q r d t s.
Proof.
  intros Bi [(l & El & Lm & Lu) Bo Wh Bd] (S1 & S2 & S3) (G1 & _ & G3 & G4). assert (l = hr_line r) as -> by congruence. split; [split; assumption|]. split.
  - destruct Bo as [Bk|(b & Eb)]; [left; auto|right]. destruct G1 as (z & Ez). exists (z ++ b). rewrite Eb, Ez, app_assoc. reflexivity.
  - intros ->. destruct (G3 (or_intror eq_refl)) as (Dn & Ed). destruct (Wh Dn) as (l & El' & Sy). split; [rewrite Ed; symmetry; exact (sa_body _ _ Sy)|]. rewrite (G4 eq_refl). split; [exact (sa_trailers _ _ Sy)|]. intros n Kn. rewrite <- S2. destruct Kn as [Kn| ->]; [exact (sa_fields _ _ Sy n Kn)|exact (sa_host _ _ Sy)].
Qed.
Theorem named_row x : seq x -> Got x -> Named_h K P_row x /\ Named_c K Pc_row x.
Proof.
  intros R G. pose proof (shown_run x R G) as Sn. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (St & I). pose proof (inv_behind K Kok Kq C kf OK QOK IO cap B LB _ _ _ _ I) as Bh. split.
  - intros h Sf q Eq. exact (view_now q _ h (Sn q Eq (far_past K _ _ Sf)) Bh St Sf).
  - intros r d t s (Ps & _) Sh Gv q Eq. refine (cview_now _ q _ r d t s _ (Sn q Eq Ps) Sh Gv). intros Bk. exists x. auto.
Qed.
Theorem told_row x : seq x -> Got x -> Told_h K P_row Pc_row (hx_b K x) (hx_w K x) (hx_t K x).
Proof.
  intros R G. refine (told_run K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB P_row Pc_row Got x _ _ R G).
  - intros y y' S G'. exact (got_back K Kq C kf cap row _ _ S G').
  - intros y Ry Gy. exact (named_row y Ry Gy).
Qed.
End ROW.
