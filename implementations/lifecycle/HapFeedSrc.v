(** * IV751, IV752, IV756: the octets written on are the client's

    [HapFeedOut] speaks of HAProxy's own state.  Here the client writes the
    requests [qs], one behind the other, of which HAProxy has received a
    front part, at any point: also in the middle of a body.

    - [at_hand]: with the header section of request [q] read, what was
      handed on of the body is a front part of the body of [q]; the length
      that is still expected is the length of the rest;
    - [front_reads]: request number [n] of the client connection is number
      [n] of [qs], for the ones that are complete and the one at hand;
    - [goods]: so the premise of [HapFeedOut] holds;
    - [feed_source]: at a time when the body of request [q] is still
      arriving, all that HAProxy has put on the server connection is the
      whole messages of earlier requests and then a front part of the octets
      of one request [a] that corresponds to [q].  HAProxy has not seen the
      end of [q]; that [a] is known is a statement about what it wrote.

    Premises: the contracts of the parser, as in [HapPartial.partial]; for
    each request read, what its flags say (IV-O380), here also for the one
    at hand ([FlagsSeen]).  Nothing is said of what the client will still
    write but that it is the rest of its request.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From FvHttp Require HFNegotiate DowngradeUnchecked Facts Mono.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr HapInterim HapPartial HapFeed HapFeedOut.
From FvHttp Require HapReq.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** [HapForward.client_good], from the header list alone *)
Lemma good_index q s l hs fl len d : ser_ok q = true -> index_all false ix0 (req_fields q) = Some (s, hs) -> FlagsOf q fl -> hl_m l = req_method q -> hl_u l = req_target q -> ver11 (hl_v l) = true ->
  (hflag F_CLEN fl = true -> len = N.of_nat (length (req_body q))) -> Good (HRec l hs fl len d) /\ Sound (HRec l hs fl len d) /\ filter kept hs = filter kept (req_fields q).
Proof.
  intros Ok Hi (Fv & s' & out' & Hi' & Fc & _ & _ & _ & Fu) Em Et Ev B. rewrite Hi in Hi'. injection Hi' as <- <-.
  destruct (ser_parts q Ok) as (NT & Ho & Ve & Fk & Cl & Mm & Mt & Tf).
  assert (H1 : length (field_values s_host (req_fields q)) <= 1) by (destruct (host_one _ Ho) as (h & ->); cbn; lia).
  assert (L1 : length (field_values s_content_length (req_fields q)) <= 1 /\ Forall (matches content_length) (field_values s_content_length (req_fields q))).
  { unfold cl_ok in Cl. destruct (field_values s_content_length (req_fields q)) as [|v [|v2 vs]]; [cbn; auto|split; [cbn; lia|constructor; [apply matchb_spec; apply andb_true_iff in Cl as [Cl _]; exact Cl|constructor]]|discriminate Cl]. }
  destruct L1 as [L1 L2]. pose proof (index_all_kept _ _ _ _ Hi eq_refl (conj H1 (fun _ => eq_refl)) (conj L1 (fun _ => eq_refl)) L2) as Kp.
  assert (Fvs : forall n, (forall f : field, lower (fst f) = n -> kept f = true) -> field_values n hs = field_values n (req_fields q)) by (intros n Kn; rewrite <- (kept_values n _ Kn), Kp; exact (kept_values n _ Kn)).
  assert (Kh : forall n, has_us n = false -> bytes_eqb n s_connection || bytes_eqb n HapHeaders.s_upgrade || bytes_eqb n s_te || bytes_eqb n s_transfer_encoding = false -> forall f : field, lower (fst f) = n -> kept f = true).
  { intros n U N f <-. rewrite has_us_lower in U. rewrite !orb_false_iff in N. destruct N as [[[N1 N2] N3] N4]. unfold kept. rewrite U, N1, N2, N3, N4. reflexivity. }
  split; [|split; [|exact Kp]].
  - constructor; cbn [hr_line hr_hdrs hr_flags hr_len].
    + exact (index_all_flr _ _ _ _ Hi Fk).
    + rewrite Ev, Fv, Ve. reflexivity.
    + rewrite (Fvs s_content_length (Kh s_content_length eq_refl eq_refl)). rewrite Fc in B |- *. pose proof (index_all_cl _ _ _ _ _ Hi) as Hc. cbn [ix0 ix_clen] in Hc. destruct Hc as [[E1 ->]|(v & cl & w & E1 & E2 & E3)]; [exact E1|].
      rewrite E3 in *. rewrite E1 in *. inversion L2 as [|? ? Mv _]; subst. destruct (digits_clean v Mv) as [Nv Dv]. pose proof (cl_parse_word v cl w Nv Dv E2) as ->. exists v. split; [reflexivity|]. rewrite E2. do 3 f_equal.
      destruct (cl_parse_w _ _ _ E2) as [_ V]. unfold cl_ok in Cl. rewrite E1 in Cl. apply andb_true_iff in Cl as [_ Cl]. apply Nat.eqb_eq in Cl. rewrite (B eq_refl), <- Cl, V. symmetry. apply N2Nat.id.
    + rewrite Fu. intros U. exact (proj2 (index_all_upg _ _ _ _ Hi U)).
  - constructor; cbn [hr_line hr_hdrs]; rewrite ?Em, ?Et; try assumption.
    unfold host_ok in *. rewrite fv_trimf, (Fvs s_host (Kh s_host eq_refl eq_refl)), <- fv_trimf.
    replace (map trimf (req_fields q)) with (req_fields q); [exact Ho|]. symmetry. rewrite <- (map_id (req_fields q)) at 2. apply map_ext_in. intros f Hf. rewrite forallb_forall in Fk. exact (proj2 (field_ok_xfield f (Fk f Hf))).
Qed.
Lemma corr_rec p q c : ser_ok q = true -> hl_m (hr_line c) = req_method q -> hl_u (hr_line c) = req_target q -> hr_data c = req_body q -> filter kept (hr_hdrs c) = filter kept (req_fields q) -> FwdCorr q (fwd_request p c).
Proof.
  intros Ok Em Et Ed Kp. destruct (ser_parts q Ok) as (_ & _ & Ve & Fk & _). constructor; unfold fwd_request; cbn [req_method req_target req_version req_body req_fields req_trailers]; try congruence.
  - rewrite kept_trimf, fwd_kept, Kp, map_map. apply map_ext_in. intros f Hf. apply filter_In in Hf as [Hf _]. rewrite forallb_forall in Fk. pose proof (proj2 (field_ok_xfield f (Fk f Hf))) as T.
    unfold trimf, lower_hdr in *. cbn [fst snd]. f_equal. exact (f_equal snd T).
  - rewrite fv_trimf, fwd_te. reflexivity.
Qed.

(** The start line and the fields are not written behind the header section. *)
Lemma line_const T q0 evs q : (forall k, q_state q0 <> MHdr k) -> HapRun T q0 evs q -> q_line q = q_line q0 /\ q_hdrs q = q_hdrs q0 /\ forall k, q_state q <> MHdr k.
Proof.
  intros N R. induction R as [q0|q0 h q1 e q2 R IH S]; [auto|]. destruct (IH N) as (E1 & E2 & N'). clear IH R.
  destruct S; try (exfalso; eapply N'; eassumption); cbn [q_line q_hdrs q_state q_eat q_fail]; (split; [exact E1|split; [exact E2|]]); intros j; try exact (N' j);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; congruence.
Qed.

Lemma ser_front q : exists c, ser q = c ++ req_body q.
Proof. exists (req_method q ++ SP :: req_target q ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field (req_fields q) ++ CRLF_b). unfold ser. repeat (rewrite <- app_assoc; cbn [app]). reflexivity. Qed.

Section SRC.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Run := (DRun K Q (no_undo K) cap).

(** What HAProxy holds of request [q], when its header section is read. *)
Record Held (q : request) (w : dst K) (lin : hline) : Prop := mkHeld {
  he_line : d_line K w = Some lin; he_m : hl_m lin = req_method q; he_u : hl_u lin = req_target q; he_v : ver11 (hl_v lin) = true;
  he_hdrs : exists s, index_all false ix0 (req_fields q) = Some (s, d_hdrs K w);
  he_data : exists t, req_body q = d_data K w ++ t;
  he_len : hflag F_CHNK (d_flags K w) = false -> d_body K w = N.of_nat (length (req_body q)) }.
Lemma held_facts T p c wb r rest q y : HeadReads T -> (Z.of_nat (length c) <= 2147483647)%Z -> Reads T c wb r -> Req p (c ++ wb ++ rest) q y false \/ Req p (c ++ wb ++ rest) q y true -> ser_ok q = true -> req_method q <> m_connect ->
  y = rest /\ r_data r = req_body q /\ hl_m (r_line r) = req_method q /\ hl_u (r_line r) = req_target q /\ ver11 (hl_v (r_line r)) = true /\ exists s, index_all false ix0 (req_fields q) = Some (s, r_hdrs r).
Proof.
  intros HRt Bc Rd RQ0 Ok Nc. assert (RQ : exists cl, Req p (c ++ wb ++ rest) q y cl) by (destruct RQ0; eauto). clear RQ0. destruct RQ as (cl0 & RQ).
  destruct (ser_parts q Ok) as (NT & Ho & Ve & _). destruct (host_one _ Ho) as (h & Hh). destruct (reads_model _ _ _ _ _ _ _ _ _ HRt Bc Rd RQ Nc NT) as (T0 & cl & M).
  destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (H1 & H2 & H3 & H4). destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (H5 & s & out & addh & Hi & Hu & Hf).
  destruct (index_all_host1 _ h Hh ix0 s out eq_refl eq_refl Hi) as [Hs _]. rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r in Hf.
  repeat (split; [congruence|]). split; [|exists s; rewrite Hf; exact Hi].
  assert (Vo : vsn_ok (hl_v (r_line r)) = true).
  { destruct Rd as (st & len & (x & Hh0) & _). destruct (HRt _ _ _ _ _ _ _ Hh0 Bc) as (_ & H). destruct (H ltac:(congruence)) as (? & ? & ? & ? & _ & _ & _ & _ & V & _). exact V. }
  rewrite Ve in H5. unfold vsn_ok in Vo. apply orb_true_iff in Vo as [E|E]; apply bytes_eqb_eq in E; rewrite E in *; [discriminate H5|reflexivity].
Qed.

(** ** IV751, IV752: the request at hand *)
Theorem at_hand B tr o w q z y : ser_ok q = true -> req_method q <> m_connect -> Run B tr (o, w) -> (forall k, d_st K w <> MHdr k) -> d_stat K w = DGo -> (B ++ d_recvd K tr) ++ z = ser q ++ y ->
  exists lin c, Held q w lin /\ ser q = c ++ req_body q /\ B ++ d_recvd K tr = c ++ d_data K w ++ skipn (offs o) (d_buf K w) /\
    length (req_body q) = length (d_data K w) + N.to_nat (d_curr K w) /\ (d_st K w = MData \/ d_st K w = MDone /\ d_curr K w = 0%N).
Proof.
  intros Ok Nc R N G E. destruct (ser_parts q Ok) as (NT & _). destruct (run_body K Kok Kq C OK QOK cap _ _ _ _ R N G) as (h0 & n & st & fl & len & l & hs & b & evs & Hd & Bn & Hn & Sb & Hr & Ev).
  set (c := firstn n h0). set (x := skipn n h0). assert (Eh : h0 = c ++ x) by (symmetry; apply firstn_skipn). assert (Lc : length c = n) by (unfold c; rewrite length_firstn; lia).
  assert (Hc : st_head (whole0 K C) (c ++ x) (HrDone (length c) st fl len l hs)) by (rewrite <- Eh, Lc; exact Hd).
  assert (Bc : length c <= cap) by (refine (head_within K Kok Kq C cap OK QOK _ _ _ _ c (x ++ h_recvd evs) st fl len l hs R N _ (ex_intro _ x Hc)); rewrite Ev, Eh, <- app_assoc; reflexivity).
  assert (Bz : (Z.of_nat (length c) <= 2147483647)%Z) by lia.
  assert (Rq : forall p, exists cl, Req strict (ser q ++ y ++ p) q (y ++ p) cl) by (intros p; eexists; exact (ser_roundtrip q (y ++ p) Ok)).
  assert (Es : forall p, ser q ++ y ++ p = c ++ x ++ h_recvd evs ++ z ++ p) by (intros p; rewrite app_assoc, <- E, Ev, Eh, <- !app_assoc; reflexivity).
  assert (Kd : st = MData /\ hflag F_CHNK fl = false \/ st = MDone /\ len = 0%N).
  { destruct st; cbn [head_next] in Hn; try tauto; exfalso. destruct (Rq []) as (cl & RQ). rewrite Es in RQ. pose proof Nc as Nc'.
    rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hc Bz RQ) in Nc'. destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hc Bz) Nc') as (t & k & K0 & Hk & _).
    destruct k as [|m|]; cbn in Hk; try congruence; try (destruct Hk; congruence). exact (head_kind _ _ _ _ _ _ _ (K0 _) RQ NT). }
  destruct (count_inv _ _ _ _ _ _ _ _ _ _ Kd Hr) as (A1 & A2 & A3 & A4 & A5 & A6). cbn [d_view q_next q_body q_data q_buf q_curr q_flags q_state] in *. rewrite Sb in A3. fold x in A3.
  destruct (line_const _ (head_req n st fl len l hs b) _ _ ltac:(intros k Z; cbn in Z; subst st; exact Hn) Hr) as (L1 & L2 & _). cbn [d_view q_line q_hdrs head_req] in L1, L2.
  set (pad0 := repeat x00 (N.to_nat (d_curr K w))). set (rst := skipn (offs o) (d_buf K w)) in *. set (more := rst ++ z ++ pad0). set (m := N.to_nat (d_curr K w)) in *.
  assert (Lm : m <= length more) by (unfold more, pad0; rewrite !length_app, repeat_length; lia).
  set (wb := d_data K w ++ firstn m more). assert (Lw : N.of_nat (length wb) = len) by (unfold wb; rewrite length_app, length_firstn; lia).
  assert (Rd : Reads (whole0 K C) c wb (HReqd l hs fl wb [])).
  { exists st, len. cbn [r_flags r_line r_hdrs r_data r_tlrs]. split; [exists x; exact Hc|]. destruct Kd as [(-> & _)|(-> & Z0)]; [exact (BoCount _ _ _ _ wb eq_refl Lw)|].
    assert (Z1 : wb = []) by (destruct wb; [reflexivity|cbn [length] in Lw; lia]). rewrite Z1. exact (BoNone _ _ _ _ eq_refl). }
  assert (Ea : ser q ++ y ++ pad0 = c ++ wb ++ skipn m more).
  { rewrite Es. f_equal. rewrite (app_assoc x), A3, <- (app_assoc (d_data K w)). change (rst ++ z ++ pad0) with more. unfold wb. rewrite <- app_assoc, firstn_skipn. reflexivity. }
  destruct (Rq pad0) as (cl & RQ). rewrite Ea in RQ. destruct (held_facts _ _ _ _ _ _ _ _ HR Bz Rd ltac:(destruct cl; [right|left]; exact RQ) Ok Nc) as (F1 & F2 & F3 & F4 & F5 & F6). cbn [r_data r_line r_hdrs] in *.
  assert (Lu : length (req_body q) = N.to_nat len) by (rewrite <- F2; lia).
  exists l, c. split; [|split; [|split; [|split]]].
  - split; auto; [rewrite L2; exact F6|exists (firstn m more); rewrite <- F2; reflexivity|intros _; rewrite A2, Lu, N2Nat.id; reflexivity].
  - rewrite F1 in Ea. rewrite app_assoc in Ea. apply app_inv_tail in Ea. rewrite Ea, F2. reflexivity.
  - rewrite Ev, Eh, <- !app_assoc. f_equal. exact A3.
  - rewrite Lu. fold m. lia.
  - destruct A6 as [(_ & A6)|A6]; auto.
Qed.
(** Complete. *)
Theorem at_end B tr o w q y : ser_ok q = true -> req_method q <> m_connect -> Run B tr (o, w) -> d_stat K w = DBlk -> B ++ d_recvd K tr = ser q ++ y -> exists lin, Held q w lin /\ d_data K w = req_body q /\ d_st K w = MDone.
Proof.
  intros Ok Nc R G E. destruct (record_held K Kok Kq C cap OK QOK _ _ _ _ R G) as (r & Cm & F & Rc & Ln). rewrite E in Cm.
  destruct (client_record K Kok Kq C cap OK QOK HR Hcap _ _ _ _ Ok Nc Cm) as (_ & F1 & F2 & F3 & F4 & _ & F5).
  unfold rec_of in Rc. destruct (d_st K w) eqn:Sd; try discriminate Rc. destruct (d_line K w) as [lin|] eqn:El; [|discriminate Rc]. injection Rc as E1 E2 E3 E4. exists lin. split; [|split; [congruence|reflexivity]].
  split; try congruence; [rewrite E2; exact F5|exists []; rewrite app_nil_r; congruence|rewrite F, <- F4; exact Ln].
Qed.
Lemma held_same q w w1 lin : Held q w1 lin -> d_flags K w1 = d_flags K w -> d_body K w1 = d_body K w -> d_line K w1 = d_line K w -> d_hdrs K w1 = d_hdrs K w -> d_data K w1 = d_data K w -> Held q w lin.
Proof. intros [A1 A2 A3 A4 A5 A6 A7] E1 E2 E3 E4 E5. rewrite E3 in A1. rewrite E4 in A5. rewrite E5 in A6. rewrite E1, E2 in A7. split; assumption. Qed.
Lemma held_good q w lin : ser_ok q = true -> Held q w lin -> FlagsOf q (d_flags K w) -> forall d, Good (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) d) /\ Sound (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) d) /\ filter kept (d_hdrs K w) = filter kept (req_fields q).
Proof.
  intros Ok [E1 E2 E3 E4 (s & E5) _ E7] F d. refine (good_index _ _ _ _ _ _ _ Ok E5 F E2 E3 E4 _). intros _. apply E7. destruct F as (_ & s' & out & Hi & _ & Fk & _). rewrite Fk. rewrite (index_all_chnk _ _ _ _ Hi (proj1 (ser_parts q Ok))). reflexivity.
Qed.

(** ** IV756: the requests of the client connection, in their order *)
Lemma front_reads M x g tr y : Log K Q (no_undo K) kf cap M cap x g tr y -> forall e B qs v z, x = begin K Q e B -> length B <= cap ->
  length g < length qs -> Forall Plain qs -> (B ++ later_got K g tr) ++ z = xs (map ser qs) ++ v ->
  Forall2 (fun q w => exists lin, Held q w lin /\ d_data K w = req_body q) (firstn (length g) qs) (map i_end g) /\
  exists B1 q v1 (tr1 : list (dev K)), nth_error qs (length g) = Some q /\ Run B1 tr1 y /\ (B1 ++ d_recvd K tr1) ++ z = ser q ++ v1 /\
    B ++ later_got K g tr = xs (map ser (firstn (length g) qs)) ++ B1 ++ d_recvd K tr1.
Proof.
  intros Lg. remember cap as cap' eqn:Ec in Lg at 2. revert Ec.
  induction Lg as [cap' x tr y S|cap' x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros -> e B qs v z -> LB Lq Pq E;
    (destruct qs as [|q qs]; [cbn in Lq; lia|]); inversion_clear Pq as [|? ? Pl Pq']; cbn [map] in E; rewrite xs_cons, <- (app_assoc (ser q)) in E; cbn [map length firstn nth_error].
  - split; [constructor|]. unfold later_got in *. cbn [flat_map app] in *. destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). exists B, q, (xs (map ser qs) ++ v), tr'. split; [reflexivity|]. split; [exact R|]. rewrite V. auto.
  - rewrite got_kept in E |- *. cbn [i_steps i_idle i_end i_next] in *.
    assert (E' : (B ++ d_recvd K tr) ++ ((d ++ later_got K g tr2) ++ z) = ser q ++ xs (map ser qs) ++ v) by (rewrite <- E, <- !app_assoc; reflexivity).
    destruct (cut_kept K Kok Kq C kf OK QOK IO HR _ _ _ _ _ _ _ _ _ _ _ _ _ Hcap Pl LB S A N A' E') as (E1 & E2 & Ew).
    cbn [length] in Lq. destruct (IH eq_refl e' (d_buf K w ++ d) qs v z Ew Lc ltac:(lia) Pq' ltac:(rewrite E2, <- !app_assoc; reflexivity)) as (I1 & B1 & q1 & v1 & tr1 & I2 & I3 & I4 & I5). split.
    + constructor; [|exact I1]. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap c w d e' c' w' A N A') as (D & G' & _).
      destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). destruct (done_record _ _ _ _ _ _ _ R D G') as (tr3 & w1 & R1 & V1 & G1 & F1 & L1 & Rc1).
      destruct Pl as (Ok & Nc & _). destruct (at_end _ _ _ _ q (d_buf K w) Ok Nc R1 G1 ltac:(rewrite V1, V; exact E1)) as (lin & H & Dt & Sd). exists lin. unfold rec_of in Rc1. rewrite Sd, D, (he_line _ _ _ H) in Rc1. destruct (d_line K w) as [lin'|] eqn:El; [|discriminate Rc1]. injection Rc1 as X1 X2 X3 X4 X5.
      split; [apply (held_same _ _ _ _ H); try assumption; rewrite (he_line _ _ _ H), El; congruence|congruence].
    + exists B1, q1, v1, tr1. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. cbn [map]. rewrite xs_cons, <- (app_assoc (ser q)), <- I5, !app_assoc. f_equal. f_equal. exact E1.
Qed.

Lemma kept_at M x g tr y : Log K Q (no_undo K) kf cap M cap x g tr y -> forall i, In i g -> exists c c' d e w', At K kf c (i_end i) /\ Next cap c d e c' /\ At K kf c' w'.
Proof. intros L. remember cap as cap' eqn:Ec in L at 2. revert Ec. induction L as [|cap' x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros -> i I; [destruct I|]. destruct I as [<-|I]; [cbn; eauto 10|exact (IH eq_refl i I)]. Qed.

(** ** The premise of [HapFeedOut] *)
Variables (qs : list request) (B : octs) (s : sst K) (l : lst) (z v : bytes).
Hypotheses (Pq : Forall Plain qs) (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Definition had : octs := B ++ later_got K (f_kept K f) (f_tr K f).
(** The client has written the requests [qs], or a front part of them; what
    HAProxy has received is a front part of that. *)
Hypotheses (Wr : had ++ z = xs (map ser qs) ++ v) (Lq : nreq K f < length qs).
(** IV-O380, for the requests read and the one at hand. *)
Definition FlagsSeen : Prop := forall n w0 q, nth_error (map i_end (f_kept K f) ++ [w]) n = Some w0 -> nth_error qs n = Some q -> Read_on K w0 -> FlagsOf q (d_flags K w0).
Hypotheses (Fl : FlagsSeen) (Live : d_stat K w = DGo \/ d_stat K w = DBlk).

Theorem now_held : Read_on K w -> exists q lin c, nth_error qs (nreq K f) = Some q /\ Held q w lin /\ ser q = c ++ req_body q /\
  (d_st K w = MDone -> d_data K w = req_body q) /\ (d_st K w = MData -> length (req_body q) = length (d_data K w) + N.to_nat (d_curr K w)) /\
  exists k, had = xs (map ser (firstn (nreq K f) qs)) ++ c ++ d_data K w ++ k.
Proof.
  intros Ro. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X. destruct (f_at K f) as [o w0] eqn:Ea. assert (Ew : w = w0) by (unfold cur; rewrite Ea; reflexivity). rewrite Ew in *.
  destruct (front_reads _ _ _ _ _ X false B qs v z eq_refl LB Lq Pq Wr) as (_ & B1 & q & v1 & tr1 & Eq & Rn & E1 & E2). exists q. rewrite Forall_forall in Pq. destruct (Pq q (nth_error_In _ _ Eq)) as (Ok & Nc & _).
  assert (Nh : forall k, d_st K w0 <> MHdr k) by (destruct Ro as [Ro|Ro]; rewrite Ro; discriminate). destruct Live as [G|G].
  - destruct (at_hand _ _ _ _ _ _ _ Ok Nc Rn Nh G E1) as (lin & c & H & E3 & E4 & E5 & E6). exists lin, c. split; [exact Eq|]. split; [exact H|]. split; [exact E3|]. split; [|split; [auto|eexists; unfold had; rewrite E2, E4; reflexivity]].
    intros Sd. destruct (he_data _ _ _ H) as (t & Et). destruct E6 as [E6|(_ & E6)]; [congruence|]. rewrite E6 in E5. cbn in E5. rewrite Et in E5 |- *. rewrite length_app in E5. destruct t; [symmetry; apply app_nil_r|cbn [length] in E5; lia].
  - destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hcap Ok Nc (proj1 (ser_parts q Ok)) Rn G E1) as (E3 & _). destruct (at_end _ _ _ _ _ _ Ok Nc Rn G E3) as (lin & H & Dt & Sd).
    destruct (ser_front q) as (c & Ec). exists lin, c. split; [exact Eq|]. split; [exact H|]. split; [exact Ec|]. split; [auto|]. split; [congruence|]. eexists. unfold had. rewrite E2, E3, Ec, Dt, <- !app_assoc. reflexivity.
Qed.
Theorem goods : Goods K s.
Proof.
  intros w0 lin I Ro El. destruct (In_nth_error _ _ I) as (n & En). assert (X : exists q lin0, nth_error qs n = Some q /\ Held q w0 lin0).
  { destruct (Nat.lt_ge_cases n (nreq K f)) as [Ln|Ln].
    - rewrite nth_error_app1 in En by (rewrite length_map; exact Ln). destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
      destruct (front_reads _ _ _ _ _ X false B qs v z eq_refl LB Lq Pq Wr) as (F2 & _). destruct (forall2_at _ _ _ F2 _ _ En) as (q & Eq & lin0 & H & _). rewrite nth_error_firstn in Eq. destruct (n <? _); [|discriminate Eq]. eauto.
    - rewrite nth_error_app2 in En by (rewrite length_map; exact Ln). rewrite length_map in En. fold (nreq K f) in En. destruct (n - nreq K f) as [|j] eqn:Ej; [|destruct j; discriminate En]. injection En as <-. replace n with (nreq K f) by lia.
      destruct (now_held Ro) as (q & lin0 & _ & Eq & H & _). eauto. }
  destruct X as (q & lin0 & Eq & H). rewrite (he_line _ _ _ H) in El. injection El as ->. rewrite Forall_forall in Pq. destruct (Pq q (nth_error_In _ _ Eq)) as (Ok & _).
  exact (proj1 (held_good _ _ _ Ok H (Fl _ _ _ En Eq Ro) (d_data K w0))).
Qed.

(** The messages of earlier requests are requests by the grammar. *)
Theorem earlier_octets done : Earlier K f done -> Forall (fun m => exists a c, ReqOctets strict (text m) a c) done.
Proof.
  intros (ns & F & _). induction F as [|n [p h] ns done (w0 & lin & En & El & Dc) _ IH]; constructor; [|exact IH]. cbn [snd] in Dc.
  destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
  destruct (front_reads _ _ _ _ _ X false B qs v z eq_refl LB Lq Pq Wr) as (F2 & _). destruct (forall2_at _ _ _ F2 _ _ En) as (q & Eq & lin0 & H & _). rewrite nth_error_firstn in Eq. destruct (n <? _); [|discriminate Eq].
  rewrite (he_line _ _ _ H) in El. injection El as ->. pose proof Pq as Pq1. rewrite Forall_forall in Pq1. destruct (Pq1 q (nth_error_In _ _ Eq)) as (Ok & _).
  assert (Sd : d_st K w0 = MDone).
  { pose proof (nth_error_In _ _ En) as I. apply in_map_iff in I as (i & <- & I). destruct (kept_at _ _ _ _ _ X i I) as (c & c' & d0 & e & w' & A & N & A'). assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). exact (proj1 (next_start K Q kf IO' cap c _ d0 e c' w' A N A')). }
  assert (Fq : FlagsOf q (d_flags K w0)) by (apply (Fl n w0 q); [rewrite nth_error_app1; [exact En|apply nth_error_Some; congruence]|exact Eq|right; exact Sd]).
  destruct (held_good _ _ _ Ok H Fq (d_data K w0)) as (G & Sn & _). destruct (w_request p _ _ G Sn Dc) as (_ & o & HW & _ & Rd). do 2 eexists. unfold text. cbn [fst snd]. rewrite HW. exact (octets_all _ _ _ Rd).
Qed.

(** ** IV751 to IV756, together *)
Variables (st : strm) (a : nat).
Hypotheses (Got : p_got (p_of K s) = S (nreq K f)) (Fc : p_fcur (p_of K s) = Some a) (Bc : p_bcur (p_of K s) = Some a) (Cu : b_cur (p_back (p_of K s)) = Some st).
Theorem feed_source h : so_far K w = Some h -> d_st K w = MData -> d_curr K w <> 0%N -> exists q lin done rest t,
  nth_error qs (nreq K f) = Some q /\ s_h st = h /\
  (* B_r is a front part of the body of the client's request, B_w one of B_r *)
  req_body q = d_data K w ++ rest /\ rest <> [] /\ d_data K w = body_put K s lin st ++ t /\
  (* what stands on the server connection *)
  b_log (p_back (p_of K s)) = done ++ [(s_p st, h)] /\ Earlier K f done /\ b_put (p_back (p_of K s)) = concat (map text done) ++ s_put st /\
  (* and which request it is the beginning of *)
  let a := fwd_request (s_p st) (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) (req_body q)) in
  FwdCorr q a /\ ser_ok a = true /\ exists o r, ReqOctets strict o a (negb (persistent 1 (req_fields a))) /\ o = s_put st ++ r /\ r <> [].
Proof.
  intros Eh Sd Cn. destruct (now_held (or_introl Sd)) as (q & lin & c & Eq & H & Es & _ & Ln & _). specialize (Ln Sd). pose proof Pq as Pq1. rewrite Forall_forall in Pq1. destruct (Pq1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT).
  assert (Fq : FlagsOf q (d_flags K w)) by (apply (Fl (nreq K f) w q); [rewrite nth_error_app2; rewrite length_map; [unfold nreq; rewrite Nat.sub_diag; reflexivity|unfold nreq; lia]|exact Eq|left; exact Sd]).
  destruct (held_good _ _ _ Ok H Fq (req_body q)) as (G & Sn & Kp). destruct (he_data _ _ _ H) as (rest & Er). assert (Lr : length rest = N.to_nat (d_curr K w)) by (rewrite Er, length_app in Ln; lia).
  assert (Ck : hflag F_CHNK (d_flags K w) = false) by (destruct Fq as (_ & s' & out & Hi & _ & Fk & _); rewrite Fk, (index_all_chnk _ _ _ _ Hi NT); reflexivity).
  pose proof (he_len _ _ _ H Ck) as Bd. assert (Cl : hflag F_CLEN (d_flags K w) = true).
  { destruct (hflag F_CLEN (d_flags K w)) eqn:Cl; [reflexivity|]. exfalso. pose proof (g_len _ G) as Gl. cbn [hr_flags hr_hdrs] in Gl. rewrite Cl in Gl.
    destruct (ser_parts q Ok) as (_ & _ & _ & _ & Co & _). unfold cl_ok in Co. assert (Z : field_values s_content_length (req_fields q) = []); [|rewrite Z in Co; rewrite Er in Co; destruct (d_data K w), rest; try discriminate Co; cbn in Lr; lia].
    rewrite <- (kept_values s_content_length), <- Kp, kept_values; [exact Gl| |]; intros f0 E0; unfold kept; rewrite <- has_us_lower, E0; reflexivity. }
  assert (Cm : Coming K w) by (split; [exact Sd|split; [exact Cl|rewrite Bd, Er, length_app; lia]]).
  pose proof (attached_now _ _ _ _ _ _ _ _ _ _ _ R Got Eh (he_line _ _ _ H) (or_introl Cm) Fc Bc Cu) as At.
  destruct (now_put _ _ _ _ _ _ _ _ _ _ R goods Got Eh (he_line _ _ _ H) Cu At Cm) as (done & r1 & L1 & _ & L3 & L4 & L5).
  destruct (body_prefix _ _ _ _ _ _ _ _ _ _ R goods Got Eh (he_line _ _ _ H) Cu At (or_introl Cm)) as (t & Et).
  assert (Nr : rest <> []) by (intros ->; cbn in Lr; lia).
  exists q, lin, done, rest, t. repeat (split; [assumption|]). cbv zeta. set (c0 := HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) (req_body q)) in *.
  destruct (pad_whole _ _ _ _ rest Eh (he_line _ _ _ H) Cm ltac:(rewrite <- Er; symmetry; exact Bd)) as (HD & _). rewrite <- Er in HD.
  assert (HD0 : D c0 = DFwd (shape (front_of (rec_now K w lin)) (req_body q) true)) by (unfold rec_now, pad in HD; cbn [set_body d_hdrs d_flags d_body d_data] in HD; rewrite <- Er in HD; exact HD).
  destruct (w_request (s_p st) _ _ G Sn HD0) as (Oa & o & HW & _ & Rd). split; [exact (corr_rec _ _ c0 Ok (he_m _ _ _ H) (he_u _ _ _ H) eq_refl Kp)|]. split; [exact Oa|].
  exists o, (r1 ++ rest). split; [exact (octets_all _ _ _ Rd)|]. split; [|destruct r1; [exact Nr|discriminate]].
  pose proof (text_is (s_p st) _ _ G HD0) as Tx. rewrite Tx in HW. injection HW as <-. change (head_text (s_p st) c0) with (head_text (s_p st) (rec_now K w lin)). change (hr_data c0) with (req_body q). rewrite Er, app_assoc, L5, <- app_assoc. reflexivity.
Qed.
End SRC.
