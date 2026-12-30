(** * IV1026, IV1027 (file DeltaAnyRead): what HAProxy holds of a request,
      whatever octets the client wrote

    [HapFeedSrc] says what HAProxy holds when the client writes well-formed
    requests.  Here nothing is assumed of the client.  The octets that came
    are any octets, and what is said of a request that was read comes from
    the reader's own contract alone:

    - [HeadMarks]: the bits of the flags word say what the reference's own
      reading of the section says (IV-O443; for well-formed requests this is
      what [HapForward.FlagsOf] has from IV-O380);
    - [read_any]: behind the header section HAProxy holds the start line,
      the fields and the length that [HeadSpec.HeadIs] gives for the octets
      of the section, and it has counted the body;
    - [good_any]: so each request that it writes on ([HapHtx.in_dom] and
      not refused) satisfies [HapOutput.Good], the premise on the header
      section under which [HapOutput.w_request] has the text that is written
      as one request of the strict grammar.

    What this does not give: that the target and the Host value are of the
    RFC's grammar ([HapOutput.Sound]).  HAProxy accepts targets that are not
    ([HapReqLine.hap_target_bytes_needed]) and requests without Host.  That
    is a premise of its own where it is used ([Fit]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Deviation H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr RespEvents HapInterim HapPartial HapFeed HapFeedOut HapFeedSrc HapNums.
From FvHttp Require HapReq HFNegotiate.
Local Notation trim_twice := HFNegotiate.trim_twice.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The flags word, for any section *)
Definition MarksAre (v : bytes) (s : ix) (fl : N) : Prop :=
  hflag F_VER_11 fl = ver11 v /\ hflag F_CLEN fl = (match ix_clen s with Some _ => true | None => false end) /\ hflag F_CHNK fl = ix_chnk s /\
  hflag F_XFER_ENC fl = ix_te s /\ hflag F_CONN_UPG fl = ix_upg s /\ hflag F_UPG_HDR fl = ix_upghdr s.
Definition HeadMarks (T : hstages) : Prop := forall c a st fl len l hs, st_head T (c ++ a) (HrDone (length c) st fl len l hs) ->
  (Z.of_nat (length c) <= 2147483647)%Z -> hl_m l <> m_connect ->
  exists x1 s fs, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1 /\ hap_headers false ix0 x1 = HDone s fs [] /\ MarksAre (hl_v l) s fl.

(** ** Content-Length: the value that is kept reads as the one that came *)
Lemma digits_again f : forall first cl0 acc x cl w r, cl_digits f first cl0 acc x = Some (cl, w, r) ->
  exists ds, x = ds ++ r /\ w = rev acc ++ ds /\ (first = true -> ds <> []) /\ Forall (fun b => is_dig b = true) ds /\ forall g, length ds < g -> cl_digits g first cl0 acc ds = Some (cl, w, []).
Proof.
  induction f as [|f IH]; intros first cl0 acc x cl w r H; cbn [cl_digits] in H; [discriminate|]. destruct x as [|c x].
  - destruct first; [discriminate|]. injection H as <- <- <-. exists []. split; [reflexivity|]. split; [symmetry; apply app_nil_r|]. split; [discriminate|]. split; [constructor|]. intros [|g] L; [cbn in L; lia|]. reflexivity.
  - destruct (is_dig c) eqn:Ed.
    + destruct ((cl0 =? 0)%N && negb first && rej_cl_lead_zero) eqn:E1; [discriminate|]. destruct (ullong_max / 10 <? cl0)%N eqn:E2; [discriminate|]. destruct (ullong_max <? cl0 * 10 + dval c)%N eqn:E3; [discriminate|].
      destruct (IH _ _ _ _ _ _ _ H) as (ds & -> & -> & _ & Fd & G). exists (c :: ds). split; [reflexivity|]. split; [cbn [rev]; rewrite <- app_assoc; reflexivity|]. split; [discriminate|]. split; [constructor; assumption|].
      intros [|g] L; [cbn in L; lia|]. cbn [cl_digits]. rewrite Ed, E1, E2, E3. apply G. cbn [length] in L. lia.
    + destruct first; [discriminate|]. injection H as <- <- <-. exists []. split; [reflexivity|]. split; [symmetry; apply app_nil_r|]. split; [discriminate|]. split; [constructor|]. intros [|g] L; [cbn in L; lia|]. reflexivity.
Qed.
Lemma loop_none b g : forall y, cl_loop g (Some b) y = None.
Proof.
  induction g as [|g IH]; intros y; [reflexivity|]. cbn [cl_loop]. destruct y as [|d y]; [reflexivity|]. destruct (hap_lws d); [apply IH|]. destruct (cl_digits _ _ _ _ _) as [[[? ?] ?]|]; [|reflexivity]. destruct (cl_tail _) as [[? ?]|]; [|reflexivity]. unfold rej_cl_dup. rewrite orb_true_r. reflexivity.
Qed.
Lemma loop_again f : forall x cl w, cl_loop f None x = Some (cl, w) -> cl_loop (S (length w)) None w = Some (cl, w).
Proof.
  induction f as [|f IH]; intros x cl w H; cbn [cl_loop] in H; [discriminate|]. destruct x as [|c x]; [discriminate|]. destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (cl_digits _ true 0%N [] (c :: x)) as [[[c1 w1] r]|] eqn:E; [|discriminate]. destruct (cl_tail r) as [[m r']|]; [|discriminate].
  assert (Q : m = false).
  { destruct m; [|reflexivity]. exfalso. assert (N : forall g y, cl_loop g (Some c1) y = None).
    { intros g y. apply loop_none. }
    rewrite N in H. discriminate H. }
  subst m. injection H as -> ->. destruct (digits_again _ _ _ _ _ _ _ _ E) as (ds & _ & Ew & Ne & Fd & G). cbn [rev app] in Ew. subst w. specialize (Ne eq_refl). destruct ds as [|d ds]; [congruence|].
  cbn [cl_loop]. assert (Dl : hap_lws d = false) by (inversion Fd as [|? ? Hd _]; subst; clear -Hd; destruct d; vm_compute in *; congruence). rewrite Dl. rewrite (G (S (length (d :: ds))) ltac:(lia)). reflexivity.
Qed.
Lemma parse_again v cl w : cl_parse None v = Some (cl, w, true) -> cl_parse None w = Some (cl, w, true).
Proof. unfold cl_parse. destruct (cl_loop _ None v) as [[c1 w1]|] eqn:E; [|discriminate]. intros H. injection H as -> ->. rewrite (loop_again _ _ _ _ E). reflexivity. Qed.

(** The Content-Length that is left in the list. *)
Lemma index_out s0 n v s o : index false s0 (n, v) = Some (s, o) -> has_us n = false \/ o = [] -> ieq n s_content_length = false -> field_values s_content_length o = [].
Proof.
  intros H _ E. assert (Z : forall v', field_values s_content_length [(n, v')] = []) by (intros v'; unfold field_values; cbn [filter fst]; unfold ieq in E; rewrite E; reflexivity).
  unfold index in H. rewrite E in H. unfold conn_parse, upg_parse in H.
  repeat match type of H with context [if ?b then _ else _] => destruct b | context [match ?b with _ => _ end] => destruct b end; try discriminate; injection H as _ <-; first [reflexivity|apply Z].
Qed.
Lemma index_all_len fs : forall s0 s out, index_all false s0 fs = Some (s, out) ->
  match ix_clen s0 with
  | Some b => field_values s_content_length out = [] /\ ix_clen s = Some b
  | None => (field_values s_content_length out = [] /\ ix_clen s = None) \/ exists cl w, field_values s_content_length out = [w] /\ cl_parse None w = Some (cl, w, true) /\ ix_clen s = Some cl end.
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H; cbn [index_all] in H; [injection H as <- <-; destruct (ix_clen s0); auto|].
  destruct (index false s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (index_all false s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as <- <-. specialize (IH _ _ _ Ea). rewrite !fv_app.
  destruct (index_flags _ _ _ _ _ _ Ei) as [_ Ec]. destruct (ieq n s_content_length) eqn:En.
  - destruct Ec as [E0 (cl & w & Hp & E1)]. rewrite E0. rewrite E1 in IH. destruct IH as [E2 ->]. rewrite E2, app_nil_r. right. exists cl, w. split; [|split; [exact (parse_again _ _ _ Hp)|reflexivity]].
    unfold index in Ei. rewrite En in Ei. destruct (has_us n) eqn:Eu; [injection Ei as <- _; congruence|]. assert (Et : ieq n s_transfer_encoding = false) by (unfold ieq in *; apply bytes_eqb_eq in En; rewrite En; reflexivity). rewrite Et, E0, Hp in Ei. injection Ei as _ <-.
    unfold field_values. cbn [filter fst]. unfold ieq in En. rewrite En. reflexivity.
  - rewrite Ec in IH. rewrite (index_out _ _ _ _ _ Ei); [exact IH| |exact En]. destruct (has_us n) eqn:Eu; [right|left; reflexivity]. unfold index in Ei. rewrite Eu in Ei. injection Ei as _ <-. reflexivity.
Qed.

(** The lines are of the grammar, since the reader refuses the others. *)
Lemma xfields_lines tlr x fs r : XFields rfc_hdev hap_profile (hpos tlr) x fs r -> forallb field_ok fs = true.
Proof.
  intros H. remember rfc_hdev as dv eqn:Ed. induction H as [x x' E|x x1 n r fs x' E Hn Hv HX IH|x x1 x2 n r r' fs x' Hd]; [reflexivity| |subst dv; discriminate Hd]. subst dv.
  rewrite forallb_app. apply andb_true_iff. split; [|exact IH]. destruct (name_kept _ _); [|reflexivity]. cbn [forallb]. rewrite andb_true_r, vtrim_hap. apply value_ok_hap in Hv. unfold field_ok. cbn [fst snd].
  rewrite !andb_true_iff. split; [split|].
  - apply matchb_spec. exact Hn.
  - apply matchb_spec, flr_iff. exact (all_trim _ _ Hv).
  - apply bytes_eqb_eq. apply trim_twice.
Qed.

(** ** The body, by length *)
Definition Cnt (q : hapreq) : Prop := q_state q = MData /\ (N.of_nat (length (q_data q)) + q_curr q = q_body q)%N \/ q_state q = MDone /\ N.of_nat (length (q_data q)) = q_body q.
Lemma by_count T q0 evs q : HapRun T q0 evs q -> q_err q0 = None -> hflag F_CHNK (q_flags q0) = false -> Cnt q0 ->
  q_err q = None /\ q_flags q = q_flags q0 /\ q_body q = q_body q0 /\ Cnt q.
Proof.
  induction 1 as [q0|q0 h q1 e q2 R IH S]; intros E0 F0 C0; [auto|]. destruct (IH E0 F0 C0) as (E1 & F1 & B1 & C1). clear IH R. rewrite <- F1, <- B1. rewrite <- F1 in F0. clear F1 B1 E0 C0 q0 h. unfold Cnt in *.
  destruct S; cbn [q_err q_flags q_body q_state q_data q_curr q_eat q_fail] in *; auto; try (exfalso; destruct C1 as [(C1 & _)|(C1 & _)]; congruence).
  - do 3 (split; [first [reflexivity|assumption]|]). destruct C1 as [(_ & C1)|(C1 & _)]; [|congruence]. rewrite F0, length_app, length_firstn. destruct (N.eqb_spec (q_curr q - N.of_nat k) 0); [right|left]; split; auto; lia.
  - do 3 (split; [first [reflexivity|assumption]|]). destruct C1 as [(_ & C1)|(C1 & _)]; [|congruence]. right. split; [reflexivity|]. lia.
Qed.
Lemma flags_const T q0 evs q : (forall k, q_state q0 <> MHdr k) -> HapRun T q0 evs q -> q_flags q = q_flags q0 /\ forall k, q_state q <> MHdr k.
Proof.
  intros N R. induction R as [q0|q0 h q1 e q2 R IH S]; [auto|]. destruct (IH N) as (E1 & N'). clear IH R.
  destruct S; try (exfalso; eapply N'; eassumption); cbn [q_flags q_state q_eat q_fail]; (split; [exact E1|]); intros j; try exact (N' j);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; congruence.
Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Run := (DRun K Q (no_undo K) cap).
Local Abbreviation QOKs := (quiet_ok K Kok Kq C OK).

(** ** Behind the header section *)
Record Sect (w : dst K) : Prop := mkSect {
  se_head : exists c y st len l, length c <= cap /\ st_head (whole0 K C) (c ++ y) (HrDone (length c) st (d_flags K w) len l (d_hdrs K w)) /\ d_line K w = Some l /\
    (hflag F_CHNK (d_flags K w) = false -> d_body K w = len /\ (st = MDone -> d_st K w = MDone));
  se_count : hflag F_CHNK (d_flags K w) = false -> d_st K w = MData /\ (N.of_nat (length (d_data K w)) + d_curr K w = d_body K w)%N \/ d_st K w = MDone /\ N.of_nat (length (d_data K w)) = d_body K w }.
Definition Behind (w : dst K) : Prop := (exists k, d_st K w = MHdr k) \/ (forall k, d_st K w <> MHdr k) /\ Sect w.
Lemma sect_same w w' : d_flags K w' = d_flags K w -> d_hdrs K w' = d_hdrs K w -> d_line K w' = d_line K w -> d_body K w' = d_body K w -> d_data K w' = d_data K w -> d_curr K w' = d_curr K w -> d_st K w' = d_st K w -> Behind w -> Behind w'.
Proof.
  intros E1 E2 E3 E4 E5 E6 E7 [(k & S)|(N & [H1 H2])]; [left; exists k; congruence|right]. rewrite <- E1, <- E2, <- E3, <- E4, <- E7 in H1. rewrite <- E1, <- E4, <- E5, <- E6, <- E7 in H2. rewrite <- E7 in N. split; [exact N|split; assumption].
Qed.
Lemma sect_body w t r ev w' : Behind w -> inbody (d_st K w) -> BodyCall K Q cap w t r ev w' -> Behind w'.
Proof.
  intros I Ib (q' & (Br & _ & _ & _ & Dq & _) & _ & _ & (d & Ew & Ed) & Rt). destruct I as [(k & S)|(N & [H1 H2])]; [exfalso; destruct Ib as [X|[X|X]]; congruence|].
  destruct (line_const _ (d_view K w t) _ _ N Br) as (L1 & L2 & L3). destruct (flags_const _ (d_view K w t) _ _ N Br) as (F1 & _). cbn [d_view q_line q_hdrs q_flags] in L1, L2, F1.
  right. rewrite Ew. split; [cbn [set_body d_st]; exact L3|]. split; cbn [set_body d_flags d_hdrs d_line d_body d_data d_curr d_st].
  - destruct H1 as (c & y & st & len & l & A1 & A2 & A3 & A4). exists c, y, st, len, l. do 3 (split; [assumption|]). intros F. destruct (by_count _ _ _ _ Br eq_refl F) as (_ & _ & -> & _); [destruct (H2 F) as [X|X]; [left|right]; exact X|]. destruct (A4 F) as (A5 & A6). split; [exact A5|]. intros Z. pose proof (A6 Z). exfalso. destruct Ib as [X|[X|X]]; congruence.
  - intros F. destruct (by_count _ _ _ _ Br eq_refl F) as (En & _ & _ & Cn); [destruct (H2 F) as [X|X]; [left|right]; exact X|]. rewrite (Ed En). cbn [d_view q_data] in Dq. rewrite <- Dq. exact Cn.
Qed.
Theorem behind_run B tr x : Run B tr x -> Behind (snd x).
Proof.
  induction 1 as [L|tr x e y R IH St]; [left; eexists; reflexivity|]. pose proof St as St0. destruct St; cbn [snd] in *;
    try (refine (sect_same _ _ _ _ _ _ _ _ _ IH); reflexivity); try (eapply sect_body; eassumption); try (left; eexists; reflexivity).
  - (* payload *) destruct IH as [(k & S)|(N & [H7 H8])]; [congruence|]. right. split; [cbn [set_body d_st]; intros k; destruct (_ =? 0)%N; [destruct (hflag _ _)|]; discriminate|]. split; cbn [set_body d_flags d_hdrs d_line d_body d_data d_curr d_st].
    { destruct H7 as (c & y0 & st & len & l & A1 & A2 & A3 & A4). exists c, y0, st, len, l. do 3 (split; [assumption|]). intros F. destruct (A4 F) as (A5 & A6). split; [exact A5|]. intros Z. pose proof (A6 Z). congruence. }
    intros F. destruct (H8 F) as [(_ & X)|(X & _)]; [|congruence]. rewrite F, length_app. destruct (N.eqb_spec (d_curr K w - N.of_nat (length x)) 0); [right|left]; split; auto; lia.
  - (* the section *) destruct (head_point K Kok Kq C cap OK _ _ _ _ _ R H) as (-> & _ & X). destruct H1 as (H1 & _). cbn [skipn firstn app] in *. pose proof (quiet_done K Kok C OK Kq QOK _ _ _ _ _ _ _ _ _ X H1) as Hd.
    pose proof (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) as SO. pose proof (head_bound _ SO _ _ _ _ _ _ _ Hd) as Bn. pose proof (head_state _ SO _ _ _ _ _ _ _ Hd) as Hn. pose proof (run_cap K Kok Kq C cap OK _ _ _ R) as Lc. cbn [snd] in Lc.
    right. cbn [set_req d_st]. split; [intros k0 ->; destruct Hn|]. split; cbn [set_req d_flags d_hdrs d_line d_body d_data d_curr d_st].
    + exists (firstn n (d_buf K w)), (skipn n (d_buf K w)), st, len, l. rewrite firstn_skipn, length_firstn, Nat.min_l by lia. split; [lia|]. auto.
    + intros F. cbn [length]. destruct st; cbn [head_next] in Hn; try contradiction; try (destruct Hn; congruence); [left; split; [reflexivity|lia]|]. right. destruct Hn as (_ & ->). auto.
  - refine (sect_same _ _ _ _ _ _ _ _ _ (sect_body _ _ _ _ _ IH H H0)); reflexivity.
  - refine (sect_same _ _ _ _ _ _ _ _ _ (sect_body _ _ _ _ _ IH H H0)); reflexivity.
  - (* the trailers *) destruct IH as [(k & S)|(N & [H7 H8])]; [congruence|]. right. split; [discriminate|]. split; cbn [set_tlr d_flags d_hdrs d_line d_body d_data d_curr d_st].
    { destruct H7 as (c0 & y0 & st & len & l & A1 & A2 & A3 & A4). exists c0, y0, st, len, l. do 3 (split; [assumption|]). intros F. destruct (A4 F) as (A5 & A6). split; [exact A5|]. intros Z. pose proof (A6 Z). congruence. }
    intros F. destruct (H8 F) as [(X & _)|(X & _)]; congruence.
  - destruct (d_st K w) eqn:S; (refine (sect_same _ _ _ _ _ _ _ _ _ IH); cbn [set_sc set_buf d_st]; auto).
Qed.
(** ** The section, in the reference's own functions *)
Record Read_any (w : dst K) (l : hline) : Prop := mkReadAny {
  ra_line : d_line K w = Some l;
  ra_is : exists x x1 s fs st len, hap_reqline x = QDone (hl_m l, hl_u l, hl_v l) x1 /\ hap_headers false ix0 x1 = HDone s fs [] /\
    uri_check (find_meth (hl_m l)) (hl_u l) (ix_host s) = Some [] /\ d_hdrs K w = fs /\ body_is s st len /\ MarksAre (hl_v l) s (d_flags K w) /\ d_body K w = len /\ (st = MDone -> d_st K w = MDone) }.
Theorem read_any w l : Behind w -> (forall k, d_st K w <> MHdr k) -> d_line K w = Some l -> head_dom (rec_now K w l) = true -> Read_any w l.
Proof.
  intros [(k & S)|(_ & [H1 _])] N El Hd; [destruct (N _ S)|]. destruct H1 as (c & y & st & len & l' & Lc & H & El' & Bd). rewrite El in El'. injection El' as <-.
  unfold head_dom in Hd. cbn [rec_now hr_flags hr_line] in Hd. rewrite !andb_true_iff, !negb_true_iff in Hd. destruct Hd as (((((D1 & D2) & D3) & D4) & D5) & D6).
  assert (Bc : (Z.of_nat (length c) <= 2147483647)%Z) by lia. assert (Nc : hl_m l <> m_connect) by (intros E; rewrite E in D5; discriminate D5).
  destruct (proj2 (HR _ _ _ _ _ _ _ H Bc) Nc) as (x1 & s & fs & addh & E1 & E2 & E3 & E4 & _ & _ & E5). destruct (HM _ _ _ _ _ _ _ H Bc Nc) as (x1' & s' & fs' & F1 & F2 & F3). rewrite E1 in F1. injection F1 as <-. rewrite E2 in F2. injection F2 as <- <-.
  assert (Z : addh = []). { destruct (hl_u l) as [|b u]; [discriminate E3|]. unfold uri_check in E3. unfold plain_target in D6. apply orb_true_iff in D6 as [D6|D6]; [assert (byte_eqb b Byte.x2a = false) as X by (apply byte_eqb_eq in D6; rewrite D6; reflexivity); rewrite X, D6 in E3; destruct (is_connect _); congruence|]. rewrite D6 in E3. destruct (find_meth _); try discriminate E3; destruct (is_nil u); congruence. }
  subst addh. rewrite app_nil_r in E4. split; [exact El|]. exists c, x1, s, fs, st, len. destruct (Bd D2). auto 12.
Qed.
(** Without Content-Length the request is complete with its section. *)
Lemma no_len w l : Read_any w l -> head_dom (rec_now K w l) = true -> hflag F_CLEN (d_flags K w) = false -> d_st K w = MDone.
Proof.
  intros [_ (x & x1 & s & fs & st & len & _ & _ & _ & _ & E5 & (_ & F2 & _ & F4 & _) & _ & Bd)] Hd Fc. unfold head_dom in Hd. cbn [rec_now hr_flags hr_line] in Hd. rewrite !andb_true_iff, !negb_true_iff in Hd.
  assert (D3 : hflag F_XFER_ENC (d_flags K w) = false) by tauto. unfold body_is in E5. rewrite <- F4, D3 in E5. rewrite F2 in Fc. destruct (ix_clen s); [discriminate Fc|]. exact (Bd E5).
Qed.
Lemma method_any x l x1 : hap_reqline x = QDone (hl_m l, hl_u l, hl_v l) x1 -> matchb method_r (hl_m l) = true.
Proof.
  intros H. apply hap_reqline_refines in H as (lead & m & w1 & u & w2 & v & eol & _ & _ & (Nm & Am) & _ & _ & _ & _ & _ & E). injection E as -> _ _. apply matchb_spec. apply plus_of; [exact Nm|]. eapply Forall_impl; [|exact Am]. intros b Hb. exact (meth_tchar b Hb).
Qed.
(** IV1027 *)
Theorem good_any w l : Read_any w l -> head_dom (rec_now K w l) = true -> forall d, Good (HRec l (d_hdrs K w) (d_flags K w) (d_body K w) d) /\ matchb method_r (hl_m l) = true.
Proof.
  intros [_ (x & x1 & s & fs & st & len & E1 & E2 & _ & E4 & E5 & (F1 & F2 & F3 & F4 & F5 & F6) & Bd & _)] Hd d. split; [|exact (method_any _ _ _ E1)].
  unfold head_dom in Hd. cbn [rec_now hr_flags hr_line] in Hd. rewrite !andb_true_iff, !negb_true_iff in Hd. destruct Hd as (((((D1 & D2) & D3) & D4) & D5) & D6).
  destruct (hap_fields_back false _ _ _ _ _ _ _ E2) as (fs0 & out & HX & Hi & Eo). cbn [rev app] in Eo. subst out. rewrite E4. constructor; cbn [hr_line hr_hdrs hr_flags hr_len].
  - exact (index_all_flr _ _ _ _ Hi (xfields_lines _ _ _ _ HX)).
  - symmetry. exact F1.
  - unfold body_is in E5. rewrite <- F4, D3 in E5. pose proof (index_all_len _ _ _ _ Hi) as L. cbn [ix0 ix_clen] in L. rewrite F2. destruct L as [(L1 & ->)|(cl & wd & L1 & L2 & L3)]; [exact L1|]. rewrite L3 in E5 |- *. destruct E5 as (_ & ->). exists wd. rewrite Bd. auto.
  - rewrite F6. intros U. exact (proj2 (index_all_upg _ _ _ _ Hi U)).
Qed.
(** What HAProxy does not check: the target and the Host value are of the
    RFC's grammar. *)
Definition Fit (w : dst K) : Prop := forall l, d_line K w = Some l -> matchb request_target (hl_u l) = true /\ target_ok strict (hl_m l) (hl_u l) = true /\ host_ok 1 (map trimf (d_hdrs K w)) = true.
Theorem sound_any w l : Read_any w l -> head_dom (rec_now K w l) = true -> Fit w -> forall d, Sound (HRec l (d_hdrs K w) (d_flags K w) (d_body K w) d).
Proof. intros H Hd F d. destruct (good_any w l H Hd d) as (_ & M). destruct (F l (ra_line _ _ H)) as (F1 & F2 & F3). split; assumption. Qed.
(** ** Each request that came to HAProxy, and the one at hand *)
Lemma log_behind M x g tr y : Log K Q (no_undo K) kf cap M cap x g tr y -> forall e B, x = begin K Q e B -> length B <= cap -> Forall (fun i => Behind (i_end i)) g /\ Behind (snd y).
Proof.
  intros Lg. remember cap as cap' eqn:Ec in Lg at 2. revert Ec. induction Lg as [cap' x tr y S|cap' x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros -> e B -> LB.
  - split; [constructor|]. destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & _). exact (behind_run _ _ _ R).
  - assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap c w d e' c' w' A N A') as (_ & _ & _ & _ & Ew).
    destruct (IH eq_refl e' (d_buf K w ++ d) Ew Lc) as (I1 & I2). split; [|exact I2]. constructor; [|exact I1].
    destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & _). exact (behind_run _ _ _ R).
Qed.
Theorem seen_any B s l : length B <= cap -> slog K Q kf cap (begin K Q false B) s l -> forall w, In w (seen K (s_f K s)) -> Behind w.
Proof.
  intros LB R w I. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X. destruct (log_behind _ _ _ _ _ X false B eq_refl LB) as (F & N).
  unfold seen in I. apply in_app_or in I as [I|[<-|[]]]; [|exact N]. apply in_map_iff in I as (i & <- & I). rewrite Forall_forall in F. exact (F i I).
Qed.
End ANY.
