(** * The candidate's staged request against HAProxy's own runs

    Adapter, not semantics: it goes from the runs of [model/HapState.v] to
    [HapReq.hap_req], the whole-input request model of the reference side.
    The implementation semantics does not need this file.

    - [cand_stages]: the header stage read as [PCHapStage.head_dec] and the
      trailer stage read as [HapChunked.trailers].  [cand_ok]: these two
      satisfy the contracts [StagesOk].
    - [cand_head_own], [cand_tlr_own]: both depend on the octets they
      consume only.
    - [run_hap_req]: a run of HAProxy's stages that finishes on these two
      is an acceptance of [hap_req] of what was received, with the same
      start line, fields, body and trailers, and what [hap_req] leaves is
      what the buffer still holds.

    - [cand_witness]: such a run on a chunked POST that arrives in three
      pieces.

    That HAProxy's header and trailer stages ARE these two readings is not
    proved (H8e covers [h1_headers_to_hdr_list], H8f and H14 the rest). *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec HapReqLine HapHeaders HapChunked HapReq PCHapStage.
From HapFV Require HapOct HapChunk HapState HapObs HapWit.
From FvHapBridge Require Import HapCandFns.
Import HapOct HapChunk HapState HapObs HapWit ListNotations.

(** ** What a finished parse read *)

Lemma qrun_own f : forall st x rl r, qrun f st x = QDone rl r ->
  exists c, c <> [] /\ x = c ++ r /\ forall y g, length (c ++ y) < g -> qrun g st (c ++ y) = QDone rl y.
Proof.
  induction f as [|f IH]; intros st x rl r H; [discriminate|]. destruct x as [|b x]; [discriminate|]. cbn [qrun] in H.
  destruct (qstep st b) as [st'|m u v|] eqn:E; [|injection H as <- <-|discriminate].
  - destruct (IH _ _ _ _ H) as (c & _ & -> & K). exists (b :: c). split; [discriminate|]. split; [reflexivity|].
    intros y g Hg. destruct g as [|g]; [cbn in Hg; lia|]. cbn [app qrun]. rewrite E. apply K. cbn in Hg. lia.
  - exists [b]. split; [discriminate|]. split; [reflexivity|]. intros y g Hg. destruct g as [|g]; [cbn in Hg; lia|].
    cbn [app qrun]. rewrite E. reflexivity.
Qed.

Lemma hrun_own tlr f : forall st s acc x s' fs r, hrun tlr f st s acc x = HDone s' fs r ->
  exists c, c <> [] /\ x = c ++ r /\ forall y g, length (c ++ y) < g -> hrun tlr g st s acc (c ++ y) = HDone s' fs y.
Proof.
  induction f as [|f IH]; intros st s acc x s' fs r H; [discriminate|]. destruct x as [|b x]; [discriminate|].
  rewrite hrun_cons in H.
  assert (K : exists c, x = c ++ r /\ forall y g, length (c ++ y) < g -> hgo tlr g (c ++ y) (hstep st b) s acc = HDone s' fs y).
  { revert H. generalize (hstep st b) s acc. intros k. induction k as [st'| | |fl k IHk]; intros s0 acc0 H; cbn [hgo] in H |- *.
    - destruct (IH _ _ _ _ _ _ _ H) as (c & _ & -> & K). exists c. split; [reflexivity|exact K].
    - injection H as <- <- <-. exists []. split; [reflexivity|]. reflexivity.
    - discriminate.
    - destruct (index tlr s0 fl) as [[s1 o]|]; [exact (IHk _ _ H)|discriminate]. }
  destruct K as (c & -> & K). exists (b :: c). split; [discriminate|]. split; [reflexivity|].
  intros y g Hg. destruct g as [|g]; [cbn in Hg; lia|]. cbn [app]. rewrite hrun_cons. apply K. cbn in Hg. lia.
Qed.

Lemma reqline_own x rl r : hap_reqline x = QDone rl r ->
  exists c, c <> [] /\ x = c ++ r /\ forall y, hap_reqline (c ++ y) = QDone rl y.
Proof. intros H. destruct (qrun_own _ _ _ _ _ H) as (c & N & E & K). exists c. repeat split; auto. intros y. apply K. lia. Qed.

Lemma headers_own tlr s x s' fs r : hap_headers tlr s x = HDone s' fs r ->
  exists c, c <> [] /\ x = c ++ r /\ forall y, hap_headers tlr s (c ++ y) = HDone s' fs y.
Proof. intros H. destruct (hrun_own _ _ _ _ _ _ _ _ _ H) as (c & N & E & K). exists c. repeat split; auto. intros y. apply K. lia. Qed.

Lemma cand_head_own x t k z : head_dec x = HdDone t k z ->
  exists c, c <> [] /\ x = c ++ z /\ forall y, head_dec (c ++ y) = HdDone t k y.
Proof.
  unfold head_dec at 1. destruct (hap_reqline x) as [[[m u] v] x1| |] eqn:L; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs x2| |] eqn:Hh; try discriminate. intros H.
  destruct (reqline_own _ _ _ L) as (c1 & N1 & -> & K1). destruct (headers_own _ _ _ _ _ _ Hh) as (c2 & _ & -> & K2).
  assert (Ez : z = x2).
  { revert H. destruct (uri_check _ _ _); [|discriminate].
    destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
    destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
    destruct (is_connect _); [intros H; injection H; auto|].
    destruct (ix_te s); [intros H; injection H; auto|]. destruct (ix_clen s); intros H; injection H; auto. }
  subst x2. exists (c1 ++ c2). split; [destruct c1; [congruence|discriminate]|]. split; [apply app_assoc|].
  intros y. unfold head_dec. rewrite <- app_assoc, K1, K2. revert H.
  destruct (uri_check _ _ _); [|discriminate].
  destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
  destruct (is_connect _); [intros H; injection H as <- <-; reflexivity|].
  destruct (ix_te s); [intros H; injection H as <- <-; reflexivity|].
  destruct (ix_clen s); intros H; injection H as <- <-; reflexivity.
Qed.

Lemma cand_tlr_own x b ts r : trailers x = CDone b ts r ->
  b = [] /\ exists c, c <> [] /\ x = c ++ r /\ forall y, trailers (c ++ y) = CDone [] ts y.
Proof.
  unfold trailers. destruct (hap_headers true ix0 x) as [s fs x2| |] eqn:Hh; try discriminate.
  destruct (existsb (fun f => forbidden_tlr (fst f)) fs) eqn:Ef; [discriminate|]. intros H; injection H as <- <- <-. split; [reflexivity|].
  destruct (headers_own _ _ _ _ _ _ Hh) as (c & N & -> & K). exists c. repeat split; auto.
  intros y. rewrite K, Ef. reflexivity.
Qed.

(** ** The two stages of the candidate *)

Definition cand_kind (k : bk) (st : hmst) (fl len : N) : Prop :=
  match k with
  | BNone => st = MDone /\ fl = 0%N /\ len = 0%N
  | BLen m => st = MData /\ fl = F_CLEN /\ len = N.of_nat m
  | BChunk => st = MSize /\ fl = F_CHNK /\ len = 0%N
  end.

Definition cand_head (x : octs) (r : headret) : Prop :=
  match head_dec x, r with
  | HdMore, HrWait _ _ => True
  | HdErr, HrErr _ _ => True
  | HdDone t k z, HrDone n st fl len l hs =>
      n = length x - length z /\ cand_kind k st fl len /\ l = HLine (mm t) (mu t) (mv t) /\ hs = mfs t
  | _, _ => False
  end.

Definition cand_tlr (x : octs) (r : tlrret) : Prop :=
  match trailers x, r with
  | CMore, TrWait => True
  | CErr, TrErr _ => True
  | CDone _ ts z, TrDone n ts' => n = length x - length z /\ ts' = ts
  | _, _ => False
  end.

Definition cand_stages : hstages := HStages cand_head cand_tlr.

Lemma cand_kind_det k st fl len st' fl' len' : cand_kind k st fl len -> cand_kind k st' fl' len' -> st = st' /\ fl = fl' /\ len = len'.
Proof. destruct k; cbn; intros (-> & -> & ->) (-> & -> & ->); auto. Qed.

(** A finished header call in terms of what it consumed. *)
Lemma cand_head_at c x st fl len l hs : cand_head (c ++ x) (HrDone (length c) st fl len l hs) ->
  exists t k, (forall y, head_dec (c ++ y) = HdDone t k y) /\ cand_kind k st fl len /\ l = HLine (mm t) (mu t) (mv t) /\ hs = mfs t.
Proof.
  unfold cand_head. destruct (head_dec (c ++ x)) as [t k z| |] eqn:E; try contradiction. intros (Hn & Hk & Hl & Hf).
  destruct (cand_head_own _ _ _ _ E) as (c' & _ & Ex & K). exists t, k. split; [|auto].
  assert (c' = c); [|subst; exact K].
  assert (Lc : length c' = length c) by (rewrite Hn, Ex, length_app; lia).
  apply (f_equal (firstn (length c))) in Ex. rewrite firstn_app_l in Ex. rewrite <- Lc, firstn_app_l in Ex. congruence.
Qed.

Lemma cand_tlr_at c x ts : cand_tlr (c ++ x) (TrDone (length c) ts) -> forall y, trailers (c ++ y) = CDone [] ts y.
Proof.
  unfold cand_tlr. destruct (trailers (c ++ x)) as [b ts' z| |] eqn:E; try contradiction. intros (Hn & ->).
  destruct (cand_tlr_own _ _ _ _ E) as (_ & c' & _ & Ex & K).
  assert (c' = c); [|subst; exact K].
  assert (Lc : length c' = length c) by (rewrite Hn, Ex, length_app; lia).
  apply (f_equal (firstn (length c))) in Ex. rewrite firstn_app_l in Ex. rewrite <- Lc, firstn_app_l in Ex. congruence.
Qed.

Theorem cand_ok : StagesOk cand_stages.
Proof.
  constructor; cbn [st_head st_tlr cand_stages].
  - intros x n st fl len l hs H. unfold cand_head in H. destruct (head_dec x) as [t k z| |] eqn:E; try contradiction.
    destruct H as (-> & _). destruct (cand_head_own _ _ _ _ E) as (c & N & -> & _). rewrite length_app.
    destruct c; [congruence|]. cbn [length]. lia.
  - intros x n st fl len l hs H. unfold cand_head in H. destruct (head_dec x) as [t k z| |]; try contradiction.
    destruct H as (_ & Hk & _). destruct k; destruct Hk as (-> & -> & ->); cbn; auto.
  - intros c x y st fl len l hs r H H2. destruct (cand_head_at _ _ _ _ _ _ _ H) as (t & k & K & Hk & -> & ->).
    unfold cand_head in H2. rewrite K in H2. destruct r as [| |n st' fl' len' l' hs']; try contradiction.
    destruct H2 as (-> & Hk' & -> & ->). destruct (cand_kind_det _ _ _ _ _ _ _ Hk Hk') as (-> & -> & ->).
    f_equal. rewrite length_app. lia.
  - intros x n ts H. unfold cand_tlr in H. destruct (trailers x) as [b ts' z| |] eqn:E; try contradiction.
    destruct H as (-> & _). destruct (cand_tlr_own _ _ _ _ E) as (_ & c & N & -> & _). rewrite length_app.
    destruct c; [congruence|]. cbn [length]. lia.
  - intros c x y ts r H H2. pose proof (cand_tlr_at _ _ _ H) as K. unfold cand_tlr in H2. rewrite K in H2.
    destruct r as [| |n ts']; try contradiction. destruct H2 as (-> & ->). f_equal. rewrite length_app. lia.
Qed.

(** ** From a finished run to [hap_req] *)

Lemma size_line_at l n y : size_line l = SzLine n [] -> chunk_line (l ++ y) = LnOk n y.
Proof.
  intros H. apply (size_line_app_ok _ _ _ y) in H. cbn [app] in H. rewrite size_line_cand in H.
  destruct (chunk_line (l ++ y)); cbn in H; try discriminate. injection H as -> ->. reflexivity.
Qed.

Lemma chunks_cand w d : HChunks' w d -> forall y, hap_chunked (w ++ y) = pre d (hap_chunked y).
Proof.
  induction 1 as [|l n p w d Hl Hn Hp H IH]; intros y; [symmetry; apply pre_nil|].
  rewrite <- app_assoc, hap_chunked_unfold, (size_line_at _ _ _ Hl).
  replace (n =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). cbv zeta.
  assert (En : N.to_nat n = length p) by lia. rewrite En.
  rewrite <- (app_assoc p), firstn_app_l, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
  change (byte_eqb oCR CR) with true. change (byte_eqb oLF LF) with true. cbv iota.
  rewrite IH. apply pre_pre.
Qed.

Theorem run_hap_req b h q : HapRun cand_stages (hapreq0 b) h q -> q_state q = MDone ->
  exists l c, q_line q = Some l /\
    hap_req (b ++ h_recvd h) = RAccept (hl_m l) (hl_u l) (hl_v l) (q_hdrs q) (q_data q) (q_tlrs q) (q_buf q) c.
Proof.
  intros R D. destruct (hrun_done _ cand_ok _ _ _ R D) as (c & w & st & len & l & (x & Hh) & Hl & _ & E & B).
  destruct (cand_head_at _ _ _ _ _ _ _ Hh) as (t & k & K & Hk & El & Ef). exists l, (mc t). split; [exact Hl|].
  rewrite E, hap_req_head, K, Ef, El. cbn [hl_m hl_u hl_v]. clear -B Hk.
  inversion B; subst; destruct k; cbn in Hk; destruct Hk as (Es & Efl & Eln); try congruence.
  - reflexivity.
  - assert (Em : k = length (q_data q)) by lia. subst k. cbn [body_whole]. unfold lres.
    replace (_ <? _) with false by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite firstn_app_l, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - cbn [body_whole]. rewrite <- !app_assoc.
    match goal with Hc : HChunks _ _ |- _ => rewrite (chunks_cand _ _ (hchunks_front _ _ Hc)) end.
    rewrite hap_chunked_unfold.
    match goal with Hg : size_line _ = SzLine 0 [] |- _ => rewrite (size_line_at _ _ _ Hg) end. cbn [N.eqb].
    match goal with Ht : st_tlr _ _ _ |- _ => rewrite (cand_tlr_at _ _ _ Ht) end. cbn. rewrite app_nil_r. reflexivity.
Qed.

(** ** A run on HAProxy's header grammar *)

Section Witness.
  Import String.StringSyntax.
  Local Open Scope string_scope.
  Definition cw_head : bytes :=
    s2b "POST /a HTTP/1.1" ++ [CR; LF] ++ s2b "Host: a" ++ [CR; LF] ++ s2b "Transfer-Encoding: chunked" ++ [CR; LF; CR; LF].
  Definition cw_1 : bytes := cw_head ++ s2b "3".
  Definition cw_2 : bytes := [CR; LF] ++ s2b "ab".
  Definition cw_3 : bytes := s2b "c" ++ [CR; LF] ++ s2b "0" ++ [CR; LF; CR; LF].
  Definition cw_line : hline := HLine (s2b "POST") (s2b "/a") (s2b "HTTP/1.1").
  Definition cw_hs : list hfield := [(s2b "Host", s2b "a"); (s2b "Transfer-Encoding", s2b "chunked")].

  (** The header section and a part of a size line, the rest in two more
      pieces that cut the size line and the data. *)
  Theorem cand_witness : exists h q, HapRun cand_stages (hapreq0 cw_1) h q /\ q_state q = MDone /\ h_recvd h = cw_2 ++ cw_3 /\
    q_data q = s2b "abc" /\ q_buf q = [].
  Proof.
    eexists _, _. split.
    - eapply hrun_step; [apply SHead with (k := 0) (n := length cw_head) (st := MSize) (fl := F_CHNK) (len := 0%N) (l := cw_line) (hs := cw_hs);
        [reflexivity|reflexivity|vm_compute; auto 8]|].
      change (skipn (length cw_head) (q_buf (hapreq0 cw_1))) with (s2b "3").
      eapply hrun_step; [apply SSizeWait with (r := 0%Z) (n := 0%N); reflexivity|].
      eapply hrun_step; [apply SRecv with (d := cw_2); reflexivity|]. cbn.
      eapply hrun_step; [apply SSize with (r := 3%Z) (n := 3%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
      eapply hrun_step; [apply SData with (k := 2); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
      eapply hrun_step; [apply SDataWait; cbn; [reflexivity|reflexivity|discriminate|reflexivity]|].
      eapply hrun_step; [apply SRecv with (d := cw_3); reflexivity|]. cbn.
      eapply hrun_step; [apply SData with (k := 1); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
      eapply hrun_step; [apply SCrlf with (r := 2%Z); [reflexivity|reflexivity|reflexivity|reflexivity]|]. cbn.
      eapply hrun_step; [apply SSize with (r := 3%Z) (n := 0%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
      eapply hrun_step; [apply STlr with (n := 2) (ts := []); [reflexivity|reflexivity|vm_compute; auto]|]. cbn.
      apply HRun0.
    - cbn; repeat split; reflexivity.
  Qed.
End Witness.
