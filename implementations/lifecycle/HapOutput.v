(** * What HAProxy writes for a request it forwards (IV370, IV377-IV379)

    [HapHtx.D] and [HapEmit.W] are functions read off the code.  Here is
    what holds of them:

    - [written_prefix], [written_whole]: what a run has written, however
      the room in the buffer comes and goes, is a front part of [W], and
      all of it once the blocks are used up; [writes_all]: some run gets
      there; [no_error]: none stops in an error when [W] is defined;
    - [d_message]: what [D] hands on, field by field;
    - [w_bytes]: [W] of that is a request line, the fields [fwd_fields],
      an empty line and the body: "name: value" lines;
    - [w_request]: read by the strict RFC grammar these octets are one
      request, [fwd_request], which satisfies [ser_ok].  This is a
      conclusion: the premises [Good] are about what HAProxy holds, not
      about what it writes. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd ReqFwdSp HSSend HapReqLine HapHeaders HapReq HapFull HapFwd.
From FvHttp Require Ambiguity Facts DowngradeAgree DowngradeUnchecked HFNegotiate.
From HapFV Require Import HapOct HapState.
From FvHapBridge Require Import HapHtx HapEmit.
Import ListNotations.
Local Open Scope list_scope.

(** ** Runs and [W] (IV378) *)
Section RUNS.
Variables (p : phi) (e : bool).

(** A header block leaves the phase alone. *)
Lemma hdr_ph s n v s' : (exists v', make_hdr s n v = HWrite v' s') \/ make_hdr s n v = HSkip s' -> w_ph s' = w_ph s.
Proof.
  unfold make_hdr. intros H.
  repeat match type of H with context [if ?b then _ else _] => destruct b | context [match ?b with _ => _ end] => destruct b end;
    destruct H as [(v' & H)|H]; try discriminate; injection H; intros; subst; reflexivity.
Qed.

Lemma set_mode_twice l s : set_mode p l (set_mode p l s) = set_mode p l s.
Proof.
  unfold set_mode. cbn. f_equal. destruct (w_want_clo s), (w_len s =? 0)%N, l, (w_clo s), (w_kal s), (p_fe_scl p), (p_be_scl p), (p_be_clo p), (p_stopped p); reflexivity.
Qed.

Lemma eoh_len_have s : w_hclen s = true -> eoh_len s = ([], s). Proof. unfold eoh_len. intros ->. reflexivity. Qed.
Lemma eoh_conn_have l s : w_hconn s = true -> eoh_conn p l s = ([], s). Proof. unfold eoh_conn. intros ->. reflexivity. Qed.
Lemma eoh_conn_not l s : w_hconn s = false -> eoh_conn p l s = (conn_line p (set_mode p l s), set_hconn (set_mode p l s)). Proof. unfold eoh_conn. intros ->. reflexivity. Qed.
Lemma eoh_mode l s : w_hclen s = true -> w_hconn s = false -> make_eoh p l (set_mode p l s) = make_eoh p l s.
Proof.
  intros L C. unfold make_eoh. rewrite (eoh_len_have s L), (eoh_len_have (set_mode p l s) L), (eoh_conn_not l s C), (eoh_conn_not l (set_mode p l s) C), set_mode_twice. reflexivity.
Qed.

Lemma pre_app a b r : pre a (pre b r) = pre (a ++ b) r.
Proof. destruct r; cbn; [rewrite app_assoc|]; reflexivity. Qed.
Lemma pre_nil r : pre [] r = r. Proof. destruct r; reflexivity. Qed.

Lemma pre_some o r x : pre o r = Some x -> exists y, r = Some y /\ x = o ++ y.
Proof. destruct r as [y|]; [|discriminate]. intros H. injection H as <-. eauto. Qed.

(** One piece takes its octets off the front of what is left. *)
Lemma step_rest c o c' r : wstep p e c o c' -> wrest p e (fst c) (snd c) = Some r -> exists r', wrest p e (fst c') (snd c') = Some r' /\ r = o ++ r'.
Proof.
  intros S. destruct S as [s m u v f bs s' P E|s n v bs v' s' P E|s n v bs s' P E|s bs P E|s bs P E C|s bs P E C|s bs P E C Nw|s x1 x2 bs P L N1 N2 B|s x bs o s' P E|s b bs P E];
    cbn [fst snd wrest]; try rewrite P; try (rewrite E; intros H; first [apply pre_some in H; exact H|exists r; auto]).
  - (* the length *) destruct (eoh_len s) as [o1 s1] eqn:E1. cbn [fst snd]. assert (P1 : w_ph s1 = PHdr /\ eoh_len s1 = ([], s1)) by (unfold eoh_len in *; rewrite E in E1; injection E1 as _ <-; auto).
    destruct P1 as [P1 E2]. rewrite P1. unfold make_eoh. rewrite E1, E2. destruct (eoh_conn p _ s1) as [o2 s2]. destruct (needs_ws s2); [discriminate|].
    cbn [app]. rewrite <- pre_app. intros H. apply pre_some in H. exact H.
  - (* the mode *) change (w_ph (set_mode p (no_more bs && e) s)) with (w_ph s). rewrite P, (eoh_mode _ s E C). intros H. exists r. auto.
  - (* the Connection line *) rewrite (eoh_conn_not _ s C). cbn [fst snd]. set (s1 := set_hconn (set_mode p (no_more bs && e) s)). assert (P1 : w_ph s1 = PHdr) by exact P. rewrite P1.
    unfold make_eoh. rewrite (eoh_len_have s E), (eoh_len_have s1 E), (eoh_conn_not _ s C), (eoh_conn_have _ s1 eq_refl). fold s1.
    destruct (needs_ws s1); [discriminate|]. cbn [app]. rewrite <- pre_app. intros H. apply pre_some in H. exact H.
  - (* the empty line *) unfold make_eoh, eoh_len, eoh_conn. rewrite E, C, Nw. cbn [app]. intros H. apply pre_some in H. exact H.
  - (* a part of a block *) unfold make_data. rewrite L. cbn [take_len w_ph w_less w_curr]. rewrite L. destruct (N.leb_spec (N.of_nat (length (x1 ++ x2))) (w_curr s)) as [B1|B1]; [|discriminate].
    rewrite length_app in B1. replace (N.of_nat (length x2) <=? w_curr s - N.of_nat (length x1))%N with true by (symmetry; apply N.leb_le; lia).
    rewrite <- pre_app. intros H. apply pre_some in H as (y & H & ->). exists y. split; [|reflexivity]. rewrite <- H. do 2 f_equal. unfold take_len. cbn. f_equal. rewrite length_app. lia.
  - destruct E as [(n & v & -> & E)|(x & -> & L & B)].
    + destruct (w_ph s); try discriminate. rewrite E. discriminate.
    + destruct (w_ph s); try discriminate. unfold make_data. rewrite L. replace (N.of_nat (length x) <=? w_curr s)%N with false by (symmetry; apply N.leb_gt; exact B). discriminate.
Qed.

Lemma run_rest c o c' r : wrun p e c o c' -> wrest p e (fst c) (snd c) = Some r -> exists r', wrest p e (fst c') (snd c') = Some r' /\ r = o ++ r'.
Proof.
  intros R H. induction R as [|o c1 o1 c2 R IH S]; [exists r; auto|]. destruct IH as (r1 & H1 & ->). destruct (step_rest _ _ _ _ S H1) as (r2 & H2 & ->).
  exists r2. rewrite app_assoc. auto.
Qed.

Lemma run_step c o c1 o' c2 : wstep p e c o c1 -> wrun p e c1 o' c2 -> wrun p e c (o ++ o') c2.
Proof.
  intros S R. induction R as [|o' c' o1 c2 R IH S1]; [rewrite app_nil_r; rewrite <- (app_nil_l o); exact (WRS _ _ _ _ _ _ _ (WR0 _ _ _) S)|].
  rewrite app_assoc. exact (WRS _ _ _ _ _ _ _ IH S1).
Qed.

(** With room for everything, everything is written. *)
Lemma run_all bs : forall s r, w_ph s <> PErr -> wrest p e s bs = Some r -> exists s', wrun p e (s, bs) r (s', []).
Proof.
  induction bs as [|b bs IH]; intros s r Ne H; cbn [wrest] in H; [injection H as <-; exists s; constructor|].
  destruct (w_ph s) eqn:P; destruct b as [m u v f|n v| |x]; try discriminate.
  - destruct (make_reqline s v f) as [s'|] eqn:E; [|discriminate]. apply pre_some in H as (y & H & ->).
    destruct (IH s' y) as (s2 & R); [unfold make_reqline in E; destruct (_ || _); [discriminate|]; injection E as <-; discriminate|exact H|].
    exists s2. exact (run_step _ _ _ _ _ (SReq _ _ _ _ _ _ _ _ _ P E) R).
  - destruct (make_hdr s n v) as [v' s'|s'|] eqn:E; [| |discriminate].
    + apply pre_some in H as (y & H & ->). destruct (IH s' y) as (s2 & R); [rewrite (hdr_ph _ _ _ _ (or_introl (ex_intro _ _ E))), P; discriminate|exact H|]. exists s2. exact (run_step _ _ _ _ _ (SHdr _ _ _ _ _ _ _ _ P E) R).
    + destruct (IH s' r) as (s2 & R); [rewrite (hdr_ph _ _ _ _ (or_intror E)), P; discriminate|exact H|]. exists s2. exact (run_step _ _ _ _ _ (SSkip _ _ _ _ _ _ _ P E) R).
  - unfold make_eoh in H. destruct (eoh_len s) as [o1 s1] eqn:E1. destruct (eoh_conn p (no_more bs && e) s1) as [o2 s2] eqn:E2. destruct (needs_ws s2) eqn:Nw; [discriminate|].
    apply pre_some in H as (y & H & ->). assert (A1 : w_ph s1 = PHdr /\ w_hclen s1 = true) by (unfold eoh_len in E1; destruct (w_hclen s) eqn:L; injection E1 as _ <-; auto). destruct A1 as [P1 L1].
    assert (A2 : w_ph s2 = PHdr /\ w_hclen s2 = true /\ w_hconn s2 = true) by (unfold eoh_conn in E2; destruct (w_hconn s1) eqn:C; injection E2 as _ <-; auto). destruct A2 as (P2 & L2 & C2).
    destruct (IH (set_ph s2 (after (no_more bs && e))) y) as (s3 & R); [unfold after; destruct (_ && _); discriminate|exact H|]. exists s3.
    pose proof (run_step _ _ _ _ _ (SEnd p e _ bs P2 L2 C2 Nw) R) as R2. rewrite <- !app_assoc.
    assert (R1 : wrun p e (s1, BEoh :: bs) (o2 ++ crlf2 ++ y) (s3, [])).
    { unfold eoh_conn in E2. destruct (w_hconn s1) eqn:C; [injection E2 as <- <-; exact R2|]. pose proof (SConn p e s1 bs P1 L1 C) as S. unfold eoh_conn in S. rewrite C in S. injection E2 as <- <-. exact (run_step _ _ _ _ _ S R2). }
    unfold eoh_len in E1. destruct (w_hclen s) eqn:L; [injection E1 as <- <-; exact R1|]. pose proof (SLen p e s bs P L) as S. unfold eoh_len in S. rewrite L in S. injection E1 as <- <-. exact (run_step _ _ _ _ _ S R1).
  - destruct (make_data (no_more bs && e) s x) as [[o s']|] eqn:E; [|discriminate]. apply pre_some in H as (y & H & ->).
    destruct (IH s' y) as (s2 & R); [unfold make_data in E; destruct (w_less s); [|destruct (_ <=? _)%N; [|discriminate]]; injection E as _ <-; unfold after; destruct (_ && _); discriminate|exact H|].
    exists s2. exact (run_step _ _ _ _ _ (SDataAll _ _ _ _ _ _ _ P E) R).
Qed.
End RUNS.

Lemma run_ph p e c o c' : wrun p e c o c' -> forall r, wrest p e (fst c) (snd c) = Some r -> w_ph (fst c) <> PErr -> w_ph (fst c') <> PErr.
Proof.
  intros R r H N. induction R as [|o c1 o1 c2 R IH S]; [exact N|]. destruct (run_rest _ _ _ _ _ _ R H) as (r1 & H1 & _).
  destruct S as [s m u v f bs s' P E|s n v bs v' s' P E|s n v bs s' P E|s bs P E|s bs P E C|s bs P E C|s bs P E C Nw|s x1 x2 bs P L N1 N2 B|s x bs o' s' P E|s b bs P E]; cbn [fst snd] in *.
  - unfold make_reqline in E. destruct (_ || _); [discriminate|]. injection E as <-. discriminate.
  - rewrite (hdr_ph _ _ _ _ (or_introl (ex_intro _ _ E))), P. discriminate.
  - rewrite (hdr_ph _ _ _ _ (or_intror E)), P. discriminate.
  - unfold eoh_len. destruct (w_hclen s); cbn; rewrite P; discriminate.
  - cbn. rewrite P. discriminate.
  - unfold eoh_conn. destruct (w_hconn s); cbn; rewrite P; discriminate.
  - cbn. unfold after. destruct (_ && _); discriminate.
  - discriminate.
  - unfold make_data in E. destruct (w_less s); [|destruct (_ <=? _)%N; [|discriminate]]; injection E as _ <-; cbn; unfold after; destruct (_ && _); discriminate.
  - exfalso. cbn [wrest] in H1. destruct E as [(n & v & -> & E)|(x & -> & L & B)]; destruct (w_ph s); try discriminate; [rewrite E in H1; discriminate|].
    unfold make_data in H1. rewrite L in H1. replace (N.of_nat (length x) <=? w_curr s)%N with false in H1 by (symmetry; apply N.leb_gt; exact B). discriminate.
Qed.

Theorem written_prefix p h r o c : W p h = Some r -> Written p h o c -> exists r', r = o ++ r'.
Proof. intros H R. destruct (run_rest _ _ _ _ _ _ R H) as (r' & _ & E). eauto. Qed.

Theorem written_whole p h r o s : W p h = Some r -> Written p h o (s, []) -> o = r.
Proof. intros H R. destruct (run_rest _ _ _ _ _ _ R H) as (r' & E & ->). injection E as <-. symmetry. apply app_nil_r. Qed.

Theorem writes_all p h r : W p h = Some r -> exists s, Written p h r (s, []).
Proof. intros H. exact (run_all p (hx_eom h) _ w0 r ltac:(discriminate) H). Qed.

Theorem no_error p h r o c : W p h = Some r -> Written p h o c -> w_ph (fst c) <> PErr.
Proof. intros H R. exact (run_ph _ _ _ _ _ R r H ltac:(discriminate)). Qed.

(** ** What [D] hands on (IV370) *)

Lemma lower2 u : lower (lower u) = lower u.
Proof. unfold lower. rewrite map_map. apply map_ext. intros b. destruct b; reflexivity. Qed.
Lemma name_lower n : matchb field_name n = true -> matchb field_name (lower n) = true.
Proof.
  intros H. apply matchb_spec, name_iff in H as [N A]. apply matchb_spec, name_iff. split; [destruct n; [contradiction|discriminate]|].
  unfold all, lower in *. rewrite Forall_map. eapply Forall_impl; [|exact A]. intros b. destruct b; vm_compute; congruence.
Qed.

(** Octets of a rewritten list value: those of the value, and commas. *)
Lemma fve_all (P : byte -> Prop) x : forall q e, Forall P x -> Forall P (fst (fve q e x)) /\ Forall P (snd (fve q e x)).
Proof.
  induction x as [|b x IH]; intros q e H; [cbn; auto|]. inversion H as [|? ? Hb Hx]; subst. cbn [fve].
  assert (C : forall q' e', Forall P (fst (cons1 b (fve q' e' x))) /\ Forall P (snd (cons1 b (fve q' e' x)))) by (intros q' e'; destruct (IH q' e' Hx); cbn; auto).
  destruct e; [apply C|]. destruct q; [destruct (byte_eqb b x5c); [apply C|]; destruct (byte_eqb b x22); apply C|].
  destruct (byte_eqb b x22); [apply C|]. destruct (byte_eqb b COMMA); [cbn; auto|apply C].
Qed.
Lemma lskip_all (P : byte -> Prop) x : Forall P x -> Forall P (lskip x).
Proof. induction 1 as [|b x Hb Hx IH]; cbn; [constructor|]. destruct (hap_lws b); [exact IH|constructor; assumption]. Qed.
Lemma rtrim_all (P : byte -> Prop) x : Forall P x -> Forall P (rtrim_lws x).
Proof. intros H. unfold rtrim_lws. apply Forall_rev, lskip_all, Forall_rev, H. Qed.
Lemma firstn_all (P : byte -> Prop) n x : Forall P x -> Forall P (firstn n x).
Proof. intros H. apply Forall_forall. intros b Hb. rewrite Forall_forall in H. apply H. rewrite <- (firstn_skipn n x). apply in_or_app. auto. Qed.
Lemma tl_all (P : byte -> Prop) x : Forall P x -> Forall P (tl x). Proof. destruct 1; cbn; auto. Qed.

Lemma list_rw_all (P : byte -> Prop) keep orig f : P COMMA -> Forall P orig -> forall off q out x, Forall P out -> Forall P x -> Forall P (list_rw keep orig f off q out x).
Proof.
  intros Pc Po. induction f as [|f IH]; intros off q out x Hout Hx; [exact Hout|]. cbn [list_rw]. destruct x as [|c x]; [exact Hout|].
  destruct (hap_lws c); [apply IH; [exact Hout|inversion Hx; assumption]|]. destruct (fve_all P (c :: x) false false Hx) as [F1 F2]. destruct (fve false false (c :: x)) as [w0 r]. cbn [fst snd] in F1, F2.
  apply IH; [|apply tl_all; exact F2]. destruct (keep _); [|exact Hout]. destruct (_ =? _); [apply firstn_all; exact Po|].
  apply Forall_app. split; [exact Hout|]. apply Forall_app. split; [destruct (is_nil out); [constructor|constructor; [exact Pc|constructor]]|apply rtrim_all; exact F1].
Qed.
Lemma flr_rw keep v : matchb field_line_rest v = true -> matchb field_line_rest (list_rw keep v (S (length v)) 0 0 [] v) = true.
Proof. rewrite !matchb_spec, !flr_iff. intros H. apply list_rw_all; [reflexivity|exact H|constructor|exact H]. Qed.

Lemma post_ok fl hs : forallb xfield_ok hs = true -> forallb xfield_ok (post_hdrs fl hs) = true.
Proof.
  intros H. unfold post_hdrs. rewrite forallb_forall in *. destruct (hflag F_CONN_UPG fl), (hflag F_UPG_HDR fl); try exact H.
  - intros f Hf. apply in_flat_map in Hf as (g & Hg & Hf). specialize (H g Hg). destruct (ieq (fst g) s_connection); [|destruct Hf as [<-|[]]; exact H].
    cbv zeta in Hf. destruct (is_nil _); [destruct Hf|]. destruct Hf as [<-|[]]. unfold xfield_ok in *. cbn [fst snd]. apply andb_true_iff in H as [Hn H]. apply andb_true_iff. split; [exact Hn|exact (flr_rw _ _ H)].
  - intros f Hf. apply filter_In in Hf as [Hf _]. exact (H f Hf).
Qed.
Lemma lower_ok hs : forallb xfield_ok hs = true -> forallb xfield_ok (map lower_hdr hs) = true.
Proof.
  rewrite !forallb_forall. intros H f Hf. apply in_map_iff in Hf as (g & <- & Hg). specialize (H g Hg). unfold xfield_ok, lower_hdr in *. cbn [fst snd].
  apply andb_true_iff in H as [Hn Hv]. apply andb_true_iff. split; [exact (name_lower _ Hn)|exact Hv].
Qed.

Lemma fv_lower n hs : field_values n (map lower_hdr hs) = field_values n hs.
Proof.
  unfold field_values. induction hs as [|f hs IH]; [reflexivity|]. cbn [map filter lower_hdr fst]. rewrite lower2. destruct (bytes_eqb (lower (fst f)) n); cbn [map snd]; [f_equal|]; exact IH.
Qed.
Lemma fv_post fl n hs : n <> s_connection -> n <> s_upgrade -> field_values n (post_hdrs fl hs) = field_values n hs.
Proof.
  intros N1 N2. unfold post_hdrs. destruct (hflag F_CONN_UPG fl), (hflag F_UPG_HDR fl); try reflexivity; unfold cut_upgrade, drop_upgrade; induction hs as [|f hs IH]; try reflexivity.
  - cbn [flat_map]. rewrite fv_app, IH. change (f :: hs) with ([f] ++ hs). rewrite fv_app. f_equal. unfold ieq. destruct (bytes_eqb (lower (fst f)) s_connection) eqn:E; [|reflexivity].
    apply bytes_eqb_eq in E. assert (Q : bytes_eqb (lower (fst f)) n = false) by (rewrite E; destruct (bytes_eqb s_connection n) eqn:Q; [apply bytes_eqb_eq in Q; congruence|reflexivity]).
    unfold field_values. cbv zeta. destruct (is_nil _); cbn [filter fst]; rewrite ?Q; reflexivity.
  - cbn [filter]. change (f :: hs) with ([f] ++ hs). rewrite fv_app, <- IH. unfold ieq. destruct (bytes_eqb (lower (fst f)) s_upgrade) eqn:E; cbn [negb]; [|rewrite <- fv_app; reflexivity].
    apply bytes_eqb_eq in E. assert (Q : bytes_eqb (lower (fst f)) n = false) by (rewrite E; destruct (bytes_eqb s_upgrade n) eqn:Q; [apply bytes_eqb_eq in Q; congruence|reflexivity]).
    unfold field_values at 2. cbn [filter]. rewrite Q. reflexivity.
Qed.
Lemma fv_post_upg fl hs : hflag F_CONN_UPG fl && hflag F_UPG_HDR fl = false -> (hflag F_UPG_HDR fl = false -> field_values s_upgrade hs = []) -> field_values s_upgrade (post_hdrs fl hs) = [].
Proof.
  unfold post_hdrs. destruct (hflag F_CONN_UPG fl), (hflag F_UPG_HDR fl); try discriminate; intros _ H; try exact (H eq_refl).
  - specialize (H eq_refl). unfold cut_upgrade. induction hs as [|f hs IH]; [reflexivity|]. change (f :: hs) with ([f] ++ hs) in H. rewrite fv_app in H. apply app_eq_nil in H as [H1 H2].
    cbn [flat_map]. rewrite fv_app, (IH H2), app_nil_r. unfold ieq. destruct (bytes_eqb (lower (fst f)) s_connection) eqn:E; [|exact H1].
    apply bytes_eqb_eq in E. unfold field_values. cbv zeta. destruct (is_nil _); [reflexivity|]. cbn [filter fst]. rewrite E. reflexivity.
  - clear H. unfold drop_upgrade, field_values. induction hs as [|f hs IH]; [reflexivity|]. cbn [filter]. unfold ieq at 1. destruct (bytes_eqb (lower (fst f)) s_upgrade) eqn:E; cbn [negb]; [exact IH|]. cbn [filter]. rewrite E. exact IH.
Qed.

(** The message, when there is one: the method, the target and the body as
    they are held; the header list with lower-case names, in order, after
    the two corrections about Upgrade. *)
Theorem d_message r h : D r = DFwd h ->
  in_dom r = true /\ refused r = false /\ hx_eom h = true /\
  hx_blks h = BSl (hl_m (hr_line r)) (hl_u (hr_line r)) (hl_v (hr_line r)) (sl_of (hr_flags r) (hr_len r)) ::
    map (fun f => BHdr (fst f) (snd f)) (d_hdrs_out r) ++ BEoh :: (if is_nil (hr_data r) then [] else [BData (hr_data r)]).
Proof. unfold D. destruct (in_dom r); [|discriminate]. destruct (refused r); [discriminate|]. intros H. injection H as <-. auto. Qed.

(** No field but Connection and Upgrade is touched. *)
Theorem d_keeps r n : n <> s_connection -> n <> s_upgrade -> field_values n (d_hdrs_out r) = field_values n (hr_hdrs r).
Proof. intros N1 N2. unfold d_hdrs_out. rewrite fv_lower. exact (fv_post _ _ _ N1 N2). Qed.

(** ** The field lines (IV372 to IV374) *)

(** What HAProxy holds, as premises: about the record alone. *)
Record Good (r : hrec) : Prop := mkGood {
  g_lines : forallb xfield_ok (hr_hdrs r) = true;
  g_ver : ver11 (hl_v (hr_line r)) = hflag F_VER_11 (hr_flags r);
  g_len : if hflag F_CLEN (hr_flags r) then exists w, field_values s_content_length (hr_hdrs r) = [w] /\ cl_parse None w = Some (hr_len r, w, true)
          else field_values s_content_length (hr_hdrs r) = [];
  g_upg : hflag F_UPG_HDR (hr_flags r) = false -> field_values s_upgrade (hr_hdrs r) = []
}.

(** The lines written for one header block, Upgrade aside. *)
Definition conn_left (v : bytes) : bytes := snd (conn_parse true ix0 v).
Definition out1 (f : field) : list field :=
  if bytes_eqb (fst f) s_transfer_encoding then []
  else if bytes_eqb (fst f) s_connection then (if is_nil (conn_left (snd f)) then [] else [(fst f, conn_left (snd f))])
  else if bytes_eqb (fst f) s_te then (if te_trailers (snd f) then [(fst f, s_trailers)] else [])
  else [f].

(** Whether some Connection field lists the option [t]. *)
Definition conn_has (t : bytes) (hs : list field) : bool :=
  existsb (fun f => bytes_eqb (fst f) s_connection && existsb (fun w => ieq w t) (list_words (S (length (snd f))) (snd f))) hs.
Definition closes (p : phi) (hs : list field) : bool :=
  conn_has s_close hs || (negb (conn_has s_keep_alive hs) && (p_fe_scl p || p_be_scl p || p_be_clo p)) || p_stopped p.
(** The Connection line of HAProxy's own, after all others. *)
Definition own_conn (p : phi) (hs : list field) : list field :=
  if negb (conn_has HapHeaders.s_upgrade hs) && closes p hs && negb (p_fake_ka p) then [(s_connection, s_close)] else [].

Definition fwd_fields (p : phi) (r : hrec) : list field := flat_map out1 (d_hdrs_out r) ++ own_conn p (d_hdrs_out r).

Definition fmt (f : field) : bytes := fmt_hdr (fst f) (snd f).
Definition blk (f : field) : hblk := BHdr (fst f) (snd f).

(** The state after the header blocks. *)
Record After (s s' : wst) (hs : list field) : Prop := mkAfter {
  a_ph : w_ph s' = PHdr; a_ver : w_ver11 s' = w_ver11 s; a_ws : w_ws s' = w_ws s; a_hconn : w_hconn s' = w_hconn s;
  a_less : w_less s' = w_less s; a_want : w_want_clo s' = w_want_clo s;
  a_clo : w_clo s' = w_clo s || conn_has s_close hs; a_kal : w_kal s' = w_kal s || conn_has s_keep_alive hs; a_upg : w_upg s' = w_upg s || conn_has HapHeaders.s_upgrade hs;
  a_len : match field_values s_content_length hs with
          | [] => w_hclen s' = w_hclen s /\ w_len s' = w_len s /\ w_curr s' = w_curr s
          | w :: _ => exists n, cl_parse None w = Some (n, w, true) /\ w_hclen s' = true /\ w_len s' = n /\ w_curr s' = n
          end
}.

Lemma eqb_no a b : a <> b -> bytes_eqb a b = false.
Proof. intros N. destruct (bytes_eqb a b) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]. Qed.

Lemma hdr_blocks p e rest hs : forall s, w_ph s = PHdr -> Forall (fun f => lower (fst f) = fst f) hs -> forallb xfield_ok hs = true -> field_values s_upgrade hs = [] ->
  (field_values s_content_length hs = [] \/ w_hclen s = false /\ exists w n, field_values s_content_length hs = [w] /\ cl_parse None w = Some (n, w, true)) ->
  exists s', After s s' hs /\ wrest p e s (map blk hs ++ rest) = pre (flat_map fmt (flat_map out1 hs)) (wrest p e s' rest).
Proof.
  induction hs as [|[n v] hs IH]; intros s P L X U C.
  - exists s. split; [constructor; cbn; rewrite ?orb_false_r; auto|]. cbn [map app flat_map]. rewrite pre_nil. reflexivity.
  - inversion L as [|? ? Ln L']; subst. cbn [fst] in Ln. cbn [forallb] in X. apply andb_true_iff in X as [Xf X].
    unfold field_values in U, C. cbn [filter fst] in U, C. rewrite Ln in U, C. destruct (bytes_eqb n s_upgrade) eqn:Eu; [discriminate U|]. fold (field_values s_upgrade hs) in U.
    assert (Nc : match n with c :: _ => byte_eqb c COLON | [] => false end = false).
    { unfold xfield_ok in Xf. apply andb_true_iff in Xf as [Xn _]. apply matchb_spec, name_iff in Xn as [_ Xn]. destruct n as [|c n]; [reflexivity|]. inversion Xn as [|? ? Hc _]; subst. destruct (byte_eqb c COLON) eqn:Ec; [|reflexivity]. apply byte_eqb_eq in Ec. subst c. discriminate Hc. }
    assert (ConnNo : bytes_eqb n s_connection = false -> forall t, conn_has t ((n, v) :: hs) = conn_has t hs) by (intros En t; unfold conn_has; cbn [existsb fst]; rewrite En; reflexivity).
    assert (ClNo : bytes_eqb n s_content_length = false -> field_values s_content_length ((n, v) :: hs) = field_values s_content_length hs) by (intros En; unfold field_values; cbn [filter fst]; rewrite Ln, En; reflexivity).
    (* what is left to do once the block has given [s1] and the lines [o] *)
    assert (Go : forall s1 o, w_ph s1 = PHdr -> (forall s', After s1 s' hs -> After s s' ((n, v) :: hs)) ->
      (field_values s_content_length hs = [] \/ w_hclen s1 = false /\ exists w n, field_values s_content_length hs = [w] /\ cl_parse None w = Some (n, w, true)) ->
      out1 (n, v) = o -> (o = [] /\ make_hdr s n v = HSkip s1 \/ exists v', o = [(n, v')] /\ make_hdr s n v = HWrite v' s1) ->
      exists s', After s s' ((n, v) :: hs) /\ wrest p e s (map blk ((n, v) :: hs) ++ rest) = pre (flat_map fmt (flat_map out1 ((n, v) :: hs))) (wrest p e s' rest)).
    { intros s1 o P1 T C1 O M. destruct (IH s1 P1 L' X U C1) as (s' & A & R). exists s'. split; [exact (T s' A)|]. cbn [flat_map]. rewrite O.
      change (map blk ((n, v) :: hs) ++ rest) with (BHdr n v :: map blk hs ++ rest). cbn [wrest]. rewrite P. destruct M as [[-> M]|(v' & -> & M)]; rewrite M, R; [reflexivity|]. rewrite pre_app. reflexivity. }
    assert (Same : forall s1, bytes_eqb n s_content_length = false -> bytes_eqb n s_connection = false -> w_ver11 s1 = w_ver11 s -> w_ws s1 = w_ws s -> w_hconn s1 = w_hconn s -> w_less s1 = w_less s -> w_want_clo s1 = w_want_clo s ->
      w_clo s1 = w_clo s -> w_kal s1 = w_kal s -> w_upg s1 = w_upg s -> w_hclen s1 = w_hclen s -> w_len s1 = w_len s -> w_curr s1 = w_curr s -> forall s', After s1 s' hs -> After s s' ((n, v) :: hs)).
    { intros s1 N1 N2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 s' [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]. rewrite E9, E10, E11 in A10. constructor; rewrite ?(ConnNo N2); try congruence. rewrite (ClNo N1). exact A10. }
    destruct (bytes_eqb n s_transfer_encoding) eqn:E1.
    { apply bytes_eqb_eq in E1. subst n. refine (Go s [] P (Same s eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) C eq_refl (or_introl (conj eq_refl eq_refl))). }
    destruct (bytes_eqb n s_content_length) eqn:E2.
    { fold (field_values s_content_length hs) in C. destruct C as [C|(H0 & w & k & C & Cp)]; [discriminate C|]. cbn [map snd] in C. injection C as <- C. change (field_values s_content_length hs = []) in C.
      apply bytes_eqb_eq in E2. subst n. apply (Go (set_len_st s k (w_less s)) [(s_content_length, v)] P); [|left; exact C|reflexivity|right; exists v; split; [reflexivity|]].
      - intros s' [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]. rewrite C in A10. constructor; rewrite ?(ConnNo eq_refl); try assumption.
        change (field_values s_content_length ((s_content_length, v) :: hs)) with (v :: field_values s_content_length hs). exists k. auto.
      - change (make_hdr s s_content_length v) with (match cl_parse (if w_hclen s then Some (w_len s) else None) v with None => HFail | Some (cl, w, _) => if w_hclen s then HSkip s else HWrite w (set_len_st s cl (w_less s)) end).
        rewrite H0, Cp. reflexivity. }
    fold (field_values s_content_length hs) in C. specialize (ClNo eq_refl).
    destruct (bytes_eqb n s_connection) eqn:E3.
    { apply bytes_eqb_eq in E3. subst n. apply (Go (set_conn_st s (fst (conn_parse true ix0 v))) (if is_nil (conn_left v) then [] else [(s_connection, conn_left v)]) P); [|exact C|reflexivity|].
      - intros s' [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]. constructor; try assumption; [rewrite A7|rewrite A8|rewrite A9]; cbn -[list_words ieq]; rewrite <- orb_assoc; reflexivity.
      - change (make_hdr s s_connection v) with (if is_nil (conn_left v) then HSkip (set_conn_st s (fst (conn_parse true ix0 v))) else HWrite (conn_left v) (set_conn_st s (fst (conn_parse true ix0 v)))).
        destruct (is_nil (conn_left v)); [left; auto|right; eauto]. }
    assert (Mk : make_hdr s n v = if bytes_eqb n s_ws_key then HWrite v (set_wskey_st s) else if bytes_eqb n s_te then (if te_trailers v then HWrite s_trailers s else HSkip s) else HWrite v s)
      by (unfold make_hdr; rewrite Nc, E1, E2, E3, Eu; reflexivity).
    assert (Ou : out1 (n, v) = if bytes_eqb n s_te then (if te_trailers v then [(n, s_trailers)] else []) else [(n, v)]) by (unfold out1; cbn [fst snd]; rewrite E1, E3; reflexivity).
    destruct (bytes_eqb n s_ws_key) eqn:E4.
    { assert (E5 : bytes_eqb n s_te = false) by (apply bytes_eqb_eq in E4; subst n; reflexivity). rewrite E5 in Ou.
      apply (Go (set_wskey_st s) [(n, v)] P); [apply Same; first [assumption|reflexivity]|exact C|exact Ou|right; eauto]. }
    refine (Go s _ P (Same s eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) C Ou _).
    rewrite Mk. destruct (bytes_eqb n s_te); [destruct (te_trailers v); [right; eauto|left; auto]|right; eauto].
Qed.

(** ** The whole output (IV375 to IV377) *)

Lemma lower_all hs : Forall (fun f : field => lower (fst f) = fst f) (map lower_hdr hs).
Proof. rewrite Forall_map. apply Forall_forall. intros f _. apply lower2. Qed.

Lemma fmt_lines fs : flat_map fmt fs = flat_map ser_field_sp fs.
Proof. induction fs as [|f fs IH]; [reflexivity|]. cbn [flat_map]. rewrite IH. reflexivity. Qed.

(** The version is written as such, whatever stands in the record: H1
    says it is one of two. *)
Theorem w_bytes p r h : Good r -> D r = DFwd h ->
  W p h = Some (qw_bytes_sp (mkQw hex (hl_m (hr_line r)) (hl_u (hr_line r)) (fwd_fields p r) QLen (hr_data r))).
Proof.
  intros [Gl Gv Gc Gu] HD. destruct (d_message _ _ HD) as (Dom & _ & He & Hb). unfold in_dom in Dom. rewrite !andb_true_iff, !negb_true_iff in Dom. destruct Dom as [[[[[[V Nk] Nx] Nu] _] _] Bw].
  unfold W. rewrite He, Hb. set (l := hr_line r) in *. set (hs := d_hdrs_out r) in *. set (ds := if is_nil (hr_data r) then [] else [BData (hr_data r)]).
  assert (Fl : sl_of (hr_flags r) (hr_len r) = SlF true (hflag F_CLEN (hr_flags r)) false false (negb (hflag F_CLEN (hr_flags r)) || (hr_len r =? 0)%N) false false) by (unfold sl_of; rewrite V, Nk, Nx, Nu; reflexivity).
  rewrite Fl. set (cl := hflag F_CLEN (hr_flags r)) in *. set (s1 := WSt PHdr true false false false false 0 0 (negb cl) false false false false).
  cbn [wrest w0 w_ph]. unfold make_reqline. cbn [sl_chnk sl_xenc sl_clen sl_bodyless orb]. replace (cl || (negb cl || (hr_len r =? 0)%N)) with true by (destruct cl; reflexivity). cbn [negb orb w_clo w_kal w_upg w_ws w_len w_curr w_hclen w_hconn w_hws w_less w_want_clo].
  rewrite Gv, V. change (WSt PHdr true _ _ _ _ _ _ _ _ _ _ _) with s1. change (map (fun f => BHdr (fst f) (snd f)) hs) with (map blk hs).
  assert (Cl : field_values s_content_length hs = field_values s_content_length (hr_hdrs r)) by (apply d_keeps; discriminate).
  destruct (hdr_blocks p true (BEoh :: ds) hs s1 eq_refl (lower_all _) (lower_ok _ (post_ok _ _ Gl))) as (s2 & A & ->).
  { unfold hs, d_hdrs_out. rewrite fv_lower. exact (fv_post_upg _ _ Nu Gu). }
  { rewrite Cl. fold cl in Gc. destruct cl; [right; split; [reflexivity|]; destruct Gc as (w & E1 & E2); eauto|left; exact Gc]. }
  destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]. cbn in A2, A3, A4, A5, A6, A7, A8, A9.
  assert (Ln : w_hclen s2 = true /\ w_curr s2 = N.of_nat (length (hr_data r)) /\ (is_nil (hr_data r) = true -> w_len s2 = 0%N)).
  { rewrite Cl in A10. unfold body_whole_b in Bw. fold cl in Gc, Bw. destruct cl.
    - destruct Gc as (w & E1 & E2). rewrite E1 in A10. destruct A10 as (n & E3 & -> & -> & ->). rewrite E2 in E3. injection E3 as <-. apply N.eqb_eq in Bw. rewrite Bw. split; [reflexivity|]. split; [reflexivity|]. destruct (hr_data r); [reflexivity|discriminate].
    - rewrite Gc in A10. destruct A10 as (-> & -> & ->). destruct (hr_data r); [auto|discriminate Bw]. }
  destruct Ln as (L1 & L2 & L3).
  assert (Last : no_more ds && true = is_nil (hr_data r)) by (unfold ds; destruct (hr_data r); reflexivity).
  cbn [wrest]. rewrite A1, Last. unfold make_eoh. rewrite (eoh_len_have _ L1), (eoh_conn_not _ _ _ A4).
  set (s3 := set_hconn (set_mode p (is_nil (hr_data r)) s2)). assert (Nw : needs_ws s3 = false) by (unfold needs_ws; cbn; rewrite A3, andb_false_r; reflexivity). rewrite Nw.
  assert (Cc : conn_line p (set_mode p (is_nil (hr_data r)) s2) = flat_map fmt (own_conn p hs)).
  { unfold conn_line, conn_value, own_conn, closes. cbn [set_mode w_upg w_want_clo w_ver11]. rewrite A2, A6, A7, A8, A9.
    replace (negb (w_len s2 =? 0)%N && is_nil (hr_data r)) with false by (destruct (is_nil (hr_data r)); [rewrite (L3 eq_refl)|rewrite andb_false_r]; reflexivity). cbn [orb].
    destruct (conn_has HapHeaders.s_upgrade hs); [reflexivity|]. cbn [negb andb]. destruct (_ || p_stopped p); cbn [negb orb andb]; [|reflexivity]. destruct (p_fake_ka p); [reflexivity|]. exact (eq_sym (app_nil_r (fmt (s_connection, s_close)))). }
  rewrite Cc. cbn [app].
  assert (Dt : wrest p true (set_ph s3 (HapEmit.after (is_nil (hr_data r)))) ds = Some (hr_data r)).
  { unfold ds. destruct (hr_data r) as [|c d] eqn:Ed; [reflexivity|]. cbn [is_nil HapEmit.after wrest]. change (w_ph (set_ph s3 PData)) with PData. cbv iota. unfold make_data.
    change (w_less (set_ph s3 PData)) with (w_less s2). change (w_curr (set_ph s3 PData)) with (w_curr s2). rewrite A5, L2, N.leb_refl. cbn [pre option_map]. rewrite app_nil_r. reflexivity. }
  rewrite Dt. cbn [pre option_map]. f_equal. unfold qw_bytes_sp, qser_sp, fwd_fields, fmt_reqline. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qpayload sl_ver11].
  change (flat_map ser_field_sp) with (flat_map fmt). fold hs. rewrite !flat_map_app. unfold crlf2, CRLF_b. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity.
Qed.

(** ** The request that this is (IV379) *)

(** What the client's request, or any other, has to give: [Good] says
    nothing of the method, the target or Host. *)
Record Sound (r : hrec) : Prop := mkSound {
  s_method : matchb method_r (hl_m (hr_line r)) = true;
  s_target : matchb request_target (hl_u (hr_line r)) = true;
  s_form : target_ok strict (hl_m (hr_line r)) (hl_u (hr_line r)) = true;
  s_hosts : host_ok 1 (map trimf (hr_hdrs r)) = true
}.

(** The values as a reader has them, without the blanks at their ends. *)
Definition fwd_request (p : phi) (r : hrec) : request :=
  mkRequest (hl_m (hr_line r)) (hl_u (hr_line r)) (1, 1) (map trimf (fwd_fields p r)) (hr_data r) [].

Lemma trimf_twice_ok f : xfield_ok f = true -> field_ok (trimf f) = true.
Proof.
  destruct f as [n v]. unfold xfield_ok, field_ok, trimf. cbn [fst snd]. intros H. apply andb_true_iff in H as [Hn Hv]. rewrite Hn, HFNegotiate.trim_twice.
  apply andb_true_iff. split; [|apply bytes_eqb_eq; reflexivity]. cbn [andb]. apply matchb_spec, flr_iff in Hv. apply matchb_spec, flr_iff. unfold all in *.
  rewrite Forall_forall in *. intros b Hb. exact (Hv b (trim_in b v Hb)).
Qed.

Lemma out1_ok f : xfield_ok f = true -> forallb xfield_ok (out1 f) = true.
Proof.
  destruct f as [n v]. intros H. unfold out1. cbn [fst snd]. destruct (bytes_eqb n s_transfer_encoding); [reflexivity|]. pose proof H as H'. unfold xfield_ok in H'. cbn [fst snd] in H'. apply andb_true_iff in H' as [Hn Hv].
  destruct (bytes_eqb n s_connection).
  - destruct (is_nil _); [reflexivity|]. cbn [forallb]. unfold xfield_ok. cbn [fst snd]. rewrite Hn. unfold conn_left, conn_parse. cbn [snd]. rewrite (flr_rw _ _ Hv). reflexivity.
  - destruct (bytes_eqb n s_te); [destruct (te_trailers v); [|reflexivity]|cbn [forallb]; rewrite H; reflexivity]. cbn [forallb]. unfold xfield_ok. cbn [fst snd]. rewrite Hn. reflexivity.
Qed.

Lemma fwd_lines_ok p r : Good r -> forallb xfield_ok (fwd_fields p r) = true.
Proof.
  intros [Gl _ _ _]. unfold fwd_fields. rewrite forallb_app. apply andb_true_iff. split; [|unfold own_conn; destruct (_ && _); reflexivity].
  pose proof (lower_ok _ (post_ok (hr_flags r) _ Gl)) as H. unfold d_hdrs_out. rewrite forallb_forall in *. intros f Hf. apply in_flat_map in Hf as (g & Hg & Hf).
  pose proof (out1_ok g (H g Hg)) as O. rewrite forallb_forall in O. exact (O f Hf).
Qed.

(** What [out1] does to the values of a name in lower case. *)
Lemma fv_out1 n hs : n <> s_transfer_encoding -> n <> s_connection -> n <> s_te -> Forall (fun f : field => lower (fst f) = fst f) hs ->
  field_values n (flat_map out1 hs) = field_values n hs.
Proof.
  intros N1 N2 N3 L. induction L as [|[k v] hs Lk L IH]; [reflexivity|]. cbn [fst] in Lk. cbn [flat_map]. rewrite fv_app, IH. change ((k, v) :: hs) with ([(k, v)] ++ hs). rewrite fv_app. f_equal.
  unfold out1. cbn [fst snd]. unfold field_values.
  destruct (bytes_eqb k s_transfer_encoding) eqn:E1; [apply bytes_eqb_eq in E1; subst k; cbn [filter fst]; rewrite Lk, (eqb_no _ _ (not_eq_sym N1)); reflexivity|].
  destruct (bytes_eqb k s_connection) eqn:E2; [apply bytes_eqb_eq in E2; subst k; destruct (is_nil _); cbn [filter fst]; rewrite ?Lk, ?(eqb_no _ _ (not_eq_sym N2)); reflexivity|].
  destruct (bytes_eqb k s_te) eqn:E3; [apply bytes_eqb_eq in E3; subst k; destruct (te_trailers v); cbn [filter fst]; rewrite ?Lk, ?(eqb_no _ _ (not_eq_sym N3)); reflexivity|]. reflexivity.
Qed.
Lemma fv_out1_te hs : Forall (fun f : field => lower (fst f) = fst f) hs -> field_values s_transfer_encoding (flat_map out1 hs) = [].
Proof.
  induction 1 as [|[k v] hs Lk L IH]; [reflexivity|]. cbn [fst] in Lk. cbn [flat_map]. rewrite fv_app, IH, app_nil_r. unfold out1. cbn [fst snd]. destruct (bytes_eqb k s_transfer_encoding) eqn:E1; [reflexivity|].
  destruct (bytes_eqb k s_connection); [destruct (is_nil _)|destruct (bytes_eqb k s_te); [destruct (te_trailers v)|]]; unfold field_values; cbn [filter fst]; rewrite ?Lk, ?E1; reflexivity.
Qed.

(** Every name but these four keeps its values. *)
Theorem fwd_values p r n : n <> s_transfer_encoding -> n <> s_connection -> n <> s_te -> n <> HapHeaders.s_upgrade -> field_values n (fwd_fields p r) = field_values n (hr_hdrs r).
Proof.
  intros N1 N2 N3 N4. unfold fwd_fields. rewrite fv_app, (fv_out1 _ (d_hdrs_out r) N1 N2 N3 (lower_all _)), (d_keeps _ _ N2 N4).
  unfold own_conn. destruct (_ && _); [|apply app_nil_r]. unfold field_values at 2. cbn [filter fst]. change (lower s_connection) with s_connection. rewrite (eqb_no _ _ (not_eq_sym N2)). apply app_nil_r.
Qed.

Lemma fwd_te p r : field_values s_transfer_encoding (fwd_fields p r) = [].
Proof. unfold fwd_fields. rewrite fv_app, (fv_out1_te (d_hdrs_out r) (lower_all _)). unfold own_conn. destruct (_ && _); reflexivity. Qed.

Lemma fv_trimf n l : field_values n (map trimf l) = map trim (field_values n l).
Proof. unfold field_values. induction l as [|f l IH]; [reflexivity|]. cbn [map filter trimf fst]. destruct (bytes_eqb (lower (fst f)) n); cbn [map snd]; [f_equal|]; exact IH. Qed.

Lemma cl_trim w : matches content_length w -> trim w = w.
Proof.
  intros H. apply DowngradeUnchecked.trim_nows. assert (A : alpha_ok Facts.not_sp_htab content_length = true) by reflexivity. exact (alpha_ok_sound _ _ _ A H).
Qed.

(** The length that is written is the length of the body that is written
    (IV373). *)
Theorem fwd_length p r : Good r -> body_whole_b r = true -> cl_ok (map trimf (fwd_fields p r)) (hr_data r) = true.
Proof.
  intros [_ _ Gc _] B. unfold cl_ok. rewrite fv_trimf, fwd_values by discriminate. unfold body_whole_b in B. destruct (hflag F_CLEN (hr_flags r)).
  - destruct Gc as (w & -> & E). destruct (cl_parse_w _ _ _ E) as [M V]. cbn [map]. rewrite (cl_trim _ M). apply matchb_spec in M. rewrite M, V. apply N.eqb_eq in B. rewrite B, Nat2N.id, Nat.eqb_refl. reflexivity.
  - rewrite Gc. exact B.
Qed.

Lemma fwd_host p r : Sound r -> host_ok 1 (map trimf (fwd_fields p r)) = true.
Proof. intros [_ _ _ H]. unfold host_ok in *. rewrite fv_trimf, fwd_values, <- fv_trimf by discriminate. exact H. Qed.

Theorem w_request p r h : Good r -> Sound r -> D r = DFwd h ->
  ser_ok (fwd_request p r) = true /\
  exists o, W p h = Some o /\ o = qw_bytes_sp (mkQw hex (hl_m (hr_line r)) (hl_u (hr_line r)) (fwd_fields p r) QLen (hr_data r)) /\
    forall y, Req strict (o ++ y) (fwd_request p r) y (negb (persistent 1 (req_fields (fwd_request p r)))).
Proof.
  intros G S HD. destruct (d_message _ _ HD) as (Dom & _). unfold in_dom in Dom. rewrite !andb_true_iff in Dom. destruct Dom as [[[[_ _] Nc] _] Bw].
  pose proof (fwd_lines_ok p r G) as Lk. pose proof (fwd_length p r G Bw) as Ln. pose proof (fwd_host p r S) as Ho. destruct S as [Sm St Sf _].
  assert (Con : bytes_eqb (hl_m (hr_line r)) s_CONNECT = false) by (destruct (bytes_eqb _ s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; rewrite E in Nc; discriminate Nc|reflexivity]).
  assert (Te : field_values s_transfer_encoding (map trimf (fwd_fields p r)) = []) by (rewrite fv_trimf, fwd_te; reflexivity).
  split.
  - unfold ser_ok, fwd_request. cbn [req_method req_target req_version req_fields req_body req_trailers fst snd]. rewrite Sm, St, Sf, Ho, Te, Ln, Con.
    assert (F : forallb field_ok (map trimf (fwd_fields p r)) = true) by (rewrite forallb_forall in *; intros f Hf; apply in_map_iff in Hf as (g & <- & Hg); exact (trimf_twice_ok g (Lk g Hg))). rewrite F. reflexivity.
  - eexists. split; [exact (w_bytes p r h G HD)|]. split; [reflexivity|]. intros y. rewrite qw_bytes_sp_values.
    assert (Es : map trimf (sp_values (fwd_fields p r)) = map trimf (fwd_fields p r)) by (unfold sp_values; rewrite map_map; reflexivity).
    pose proof (xw_roundtrip (mkQw hex (hl_m (hr_line r)) (hl_u (hr_line r)) (sp_values (fwd_fields p r)) QLen (hr_data r)) y) as R. unfold xw_ok, xw_req, xser_ok in R. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qtr] in R. rewrite Es in R.
    apply R. split; [exact hex_hx_ok|]. rewrite Sm, St, Sf, Ho, Con. split; [|split; assumption].
    assert (F : forallb xfield_ok (sp_values (fwd_fields p r)) = true).
    { rewrite forallb_forall in *. intros f Hf. unfold sp_values in Hf. apply in_map_iff in Hf as (g & <- & Hg). specialize (Lk g Hg). unfold xfield_ok in *. cbn [fst snd]. apply andb_true_iff in Lk as [H1 H2]. apply andb_true_iff. split; [exact H1|].
      apply matchb_spec, DowngradeAgree.flr_sp, matchb_spec. exact H2. }
    rewrite F. reflexivity.
Qed.

Lemma ltrim_length u : length (ltrim u) <= length u.
Proof. induction u as [|b u IH]; cbn; [lia|]. destruct (is_sp_htab b); cbn; lia. Qed.
Lemma trim_length u : length (trim u) <= length u.
Proof. unfold trim, rtrim. rewrite length_rev. pose proof (ltrim_length (rev (ltrim u))). pose proof (ltrim_length u). rewrite length_rev in *. lia. Qed.

(** [H1Ser.ser] writes "name:value" and so never writes these octets: with
    a field there, and Host is always one, a request that [ser] writes so
    does not exist.  This is a limit of [ser], not a fault of the output. *)
Theorem w_not_ser p r h o : Good r -> Sound r -> D r = DFwd h -> W p h = Some o -> forall q, ser_ok q = true -> ser q <> o.
Proof.
  intros G S HD HW q Q E. destruct (w_request p r h G S HD) as (Ok & o' & HW' & Eo & Rd). rewrite HW in HW'. injection HW' as <-.
  pose proof (ser_roundtrip q [] Q) as R1. specialize (Rd []). rewrite <- E in Rd. destruct (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ R1 Rd) as [(Em & Et & _ & Ef & _) _]. unfold fwd_request in Em, Et, Ef. cbn [req_method req_target req_fields] in Em, Et, Ef.
  destruct (fwd_fields p r) as [|[n v] fs] eqn:Fs.
  { unfold ser_ok, fwd_request in Ok. rewrite Fs in Ok. cbn [req_fields map] in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[[[_ H] _] _] _] _]. discriminate H. }
  cbn [map] in Ef. inversion Ef as [|[n1 v1] ? ? ? [En _] _ Eq]; subst. cbn [fst trimf] in En. subst n1.
  assert (Fk : field_ok (n, v1) = true) by (assert (H : forallb field_ok (req_fields q) = true) by (unfold ser_ok in Q; rewrite !andb_true_iff in Q; tauto); rewrite <- Eq in H; cbn [forallb] in H; apply andb_true_iff in H as [H _]; exact H).
  unfold field_ok in Fk. rewrite !andb_true_iff in Fk. destruct Fk as [_ Tv]. apply bytes_eqb_eq in Tv. cbn [snd] in Tv.
  rename Eo into E.
  unfold ser, qw_bytes_sp, qser_sp in E. rewrite <- Eq, Em, Et in E. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body flat_map] in E. unfold ser_field at 1, ser_field_sp at 1 in E. cbn [fst snd] in E.
  apply app_inv_head in E. injection E as E. apply app_inv_head in E. injection E as E. rewrite <- !app_assoc in E. apply app_inv_head in E. cbn [app] in E. injection E as E.
  destruct v1 as [|c v1]; [discriminate E|]. injection E as -> _. pose proof (trim_length v1) as L. assert (T : trim (SP :: v1) = trim v1) by reflexivity. rewrite T in Tv. rewrite Tv in L. cbn [length] in L. lia.
Qed.
