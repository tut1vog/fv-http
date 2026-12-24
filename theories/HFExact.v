(** * HF-II-B, exact reading (HF57, HF-F37)

    The readers of HTTP/1.1 give back a message up to runs of spaces
    ([SpRun.req_sim]) for one reason only: a folded line (obs-fold,
    RFC 9112 §5.2) may be replaced by any number of spaces.  What a sender
    of HF writes has no folded line, so its fields are read octet for
    octet, by every profile: [read_exact], [resp_exact], [sees_exact].
    The spaces inside a quoted string are data, and they arrive. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Sound Prefix SpRun Main Exec Response H1Ser RSer Proxy Conditional Range Cache Origin Server ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFResource HFTurn HFProxy HFReceive HFRelay.
Import ListNotations.

Lemma name_no_colon n : matches field_name n -> ~ In COLON n.
Proof. apply no_char. vm_compute. reflexivity. Qed.
Lemma name_no_blank n b : matches field_name n -> In b n -> is_sp_htab b = false.
Proof.
  intros M I. pose proof (alpha_ok_sound (fun b => negb (is_sp_htab b)) field_name n ltac:(vm_compute; reflexivity) M) as F.
  rewrite Forall_forall in F. apply negb_true_iff. exact (F b I).
Qed.
Lemma name_nonempty n : matches field_name n -> n <> [].
Proof. intros M ->. apply matchb_spec in M. discriminate M. Qed.

(** The strict reader folds nothing; whatever else reads the same octets
    finds the same fields. *)
Theorem fields_exact pos cur first x fs x' : Fields strict pos cur first x fs x' ->
  forall p fs' x'', Fields p pos cur first x fs' x'' -> fs' = fs /\ x'' = x'.
Proof.
  intros H p. pose proof (profile_le_strict p) as Hle.
  induction H as [cur first x x' o E Hf|cur first x x1 n r o fs x' E Hn Hf F IH|cur first x x1 n w r o fs x' Hwc|x x1 b c fs x' Hc|first x x1 n r b c k fs x' Hu];
    [| |destruct pos; discriminate Hwc|discriminate Hc|destruct pos; discriminate Hu].
  - intros fs' x'' K. pose proof (pline_mono _ _ Hle _ _ _ _ E) as E'. rewrite qview_nil in E'. pose proof (flush_mono _ _ Hle _ _ _ Hf) as Hf'.
    inversion K as [? ? ? ? ? E2 F2|? ? ? ? n2 r2 ? ? ? E2|? ? ? ? n2 w2 r2 ? ? ? _ E2|? ? ? ? ? ? _ E2|? ? ? ? ? ? ? ? ? ? _ E2]; subst; rewrite E' in E2;
      try discriminate E2; try (injection E2 as X _; destruct n2; [try destruct w2|]; discriminate X).
    injection E2 as <-. rewrite Hf' in F2. injection F2 as <-. split; reflexivity.
  - assert (CR' : crfree (n ++ COLON :: r)).
    { apply crfree_app. split; [exact (crfree_of _ _ crf_field_name Hn)|]. constructor; [reflexivity|]. exact (proj2 (Fields_mono_cr _ _ Hle _ _ _ _ _ _ F) n r eq_refl). }
    intros fs' x'' K. pose proof (pline_mono _ _ Hle _ _ _ _ E) as E'. rewrite (qview_crfree _ _ _ _ CR') in E'. pose proof (flush_mono _ _ Hle _ _ _ Hf) as Hf'.
    assert (HD : forall b c, n ++ COLON :: r = b :: c -> is_sp_htab b = false).
    { intros b c X. destruct n as [|b0 n]; [destruct (name_nonempty [] Hn eq_refl)|]. injection X as <- _. apply (name_no_blank _ _ Hn). left. reflexivity. }
    inversion K as [? ? ? ? ? E2 F2|? ? ? ? n2 r2 ? ? ? E2 N2 F2 K2|? ? ? ? n2 w2 r2 ? ? ? _ E2 N2 W2 B2 F2 K2|? ? b2 c2 ? ? _ E2 B2|? ? ? ? ? b2 c2 ? ? ? _ E2 B2]; subst; rewrite E' in E2.
    + injection E2 as X _. destruct n; discriminate X.
    + injection E2 as X <-. apply (f_equal (split_first COLON)) in X. rewrite !split_first_app in X by (apply name_no_colon; assumption). injection X as <- <-.
      rewrite Hf' in F2. injection F2 as <-. destruct (IH _ _ K2) as [-> ->]. split; reflexivity.
    + exfalso. injection E2 as X _. apply (f_equal (split_first COLON)) in X. rewrite forallb_forall in B2.
      rewrite app_assoc, !split_first_app in X.
      * injection X as X _. destruct w2 as [|b w2]; [congruence|]. pose proof (B2 b (or_introl eq_refl)) as B. rewrite (name_no_blank n b Hn) in B; [discriminate B|]. rewrite X. apply in_app_iff. right. left. reflexivity.
      * intros I. apply in_app_iff in I as [I|I]; [exact (name_no_colon _ N2 I)|discriminate (B2 _ I)].
      * apply name_no_colon. exact Hn.
    + injection E2 as X _. rewrite (HD _ _ X) in B2. discriminate B2.
    + injection E2 as X _. rewrite (HD _ _ X) in B2. discriminate B2.
Qed.

Lemma head_exact p x rl fs x' rl' fs' x'' : Head strict x rl fs x' -> Head p x rl' fs' x'' -> fs' = fs.
Proof.
  intros H K. inversion H as [? ? ? ? ? B|? c x1 ? ? ? E R F]; subst; [discriminate B|]. pose proof (pline_mono _ _ (profile_le_strict p) _ _ _ _ E) as E'.
  assert (NE : qview strict p PStart c <> []).
  { unfold qview. assert (c <> []) by (inversion R as [m t v|]; subst; [destruct m|discriminate]; discriminate). destruct (_ && _); [|assumption]. destruct c; [congruence|discriminate]. }
  inversion K as [? ? ? ? ? _ E2|? c2 ? ? ? ? E2 _ F2]; subst; rewrite E' in E2; [injection E2 as X _; congruence|]. injection E2 as _ <-. exact (proj1 (fields_exact _ _ _ _ _ _ F _ _ _ F2)).
Qed.
Lemma sim_nil fs : fs_sim [] fs -> fs = [].
Proof. intros H. inversion H. reflexivity. Qed.

(** What a client writes is read as it was, whatever the profile. *)
Theorem read_exact p q q' : ser_ok q = true -> Reads p q q' -> q' = q.
Proof.
  intros O R. destruct (R []) as (c & A). apply spec_accept in A. pose proof (ser_roundtrip q [] O) as B.
  destruct (ser_all_profiles p q [] O) as (q2 & c2 & E & (M & T & V & _ & BD & TR)). destruct (R []) as (c3 & A'). rewrite E in A'. injection A' as -> _ .
  assert (F : req_fields q' = req_fields q) by (inversion A; inversion B; subst; cbn [req_fields]; eapply head_exact; eassumption).
  assert (N : req_trailers q = []). { unfold ser_ok in O. rewrite !andb_true_iff in O. destruct O as [[[_ X] _] _]. apply is_nil_list_true in X. exact X. }
  rewrite N in TR. apply sim_nil in TR. destruct q, q'. cbn in *. congruence.
Qed.
Corollary reads_self p q : ser_ok q = true -> Reads p q q.
Proof.
  intros O y. destruct (ser_all_profiles p q y O) as (q2 & c & E & S). exists c. rewrite E. f_equal. apply (read_exact p); [exact O|].
  intros z. destruct (ser_all_profiles p q [] O) as (q3 & c3 & E3 & _). rewrite app_nil_r in E3. exists c3. pose proof (spec_prefix_accept p (ser q) y q3 [] c3 E3) as X. rewrite E in X. injection X as -> _. exact (spec_prefix_accept p (ser q) z q3 [] c3 E3).
Qed.

(** And so is what a server writes. *)
Theorem resp_exact rp eof m r y r' y' c : rser_ok m r = true -> Resp rp eof m (rser r ++ y) r' y' c -> r' = r /\ y' = y.
Proof.
  intros O A. pose proof (rser_roundtrip m r eof y O) as B. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ B A) as [(V & S & RS & _ & BD & TR) <-]. split; [|reflexivity].
  assert (F : rsp_fields r' = rsp_fields r).
  { inversion A as [? ? ? ? ? ? ? ? ? ? ? ? HA]; inversion B as [? ? ? ? ? ? ? ? ? ? ? ? HB]; subst; cbn [rsp_fields].
    inversion HA as [? ? ? ? ? ? ? ? EA _ FA]; inversion HB as [? ? ? ? ? ? ? ? EB _ FB]; subst. pose proof (pline_mono _ _ (profile_le_strict (rp_base rp)) _ _ _ _ EB) as E'.
    rewrite E' in EA. injection EA as _ <-. exact (proj1 (fields_exact _ _ _ _ _ _ FB _ _ _ FA)). }
  assert (N : rsp_trailers r = []). { unfold rser_ok in O. rewrite !andb_true_iff in O. destruct O as [[_ X] _]. apply is_nil_list_true in X. exact X. }
  rewrite N in TR. apply sim_nil in TR. destruct r, r'. cbn in *. congruence.
Qed.
Lemma exchange_exact rp eof up m ws : forallb (rser_ok m) ws = true -> forall y seen y' c, Response.Exchange rp eof up m (concat (map rser ws) ++ y) seen y' c -> length seen = length ws -> seen = ws.
Proof.
  induction ws as [|w ws IH]; intros O y seen y' c X L; [destruct seen; [reflexivity|discriminate L]|]. cbn [forallb] in O. apply andb_true_iff in O as [O1 O2]. cbn [map concat] in X. rewrite <- app_assoc in X.
  inversion X as [? r ? ? R I|? r x1 ? rs ? ? R I X2]; subst; destruct (resp_exact _ _ _ _ _ _ _ _ O1 R) as [-> E]; [destruct ws; [reflexivity|discriminate L]|]. subst x1. f_equal. apply (IH O2 _ _ _ _ X2). cbn in L. lia.
Qed.
Theorem sees_exact rp q q' ws seen : req_sim q q' -> server_ok q' ws = true -> Sees rp q ws seen -> seen = ws.
Proof.
  intros S K V. destruct (server_seen rp q q' ws S K) as (s0 & V0 & F0). pose proof (sees_unique _ _ _ _ _ _ V0 V) as F. destruct (V true []) as (k & X).
  apply (exchange_exact rp true (offers_upgrade q) (req_method q)) with (y := []) (y' := []) (c := k); [|exact X|rewrite <- (Forall2_length F), <- (Forall2_length F0); reflexivity].
  unfold server_ok in K. rewrite !andb_true_iff in K. destruct K as [[_ Hall] _]. destruct S as (M & _). rewrite M. apply forallb_forall. intros r I. apply one_ok_rser. exact (proj1 (forallb_forall _ _) Hall r I).
Qed.

(** The two spaces inside the quotes are still two. *)
Definition quoted_q : request := mkRequest [x47; x45; x54] [x2f] (1, 1) [([x48; x6f; x73; x74], [x61]); ([x45; x78], [x22; x61; x20; x20; x62; x22])] [] [].
Lemma quoted_ok : ser_ok quoted_q = true.
Proof. vm_compute. reflexivity. Qed.
Example spaces_arrive p q' : Reads p quoted_q q' -> field_values [x65; x78] (req_fields q') = [[x22; x61; x20; x20; x62; x22]].
Proof. intros R. rewrite (read_exact p _ _ quoted_ok R). vm_compute. reflexivity. Qed.

(** ** The trips of HF

    [direct_sees] and [relay_sees] compare fields up to runs of spaces.
    They hold octet for octet: on each hop the messages read are the ones
    written, so whatever differs is what the proxy did ([FwdReq],
    [FwdAll]). *)
Section Trips.
Context {St : Type} (A : app St) (L : local).
Theorem direct_exact lv c p rp s q q' ls s' r seen : DirectVia A L lv c p rp s q q' ls s' r seen ->
  q' = q /\ exists w, Writes r w /\ seen = ls ++ [w].
Proof.
  intros [w C R S _ W K V]. split; [exact (read_exact p q q' (client_ok_ser _ (proj1 C)) R)|]. exists w. split; [exact W|exact (sees_exact _ _ _ _ _ S K V)].
Qed.
Corollary direct_fields lv c p rp s q s' r seen : Direct A L lv c p rp s q s' r seen -> exists f, final_of seen = Some f /\
  forall n, n <> s_content_length -> n <> Cache.s_date -> field_values n (rsp_fields f) = values n r.
Proof. intros (q' & ls & D). destruct (direct_exact _ _ _ _ _ _ _ _ _ _ _ D) as (_ & w & (_ & _ & _ & W & _) & ->). exists w. split; [apply last_app|exact W]. Qed.
Theorem relay_exact lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen : RelayVia A L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen ->
  q1 = q /\ FwdReq lv px q q2 /\ q3 = q2 /\ exists w, Writes r w /\ FwdAll lv px (snd (req_version q)) (proxy_asked q q2) (req_method q) (ls ++ [w]) seen.
Proof.
  intros [w ws2 ws3 C _ R1 S1 F O2 R2 S2 _ W K V2 FA K3 V3]. pose proof (read_exact p1 q q1 (client_ok_ser _ (proj1 C)) R1) as ->. pose proof (read_exact p2 q2 q3 O2 R2) as ->.
  rewrite (sees_exact _ _ _ _ _ S2 K V2) in FA. rewrite (sees_exact _ _ _ _ _ S1 K3 V3). split; [reflexivity|]. split; [exact F|]. split; [reflexivity|]. exists w. split; [exact W|exact FA].
Qed.
End Trips.
