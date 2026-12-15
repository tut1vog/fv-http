(** * Dead partial lines (validation V6, continued)

    The executable layer rejects with 400 as soon as the partial line it
    is waiting on is dead ([Spec.start_dead], [Spec.name_dead],
    [Spec.chunk_line_dead]) or a chunk's data is followed by something
    other than CR.  This file has the two facts that make that sound:

    - *consistency* ([head_loop_dead_app], [fields_loop_dead_app],
      [chunk_loop_dead_app]): whatever completes a dead partial line, the
      parser rejects it with the same 400 when the line ends, so the
      verdict does not depend on how the input was split
      ([Prefix.spec_prefix_reject] still holds);
    - *liveness* ([exec_wait_not_dead]): when the parser waits, the input
      is neither [HeadDead] nor [BodyDead], and it never runs out of
      fuel ([exec_fuel_no_oof]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Viable Grammar Spec SpRun Exec Mono Sound Complete Wait.
Import ListNotations.

(** ** Line contents *)

Definition sb (bcr : bool) (u : bytes) : bytes := if bcr then map (sub_byte CR SP) u else u.

Lemma strip_cr_some raw c : strip_cr raw = Some c -> raw = c ++ [CR].
Proof.
  unfold strip_cr. destruct (rev raw) as [|b r] eqn:E; [discriminate|].
  destruct (byte_eqb b CR) eqn:B; [|discriminate]. intros H. injection H as <-.
  apply byte_eqb_eq in B. subst b. rewrite <- (rev_involutive raw), E. reflexivity.
Qed.

Lemma line_more_split blf bcr x : line blf bcr x = LMore -> split_lf x = None.
Proof.
  unfold line, next_line. destruct (split_lf x) as [[raw z]|]; [|reflexivity].
  destruct (strip_cr raw); [discriminate|]. destruct blf; discriminate.
Qed.

Lemma line_of_split blf bcr x : split_lf x = None -> line blf bcr x = LMore.
Proof. intros H. unfold line, next_line. rewrite H. reflexivity. Qed.

(** A line that completes a partial line [x] (no LF yet) starts with [x],
    less a final CR that turned out to end the line, with bare CRs
    replaced where permitted. *)
Lemma line_app_more blf bcr x y c x1 :
  split_lf x = None -> line blf bcr (x ++ y) = LOk c x1 ->
  exists x' w, (x' = x \/ x = x' ++ [CR]) /\ c = sb bcr (x' ++ w).
Proof.
  intros Hx. unfold line, next_line.
  destruct (split_lf (x ++ y)) as [[raw z]|] eqn:E; [|discriminate].
  destruct (split_lf_none_app _ _ _ _ Hx E) as [r2 [-> _]].
  destruct (strip_cr (x ++ r2)) as [c0|] eqn:S.
  - apply strip_cr_some in S. intros H. injection H as <- _.
    destruct r2 as [|b r2'] using rev_ind.
    + rewrite app_nil_r in S. exists c0, []. split; [right; exact S|].
      rewrite app_nil_r. reflexivity.
    + rewrite app_assoc in S. apply app_inj_tail in S as [S _].
      exists x, r2'. split; [left; reflexivity|]. rewrite S. reflexivity.
  - destruct blf; [|discriminate]. intros H. injection H as <- _.
    exists x, r2. split; [left; reflexivity|reflexivity].
Qed.

Lemma byte_eqb_refl b : byte_eqb b b = true.
Proof. apply byte_eqb_eq. reflexivity. Qed.

Lemma byte_eqb_neq a b : byte_eqb a b = false -> a <> b.
Proof. intros H E. subst. rewrite byte_eqb_refl in H. discriminate. Qed.

Lemma res_map_more' {A B} (f : A -> B) r : res_map f r = More -> r = More.
Proof. destruct r; simpl; congruence. Qed.

Lemma skipn_nth_cons_d {A} n (l : list A) d : n < length l -> skipn n l = nth n l d :: skipn (S n) l.
Proof.
  revert l; induction n as [|n IH]; intros [|a l] H; cbn in H |- *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

(** ** What a completion of a partial line looks like after [norm] *)

Lemma strip_cr_snoc u b : strip_cr (u ++ [b]) = if byte_eqb b CR then Some u else None.
Proof. unfold strip_cr. rewrite rev_app_distr. cbn. rewrite rev_involutive. reflexivity. Qed.

Lemma strip1_prefix u : exists z, u = strip1 u ++ z.
Proof.
  destruct u as [|b u'] using rev_ind; [exists []; reflexivity|]. unfold strip1. rewrite strip_cr_snoc.
  destruct (byte_eqb b CR); [exists [b]|exists []; rewrite app_nil_r]; reflexivity.
Qed.

Lemma strip1_app x y : exists z, strip1 (x ++ y) = strip1 x ++ z.
Proof.
  destruct (strip1_prefix x) as [z0 Hz0].
  destruct y as [|b y'] using rev_ind.
  - exists []. rewrite !app_nil_r. reflexivity.
  - unfold strip1 at 1. rewrite app_assoc, strip_cr_snoc.
    destruct (byte_eqb b CR); [exists (z0 ++ y')|exists (z0 ++ y' ++ [b])];
      rewrite Hz0 at 1; rewrite <- !app_assoc; reflexivity.
Qed.

Lemma norm_app x y : exists z, norm (x ++ y) = norm x ++ z.
Proof.
  unfold norm. destruct (strip1_app x y) as [z ->]. exists (map (sub_byte CR SP) z). apply map_app.
Qed.

Lemma sub_idem b : sub_byte CR SP (sub_byte CR SP b) = sub_byte CR SP b.
Proof. unfold sub_byte at 2 3. destruct (byte_eqb b CR) eqn:E; [reflexivity|]. unfold sub_byte. rewrite E. reflexivity. Qed.

Lemma map_sub_sb bcr u : map (sub_byte CR SP) (sb bcr u) = map (sub_byte CR SP) u.
Proof.
  destruct bcr; [|reflexivity]. unfold sb. rewrite map_map. apply map_ext. exact sub_idem.
Qed.

(** The completed line, with bare CRs read as SP, extends [norm x]. *)
Lemma norm_content x x' w bcr :
  (x' = x \/ x = x' ++ [CR]) -> exists z, map (sub_byte CR SP) (sb bcr (x' ++ w)) = norm x ++ z.
Proof.
  rewrite map_sub_sb. unfold norm. intros [ -> | -> ].
  - destruct (strip1_prefix x) as [z0 Hz0]. exists (map (sub_byte CR SP) (z0 ++ w)).
    rewrite <- map_app, app_assoc, <- Hz0. reflexivity.
  - unfold strip1. rewrite strip_cr_snoc, byte_eqb_refl. exists (map (sub_byte CR SP) w). apply map_app.
Qed.

(** A word of [r] whose normal form extends [u] makes [u] viable. *)
Lemma dead_viable r u v z :
  cr_sp_ok r = true -> matches r v -> map (sub_byte CR SP) v = u ++ z -> viable r u = true.
Proof.
  intros Hc Hm E. apply (viable_complete _ _ z). rewrite <- E. exact (cr_sp_map _ _ Hc Hm).
Qed.

(** ** The request-line *)

Lemma cr_sp_rl : cr_sp_ok rl_rule = true. Proof. vm_compute. reflexivity. Qed.

Lemma seq_m a b u v w : matches a u -> matches b v -> w = u ++ v -> matches (RSeq a b) w.
Proof. intros Hu Hv ->. constructor; assumption. Qed.

Lemma ws1_sp : matches (RPlus lenient_ws) [SP]. Proof. apply matchb_spec. reflexivity. Qed.

Lemma ReqLine_rule p c rl : ReqLine p c rl -> matches rl_rule c.
Proof.
  destruct 1 as [m t v Hm Ht Hv|w0 m w1 t w2 v w3 _ H0 H1 H2 H3 Hm Ht Hv]; unfold rl_rule.
  - apply (seq_m _ _ [] (m ++ SP :: t ++ SP :: v)); [constructor| |reflexivity].
    apply (seq_m _ _ m (SP :: t ++ SP :: v)); [exact Hm| |reflexivity].
    apply (seq_m _ _ [SP] (t ++ SP :: v)); [exact ws1_sp| |reflexivity].
    apply (seq_m _ _ t (SP :: v)); [exact Ht| |reflexivity].
    apply (seq_m _ _ [SP] v); [exact ws1_sp| |reflexivity].
    apply (seq_m _ _ v []); [exact Hv|constructor|rewrite app_nil_r; reflexivity].
  - repeat (apply MSeq; [assumption|]). assumption.
Qed.

Lemma start_dead_content p x x' w bcr rl :
  start_dead x = true -> (x' = x \/ x = x' ++ [CR]) -> ReqLine p (sb bcr (x' ++ w)) rl -> False.
Proof.
  intros D Hx R. destruct (norm_content x x' w bcr Hx) as [z Ez].
  pose proof (dead_viable _ _ _ _ cr_sp_rl (ReqLine_rule _ _ _ R) Ez) as V.
  unfold start_dead in D. rewrite V in D. discriminate.
Qed.

Lemma viable_rl_nil : viable rl_rule [] = true. Proof. vm_compute. reflexivity. Qed.

Lemma start_dead_nonempty x x' w bcr :
  start_dead x = true -> (x' = x \/ x = x' ++ [CR]) -> sb bcr (x' ++ w) <> [].
Proof.
  intros D Hx E. destruct (norm_content x x' w bcr Hx) as [z Ez]. rewrite E in Ez.
  unfold start_dead in D. destruct (norm x); [|discriminate]. rewrite viable_rl_nil in D. discriminate.
Qed.

Lemma start_dead_app u w : start_dead u = true -> start_dead (u ++ w) = true.
Proof.
  unfold start_dead. destruct (norm_app u w) as [z ->]. intros H. apply negb_true_iff in H.
  apply negb_true_iff, not_true_iff_false. intros V. apply viable_prefix in V. congruence.
Qed.

(** ** Field names *)

Lemma cr_sp_name : cr_sp_ok name_rule = true. Proof. vm_compute. reflexivity. Qed.

Lemma split_first_nosep sep u l r : split_first sep u = Some (l, r) -> ~ In sep l.
Proof.
  revert l r; induction u as [|b u IH]; intros l r H; cbn in H; [discriminate|].
  destruct (byte_eqb b sep) eqn:E.
  - injection H as <- _. intros [].
  - destruct (split_first sep u) as [[l' r']|] eqn:E2; [|discriminate]. injection H as <- _.
    intros [Hb|Hb]; [subst; rewrite byte_eqb_refl in E; discriminate|exact (IH _ _ eq_refl Hb)].
Qed.

Lemma upto_colon_prefix u : forall z n r, ~ In COLON n -> u ++ z = n ++ COLON :: r ->
  exists z', n ++ [COLON] = upto_colon u ++ z'.
Proof.
  induction u as [|b u IH]; intros z n r Hn E; [exists (n ++ [COLON]); reflexivity|].
  destruct n as [|b' n]; cbn in E |- *; injection E as -> E.
  - rewrite byte_eqb_refl. exists []. reflexivity.
  - assert (Hb : byte_eqb b' COLON = false).
    { apply not_true_iff_false. intros Hb. apply byte_eqb_eq in Hb. apply Hn. left. exact Hb. }
    rewrite Hb. destruct (IH z n r (fun Hi => Hn (or_intror Hi)) E) as [z' Ez'].
    exists z'. cbn. rewrite Ez'. reflexivity.
Qed.

Lemma upto_colon_app u z : exists z', upto_colon (u ++ z) = upto_colon u ++ z'.
Proof.
  induction u as [|b u IH]; [exists (upto_colon z); reflexivity|]. cbn.
  destruct (byte_eqb b COLON); [exists []; reflexivity|]. destruct IH as [z' ->]. exists z'. reflexivity.
Qed.

Lemma sub_not_colon n : ~ In COLON n -> ~ In COLON (map (sub_byte CR SP) n).
Proof.
  intros Hn Hi. apply in_map_iff in Hi as [b [Hb Hi]]. unfold sub_byte in Hb.
  destruct (byte_eqb b CR); [discriminate|]. subst b. exact (Hn Hi).
Qed.

Lemma ows_of' w : Forall (fun b => is_sp_htab b = true) w -> matches OWS w.
Proof.
  intros Hw. apply charclass_star_of. eapply Forall_impl; [|exact Hw]. intros b Hb.
  unfold is_sp_htab in Hb. apply orb_true_iff in Hb as [Hb|Hb]; apply byte_eqb_eq in Hb; subst; reflexivity.
Qed.

Lemma name_rule_of n : matchb field_name n = true \/ ws_name_ok n = true -> matches name_rule (n ++ [COLON]).
Proof.
  unfold name_rule. intros [H|H].
  - apply matchb_spec in H. apply (seq_m _ _ n ([] ++ [COLON])); [exact H| |reflexivity].
    constructor; [constructor|constructor; lia].
  - unfold ws_name_ok in H. rewrite !andb_true_iff in H. destruct H as [[[Hm _] Hf] He].
    apply bytes_eqb_eq in He. rewrite <- He, <- app_assoc. apply matchb_spec in Hm.
    constructor; [exact Hm|]. constructor; [|constructor; lia].
    apply ows_of', Forall_forall. intros b Hb. rewrite forallb_forall in Hf. exact (Hf b Hb).
Qed.

(** A dead field line fails the field-line checks of [fields_loop]. *)
Lemma name_dead_fails x x' w bcr : name_dead x = true -> (x' = x \/ x = x' ++ [CR]) ->
  exists b c', sb bcr (x' ++ w) = b :: c' /\ is_sp_htab b = false /\
    match split_first COLON (b :: c') with
    | Some (n, r) => matchb field_name n = false /\ ws_name_ok n = false
    | None => True
    end.
Proof.
  intros D Hx. destruct (norm_content x x' w bcr Hx) as [z Ez].
  destruct x as [|b0 xt]; [discriminate|]. unfold name_dead in D.
  rewrite !andb_true_iff in D. destruct D as [[Hs Hc] Hv].
  apply negb_true_iff in Hs, Hc, Hv. pose proof (byte_eqb_neq _ _ Hc) as Hc'.
  destruct x' as [|b0' xt'].
  - exfalso. destruct Hx as [Hx|Hx]; [discriminate|]. injection Hx as Hx _. exact (Hc' Hx).
  - assert (b0' = b0) by (destruct Hx as [Hx|Hx]; injection Hx; auto). subst b0'.
    remember (sb bcr ((b0 :: xt') ++ w)) as v eqn:Ev.
    assert (Hv0 : exists c', v = b0 :: c').
    { subst v. unfold sb. destruct bcr; cbn [map app]; [rewrite (sub_byte_id b0 Hc')|]; eauto. }
    destruct Hv0 as [c' ->]. exists b0, c'. split; [reflexivity|]. split; [exact Hs|].
    destruct (split_first COLON (b0 :: c')) as [[n r]|] eqn:E; [|exact I].
    assert (K : matches name_rule (n ++ [COLON]) -> False).
    { intros Hm. pose proof (split_first_nosep _ _ _ _ E) as Hn. apply split_first_spec in E.
      rewrite E, map_app in Ez. cbn [map] in Ez.
      replace (sub_byte CR SP COLON) with COLON in Ez by reflexivity.
      destruct (upto_colon_prefix _ _ _ _ (sub_not_colon _ Hn) (eq_sym Ez)) as [z' Ez'].
      apply (cr_sp_map _ _ cr_sp_name) in Hm. rewrite map_app in Hm. cbn [map] in Hm.
      replace (sub_byte CR SP COLON) with COLON in Hm by reflexivity. rewrite Ez' in Hm.
      apply viable_complete in Hm. congruence. }
    split; apply not_true_iff_false; intros H; apply K, name_rule_of; auto.
Qed.

Lemma name_dead_app u w : name_dead u = true -> name_dead (u ++ w) = true.
Proof.
  destruct u as [|b u]; [discriminate|]. unfold name_dead. cbn [app].
  rewrite !andb_true_iff. intros [[H1 H2] H3]. split; [split; assumption|].
  apply negb_true_iff in H3. apply negb_true_iff, not_true_iff_false. intros V.
  change (b :: u ++ w) with ((b :: u) ++ w) in V. destruct (norm_app (b :: u) w) as [z Ez].
  rewrite Ez in V. destruct (upto_colon_app (norm (b :: u)) z) as [z' Ez'].
  rewrite Ez' in V. apply viable_prefix in V. congruence.
Qed.

(** ** Chunk-size lines *)

Lemma is_hexdig_CR : is_hexdig CR = false. Proof. reflexivity. Qed.

Lemma cr_sp_chunk : cr_sp_ok chunk_rule = true. Proof. vm_compute. reflexivity. Qed.

Lemma chunk_line_dead_fails x x' w bcr : chunk_line_dead x = true -> (x' = x \/ x = x' ++ [CR]) ->
  forall hs ext, span is_hexdig (sb bcr (x' ++ w)) = (hs, ext) ->
  matchb chunk_size hs && matchb chunk_ext ext = false.
Proof.
  intros D Hx hs ext Sp. destruct (norm_content x x' w bcr Hx) as [z Ez].
  apply not_true_iff_false. intros H. apply andb_true_iff in H as [H1 H2].
  apply matchb_spec in H1, H2. apply span_spec in Sp. rewrite Sp in Ez.
  assert (Hm : matches chunk_rule (hs ++ ext)) by (constructor; assumption).
  pose proof (dead_viable _ _ _ _ cr_sp_chunk Hm Ez) as V.
  unfold chunk_line_dead in D. rewrite V in D. discriminate.
Qed.

Lemma chunk_line_dead_app u w : chunk_line_dead u = true -> chunk_line_dead (u ++ w) = true.
Proof.
  unfold chunk_line_dead. destruct (norm_app u w) as [z ->]. intros H. apply negb_true_iff in H.
  apply negb_true_iff, not_true_iff_false. intros V. apply viable_prefix in V. congruence.
Qed.

(** ** Consistency: a dead partial line is rejected when it ends *)

Section Consistency.
  Variable p : Profile.

  Lemma head_loop_dead_app m x y :
    pline p PStart x = LMore -> start_dead x = true -> head_loop p (S m) (x ++ y) = Err 400.
  Proof.
    intros L D. unfold pline in L. pose proof (line_more_split _ _ _ L) as Hx.
    cbn [head_loop]. destruct (pline p PStart (x ++ y)) as [c x1| |] eqn:E.
    - unfold pline in E. destruct (line_app_more _ _ _ _ _ _ Hx E) as (x' & w & Hx' & ->).
      pose proof (start_dead_nonempty x x' w (bare_cr p PStart) D Hx') as Hne.
      destruct (sb (bare_cr p PStart) (x' ++ w)) as [|b c] eqn:Ec; [contradiction|].
      destruct (reqline_exec p (b :: c)) as [rl|] eqn:R; [|reflexivity].
      exfalso. rewrite <- Ec in R.
      exact (start_dead_content p x x' w _ rl D Hx' (reqline_exec_sound p _ _ R)).
    - reflexivity.
    - rewrite start_dead_app by exact D. reflexivity.
  Qed.

  Lemma fields_loop_dead_app pos m cur first x y :
    pline p pos x = LMore -> name_dead x = true -> fields_loop p pos (S m) cur first (x ++ y) = Err 400.
  Proof.
    intros L D. unfold pline in L. pose proof (line_more_split _ _ _ L) as Hx.
    cbn [fields_loop]. destruct (pline p pos (x ++ y)) as [c x1| |] eqn:E.
    - unfold pline in E. destruct (line_app_more _ _ _ _ _ _ Hx E) as (x' & w & Hx' & ->).
      destruct (name_dead_fails x x' w (bare_cr p pos) D Hx') as (b & c & Ec & Hs & Hf). rewrite Ec, Hs.
      destruct (split_first COLON (b :: c)) as [[n r]|]; [|reflexivity].
      destruct Hf as [Hm Hw]. rewrite Hm, Hw, andb_false_r. reflexivity.
    - reflexivity.
    - rewrite name_dead_app by exact D. reflexivity.
  Qed.

  Lemma chunk_loop_dead_app m x y :
    line false (bare_cr_chunk p) x = LMore -> chunk_line_dead x = true ->
    chunk_loop p (S m) (x ++ y) = Err 400.
  Proof.
    intros L D. pose proof (line_more_split _ _ _ L) as Hx.
    cbn [chunk_loop]. destruct (line false (bare_cr_chunk p) (x ++ y)) as [c x1| |] eqn:E.
    - destruct (line_app_more _ _ _ _ _ _ Hx E) as (x' & w & Hx' & ->).
      destruct (span is_hexdig _) as [hs ext] eqn:Sp.
      rewrite (chunk_line_dead_fails x x' w _ D Hx' _ _ Sp). reflexivity.
    - reflexivity.
    - rewrite chunk_line_dead_app by exact D. reflexivity.
  Qed.
End Consistency.

(** ** Liveness: waiting is never on a dead input *)

Lemma line_vs_generous blf bcr x c0 x1 : next_line true x = LOk c0 x1 ->
  line blf bcr x = LBad \/ exists c, line blf bcr x = LOk c x1 /\ (c = [] <-> c0 = []).
Proof.
  intros E. destruct (line blf bcr x) as [c x1'| |] eqn:L.
  - right. destruct (line_generous _ _ _ _ _ L) as (c0' & E' & Hc). rewrite E in E'.
    injection E' as <- <-. exists c. split; [reflexivity|tauto].
  - left. reflexivity.
  - apply line_more in L. congruence.
Qed.

Lemma line_next_false bcr x c x1 : next_line false x = LOk c x1 -> line false bcr x = LOk (sb bcr c) x1.
Proof. intros E. unfold line. rewrite E. destruct bcr; reflexivity. Qed.

Lemma span_hex_sb bcr c hs ext : span is_hexdig c = (hs, ext) -> span is_hexdig (sb bcr c) = (hs, sb bcr ext).
Proof.
  destruct bcr; [|unfold sb; auto]. unfold sb. revert hs.
  induction c as [|b c IH]; intros hs H; cbn [span map] in H |- *; [injection H as <- <-; reflexivity|].
  destruct (is_hexdig b) eqn:Hb.
  - assert (b <> CR) by (intros ->; rewrite is_hexdig_CR in Hb; discriminate).
    rewrite (sub_byte_id b H0), Hb. destruct (span is_hexdig c) as [l r] eqn:E.
    injection H as <- <-. rewrite (IH l eq_refl). reflexivity.
  - injection H as <- <-. cbn [map].
    destruct (byte_eqb b CR) eqn:Ec.
    + apply byte_eqb_eq in Ec. subst b. reflexivity.
    + rewrite (sub_byte_id b (byte_eqb_neq _ _ Ec)), Hb. reflexivity.
Qed.

Lemma Fields_ended q pos cur first x fs x' : Fields q pos cur first x fs x' -> FieldsEnded x.
Proof.
  induction 1 as [cur first x x' o E _|cur first x x1 n r o fs x' E _ _ _ IH
                 |cur first x x1 n w r o fs x' _ E _ _ _ _ _ IH|x x1 b c fs x' _ E _ _ IH
                 |first x x1 n r b c k fs x' _ E _ _ IH];
    unfold pline in E; destruct (line_generous _ _ _ _ _ E) as (c0 & E0 & Hc).
  - apply (FE_end _ x'). rewrite E0. f_equal. apply Hc. reflexivity.
  - destruct c0 as [|b0 c0]; [exfalso; destruct Hc as [Hz _]; specialize (Hz eq_refl); apply (f_equal (@length byte)) in Hz; rewrite ?length_app in Hz; cbn in Hz; lia|].
    exact (FE_line _ _ _ _ E0 IH).
  - destruct c0 as [|b0 c0]; [exfalso; destruct Hc as [Hz _]; specialize (Hz eq_refl); apply (f_equal (@length byte)) in Hz; rewrite ?length_app in Hz; cbn in Hz; lia|].
    exact (FE_line _ _ _ _ E0 IH).
  - destruct c0 as [|b0 c0]; [exfalso; destruct Hc as [Hz _]; specialize (Hz eq_refl); apply (f_equal (@length byte)) in Hz; rewrite ?length_app in Hz; cbn in Hz; lia|].
    exact (FE_line _ _ _ _ E0 IH).
  - destruct c0 as [|b0 c0]; [exfalso; destruct Hc as [Hz _]; specialize (Hz eq_refl); apply (f_equal (@length byte)) in Hz; rewrite ?length_app in Hz; cbn in Hz; lia|].
    exact (FE_line _ _ _ _ E0 IH).
Qed.

Lemma Head_ended q x rl fs x' : Head q x rl fs x' -> HeadEnded x.
Proof.
  induction 1 as [x x1 rl fs x' _ E _ IH|x c x1 rl fs x' E Hr HF];
    unfold pline in E; destruct (line_generous _ _ _ _ _ E) as (c0 & E0 & Hc).
  - assert (c0 = []) by (apply Hc; reflexivity). subst c0. exact (HE_skip _ _ E0 IH).
  - destruct c0 as [|b0 c0].
    + exfalso. apply (ReqLine_nonempty q c rl Hr). apply Hc. reflexivity.
    + exact (HE_start _ _ _ _ E0 (Fields_ended _ _ _ _ _ _ _ HF)).
Qed.

Lemma fields_dead_not_ended x : FieldsDead x -> FieldsEnded x -> False.
Proof.
  induction 1 as [u Hu _|x b c x1 E _ IH]; intros HF.
  - destruct HF as [? ? E|? ? ? ? E _]; unfold next_line in E; rewrite Hu in E; discriminate.
  - destruct HF as [? ? E'|? ? ? ? E' HF']; rewrite E in E'; inversion E'; subst. exact (IH HF').
Qed.

Lemma head_dead_not_ended x : HeadDead x -> HeadEnded x -> False.
Proof.
  induction 1 as [u Hu _|x x1 E _ IH|x b c x1 E HD]; intros HE.
  - destruct HE as [? ? E _|? ? ? ? E _]; unfold next_line in E; rewrite Hu in E; discriminate.
  - destruct HE as [? ? E' HE'|? ? ? ? E' _]; rewrite E in E'; inversion E'; subst. exact (IH HE').
  - destruct HE as [? ? E' _|? ? ? ? E' HF]; rewrite E in E'; inversion E'; subst.
    exact (fields_dead_not_ended _ HD HF).
Qed.

Section Liveness.
  Variable p : Profile.

  Lemma fields_dead_not_more pos : forall x, FieldsDead x ->
    forall n cur first, fields_loop p pos n cur first x = More -> False.
  Proof.
    induction 1 as [u Hu D|x b c x1 E _ IH]; intros [|n] cur first H; cbn [fields_loop] in H;
      try discriminate; unfold pline in H.
    - rewrite (line_of_split _ _ _ Hu), D in H. discriminate.
    - destruct (line_vs_generous (bare_lf p pos) (bare_cr p pos) _ _ _ E) as [L|(c' & L & Hc)];
        rewrite L in H; [discriminate|].
      destruct c' as [|b' c']; [destruct (flush p pos cur); discriminate|].
      repeat match goal with
        | H : (if ?b then _ else _) = More |- _ => destruct b
        | H : (match ?t with _ => _ end) = More |- _ => destruct t
        | H : res_map _ _ = More |- _ => apply res_map_more in H
        | H : Err _ = More |- _ => discriminate H
        | H : Ok _ _ = More |- _ => discriminate H
        end; eauto.
  Qed.

  Lemma head_dead_not_more : forall x, HeadDead x -> forall n, head_loop p n x = More -> False.
  Proof.
    induction 1 as [u Hu D|x x1 E _ IH|x b c x1 E HD]; intros [|n] H; cbn [head_loop] in H;
      try discriminate; unfold pline in H.
    - rewrite (line_of_split _ _ _ Hu), D in H. discriminate.
    - destruct (line_vs_generous (bare_lf p PStart) (bare_cr p PStart) _ _ _ E) as [L|(c' & L & Hc)];
        rewrite L in H; [discriminate|].
      assert (c' = []) by (apply Hc; reflexivity). subst c'.
      destruct (skip_leading_empty p); [exact (IH _ H)|discriminate].
    - destruct (line_vs_generous (bare_lf p PStart) (bare_cr p PStart) _ _ _ E) as [L|(c' & L & Hc)];
        rewrite L in H; [discriminate|].
      destruct c' as [|b' c']; [assert (Hz : b :: c = []) by (apply Hc; reflexivity); discriminate|].
      destruct (reqline_exec p (b' :: c')); [|discriminate].
      apply res_map_more in H. exact (fields_dead_not_more _ _ HD _ _ _ H).
  Qed.

  Lemma chunks_dead_not_more : forall x, ChunksDead x -> forall k, chunk_loop p k x = More -> False.
  Proof.
    induction 1 as [u Hu D|x c x1 hs ext E Sp Hpos Hlt Hnth|x c x1 hs ext d x2 E Sp Hpos Hd Hx1 _ IH];
      intros [|k] H; cbn [chunk_loop] in H; try discriminate.
    - rewrite (line_of_split _ _ _ Hu), D in H. discriminate.
    - rewrite (line_next_false _ _ _ _ E), (span_hex_sb _ _ _ _ Sp) in H.
      destruct (negb _); [discriminate|].
      replace (hex_value hs =? 0) with false in H by (symmetry; apply Nat.eqb_neq; lia).
      assert (Hb : byte_eqb (nth (hex_value hs) x1 x00) CR = false) by (apply not_true_iff_false;
        intros Hb; apply byte_eqb_eq in Hb; contradiction).
      destruct (length x1 <? hex_value hs + 2) eqn:L.
      + replace (hex_value hs <? length x1) with true in H by (symmetry; apply Nat.ltb_lt; exact Hlt).
        rewrite Hb in H. discriminate.
      + apply Nat.ltb_ge in L. rewrite (skipn_nth_cons_d _ x1 x00 Hlt), Hb in H.
        destruct (skipn (S (hex_value hs)) x1) eqn:Es.
        * apply (f_equal (@length byte)) in Es. rewrite length_skipn in Es. cbn in Es. lia.
        * cbn [andb] in H. discriminate.
    - rewrite (line_next_false _ _ _ _ E), (span_hex_sb _ _ _ _ Sp) in H.
      destruct (negb _); [discriminate|].
      replace (hex_value hs =? 0) with false in H by (symmetry; apply Nat.eqb_neq; lia).
      subst x1. rewrite length_app in H. cbn [length] in H.
      replace (length d + S (S (length x2)) <? hex_value hs + 2) with false in H
        by (symmetry; apply Nat.ltb_ge; lia).
      rewrite <- Hd, skipn_app, skipn_all, Nat.sub_diag in H. cbn [skipn app] in H.
      rewrite byte_eqb_refl, byte_eqb_refl in H. cbn [andb] in H.
      apply res_map_more in H. exact (IH _ H).
  Qed.
End Liveness.

Section Exec.
  Variable p : Profile.

  Lemma chunk_loop_fuel n : forall x, chunk_loop p n x = OutOfFuel -> n <= length x.
  Proof.
    induction n as [|n IH]; intros x H; [lia|]. cbn [chunk_loop] in H.
    destruct (line false (bare_cr_chunk p) x) as [c x1| |] eqn:L;
      [|discriminate|destruct (chunk_line_dead x); discriminate].
    pose proof (line_length _ _ _ _ _ L) as Hl.
    destruct (span is_hexdig c) as [hs ext].
    destruct (negb _); [discriminate|].
    destruct (hex_value hs =? 0).
    - destruct (matchb zeros hs); [|discriminate].
      apply res_map_oof in H. pose proof (fields_loop_fuel p _ _ _ _ _ H). lia.
    - destruct (length x1 <? hex_value hs + 2); [destruct (_ && _); discriminate|].
      destruct (skipn (hex_value hs) x1) as [|b1 [|b2 x2]] eqn:Sk; try discriminate.
      destruct (byte_eqb b1 CR && byte_eqb b2 LF); [|discriminate].
      apply res_map_oof in H. pose proof (IH _ H).
      assert (length x2 < length x1).
      { apply (f_equal (@length byte)) in Sk. rewrite length_skipn in Sk. cbn in Sk. lia. }
      lia.
  Qed.

  (** With the fuel [spec] gives it, the parser never runs out. *)
  Lemma exec_fuel_no_oof x : exec_fuel p (S (length x)) x <> OutOfFuel.
  Proof.
    intros H. unfold exec_fuel in H. destruct (early p (S (length x)) x); [discriminate|]. unfold exec_core in H.
    destruct (head_loop p (S (length x)) x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Eh; try discriminate.
    - pose proof (Head_length _ _ _ _ _ (head_loop_sound p _ _ _ _ _ Eh)) as Hl.
      repeat match goal with H : (if ?b then _ else _) = OutOfFuel |- _ => destruct b; [discriminate|] end.
      apply res_map_oof in H. unfold req_body_exec in H.
      destruct (bytes_eqb m s_CONNECT).
      + unfold framing_exec in H. cbv zeta in H.
        destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|];
          repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end; discriminate.
      + unfold body_exec in H. cbv zeta in H.
        destruct (field_values s_transfer_encoding fs).
        * destruct (field_values s_content_length fs);
            repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end; discriminate.
        * repeat match goal with H : (if ?c then _ else _) = OutOfFuel |- _ => destruct c; [discriminate|] end.
          apply res_map_oof in H. pose proof (chunk_loop_fuel _ _ H). lia.
    - pose proof (head_loop_fuel p _ _ Eh). lia.
  Qed.

  Lemma head_lenient_same x rl1 fs1 x1 rl2 fs2 x2 :
    Head p x rl1 fs1 x1 -> Head lenient_req x rl2 fs2 x2 ->
    rl1 = rl2 /\ x1 = x2 /\ (field_values s_transfer_encoding fs1 = [] <-> field_values s_transfer_encoding fs2 = []).
  Proof.
    intros H1 H2.
    apply (Head_mono p lenient (profile_le_lenient p)) in H1.
    apply (Head_mono lenient_req lenient (profile_le_lenient lenient_req)) in H2.
    destruct (head_loop_complete lenient _ _ _ _ H1 (S (length x))) as (f1 & E1 & S1); [lia|].
    destruct (head_loop_complete lenient _ _ _ _ H2 (S (length x))) as (f2 & E2 & S2); [lia|].
    rewrite E1 in E2. injection E2 as <- <- <-. split; [reflexivity|]. split; [reflexivity|].
    pose proof (field_values_sim s_transfer_encoding _ _ S1) as V1.
    pose proof (field_values_sim s_transfer_encoding _ _ S2) as V2.
    rewrite (map_sq_nil _ _ V1), (map_sq_nil _ _ V2). tauto.
  Qed.

  Lemma exec_body_dead x : BodyDead x -> exec_fuel p (S (length x)) x = More -> False.
  Proof.
    intros (m & t & minor & fs & x1 & Hh & Hc & Hte & Hd) H. unfold exec_fuel in H.
    destruct (early p (S (length x)) x); [discriminate|]. unfold exec_core in H.
    destruct (head_loop p (S (length x)) x) as [[[[m' t'] [maj minor']] fs'] x1'| | |] eqn:Eh;
      try discriminate.
    - destruct (head_lenient_same _ _ _ _ _ _ _ (head_loop_sound p _ _ _ _ _ Eh) Hh) as (Erl & -> & Ete).
      injection Erl as -> -> -> ->.
      repeat match goal with H : (if ?b then _ else _) = More |- _ => destruct b; [discriminate|] end.
      apply res_map_more in H. unfold req_body_exec in H. rewrite Hc in H.
      unfold body_exec in H. cbv zeta in H.
      assert (Hne : field_values s_transfer_encoding fs' <> []) by (intros E; apply Hte, Ete, E).
      destruct (field_values s_transfer_encoding fs') eqn:Ef; [contradiction|].
      repeat match goal with H : (if ?c then _ else _) = More |- _ => destruct c; [discriminate|] end.
      apply res_map_more in H. exact (chunks_dead_not_more p _ Hd _ H).
    - exact (head_loop_more p _ _ Eh (Head_ended _ _ _ _ _ Hh)).
  Qed.

  (** When the parser waits, the input is not dead. *)
  Theorem exec_wait_not_dead x :
    exec_fuel p (S (length x)) x = More -> ~ HeadDead x /\ ~ BodyDead x.
  Proof.
    intros H. split; [|intros Hb; exact (exec_body_dead _ Hb H)].
    intros HD. unfold exec_fuel in H. destruct (early p (S (length x)) x); [discriminate|]. unfold exec_core in H.
    destruct (head_loop p (S (length x)) x) as [[rl fs] x1| | |] eqn:Eh; try discriminate.
    - exact (head_dead_not_ended _ HD (Head_ended _ _ _ _ _ (head_loop_sound p _ _ _ _ _ Eh))).
    - exact (head_dead_not_more p _ HD _ Eh).
  Qed.
End Exec.
